"""Source-location census for RH work, not a proof or dependency audit.

The input is the saved rg --files --hidden --no-ignore scan with cache,
dependency build, and verification directories excluded. Nothing is compiled.
"""
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re

project = Path(__file__).resolve().parents[2]
workspace = project.parents[2]
out = project / 'RHClose/verification'
snapshot = Path('/private/tmp/rh-brick-files-all-20260906.txt')
if not snapshot.exists():
    snapshot = out / 'September06RHBricks.paths.txt'
prefixes = ('thesis_final/16_riemann_hypothesis/',
            'thesis_final/14_number_theory/',
            'thesis_final/experiments/sage/ch14_number_theory/')
paths = sorted(set(p for p in snapshot.read_text().splitlines()
                   if p.startswith(prefixes)))
(out / 'September06RHBricks.paths.txt').write_text('\n'.join(paths) + '\n')


def mask_comments_strings(text):
    """Retain offsets/newlines while masking Lean nested comments and strings."""
    result = list(text)
    i = depth = 0
    quoted = line_comment = False
    while i < len(text):
        pair = text[i:i + 2]
        if line_comment:
            if text[i] == '\n':
                line_comment = False
            else:
                result[i] = ' '
            i += 1
        elif depth:
            if pair == '/-':
                result[i:i + 2] = '  '
                depth += 1
                i += 2
            elif pair == '-/':
                result[i:i + 2] = '  '
                depth -= 1
                i += 2
            else:
                if text[i] != '\n':
                    result[i] = ' '
                i += 1
        elif quoted:
            if text[i] == '\\' and i + 1 < len(text):
                result[i] = ' '
                if text[i + 1] != '\n':
                    result[i + 1] = ' '
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                if text[i] != '\n':
                    result[i] = ' '
                i += 1
        elif pair == '/-':
            result[i:i + 2] = '  '
            depth = 1
            i += 2
        elif pair == '--':
            result[i:i + 2] = '  '
            line_comment = True
            i += 2
        elif text[i] == '"':
            result[i] = ' '
            quoted = True
            i += 1
        else:
            i += 1
    return ''.join(result)


declaration = re.compile(
    r'^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial|opaque)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|class|inductive|axiom|instance)'
    r'[ \t]+([^\s:({\[]+)', re.M)
files = []
declarations = []
duplicates = defaultdict(list)
tree_counts = Counter()
for relative in paths:
    path = workspace / relative
    row = {'path': relative, 'bytes': path.stat().st_size,
           'extension': path.suffix, 'sha256_lean_only': ''}
    if path.suffix == '.lean':
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        row['sha256_lean_only'] = digest
        duplicates[digest].append(relative)
        masked = mask_comments_strings(raw.decode('utf-8'))
        for match in declaration.finditer(masked):
            declarations.append({'path': relative,
                                 'line': masked.count('\n', 0, match.start()) + 1,
                                 'kind': match.group(1), 'name_as_written': match.group(2)})
        tree_counts['/'.join(Path(relative).parts[:3])] += 1
    files.append(row)


def tsv(name, rows, fields):
    with (out / name).open('w', newline='') as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, delimiter='\t')
        writer.writeheader()
        writer.writerows(rows)


tsv('September06RHBricks.files.tsv', files,
    ['path', 'bytes', 'extension', 'sha256_lean_only'])
tsv('September06RHBricks.declarations.tsv', declarations,
    ['path', 'line', 'kind', 'name_as_written'])
duplicate_groups = {h: p for h, p in duplicates.items() if len(p) > 1}
(out / 'September06RHBricks.duplicates.json').write_text(
    json.dumps(duplicate_groups, indent=2) + '\n')
summary = {
    'scope': list(prefixes), 'date': '2026-09-06',
    'method': 'Filtered saved no-ignore file scan; Lean byte hashes and comment/string-masked declaration regex. No compilation.',
    'excluded': ['.git', '.lake (including package checkouts)', 'node_modules',
                 '__pycache__', '.venv', 'venv', '.mypy_cache', '.pytest_cache',
                 '.cache', 'verification', 'compiled Lean/Python objects'],
    'file_paths_indexed': len(files),
    'lean_file_copies': sum(tree_counts.values()),
    'unique_lean_byte_contents': len(duplicates),
    'exact_duplicate_groups': len(duplicate_groups),
    'mechanical_declaration_rows_including_duplicates': len(declarations),
    'lean_copies_by_tree': dict(sorted(tree_counts.items())),
    'limits': ['A path or declaration indexed is not a theorem body inspected.',
               'Regex names are unqualified as written and are navigation aids, not Lean parser output.',
               'Byte equality establishes identical source, not compatible toolchains or proof dependencies.',
               'Semantic duplicates and dependencies in excluded .lake checkouts need separate inspection.',
               'Saved experiment outputs are indexed, not rerun or all reviewed.'],
}
(out / 'September06RHBricks.census.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps(summary, indent=2))
