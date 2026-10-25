#!/usr/bin/env python3
"""
md_to_latex.py — Clean markdown-to-LaTeX converter for thesis chapters.

Handles:
- # → \chapter, ## → \section, ### → \subsection
- {#sec:...} anchors → \label{sec:...}
- $$...$$ with \label → \begin{equation}...\end{equation}
- $$...$$ without label → \[...\]
- > blockquotes → \begin{quote}...\end{quote}
- **bold** → \textbf{}, *italic* → \textit{}
- `code` → \texttt{}
- - list items → \begin{itemize}...\end{itemize}
- 1. numbered → \begin{enumerate}...\end{enumerate}
- [@key] → \cite{key}
- Markdown tables → \begin{table}...\begin{tabular}...\end{tabular}
- § → \S{}
- Bare \to, \sim etc. outside math → wrapped in $...$

Usage: python3 md_to_latex.py input.md output.tex
"""

import re
import sys

def convert_inline(line):
    """Convert inline markdown to LaTeX."""
    # [@key] → \cite{key}
    line = re.sub(r'\[@([^\]]+)\]', r'\\cite{\1}', line)

    # **bold** → \textbf{bold} (do before italic)
    line = re.sub(r'\*\*([^*]+)\*\*', r'\\textbf{\1}', line)

    # *italic* → \textit{italic} (but not inside math $...$)
    # Simple: just convert *text* where text doesn't contain $
    line = re.sub(r'(?<!\*)\*([^*$]+)\*(?!\*)', r'\\textit{\1}', line)

    # `code` → \texttt{code}
    line = re.sub(r'`([^`]+)`', lambda m: '\\texttt{' + m.group(1).replace('_', '\\_') + '}', line)

    # § → \S{}
    line = line.replace('§', '\\S{}')

    # Fix bare \to outside math
    line = re.sub(r'(?<!\$)\\to(?!\$)', r'$\\to$', line)

    return line

def convert_md_to_latex(input_path, output_path):
    with open(input_path, 'r') as f:
        lines = f.readlines()

    output = []
    i = 0
    in_list = False
    list_type = None  # 'itemize' or 'enumerate'
    in_table = False
    table_lines = []
    in_display_math = False
    math_lines = []
    in_quote = False

    while i < len(lines):
        line = lines[i].rstrip()

        # --- Display math $$...$$ ---
        if line.startswith('$$') and not in_display_math:
            if line.endswith('$$') and line.count('$$') == 2 and len(line) > 4:
                # Single-line display math
                content = line[2:-2]
                label_match = re.search(r'\\label\{([^}]+)\}', content)
                if label_match:
                    content = content.replace(label_match.group(0), '').strip()
                    output.append('\\begin{equation}')
                    output.append(content)
                    output.append('\\label{' + label_match.group(1) + '}')
                    output.append('\\end{equation}')
                else:
                    output.append('\\[')
                    output.append(content)
                    output.append('\\]')
            else:
                in_display_math = True
                math_lines = []
                if len(line) > 2:
                    math_lines.append(line[2:])
            i += 1
            continue

        if in_display_math:
            if line.endswith('$$'):
                if len(line) > 2:
                    math_lines.append(line[:-2])
                content = '\n'.join(math_lines)
                label_match = re.search(r'\\label\{([^}]+)\}', content)
                if label_match:
                    content = content.replace(label_match.group(0), '').strip()
                    output.append('\\begin{equation}')
                    output.append(content)
                    output.append('\\label{' + label_match.group(1) + '}')
                    output.append('\\end{equation}')
                else:
                    output.append('\\[')
                    output.append(content)
                    output.append('\\]')
                in_display_math = False
                math_lines = []
            else:
                math_lines.append(line)
            i += 1
            continue

        # --- Headers ---
        if line.startswith('# ') and not line.startswith('## '):
            title = line[2:].strip()
            # Remove "Chapter N — " prefix
            title = re.sub(r'^Chapter \d+ [—–-] ', '', title)
            anchor = ''
            anchor_match = re.search(r'\{#([^}]+)\}', title)
            if anchor_match:
                anchor = '\\label{' + anchor_match.group(1) + '}'
                title = title.replace(anchor_match.group(0), '').strip()
            title = convert_inline(title)
            output.append('\\chapter{' + title + '}' + anchor)
            i += 1
            continue

        if line.startswith('## '):
            title = line[3:].strip()
            # Remove "6.X " number prefix
            title = re.sub(r'^\d+\.\d+\s+', '', title)
            anchor = ''
            anchor_match = re.search(r'\{#([^}]+)\}', title)
            if anchor_match:
                anchor = '\\label{' + anchor_match.group(1) + '}'
                title = title.replace(anchor_match.group(0), '').strip()
            title = convert_inline(title)
            output.append('')
            output.append('\\section{' + title + '}' + anchor)
            i += 1
            continue

        if line.startswith('### '):
            title = line[4:].strip()
            title = re.sub(r'^\d+\.\d+\.\d+\s+', '', title)
            anchor = ''
            anchor_match = re.search(r'\{#([^}]+)\}', title)
            if anchor_match:
                anchor = '\\label{' + anchor_match.group(1) + '}'
                title = title.replace(anchor_match.group(0), '').strip()
            title = convert_inline(title)
            output.append('')
            output.append('\\subsection{' + title + '}' + anchor)
            i += 1
            continue

        # --- Horizontal rules ---
        if line.strip() == '---':
            output.append('')
            i += 1
            continue

        # --- Blockquotes ---
        if line.startswith('> '):
            if not in_quote:
                output.append('\\begin{quote}')
                in_quote = True
            content = line[2:].strip()
            content = convert_inline(content)
            output.append(content)
            i += 1
            continue
        elif in_quote and (line.strip() == '' or not line.startswith('>')):
            output.append('\\end{quote}')
            in_quote = False
            # Don't skip — process this line normally

        # --- Tables ---
        if line.startswith('|') and not in_table:
            in_table = True
            table_lines = [line]
            i += 1
            continue
        elif in_table:
            if line.startswith('|'):
                table_lines.append(line)
                i += 1
                continue
            else:
                # End of table — convert
                output.extend(convert_table(table_lines))
                in_table = False
                table_lines = []
                # Don't skip — process this line

        # --- Lists ---
        if re.match(r'^- ', line) or re.match(r'^\d+\. ', line):
            new_type = 'enumerate' if re.match(r'^\d+\. ', line) else 'itemize'
            if not in_list:
                output.append('\\begin{' + new_type + '}')
                in_list = True
                list_type = new_type
            if re.match(r'^\d+\. ', line):
                content = re.sub(r'^\d+\.\s+', '', line)
            else:
                content = line[2:]
            content = convert_inline(content)
            output.append('\\item ' + content)
            i += 1
            continue
        elif in_list and line.startswith('  '):
            # Continuation of list item
            content = convert_inline(line.strip())
            output.append('  ' + content)
            i += 1
            continue
        elif in_list:
            output.append('\\end{' + list_type + '}')
            in_list = False
            list_type = None
            # Don't skip

        # --- Regular paragraphs ---
        if line.strip() == '':
            output.append('')
        else:
            output.append(convert_inline(line))

        i += 1

    # Close any open environments
    if in_list:
        output.append('\\end{' + list_type + '}')
    if in_quote:
        output.append('\\end{quote}')
    if in_table:
        output.extend(convert_table(table_lines))

    with open(output_path, 'w') as f:
        f.write('\n'.join(output))

    print(f"Converted {input_path} → {output_path} ({len(output)} lines)")

def convert_table(table_lines):
    """Convert markdown table lines to LaTeX tabular."""
    if len(table_lines) < 2:
        return table_lines

    # Parse header
    header = [c.strip() for c in table_lines[0].split('|')[1:-1]]
    ncols = len(header)

    # Skip separator line (|---|---|...)
    data_start = 2 if len(table_lines) > 1 and re.match(r'^\|[-:|]+\|$', table_lines[1].strip()) else 1

    result = []
    col_spec = 'l' * ncols
    result.append('\\begin{table}[htbp]')
    result.append('\\centering')
    result.append('\\begin{tabular}{' + col_spec + '}')
    result.append('\\toprule')

    # Header row
    header_tex = [convert_inline(h) for h in header]
    result.append(' & '.join(header_tex) + ' \\\\')
    result.append('\\midrule')

    # Data rows
    for line in table_lines[data_start:]:
        cells = [c.strip() for c in line.split('|')[1:-1]]
        cells_tex = [convert_inline(c) for c in cells]
        result.append(' & '.join(cells_tex) + ' \\\\')

    result.append('\\bottomrule')
    result.append('\\end{tabular}')
    result.append('\\end{table}')

    return result

if __name__ == '__main__':
    if len(sys.argv) != 3:
        print(f"Usage: {sys.argv[0]} input.md output.tex")
        sys.exit(1)
    convert_md_to_latex(sys.argv[1], sys.argv[2])
