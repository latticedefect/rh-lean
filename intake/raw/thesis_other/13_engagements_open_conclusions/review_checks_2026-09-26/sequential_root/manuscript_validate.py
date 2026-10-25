from pathlib import Path
import subprocess,re,json,hashlib
root=Path.cwd();p=root/'thesis_final/13_engagements_open_conclusions/chapter.md';out=Path(__file__).parent
old=subprocess.check_output(['git','show','b297a766:thesis_final/13_engagements_open_conclusions/chapter.md'],text=True);new=p.read_text()
labels=lambda s:set(re.findall(r'\\label\{([^}]+)\}|\{#([^}]+)\}',s))
oldlabels=labels(old);newlabels=labels(new);assert oldlabels<=newlabels
numbers=lambda s:re.findall(r'^#{2,4} (13\.[0-9]+[a-z]?(?:\.[0-9A-Z]+[a-z]?)?)\b',s,re.M)
assert numbers(new)==numbers(old)
bib=(root/'thesis_final/bibliography/refs.bib').read_text();keys=set(re.findall(r'@\w+\s*\{\s*([^,]+)',bib));cites=set(re.findall(r'(?:\[@|;\s*@)([\w:-]+)',new));assert cites<=keys,cites-keys
parsed=subprocess.run(['pandoc',str(p),'-f','markdown+tex_math_single_backslash','-t','json'],capture_output=True,text=True);assert parsed.returncode==0,parsed.stderr
ast=json.loads(parsed.stdout);math=[];stray=[]
def walk(x):
 if isinstance(x,dict):
  if x.get('t')=='Math':math.append(x['c'][1])
  if x.get('t')=='Str' and re.search(r'\\(?:approx|times|varphi|frac|Delta)',x.get('c','')):stray.append(x['c'])
  for v in x.values():walk(v)
 elif isinstance(x,list):
  for v in x:walk(v)
walk(ast)
assert len(math)>1000
assert not stray,stray
paths=json.loads((out/'path_expansions.json').read_text())
for path in paths.values():assert (root/'thesis_final'/path).is_file(),path
def section(text,a,b):return text[text.index(a):text.index(b,text.index(a))]
assert section(old,'#### Integer scaling dimension: retain the finite terms','**5. The resolvent as a candidate')==section(new,'#### Integer scaling dimension: retain the finite terms','**5. The resolvent as a candidate')
assert section(old,'**Theorem (BH momentum polynomial at integer','**Corollary.**')==section(new,'**Theorem (BH momentum polynomial at integer','**Corollary.**')
assert section(old,'#### 13.1.1b','### 13.1.2')==section(new,'#### 13.1.1b','### 13.1.2')
record={'chapter_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'original_lines':len(old.splitlines()),'current_lines':len(new.splitlines()),'old_label_count':len(oldlabels),'new_label_count':len(newlabels),'lost_labels':list(oldlabels-newlabels),'section_number_order_preserved':True,'citation_keys_resolved':sorted(cites),'pandoc_math_nodes':len(math),'pandoc_stderr':parsed.stderr,'stray_math_commands':stray,'unique_script_paths_repaired':len(paths),'finite_width_integer_dimension_audit_verbatim':True,'BH_low_degree_polynomial_proof_verbatim':True,'LeeYang_subsection_verbatim':True}
(out/'manuscript_validate.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
