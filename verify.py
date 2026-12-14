"""Compile all modules with Lean and audit every explicit theorem and lemma.
No model data, packages beyond Lean, or credentials are required."""
import hashlib, json, re, os, sys, tempfile, subprocess as sp
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
os.chdir(root)
def cmd(args):
    p=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT,encoding='utf8',errors='replace',timeout=400)
    if p.returncode:
        raise RuntimeError(p.stdout[-1800:])
    return p.stdout
def declarations(text):
    stack=[]
    for no,line in enumerate(text.splitlines(),1):
        m=re.match(r'^(namespace|section|end)(?:\s+([^\s]+))?\s*$',line.strip())
        if m:
            if m[1]=='end':
                if stack:stack.pop()
            else:stack.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s{(:]+)',line)
        if m:yield no,'.'.join([v for v in stack if v]+[m[1]])
def audit(p):
    text=p.read_text(encoding='utf-8-sig')
    items=list(declarations(text))
    assert items,p
    if re.search(r'(?m)^\s*(?:axiom|unsafe|opaque|sorry|admit)\b',text):raise ValueError(p)
    extra='\n'.join('#print axioms '+name for _,name in items)
    with tempfile.TemporaryDirectory(dir=root) as h:
        src=Path(h)/'Inspect.lean'
        src.write_text(text+'\n\n'+extra+'\n',encoding='utf-8')
        out=cmd(['lake','env','lean',str(src)])
    found=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    if len(found)!=len(items) or 'sorryAx' in out or 'uses `sorry`' in out:raise ValueError((str(p),out[-450:]))
    rows=[]
    for (line,name),(reported,used)in zip(items,found):
        a=sorted(x.strip()for x in used.split(',')if x.strip())
        if not set(a)<={'propext','Quot.sound','Classical.choice'}:raise ValueError((p,name,a))
        if reported!=name and not reported.endswith('.'+name):raise ValueError((name,reported))
        rows.append(dict(name=name,line=line,axioms=a))
    return dict(file=p.as_posix(),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),declarations=rows)
if __name__=='__main__':
    version=cmd(['lean','--version']).strip()
    assert '4.35.0' in version,version
    print(cmd(['lake','build']).strip().splitlines()[-1],flush=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        checked=list(pool.map(audit,sorted(Path('FormalProofs').glob('*.lean'))))
    n=sum(len(row['declarations'])for row in checked)
    print('Checked',n,'declarations across',len(checked),'modules')
    record=dict(lean='4.35.0',checked=n,modules=checked)
    dump=json.dumps(record,indent=2,ensure_ascii=False)+'\n'
    dest=Path('audit.json')
    if '--check' in sys.argv:
        assert json.loads(dest.read_text(encoding='utf8'))==record,'Receipt does not match'
    else:dest.write_text(dump,encoding='utf8')
