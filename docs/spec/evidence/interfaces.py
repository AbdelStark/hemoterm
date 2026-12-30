"""Extracts the Blood interface blocks of the specification, adds stub bodies, and writes a workspace to type-check."""
import re,os,sys,glob
root=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..')); out=sys.argv[1]
os.makedirs(out)  # refuses an existing directory
default={'0002':'hemoterm.tui','0003':'hemoterm.tui','0004':'hemoterm.tui','0005':'hemoterm.tui','0006':'hemoterm.agent','0007':'hemoterm.tx','0008':'hemoterm.session','0009':'hemoterm.tx','0010':'hemoterm.agent','0011':'hemoterm.agent','0012':'hemoterm.agent'}
ns={}
def body(sig):
    params=sig[sig.index('('):]
    depth=0
    for i,c in enumerate(params):
        depth+= c=='('; depth-= c==')'
        if depth==0: break
    plist,rest=params[1:i],params[i+1:]
    moves=re.findall(r'move (\w+):',plist)
    b=' '.join(f'sink(move {m});' for m in moves)
    m=re.match(r'\s*->\s*(.+?)(?:\s+(?:needs|fails|from|ensures)\b|$)',rest.replace('\n',' '))
    if m:
        if m.group(1).strip().startswith('view'): b+=' p.patch'
        else: b+=' stub()'
    return '{ '+b+' }'
for f in sorted(glob.glob(root+'/spec/03*.md'))+sorted(glob.glob(root+'/rfcs/RFC-*.md')):
    k=re.search(r'RFC-(\d+)',f); cur=default.get(k.group(1)) if k else None
    for blk in re.findall(r'```blood\n(.*?)```',open(f).read(),re.S):
        if 'expect:' in blk or 'blood build' in blk: continue
        lines=blk.split('\n'); i=0; depth=0; buf=[]
        while i<len(lines):
            l=lines[i]
            m=re.match(r'namespace (\S+)',l)
            if m: cur=m.group(1); i+=1; continue
            if depth==0 and re.match(r'pub fn',l):
                sig=re.sub(r'\s*//.*','',l)
                while i+1<len(lines) and re.match(r'\s+(needs|fails|requires|->)',lines[i+1]): i+=1; sig+='\n'+re.sub(r'\s*//.*','',lines[i])
                buf.append(sig+' '+body(sig)); i+=1; continue
            c=re.sub(r'//.*','',l); depth+=c.count('{')-c.count('}')
            buf.append(l.replace('{ .. }','{ priv x: u8 }')); i+=1
        ns.setdefault(cur,[]).append(f'// {os.path.basename(f)}\n'+'\n'.join(buf))
deps={'hemoterm.tui':[],'hemoterm.tx':[],'hemoterm.session':['hemoterm.tx'],'hemoterm.agent':['hemoterm.tui','hemoterm.tx','hemoterm.session']}
mem=[]
for n,bl in ns.items():
    if n not in deps: print('skip',n); continue
    d=n.split('.')[1]; mem.append(d); os.makedirs(f'{out}/{d}')
    open(f'{out}/{d}/package.blood','w').write('Package { name: "%s", caps: [], deps: [%s] }\n'%(n,', '.join('Dep { name: "%s" }'%x for x in deps[n])))
    open(f'{out}/{d}/{d}.blood','w').write(f'namespace {n}\npriv fn stub<T: ?Discard>() -> T {{ stub<T>() }}\npriv fn sink<T: ?Discard>(move x: T) {{ sink<T>(move x) }}\n'+'\n'.join(bl))
open(out+'/workspace.blood','w').write('Workspace { members: [%s], toolchain: "0.0.28" }\n'%', '.join('"%s"'%x for x in mem))
