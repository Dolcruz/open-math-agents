"""Exact four-row frontier enumeration; all codes are high-column-first."""
from pathlib import Path
from collections import defaultdict
HERE=Path(__file__).resolve().parent

def encode(xs,b):
    z=0
    for x in xs:z=b*z+x
    return z

def digits(x,n,b):
    return [x//b**(n-1-i)%b for i in range(n)]

def transpose(c):
    rows=digits(c,4,27)
    return encode([sum(rows[r]//3**j%3*3**r for r in range(4)) for j in range(3)],81)

def project(c,width,lower=False):
    cols=digits(c,width,81)
    return encode([x//3 if lower else x%27 for x in cols],27)

def main():
    ns=defaultdict(list)
    for line in (HERE/'a186564_quads.tsv').read_text().splitlines():
        s,d=map(int,line.split())
        hs=s%27*729+(s//27%27)*27+s//729
        ns[hs].append(d)
    isq=lambda s,d:d in ns.get(s,())
    initial=sorted(transpose(s*27+d) for s,ds in ns.items() for d in ds)
    assert len(initial)==len(set(initial))==721
    def vok(s):
        cols=digits(s,3,81)
        rows=[sum(cols[j]//3**r%3*3**j for j in range(3)) for r in range(4)]
        return isq(encode(rows[:3],27),rows[3])
    def step(s,d):
        return (isq(project(s,3),d%27) and
                isq(project(s,3,True),d//3) and vok(s%6561*81+d))
    next4={s:[d for d in range(81) if step(s,d)]for s in initial}
    next4={s:ds for s,ds in next4.items()if ds}
    edges=sum(len(ds)for ds in next4.values())
    assert edges==173
    (HERE/'a186564_vertical_initial.tsv').write_text('\n'.join(map(str,initial))+'\n')
    (HERE/'a186564_vertical_next.tsv').write_text(''.join(f'{s}\t{d}\n'for s,ds in next4.items()for d in ds))
    codes=initial
    for width in range(4,8):
        codes=[81*s+d for s in codes for d in next4.get(s%531441,())]
        assert len(codes)==len(set(codes))
        print('width',width,'count',len(codes),flush=True)
    assert len(codes)==2617
    (HERE/'a186564_vertical_edges.tsv').write_text(''.join(f'{c}\t{project(c,7)}\t{project(c,7,True)}\n'for c in codes))
    strips=[list(map(int,l.split()))for l in (HERE/'a186564_strips.tsv').read_text().splitlines()]
    high=lambda c:encode([c//27**j%27 for j in range(7)],27)
    hg={s[0]:high(s[1])for s in strips}
    oldE=[tuple(map(int,l.split()))for l in (HERE/'a186564_transitions.tsv').read_text().splitlines()]
    assert {(project(c,7),project(c,7,True))for c in codes}=={(hg[s],hg[t])for s,t in oldE}
    print('vertical sources',len(next4),'localedges',edges,'graphcomparison PASS')

if __name__=='__main__':main()
