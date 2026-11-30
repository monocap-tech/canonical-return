import json,re,sys
from fractions import Fraction as F
sys.set_int_max_str_digits(0)
src=open('/home/claude/canonical-return/formalization/cr-alp/Comparator.lean').read()
blk=src[src.index('noncomputable def Dcap'):]
blk=blk[:blk.index('\n\n')]
bands=[(int(a),float(F(b))) for a,b in re.findall(r'if j ≤ (\d+) then ([\d/]+) else',blk)]
last=float(F(re.findall(r'else\s+([\d/]+)\s*$',blk.strip())[0]))
def D(j):
    for e,v in bands:
        if j<=e: return v
    return last
mins={};m=last
for j in range(9000,85,-1): m=min(m,D(j)); mins[j]=m
print('cap',last,'last band end',bands[-1][0],'D at',{j:round(D(j),3) for j in (256,512,850,1024,1536,2049)})
r=json.load(open('/tmp/scr/ap3_J8192.json'))
for k,s in r['sectors'].items():
    E=float(F(s['E']))
    e2={j:max(F(lo)**2,F(hi)**2) for j,lo,hi in s['prefix_intervals']}
    e2={j:float(v) for j,v in e2.items()}
    js=sorted(e2)
    far=sum(e2[j] for j in js if j>4096)  # ~ mass beyond 8192 if decay ~1/J
    print('sector',k,'mass beyond 8192 (extrapolated)/E %.2e'%(far/(last-2.625)/E),'rho ceiling', s['rho_upper'][:20])
    for J in (850,900,1024,1280,1536,2048,4096):
        pre=sum(e2[j]/(D(j)-2.625) for j in js if j<=J)
        raw=sum(e2[j] for j in js if j>J)+far
        tl=raw/(mins[J+1]-2.625)
        print('  J %5d prefix/E %.4f  true-tail/E %.4f  U/E(true tail) %.4f  room: bound may be %.0fx the true squared tail (U/E<0.43|0.39)'%(J,pre/E,tl/E,(pre+tl)/E,((0.43 if k=='1' else 0.39)*E-pre)/tl))
