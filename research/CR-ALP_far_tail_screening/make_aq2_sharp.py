s=open('cr_alp_123aq2_frozen_response_audit.py').read()
def sub(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
sub("J=2048\n","import os\nJ=int(os.environ.get('P_J','2048'))\nimport cr_alp_123an_independent_receiver_audit as AN\nAN.J=J-1\n")
sub("cap=next(dg(b) for b in bands if b['start']==2049)","cap=min(dg(b) for b in bands if b['end'] is None or b['end']>=min(J,2048)+1)")
sub("for j in high:\n            cg=","for j in bank:\n            cg=")
sub("                om,orr=oldprefix[j][l];opg=int(ac['prefix_grid'])\n                assert F(m-r,PG)<=F(om+orr,opg) and F(om-orr,opg)<=F(m+r,PG),(k,j,l,'prefix overlap')\n","")
sub("for j in (bank[0],bank[-1],high[-1]):","for j in (bank[0],bank[-1]):")
sub("            for name,v in [('source_pole',fb),('combined_pole',T),('alpha',alpha),('leading_combined_moment',H0)]:assert overlap(v,ac['tail_receipts'][col][name]),(k,col,name)\n","")
a=s.index("        Zm=mat(");b=s.index("        # Recompute the metric-first")
s=s[:a]+"        BG=int(al['whitening_grid']);BW=np.array([[int(v) for v in row] for row in al['whitening_matrix']],dtype=object)\n"+s[b:]
sub("if label=='gamma_sine':fac/=5\n","if label=='gamma_sine':fac/=5\n                if label=='prime_sine':fac*=F(os.environ.get('P_P','4'))/4\n")
a=s.index("        rho=up(p+(metric_root(lead)");b=s.index("if __name__=='__main__'")
s=s[:a]+'''        parts={}
        for lab_,_,b_ in momentbounds: parts[lab_]=parts.get(lab_,0.0)+float(F(b_))
        sl=float(metric_root(lead));total=sl+float(series)+float(rem)
        print('RHO',k,'J',J,'pp',os.environ.get('P_P','4'),'sqrtlead',round(sl,6),'series',round(float(series),6),{a_:round(v,6) for a_,v in parts.items()},'rem',round(float(rem),6),'dc',float(dc),'tail',round(total**2/float(dc),6),flush=True)
'''+s[b:]
open('aq2_sharp.py','w').write(s)
