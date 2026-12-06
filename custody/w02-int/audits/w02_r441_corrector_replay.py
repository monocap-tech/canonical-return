"""R4.41 replay final even/odd extension correctors and odd receiver kernel.
Recompute directed physical/moment rows with original BQ evaluator;
retain literal rational right inverse and coefficient centers.
Earlier corrector batches and action/tail acceptance remain separate.
"""
import hashlib,io,json,sys,zipfile,tempfile
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import numpy as np
sys.set_int_max_str_digits(0)
root=Path.cwd();out=Path(sys.argv[1]).resolve();name=sys.argv[2];parity=int(name=='odd')
assert name in ('even','odd');out.mkdir(parents=True,exist_ok=True)
r={'status':'INCOMPLETE','parity':name,'scope':'last extension and odd kernel coefficient enclosure replay on frozen right inverse; inherited directed scalar model','promotion':'WITHHELD','standing_conditional_index':203,'candidate_conditional_index':202}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(f,h,git=False):
    b=f.read_bytes();assert (blob(b) if git else sha(b))==h,f;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def obj(a):return np.vectorize(int,otypes=[object])(a)
def norm(a,s=1):
    v=sum(int(x)**2 for x in a.flat);t=isqrt(v);return F(t+(t*t<v),s)
def sqrtup(x,g=10**100):
    t=isqrt(x.numerator*g*g//x.denominator);return F(t+(F(t*t,g*g)<x),g)
def op(a,s):
    G=a@a.T if a.shape[0]<=a.shape[1] else a.T@a
    return min(norm(a,s),sqrtup(F(max(sum(abs(int(v)) for v in row) for row in G),s*s)))
def arc(st,h):
    b=b''.join(x.read_bytes() for x in sorted((root/'custody/T1D-archives/parts'/f'CR-INT-T1D-{st}-reproducibility.zip').glob('part-*.bin')))
    assert sha(b)==h;return zipfile.ZipFile(io.BytesIO(b))
save()
try:
    p=parity
    if p:
        ne=json.loads(read(root/'norm-evidence/custody/w02-int/r439-normalization/odd/result.json','b536418f55c532c07b7cabe4d6b7d8339afd9588',True))
        assert ne['status']=='PASS_LITERAL_NORMALIZATION_TRANSFER'
        old=npz(read(root/'extension-evidence/custody/en/generated/new/odd_corrector.npz','59299810a0149c39e01f231c3d60d955c4ea86f87707cc86ca038f550c90478c'))
        merged=npz(read(root/'merged-evidence/custody/en/generated/merged/odd_merged_corrector.npz','9558261d14698861a6681c8f432c717f0496de898fd312ce8020f59b466c1284'))
    else:
        ne=json.loads(read(root/'custody/w02-int/r440-even-radius/result.json','8051d10beed1e4476790da668d29ae5c194f7598',True))
        assert ne['status']=='PASS_ORIGINAL_EVEN_RADIUS'
        old=npz(read(root/'extension-evidence/custody/w02-int/r419-even-capacity/even_corrector.npz','02c5bdbf81bb5be17150d595e16b85608dcbf77f544004d7856fd3db30bafc08'))
        merged=npz(read(root/'merged-evidence/custody/w02-int/r421-even-energy/even_merged_corrector.npz','b0d7c5dd087297428d0c6f07cfddbc030601ce45e0e76f057a1c988429ca875b'))
    je=root/'joint-evidence/custody/w02-int/r438-bo-lift-replay'/name
    jr=json.loads(read(je/'result.json','f359f9e57946c25334263ae686500d872cc2d163' if p else 'eedfc213510376e168fc7665354ec0bfea89cb65',True))
    assert jr['status'] in ('PASS_BO_JOINT_REPLAY','PASS_BO_JOINT_REPLAY_NEW_RADIUS')
    nj=npz(read(je/(name+'_joint.npz'),jr['output_sha256'][name+'_joint.npz']))
    bk=arc('BK','805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac')
    bo=arc('BO','de9ed042d12afda71513b8110d0cf10cab84451e20aa4e7546d9dde2dfb54fb4')
    source=read(root/'corrector-source/custody/w02-int/r419-even-capacity/bq_corrector.py','74efa6bd0f8d4c4c57023f750955109ff7435f6a',True)
    with tempfile.TemporaryDirectory() as t:
        parent=Path(t);work=parent/'work';work.mkdir()
        for st,z,ns in [('bk',bk,[name+'/physical_dictionary.npz',name+'/exceptional.npz']),('bo',bo,[name+'_joint.npz',name+'_overlap.npz','bn_energy.py'])]:
            for n in ns:
                member=n if st=='bk' else 'cr_int_t1d_bo/'+n
                dest=parent/('cr_int_t1d_'+st)/n;dest.parent.mkdir(parents=True,exist_ok=True)
                data=z.read(member);assert sha(data)==jr['inputs'][st.upper()+'/'+n]['sha256'];dest.write_bytes(data)
        sys.path.insert(0,str(parent/'cr_int_t1d_bo'))
        new=old['new'];assert len(new)==16
        np.save(work/(name+'_new.npy'),new)
        code=source.decode();marker='V=rnd(np.linalg.pinv(fl(P,S)))';assert code.count(marker)==1
        # Reuse the original directed row evaluator only. Never regenerate Z.
        prefix=code.split(marker)[0]
        ns={'__file__':str(work/'bq_corrector.py'),'__name__':'__main__'}
        oldargv=sys.argv[:];sys.argv=['bq_corrector.py',str(p)]
        try:exec(compile(prefix,'archived-bq-directed-rows','exec'),ns)
        finally:sys.argv=oldargv
        S=ns['S'];P=ns['P'];Pn=ns['Pn'];ep=ns['ep'];en=ns['en'];assert S==int(old['coefficient_scale'])==10**60
        assert P.shape==((123,139) if p else (125,141)) and Pn.shape==(len(P),16)
        assert np.array_equal(P,obj(old['P'])) and np.array_equal(Pn,obj(old['Pn']))
        # Reattach the regenerated BO moment rows to the literal P center.
        oj=npz((parent/'cr_int_t1d_bo'/(name+'_joint.npz')).read_bytes())
        ms=int(oj['scale']);assert int(nj['scale'])==ms
        me=norm(obj(nj['M'])-obj(oj['M']),ms)+F(str(nj['Merror']))
        ep=ep-F(str(oj['Merror']))+me
        assert ep>=0 and en>=0
        Z=obj(old['Z']);zs=int(old['Zscale']);C=obj(old['C']);U=obj(old['coefficient'])
        assert Z.shape==(P.shape[1],P.shape[0]) and C.shape==(P.shape[1],16)
        assert np.array_equal(U,np.vstack([-C,np.eye(16,dtype=object)*S]))
        assert np.array_equal(old['indices'],np.r_[oj['indices'],new])
        I=np.eye(len(P),dtype=object);E=P@Z-I*S*zs
        nz=op(Z,zs);rho=op(E,S*zs)+ep*nz;assert rho<1
        Cbar=Z@Pn
        # Exact C_true is Z(P_true Z)^-1 Pn_true; Cbar is in range Z.
        # Use operator bound for left factors and Frobenius residual.
        ncb=norm(Cbar,zs*S)
        res=norm(P@Cbar-Pn*S*zs,S*S*zs)+ep*ncb+en
        ec=nz*res/(1-rho)+norm(Cbar-C*zs,zs*S)
        hist=F(str(old['coefficient_error']))
        assert ec<=hist, 'extension allowance not recovered'
        # Confirm the literal final 16 columns of the merged bank.
        assert int(merged['coefficient_scale'])==S and len(set(map(int,merged['indices'])))==len(merged['indices'])
        ix={int(k):i for i,k in enumerate(merged['indices'])}
        emb=np.zeros((len(ix),16),dtype=object)
        emb[[ix[int(k)] for k in old['indices']]]=U
        assert np.array_equal(emb,obj(merged['coefficient'])[:,-16:])
        r.update(status='PASS_FINAL_EXTENSION',extension={'columns':16,'literal_P_Pn':'PASS','right_inverse_residual':str(rho),'replayed_radius':str(ec),'original_radius':str(hist),'radius_ratio_diagnostic':float(ec/hist),'literal_merged_columns':'PASS','exact_constraint_rows':len(P),'exact_moment_rows':4},earlier_merged_columns=int(merged['coefficient'].shape[1])-16)
        save()
        if p:
            kp=root/'kernel-evidence/custody/w02-int/kernel-pilot'
            kr=json.loads(read(kp/'result.json','be1a592226ae64128033a4a484328fad3a96f66c',True));assert kr['status']=='PASS'
            k=npz(read(kp/'odd_kernel_corrector.npz','3e57b83839176ed9b7ee3f4d313199295e202ded',True))
            T=obj(k['coefficient']);ts=int(k['coefficient_scale']);assert T.shape==(139,16) and np.array_equal(k['indices'],oj['indices'])
            # The original exact kernel synthesis is T-Z(P_true Z)^-1 P_true T.
            # Both the original P,Z and actual T are frozen.
            ke=nz*(norm(P@T,S*ts)+ep*norm(T,ts))/(1-rho)
            kh=F(str(k['coefficient_error']))
            assert ke<=kh, 'kernel allowance not recovered'
            r['kernel']={'columns':16,'exact_constraint_rows':123,'exact_moment_rows':4,'replayed_radius':str(ke),'original_radius':str(kh),'radius_ratio_diagnostic':float(ke/kh)}
        np.savez_compressed(out/'corrector-enclosure.npz',indices=old['indices'],coefficient=old['coefficient'],coefficient_scale=str(S),coefficient_error=str(ec),P=old['P'],Pn=old['Pn'],Perror=str(ep),Pnerror=str(en),Z=old['Z'],Zscale=str(zs),rho=str(rho))
        r.update(status='PASS_CORRECTOR_EXTENSION_REPLAY',output_sha256=sha((out/'corrector-enclosure.npz').read_bytes()),remaining=['replay earlier merged corrector batches and original receiver radii','directed action and structured tail acceptance','signed source identity and form-domain review'])
        save();print('PASS',name,'extension radius ratio',float(ec/hist),flush=True)
except Exception as exc:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(exc),traceback=traceback.format_exc());save();raise
