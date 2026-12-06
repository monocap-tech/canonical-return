"""R4.32 archive threshold replay: does not regenerate upstream large comparator."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
import numpy as np
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p,h,git=False):
    b=p.read_bytes();assert (blob(b) if git else sha(b))==h,p;return b
def npz(b):
    with np.load(io.BytesIO(b),allow_pickle=False) as z:return {k:z[k] for k in z.files}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
r={'status':'INCOMPLETE','scope':'archive threshold and dictionary identity replay; no regeneration of BI/BJ comparator or original source proof','standing_conditional_index':203,'candidate_conditional_index':202,'promotion':'WITHHELD'}
save()
try:
    pins={'AM':'daaeaf9a436ac60b878b45a9e23c32d767662e97','AP':'f661692ac91cf11bbf6f1248624cf1aac706ff6d','AQ':'66a668751b90e0bf6a35883db8ba75abaabf5f2a','AW':'7eb88236248ed2d381ee784af1876b2894a18230','AY':'239d0b24f43fb601125a6aa3f94ea589ea4d0fc3','BJ':'96e09189330f9745e5007054b368a18cdec2b206','BK':'6737f95b3d3adc38c4441cc21c9a2e1123ae1427','BN':'629453a135554bf0b36a48b8b9964a5614abc764','BO':'abb3080a4396984701d2d5687238ca0a17102fd0','BQ':'3f4c7255bc972cbdeaaa1cc92221e38f9f26acb1','BS':'5e526c9c00e04140e33d44d9462323e6259b7fc5','BV':'9200ba03b21aab8039c26df5528df7cef0b41449'}
    for stage,pin in pins.items():read(root/'historical-reports/research'/f'CR-INT-T1D-{stage}.md',pin,True)
    raw=b''.join(p.read_bytes() for p in sorted((root/'custody/T1D-archives/parts/CR-INT-T1D-BK-reproducibility.zip').glob('part-*.bin')))
    assert len(raw)==2992441 and sha(raw)=='805fa6a91f0bdb9dbfffde06a9c8a774df744c0ef7b1df74690447e0454669ac'
    z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
    assert len(z.namelist())==len(set(z.namelist()))
    r.update(status='ARCHIVE_AUTHENTICATED',report_pins=pins,archive_sha256=sha(raw),archive_members=z.namelist())
    save()
    rr=json.loads(read(root/'custody/w02-int/r431-rank-reconciliation/result.json','999fc414c856aaf2a650e6ee259042c2f8fc4e3b',True))
    assert rr['status']=='PASS_CONDITIONAL_RANK_RECONCILIATION'
    rec={}
    for name,p,m,k,d,mu,gl,dh,eh in [
        ('even',0,5081,4960,121,F(17,10000),F(177,100),'bf606cf0cd9f9c64ca8d8148a468f77706c7e9c866c128775627cefba019749b','4c5c5b984027b93748450b03b04fdeeab27762a71844554d8d963e992008e7f9'),
        ('odd',1,5143,5024,119,F(53,10000),F(187,100),'6e2c1abae0f828f6d551a3d936b891020fa8858db5bb6b2ad585c6dacbedac9c','f9452107d18a0a77da0e3bf5803dbc36e6543811860120f2be3c1f625f5ccf10')]:
        db=z.read(name+'/physical_dictionary.npz');eb=z.read(name+'/exceptional.npz')
        assert sha(db)==dh and sha(eb)==eh
        dic,ex=npz(db),npz(eb)
        gram=npz(z.read(name+'/physical_gram.npz'))
        assert ex['E'].shape==(m,d) and int(ex['k'])==k and m-k==d and int(ex['parity'])==p
        assert int(dic['parity'])==p and int(dic['weight_scale'])==10**8
        j=dic['indices'];assert j.shape==(m,) and len(set(map(int,j)))==m and np.all(j%2==p) and np.all(j>=0)
        assert int(sum(j==0))==1-p and np.all(dic['weights']>0)
        beta=F(str(ex['beta']));assert 0<=beta<1-2*mu
        assert 0<=F(str(ex['delta']))<1 and 0<=F(str(ex['dE']))<1
        assert 0<=F(str(ex['rho']))<1
        lo,hi=F(str(gram['lower'])),F(str(gram['upper']))
        assert gl<lo<=hi<12 and gram['K'].shape==(d,d)
        ev=root/(name+'-receiver')/'custody/w02-int'/('r423-even-receiver' if p==0 else 'r33a-receiver')
        rp='bda3b374da5258668f4403f12729810332812c24f6275c691c4e6c1a76427e3d' if p==0 else 'c11d51ae60751ca7825a0c2f6623f4ea6d0b1a88499de27bdb59c2c18adb41fd'
        v=npz(read(ev/'receiver.npz',rp))
        assert np.array_equal(v['trig_indices'],j) and F(str(v['mu']))==mu
        sj,sw=v['surplus_indices'],v['surplus_weights']
        assert len(set(map(int,sj)))==len(sj)==(1890 if p==0 else 1882)
        assert np.all(sj%2==p) and np.all((sw>0)&(sw<10**8)) and not np.intersect1d(sj,j).size
        rec[name]={'exceptional_dim':d,'deficit_dim':m,'absorbed_dim':k,'beta':str(beta),'coercivity_margin':str(mu),'beta_slack':str(1-2*mu-beta),'physical_gram_lower':str(lo),'physical_gram_upper':str(hi),'dictionary_sha256':dh,'exceptional_sha256':eh,'receiver_sha256':rp,'retained_surplus_count':len(sj),'surplus_internal_range_and_parity':'PASS','surplus_original_census_attachment':'OPEN'}
        r['parities']=rec;save()
    assert sum(v['exceptional_dim'] for v in rec.values())==240
    assert rr['candidate_ranks']=={'odd':33,'even':5} and rr['candidate_conditional_index']==202
    r.update(status='PASS_ARCHIVED_BK_THRESHOLDS',remaining=['full BI/BJ/BK comparator replay or independent acceptance of inherited certificate','original surplus census attachment','original normalized lift and corrector constraints and directed action/tail chain','review original signed source identity and proposed form/core derivation'],analytic_contract='ANALYTIC-CONTRACT.md')
    save();print(json.dumps(r,indent=2),flush=True)
except Exception as e:
    import traceback
    r.update(last_status=r['status'],status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
