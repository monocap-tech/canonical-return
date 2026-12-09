from pathlib import Path
import hashlib
root=Path('/mnt/data'); home=root/'cr_int_t1d_bi'
for p,prev,oldn,m,n in [(0,'bh',896,5080,12619),(1,'bg',896,5143,12811)]:
 old=root/f'cr_int_t1d_{prev}'; dest=home/('even' if p==0 else 'odd');dest.mkdir(exist_ok=True)
 for ln in (old/f'{prev}_projected_sha256.txt').read_text().splitlines():
  h,name=ln.split(); assert hashlib.file_digest((old/name).open('rb'),'sha256').hexdigest()==h
 print(p,'ten parent checkpoint hashes PASS')
 # upstream read-only dependencies only
 for f in old.iterdir():
  if f.is_file() and (f.is_symlink() or f.name in ['az_H.npy','az_C.npy','az_V.npy','az_base.npz','az_H.err','az_C.err','az_phases.npz']) and not f.name.startswith(('bh_','bg_')):
   if f.name in ('bb_metric_input.npz','bb_metric_0.npz','bb_metric_1.npz','az_carr.npy') or f.name.startswith('az_cross_') and f.suffix=='.npz':continue
   target=dest/f.name
   if not target.exists():target.symlink_to(f.resolve())
 # scripts adapt parent references and sizes, new output prefixes
 for name in ['select','cross','metric','schur','prebuild','finish','ridge']:
  s=(old/f'{prev}_{name}.py').read_text()
  parentprev='be' if p==0 else 'bf'; oldhash=next(ln.split()[0] for ln in (old/f'{prev}_projected_sha256.txt').read_text().splitlines() if ln.endswith('bb_metric_input.npz'))
  import re
  s=s.replace(f'cr_int_t1d_{parentprev}',f'cr_int_t1d_{prev}').replace(f'{prev.upper()}_PARENT','BI_PARENT')
  s=s.replace(f'../cr_int_t1d_{prev}',f'../../cr_int_t1d_{prev}')
  s=s.replace(f'{prev}_','bi_')
  if name=='select':
   s=re.sub(r"assert h.hexdigest\(\)=='.*?'",f"assert h.hexdigest()=='{oldhash}'",s)
   s=s.replace('+=1/256','+=1/512').replace('score=np.sum(Q*Q,axis=1)','weights=1/(1+((v-.99)/.05)**2);score=(Q*Q)@weights')
  if name in ['schur','prebuild']:s=s.replace(f'({n},{m},896)',f'({n},{m},960)')
  if name=='metric':s=s.replace('len(k)==832','len(k)==896').replace('[:832,:832]','[:896,:896]').replace('692224','802816').replace('2*832*64','2*896*64')
  (dest/f'bi_{name}.py').write_text(s)
 # threshold script from even BH, adapt parity checkpoint dims; same composition
 s=(root/'cr_int_t1d_bh'/'bh_threshold.py').read_text().replace('bh_','bi_').replace('r=1/256','r=1/512').replace('old=832','old=896').replace('len(D)==896','len(D)==960').replace('Q.shape[0]==5080',f'Q.shape[0]=={m}')
 (dest/'bi_threshold.py').write_text(s)
