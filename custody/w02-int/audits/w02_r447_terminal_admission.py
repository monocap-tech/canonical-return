"""R4.47 terminal conditional admission: authenticate prior native receipts,
reconcile exact counts and bounds. Not a new proof of inherited premises."""
import hashlib,json,sys,subprocess
from pathlib import Path
from fractions import Fraction as F
sys.set_int_max_str_digits(0)
root=Path.cwd();out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
m=json.loads((root/'custody/w02-int/r447-terminal-admission/manifest.json').read_text())
r={'status':'INCOMPLETE','promotion':'WITHHELD','scope':m['scope'],'conditions':m['conditions'],'receipts':[]}
def save():(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
def raw(ref,path):return subprocess.check_output(['git','show',ref+':'+path])
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def checked(ref,path,pin):
    b=raw(ref,path);assert blob(b)==pin,(ref,path);return b
save()
try:
    v={}
    for x in m['receipts']:
        a=json.loads(checked(x['commit'],x['path'],x['blob']))
        assert a['status']==x['status'],x['id']
        v[x['id']]=a;r['receipts'].append(x);save()
    for x in m['analytical']:checked(m['parent'],x['path'],x['blob'])
    r['analytical']=m['analytical']
    assert v['rank']['standing_conditional_index']==203 and v['rank']['candidate_conditional_index']==202
    assert v['energy-even']['signed_energy']['regenerated_inside_original'] and v['norm-odd']['signed_energy']['regenerated_inside_original']
    assert v['energy-even']['signed_energy']['all_24_prime_powers'] and v['norm-odd']['signed_energy']['all_24_prime_powers']
    assert F(v['norm-even']['tightened_transferred_radius'])<=F(v['norm-even']['original_radius'])
    assert v['norm-even']['original_energy_allowance_sufficient'] and v['norm-even']['original_trial_coordinates_unchanged']
    assert v['norm-odd']['normalization']['original_radius_sufficient'] and v['norm-odd']['normalization']['original_relative_error_sufficient']
    assert v['historical-hashes']['columns']==352 and v['historical-hashes']['historical_batches']==22
    coverage={}
    for p,d,n,phys,head,blocks in [('even',121,5,128,121,7),('odd',119,33,368,119,22)]:
        assert v['gram-'+p]['dimension']==d and F(v['gram-'+p]['gram_lower'])>0
        assert v['quotient']['verified_ranks'][p]==n
        iv=v['initial-'+p];last=v['last-'+p]['extension'];hist=v['historical']['records']
        slots=[(x['slot_start'],x['slot_stop']) for x in iv['records']]
        slots += [(x['start'],x['stop']) for x in hist if x['parity']==p]
        assert last['columns']==16 and last['exact_constraint_rows']==d+4 and last['exact_moment_rows']==4
        assert F(last['replayed_radius'])<=F(last['original_radius'])
        slots.append((phys-16,phys));slots.sort()
        cur=0
        for lo,hi in slots:
            assert lo==cur and hi-lo==16;cur=hi
        assert cur==phys
        k=0
        if p=='odd':
            q=v['last-odd']['kernel'];assert q['columns']==16 and q['exact_moment_rows']==4
            assert F(q['replayed_radius'])<=F(q['original_radius']);k=16
        fin=v['finite']['sectors'][p]
        assert fin['columns']==head+phys+k and len(fin['blocks'])==blocks
        j=0
        for x in fin['blocks']:
            assert x['lo']==j and x['hi']>j and 0<=F(x['directed_error'])<=F(x['original_error']);j=x['hi']
        assert j==fin['columns']
        a=next(x for x in v['transport']['receipts'] if x['p']==p)
        assert a['status']=='PASS_TERMINAL_TRANSPORT_RECONCILIATION' and a['rank']==n and a['exceptional_dimension']==d and a['residual_dimension']==d-n
        assert a['checks']['constraint_rank']==n and a['checks']['original_receiver_budgets']==blocks
        assert a['checks']['exact_Gram_residual_assembly']=='PASS' and len(a['checks']['CRT_grams'])==4
        assert F(a['terminal_lower'])==F(v['rank'][p+'_lower'])>0
        q=v['surplus']['parities'][p];assert q['exact_matches']==q['retained']==a['checks']['surplus_membership'] and not q['missing'] and not q['excess']
        coverage[p]={'exceptional_dimension':d,'rank':n,'residual_dimension':d-n,'physical_correctors':phys,'kernel_correctors':k,'head_columns':head,'action_entries':fin['entries'],'action_blocks':blocks,'strict_terminal_lower':a['terminal_lower']}
    assert sum(x['physical_correctors']+x['kernel_correctors'] for x in coverage.values())==512
    assert sum(x['action_entries'] for x in coverage.values())==18522361 and v['finite']['shards']==14
    assert v['tails']['columns']==752 and v['tails']['blocks']==29 and v['tails']['tail_replays']==34
    for x in v['census']['receipts']:
        if x['mode']=='tail-hashes':assert x['checks']==34 and x['status']=='PASS_TAIL_BINARY_REHASH'
        else:assert x['status']=='PASS_LITERAL_CENSUS_REPLAY' and x['original_sha256']==x['replay_sha256']
    assert set(x['mode'] for x in v['census']['receipts'])=={'AQ','AS','AW','tail-hashes'}
    idx=sum(x['residual_dimension'] for x in coverage.values());assert idx==202
    r.update(status='PASS_CONDITIONAL_ADMISSION_REVIEW',promotion='CONDITIONAL_ONLY',conditional_negative_index_upper=idx,coverage=coverage,previous_conditional_bound=203,unconditional_admission='NOT_CLAIMED',lean_certification='NOT_CLAIMED',global_positivity='NOT_CLAIMED',RH='NOT_CLAIMED')
    save();print('PASS conditional fixed-window index <=',idx,flush=True)
except Exception as e:
    import traceback
    r.update(status='FAILED',error=repr(e),traceback=traceback.format_exc());save();raise
