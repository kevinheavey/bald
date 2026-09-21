"""Candidate-oriented paired comparisons; exploratory selection needs confirmation."""
from pathlib import Path
import sys,json,lzma
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bench_stats import paired_ratio,aggregate_paired_ratio
source=Path(sys.argv[1]); raw=lzma.decompress(source.read_bytes()) if source.suffix=='.xz' else source.read_bytes(); d=json.loads(raw); result={'complete':d['complete'],'comparisons':{},'selected':None}
assert d['complete'] and len(d['cells']) == 16
for c in d['cells']:
 assert c['cross_arm_identical_bytes']
 for v in c['validation'].values():
  assert not v['missing_exports'] and v['runtime']['exit_code'] == 0
names=list(d['binaries']); base='bald'
for arm in names:
 if arm==base: continue
 rows=[]; cells=[]
 for c in d['cells']:
  values={a:[s['ms'] for s in c['samples'] if s['round']>=0 and s['arm']==a] for a in [arm,base]}
  # Invert the runner's stored interval; do not redraw a second bootstrap
  # for the same per-cell comparison under an unrelated seed.
  raw=c['rival_over_bald'][arm]['ratio_ci']
  r=(1/raw[0],1/raw[2],1/raw[1])
  verdict='win' if r[1]>1 else 'loss' if r[2]<1 else 'inconclusive'
  cells.append({'key':c['key'],'base_over_candidate':r,'verdict':verdict})
  rows.append((values[arm],values[base]))
 aggregate=aggregate_paired_ratio(rows,'aggregate:'+arm)
 counts={v:sum(c['verdict']==v for c in cells) for v in ['win','loss','inconclusive']}
 result['comparisons'][arm]={'cells':cells,'equal_cell_aggregate':aggregate,'counts':counts,'eligible':aggregate[1]>1 and counts['win']>0 and counts['loss']==0}
 print(arm,aggregate,counts,flush=True)
 for c in cells:
  print(' ',c['key'],*[round(x,5) for x in c['base_over_candidate']],c['verdict'])
eligible=[(v['equal_cell_aggregate'][0],a) for a,v in result['comparisons'].items() if v['eligible']]
if eligible: result['selected']=max(eligible)[1]
result['incremental_comparisons']={}
# Direct same-run effects of adding each factor to the other backgrounds.
for left,right in [('a','aw'),('w','aw'),('a','ap'),('p','ap'),('w','wp'),('p','wp'),('aw','awp'),('ap','awp'),('wp','awp')]:
 if left not in names or right not in names:continue
 rows=[]; cells=[]
 for c in d['cells']:
  values={a:[s['ms'] for s in c['samples'] if s['round']>=0 and s['arm']==a] for a in [left,right]}
  cells.append({'key':c['key'],'left_over_right':paired_ratio(values[right],values[left],c['key']+':'+left+'/'+right)})
  rows.append((values[right],values[left]))
 result['incremental_comparisons'][left+'/'+right]={'equal_cell_aggregate':aggregate_paired_ratio(rows,left+'/'+right),'cells':cells}
source.with_name(source.name.removesuffix('.xz').removesuffix('.json')+'-summary.json').write_text(json.dumps(result,indent=2)+'\n')
print('Selected for independent confirmation:',result['selected'])
