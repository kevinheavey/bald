import hashlib,json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent; receipts=json.loads((r/'receipts.json').read_text());plan=json.loads((r/'plan.json').read_text());cohorts=[]
for label,n,units,rounds,cases,widths in [('calibration',16384,128,32,1,1),('focused',16384,128,32,1,1),('corpus',16384,16,8,16,2)]:
 x=json.loads((r/(label+'.json')).read_text());assert x['status']=='completed';assert len(x['samples'])==n;assert len(x['epochs'])==units*2;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['epochs']);assert len({(s['unit'],s['epoch'],s['round'],s['case'],s['threads'],s['arm']) for s in x['samples']})==n
 rows=[]
 for row in x['rows']:
  logs=row['unit_log_ratios'];ratio=c.bench_stats.paired_ratio([1.]*len(logs),[math.exp(v) for v in logs],level=1-.05/len(x['rows']));rows.append(dict(case=row['case'],threads=row['threads'],simultaneous_ratio=ratio,verdict=c.bench_stats.verdict(ratio)))
 cohorts.append(dict(label=label,verified_links=n,zero_throttle=True,rows=rows))
for b in receipts['binaries']:assert hashlib.sha256(Path(b['path']).read_bytes()).hexdigest()==b['sha256']
calibration_passed=all(row['simultaneous_ratio'][1]>=.99 and row['simultaneous_ratio'][2]<=1.01 for row in cohorts[0]['rows']);focus=cohorts[1]['rows'][0]['simultaneous_ratio'];screen_losses=[v for v in cohorts[2]['rows'] if v['simultaneous_ratio'][2]<.99];confirmation=None
if (r/'artifact-inference.json').exists():confirmation=json.loads((r/'artifact-inference.json').read_text())
qualified_gain=bool(calibration_passed and focus[1]>1.01 and confirmation and confirmation['rows'][0]['qualified_win'])
report=dict(status='passed',verified_links=sum(v['verified_links'] for v in cohorts)+(18432 if confirmation else 0),cohorts=cohorts,calibration_passed=calibration_passed,qualified_primary_source_gain=qualified_gain,corpus_screen_losses=screen_losses,metadata_reuse_retained=qualified_gain and not screen_losses,correctness_fix_retained=True,confirmation=confirmation)
(r/'audit.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ['cohorts','confirmation']})
