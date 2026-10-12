import hashlib,json,math,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;receipts=json.loads((r/'receipts.json').read_text());cohorts=[]
for label,n,units in [('calibration',32768,128),('focused',32768,128),('corpus',16384,16)]:
 x=json.loads((r/(label+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==n and len(x['epochs'])==units*2;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['epochs']);assert len({(s['unit'],s['epoch'],s['round'],s['case'],s['threads'],s['arm']) for s in x['samples']})==n
 rows=[]
 for row in x['rows']:
  logs=row['unit_log_ratios'];ratio=c.bench_stats.paired_ratio([1.]*len(logs),[math.exp(v) for v in logs],level=1-.05/len(x['rows']));rows.append(dict(case=row['case'],threads=row['threads'],simultaneous_ratio=ratio,verdict=c.bench_stats.verdict(ratio)))
 cohorts.append(dict(label=label,verified_links=n,zero_throttle=True,rows=rows))
for b in receipts['binaries']:assert hashlib.sha256(Path(b['path']).read_bytes()).hexdigest()==b['sha256']
decision=json.loads((r/'preconfirmation-decision.json').read_text());confirmations=[];links=sum(x['verified_links'] for x in cohorts)
for case in decision['confirmation_cases']:
 x=json.loads((r/('artifact-'+case+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==18432;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['blocks']);confirmations.append(json.loads((r/('artifact-'+case+'-inference.json')).read_text()));links+=18432
losses=[v for v in cohorts[2]['rows'] if v['simultaneous_ratio'][2]<.99];wins=[x['case'] for x in confirmations if x['rows'][0]['qualified_win']];retained=bool(decision['calibration_passed'] and wins and not losses)
report=dict(status='passed',verified_links=links,cohorts=cohorts,decision=decision,confirmations=confirmations,qualified_primary_source_wins=wins,screen_losses=losses,retained=retained);(r/'audit.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ['cohorts','confirmations','decision']})
