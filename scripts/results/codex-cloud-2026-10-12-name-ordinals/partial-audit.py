import hashlib,json,math,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;cohorts=[];links=0
def cohort(label,expected,units,family):
 global links
 x=json.loads((r/(label+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==expected and len(x['epochs'])==units*2;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['epochs']);assert len({(s['unit'],s['epoch'],s['round'],s['case'],s['threads'],s['arm']) for s in x['samples']})==expected;rows=[]
 for row in x['rows']:
  logs=row['unit_log_ratios'];v=c.bench_stats.paired_ratio([1.]*len(logs),[math.exp(z) for z in logs],level=1-.05/family);rows.append(dict(case=row['case'],threads=row['threads'],ratio=v,verdict=c.bench_stats.verdict(v)))
 result=dict(label=label,verified_links=expected,zero_throttle=True,rows=rows);cohorts.append(result);links+=expected;return rows
primary=cohort('screen-primary',3072,16,3);screen=cohort('screen-corpus',4096,8,32);d=json.loads((r/'screen-decision.json').read_text());chosen=d['qualification_cases'];confirmations=[];losses=[]
if chosen:
 controls=cohort('calibration',16384*len(chosen),128,3);focused=cohort('focused',16384*len(chosen),128,3);losses=None;q=json.loads((r/'qualification-decision.json').read_text())
 for case in q['confirmation_cases']:
  x=json.loads((r/('artifact-'+case+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==18432;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['blocks']);assert len({(s['replica'],s['block'],s['round'],s['arm']) for s in x['samples']})==18432;confirmations.append(json.loads((r/('artifact-'+case+'-inference.json')).read_text()));links+=18432
receipts=json.loads((r/'receipts.json').read_text())
for b in receipts['binaries']:assert hashlib.sha256(Path(b['path']).read_bytes()).hexdigest()==b['sha256']
wins=[x['case'] for x in confirmations if x['rows'][0]['qualified_win']];report=dict(status='passed-for-completed-cohorts',verified_links=links,screen_decision=d,cohorts=cohorts,confirmations=confirmations,qualified_primary_wins=wins,screen_losses=losses,retained=bool(wins and losses is not None and not losses),corpus_status='incomplete-three-quota-invalid-cohorts',source_code_merged=False);(r/'partial-audit.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ['cohorts','confirmations','screen_decision']})

excluded=[]
for path in sorted(r.glob('invalid-corpus-quota*.json')):
 x=json.loads(path.read_text());assert x['status']=='invalid-interference';assert all(v['verified'] for v in x['samples']);assert len({(v['unit'],v['epoch'],v['round'],v['case'],v['threads'],v['arm']) for v in x['samples']})==len(x['samples']);event=x['invalid_epoch'];assert event['end']['nr_throttled']>event['start']['nr_throttled'];excluded.append(dict(file=path.name,observations=len(x['samples']),quota_events=event['end']['nr_throttled']-event['start']['nr_throttled'],throttled_usec=event['end']['throttled_usec']-event['start']['throttled_usec']))
assert len(excluded)==3
report['excluded_cohorts']=excluded
report['excluded_links']=sum(x['observations'] for x in excluded)
(r/'partial-audit.json').write_text(json.dumps(report,indent=2)+'\n')
