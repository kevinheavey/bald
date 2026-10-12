import json,math,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;cal=json.loads((r/'calibration.json').read_text());focus=json.loads((r/'focused.json').read_text())
def simultaneous(x):
 assert x['status']=='completed'
 return [dict(case=row['case'],ratio=c.bench_stats.paired_ratio([1.]*len(row['unit_log_ratios']),[math.exp(z) for z in row['unit_log_ratios']],level=1-.05/2)) for row in x['rows']]
controls=simultaneous(cal);focused=simultaneous(focus);passed=all(row['ratio'][1]>=.99 and row['ratio'][2]<=1.01 for row in controls);cases=[row['case'] for row in focused if passed and row['ratio'][1]>1.01];decision=dict(calibration_passed=passed,controls=controls,focused=focused,confirmation_cases=cases);(r/'preconfirmation-decision.json').write_text(json.dumps(decision,indent=2)+'\n');print(decision)
