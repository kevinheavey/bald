import json,math,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent
def rows(label):
 x=json.loads((r/(label+'.json')).read_text());assert x['status']=='completed';return {row['case']:c.bench_stats.paired_ratio([1.]*len(row['unit_log_ratios']),[math.exp(v) for v in row['unit_log_ratios']],level=1-.05/3) for row in x['rows']}
cal=rows('calibration');focus=rows('focused');cases=[case for case,v in focus.items() if cal[case][1]>=.99 and cal[case][2]<=1.01 and v[1]>1.01];d=dict(controls=cal,focused=focus,confirmation_cases=cases);(r/'qualification-decision.json').write_text(json.dumps(d,indent=2)+'\n');print(d)
