import subprocess,re,json,collections
from pathlib import Path
r=Path(__file__).parent
report=json.loads((r/'results.json').read_text())
for case in sorted({x['case'] for x in report['samples']}):
 groups={}
 for arm in ['baseline','ordinal','compact']:
  p=r/f'{case}-{arm}-0.cg'
  if not p.exists():continue
  text=subprocess.check_output(['/workspace/tooling/valgrind/usr/bin/callgrind_annotate','--auto=no','--threshold=100','--show-percs=no',str(p)],text=True)
  (r/f'{case}-{arm}-0.annotation').write_text(text)
  totals=collections.Counter()
  for line in text.splitlines():
   m=re.match(r'\s*([\d,]+)\s+(.+?):(.+)',line)
   if not m:continue
   file,fn=m[2],re.sub(r' \[.*\]$','',m[3]);totals[fn]+=int(m[1].replace(',',''))
  groups[arm]=totals
 if len(groups)<3:continue
 print('\nCASE',case)
 for arm in ['ordinal','compact']:
  diff={k:groups[arm][k]-groups['baseline'][k] for k in groups[arm].keys()|groups['baseline'].keys()}
  print('ARM',arm,'largest increases')
  for k in sorted(diff,key=diff.get,reverse=True)[:12]:print(diff[k],k)
  print('largest decreases')
  for k in sorted(diff,key=diff.get)[:8]:print(diff[k],k)
