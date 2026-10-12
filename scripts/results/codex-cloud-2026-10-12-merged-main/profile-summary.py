"""Demangle diagnostic samples without treating sampled shares as elapsed savings."""
import json,re,subprocess
from pathlib import Path
r=Path(__file__).parent;arms={}
for arm in ['bald','wild']:
 p=r/('profile-'+arm+'.txt');rows=[]
 for line in p.read_text().splitlines():
  m=re.match(r'\s+([\d.]+)%\s+(\d+)\s+\[.\]\s+(\S+)',line)
  if m:
   pct,n,sym=m.groups();symbol=subprocess.check_output(['llvm-cxxfilt',sym],text=True).strip();rows.append(dict(percent=float(pct),samples=int(n),symbol=symbol,mangled=sym))
 samples=int(re.search(r'# Samples: (\d+)',p.read_text()).group(1));arms[arm]=dict(total_samples=samples,symbols=rows)
 # Text reports remain raw; retain a readable version too.
 result=subprocess.run(['llvm-cxxfilt'],input=(r/('profile-'+arm+'-callers.txt')).read_text(),capture_output=True,text=True,check=True)
 (r/('profile-'+arm+'-callers-demangled.txt')).write_text('\n'.join(line.rstrip() for line in result.stdout.splitlines())+'\n')
(r/'profile-summary.json').write_text(json.dumps(dict(method='Flat sampled user-CPU shares, conditioned on linker comm; 128 verified fresh links per arm; not elapsed savings',arms=arms),indent=2)+'\n')
print('Samples', {arm:x['total_samples'] for arm,x in arms.items()})
print('Bald libc cache queries',sum(x['percent'] for x in arms['bald']['symbols'] if any(z in x['symbol'] for z in ['intel_check_word','get_common_cache_info','handle_intel'])))
