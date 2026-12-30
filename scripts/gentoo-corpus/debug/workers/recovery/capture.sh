#!/bin/bash
set -eu
mkdir -p /etc/portage
cat >>/etc/portage/bashrc <<'SH'
if [[ ${CATEGORY:-}/${PF:-} == app-admin/fetchlog-1.6 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFLAGS='CFLAGS=-O0\ -g\ -pipe\ -Wall\ -Wcast-qual\ -Wstrict-prototypes\ -Wmissing-prototypes\ -Wmissing-declarations\ -Winline\ -Wcast-align'
fi
if [[ ${EBUILD_PHASE:-} == compile && -n ${A:-} ]]; then printf '%s\n' "$A" > /corpus/archives; fi
SH
#!/bin/bash
set -eu
cd /
cpv=$1
grep -Fxq "$cpv" /seed/packages
if [ -d /corpus ]; then mv /corpus /previous-${cpv#*/}; fi
mkdir -p /corpus/{hcache,store,records/{tmp,links}}
chmod 1777 /corpus /corpus/{hcache,store,records,records/tmp,records/links}
bash /seed/compile.sh "$cpv" debug
mv /corpus/records/links /corpus/records/links-bfd
python3 /seed/collect.py "$cpv" >/corpus/records/installed.json
python3 - "$cpv" <<'PY'
import json,re,sys
from pathlib import Path
cpv=sys.argv[1]
text=Path('/var/tmp/portage',cpv,'temp/environment').read_text(errors='replace')
d={}
for k in ('CFLAGS','CXXFLAGS','LDFLAGS','USE','INHERITED','RESTRICT','LICENSE','A','CHOST'):
 m=re.search(r'^(?:declare (?:-[^ ]+ )?|export )?'+k+r'=(.*)$',text,re.M)
 if m:d[k]=m[1].strip('"').strip("'")
Path('/corpus/effective.json').write_text(json.dumps(d,sort_keys=True))
print(cpv,d.get('CFLAGS'),d.get('USE'),len(list(Path('/corpus/records/links-bfd').glob('*.json'))))
PY

cat /corpus/archives
python3 - <<'PY'
from pathlib import Path
import json
p=Path('/corpus/effective.json')
d=json.loads(p.read_text())
d['A']=Path('/corpus/archives').read_text().strip()
assert d['A']
p.write_text(json.dumps(d,sort_keys=True))
PY
