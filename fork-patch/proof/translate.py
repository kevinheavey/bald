# tr2.py OUT: the worklist entry plus append_rows, translated through bald-resolve-extract-pipeline
import sys,shutil,tomllib
from pathlib import Path
sys.dont_write_bytecode=True
R=Path('/home/user/bald')
src=(R/'scripts/check-crates-aeneas.py').read_text()
a='pin = re.search(r"^pin=(\\w+)$", (ROOT / "scripts/check-relr-aeneas.sh").read_text(), re.M)[1]'
assert a in src
g={'__name__':'c','__file__':str(R/'scripts/check-crates-aeneas.py')}
exec(compile(src.replace(a,'pin = read("git", "rev-parse", "HEAD", cwd=fork)'),g['__file__'],'exec'),g)
e=g['catalog']('elf')[0]['resolve-extract-worklist']
e['roots']=[r.replace('crate::','bald_resolve_extract_worklist::') for r in e['roots']]+['bald_resolve_extract_symbols::append_rows']
e['include']=e['include']+['bald_input_facts::member::_::LOCAL_REFERENCE','bald_input_facts::member::GsymMeta','bald_input_types::FileId','bald_resolve_extract_symbols::append_rows','bald_resolve_extract_symbols::missing_lazy_definition','bald_resolve_extract_worklist::keeps_seed'];e['arbitrary']=True
found=g['tools'](Path.home()/'aeneas');out=Path(sys.argv[1]);shutil.rmtree(out,ignore_errors=True);out.mkdir(parents=True)
m=g['Mode'](True,found,out,out);cwd=out/'t'
m.extract('resolve-extract-pipeline',e,cwd)
try: m.translate('resolve-extract-pipeline',e,cwd)
except KeyError as x: print('key',x)
