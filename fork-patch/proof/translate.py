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
e['roots']=[r.replace('crate::','bald_resolve_extract_worklist::') for r in e['roots']]+['bald_resolve_extract_symbols::append_rows','bald_resolve_extract_drain::serial_step','bald_resolve_extract_chosen::_::admits']
e['include']=e['include']+['bald_input_facts::member::_::LOCAL_REFERENCE','bald_input_facts::member::GsymMeta','bald_input_types::FileId','bald_resolve_extract_symbols::append_rows','bald_resolve_extract_symbols::missing_lazy_definition','bald_resolve_extract_worklist::keeps_seed','bald_resolve_extract_drain::serial_step','bald_resolve_extract_walks::append','bald_resolve_extract_chosen::Chosen','bald_resolve_extract_walks::Reference','bald_resolve_extract_drain::OrderedRecord','bald_resolve_extract_drain::_::record','bald_resolve_extract_symbols::append_references'];e['include']+=['bald_resolve_extract_chosen::_::eq','bald_resolve_extract_chosen::_::lld_watch','bald_resolve_lazy_table::_::eq','bald_resolve_extract_chosen::_::contest','bald_resolve_extract_chosen::_::admits','bald_resolve_extract_chosen::_::scan_pick','bald_resolve_extract_chosen::_::claim_multi_names','bald_resolve_extract_chosen::_::claim_multi_name','bald_resolve_extract_chosen::_::claim_name','bald_resolve_extract_chosen::_::multi_names_at','bald_resolve_extract_chosen::_::in_order','bald_resolve_extract_chosen::_::note_redefined','bald_resolve_extract_chosen::_::note_defined','bald_input_facts::member::_::GROUPED_DEFINITION'];e['roots']+=['bald_resolve_extract_drain::drain_with_threshold'];e['include']+=['bald_resolve_extract_drain::drain_with_threshold','bald_resolve_extract_drain::settle','bald_resolve_extract_drain::take_late_references','bald_resolve_extract_drain::DrainState','bald_resolve_extract_chosen::_::needs_restart','bald_resolve_extract_chosen::_::lld_order','bald_resolve_extract_chosen::_::contested','bald_resolve_extract_chosen::_::lld_conflict'];e['arbitrary']=True;e['models']=dict(e.get('models',{}),**{'core.sync.atomic.AtomicBoolAlign1U8.get_mut':'fun a => ok (a.1, fun v => (v, a.2))'})
found=g['tools'](Path.home()/'aeneas');out=Path(sys.argv[1]);shutil.rmtree(out,ignore_errors=True);out.mkdir(parents=True)
m=g['Mode'](True,found,out,out);cwd=out/'t'
m.extract('resolve-extract-pipeline',e,cwd)
try: m.translate('resolve-extract-pipeline',e,cwd)
except KeyError as x: print('key',x)
