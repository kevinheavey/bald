"""Keep fresh counters where changed table occupancy changes probe frequencies.

Control-flow identity alone does not imply the same dynamic distribution.
All other records use the established symbol/hash matching rules.
"""
import argparse, importlib.util, json, re, subprocess, tempfile
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('prior', type=Path)
p.add_argument('fresh', type=Path)
p.add_argument('output', type=Path)
p.add_argument('--audit', required=True, type=Path)
a = p.parse_args()
spec = importlib.util.spec_from_file_location('retain', Path(__file__).resolve().parents[2]/'pgo_retain_unchanged.py')
retain = importlib.util.module_from_spec(spec); spec.loader.exec_module(retain)
pattern = re.compile('long_table|dedup_fragment_slice_long|long_merge_fragment_equal')
tool = retain.llvm_profdata()
with tempfile.TemporaryDirectory(prefix='bald-merge-profile-') as tmp:
    root = Path(tmp)
    prior = root/'prior.txt'; fresh = root/'fresh.txt'; selected = root/'selected.txt'
    subprocess.run([tool, 'merge', '--text', a.prior, '-o', prior], check=True)
    subprocess.run([tool, 'merge', '--text', a.fresh, '-o', fresh], check=True)
    header, records = retain.read_text_profile(prior)
    _, fresh_records = retain.read_text_profile(fresh)
    forced = [name for (name, _), _ in fresh_records if pattern.search(name)]
    assert forced, 'refresh pattern matched no records'
    prior.write_text(header+'\n'+'\n\n'.join(record for (name, _),record in records if not pattern.search(name))+'\n')
    old, new = retain.retain_unchanged_records(prior, fresh, selected)
    subprocess.run([tool, 'merge', selected, '-o', a.output], check=True)
    audit = {'pattern': pattern.pattern, 'forced_fresh_symbols': forced,
             'retained': old, 'fresh': new}
    a.audit.write_text(json.dumps(audit, indent=2)+'\n')
    print(f'retained {old}; fresh {new}; explicitly refreshed {len(forced)}')
