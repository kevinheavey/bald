#!/usr/bin/env python3
"""Verify old failures and fixed behavior using the maintained Rust models."""
import argparse, hashlib, json, os, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3];sys.path.insert(0,str(ROOT/'scripts'))
import bench_env,bench_exec
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('baseline',type=Path);p.add_argument('candidate',type=Path)
p.add_argument('--tests-dir',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
a=p.parse_args(); rows=[]
cases=[('macho_diagnostics','executable_chained_rebases_below_the_image_base_are_rejected'),('macho_fixups','authenticated_weak_pointers_coalesce_and_keep_their_signing_scheme'),('macho_fixups','empty_dylib_export_commands_do_not_leak_symbol_table_definitions'),('macho_fast_relink','rapid_forked_relinks_do_not_record_new_inputs_against_old_outputs')]
for arm,binary in [('base',a.baseline),('cand',a.candidate)]:
 for suite,name in cases:
  candidates=[f for f in a.tests_dir.glob(suite+'-*') if f.is_file() and '.' not in f.name and os.access(f,os.X_OK)]
  assert len(candidates)==1,candidates
  env=bench_env.controlled_environment();env['CARGO_BIN_EXE_bald']=str(binary.resolve())
  ms,code,drained,diag=bench_exec.run([str(candidates[0]),'--exact',name,'--nocapture'],cwd=ROOT,environment=env)
  assert drained,(arm,name,diag)
  assert code==(101 if arm=='base' else 0),(arm,name,code,diag)
  if arm=='base':assert 'panicked at' in diag,diag
  rows.append(dict(arm=arm,test=name,exit_code=code,descendants_drained=drained,stderr=diag,binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest()))
  print(arm,name,'expected result',code,flush=True)
a.output.write_text(json.dumps(rows,indent=2)+'\n')
