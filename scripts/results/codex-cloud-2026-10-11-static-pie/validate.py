"""Verify every prepared workload at both thread widths, without collecting benchmark claims."""
import json
import os
from pathlib import Path
import subprocess
import sys
import run as campaign

root = campaign.ROOT
os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])
environment = campaign.bench_env.cold_link_environment()
campaign.bench_host.assert_no_compilers()
campaign.bench_host.assert_output_space(campaign.OUT)
(root/'search-fixture.txt').write_text('plain\ncloud marker\nlast\n')
checks = []
inputs = set()
for case in campaign.workloads():
    for arm in campaign.LINKERS:
        for threads in (1, 4):
            output = campaign.OUT/f"readiness-{case['name']}-{arm}-t{threads}"
            command = campaign.command(case, arm, threads, output)
            if threads == 4:
                trace = root/'traces'/f"readiness-{case['name']}-{arm}.strace"
                rc, error, opened = campaign.bench_manifest.trace_command_inputs(
                    command, cwd=Path(case['cwd']), environment=environment,
                    trace=trace, excluded=[output, trace])
                inputs.update(opened)
            else:
                _, rc, drained, error = campaign.bench_exec.run(command, cwd=case['cwd'], environment=environment)
                if not drained:
                    raise RuntimeError(f'Undrained descendants: {error}')
            if rc or not campaign.verify(case, output, environment):
                raise RuntimeError(f"Failed {case['name']}/{arm}/t{threads}: rc={rc} {error}")
            checks.append(dict(case=case['name'], arm=arm, threads=threads, passed=True))
            campaign.bench_exec.remove_output(str(output))
    print('Verified:',case['name'],flush=True)
linkers = {}
for arm, binary in campaign.LINKERS.items():
    source = campaign.REPO if arm == 'bald' else Path('/workspace/reference')/arm
    linkers[arm] = dict(path=str(binary), sha256=campaign.bench_manifest.sha256(binary),
        revision=subprocess.check_output(['git','-C',str(source),'rev-parse','HEAD'],text=True).strip(),
        version=subprocess.check_output([str(binary),'--version'],text=True,env=environment).strip())
report = dict(name='bald-cloud-bench', status='passed', published=False,
    checks=checks, linkers=linkers, inputs=campaign.bench_manifest.file_identities(inputs),
    host=campaign.bench_manifest.linux_host_controls(),
    scope='Compact synthetic corpus and ripgrep debug/release; functional and tracing readiness, no performance qualification')
(root/'readiness.json').write_text(json.dumps(report,indent=2)+'\n')
print(f'{len(checks)} functional link checks passed; {len(inputs)} traced input files')
