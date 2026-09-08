"""Final Windows full-link comparison; run outside the clean source checkout.

Fresh outputs, BALD_CACHE=0, warm filesystem caches, eight balanced rounds.
Every successful output gets fresh native runtime/debugger validation and an
independent hash audit before reclamation. No timing sample is discarded.
"""
from contextlib import ExitStack
from datetime import datetime, timezone
from pathlib import Path
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import time

repo = Path(r'C:\src\bald-perf')
sys.path.insert(0, str(repo / 'scripts'))
import windows_app_common as c

def load(name, filename):
    spec = importlib.util.spec_from_file_location(name, repo / 'scripts' / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

b = load('apps', 'bench-windows-apps.py')
it = load('iteration', 'bench-iterate-windows-apps.py')
ch = load('chromium', 'bench-chromium-windows.py')
ci = load('chromium_iteration', 'bench-iterate-chromium-windows.py')
p = load('probe', 'probe-windows-app.py')
root = Path(r'D:\bald-workloads')
build = Path(r'D:\chromium\src\out\BaldPerf')
evidence = Path(r'C:\Users\Administrator\bald-results\chromium-link')
origin = root / '.bald-iteration/runs/20260908-212218-050725/iteration.json'
retained = json.loads(origin.read_text())
sources = json.loads((origin.parent / 'source-inventory.json').read_text())
assert it.source_inventory(repo) == sources
assert not ch.git(repo, 'status', '--porcelain')
assert retained['complete']
assert c.record(Path(retained['tool']['path'])) == retained['tool']
head = ch.git(repo, 'rev-parse', 'HEAD')
assert head == '9a72a025144735e3430ba63a7d54ce4f33f4fb29'
# Neither incremental sidecars nor a persistent link cache may be reused.
os.environ['BALD_CACHE'] = '0'
for key in ('BALD_LARGE_PAGES', 'RAYON_NUM_THREADS', 'BALD_STATS'):
    os.environ.pop(key, None)
os.environ['LIB'] = ''
bins = {'bald': Path(retained['tool']['path']),
        'rad': Path(r'C:\bald-tools\radlink-0.9.28-alpha\radlink.exe'),
        'rad-large-pages': Path(r'C:\bald-tools\radlink-0.9.28-alpha\radlink.exe'),
        'lld': Path(r'C:\bald-tools\llvm-22.1.8\bin\lld-link.exe')}
lldb = Path(r'C:\bald-tools\llvm-22.1.8\bin\lldb.exe')
python_home = Path(subprocess.check_output(['uv', 'python', 'find', '3.11'], text=True).strip()).parent
directory = root / 'final-full-link-9a72a025'
directory.mkdir(exist_ok=False)
path = directory / 'comparison.json'
report = dict(schema='bald.final-windows-full-link.v1', head=head, complete=False,
    started_utc=datetime.now(timezone.utc).isoformat(), directory=str(directory), rounds=8,
    method=__doc__, source_build_report=c.record(origin), source_file_count=len(sources),
    source_inventory_sha256=it.digest(sources), tools={k:c.record(v) for k,v in bins.items()},
    environment={k:os.environ.get(k) for k in ('BALD_CACHE','BALD_LARGE_PAGES','RAYON_NUM_THREADS','LIB')},
    helper=c.record(Path(__file__)), workloads={},
    host={'processor':os.environ.get('PROCESSOR_IDENTIFIER'),'logical_cpus':os.cpu_count(),
          'windows':subprocess.check_output(['cmd','/c','ver'],text=True).strip(),
          'power_plan':subprocess.check_output(['powercfg','/getactivescheme'],text=True).strip()})
c.save(path, report)
shutil.copyfile(origin, directory/'build-origin.json')
c.save(directory/'source-inventory.json',sources)
shutil.copyfile(Path(__file__),directory/'final-cold.py')
scripts = [repo/'scripts'/name for name in ('bench-windows-apps.py','bench-iterate-windows-apps.py',
    'bench-chromium-windows.py','bench-iterate-chromium-windows.py','windows_app_common.py','probe-windows-app.py')]
scripts += list((repo/'scripts/results/windows-2026-09-05').glob('chromium-*-probe.ps1'))
report['scripts']=[c.record(x) for x in scripts]
for arm,binary in bins.items():
    flag='/rad_version' if arm.startswith('rad') else '--version'
    version=subprocess.run([str(binary),flag],capture_output=True,text=True,errors='replace',timeout=15)
    report['tools'][arm]['version']=version.stdout.strip()+version.stderr.strip()
report['large_pages_preflight']=json.loads(subprocess.check_output(['powershell','-NoProfile','-ExecutionPolicy','Bypass','-File',str(repo/'scripts/test-large-pages-windows.ps1')],text=True,timeout=60))
assert report['large_pages_preflight']['allocation_verified']
c.save(path,report)

def verify_tools():
    for arm,binary in bins.items():
        assert c.record(binary) == {k:v for k,v in report['tools'][arm].items() if k!='version'}
    assert [c.record(x) for x in scripts]==report['scripts']
    assert it.source_inventory(repo)==sources
    assert ch.git(repo,'rev-parse','HEAD')==head and not ch.git(repo,'status','--porcelain')

def chromium_sample(arm, binary, destination, round_index, arguments, adapted):
    destination.mkdir(parents=True)
    dll=destination/f'chrome-{arm}-check.dll'
    outputs=[dll,Path(str(dll)+'.pdb'),Path(str(dll)+'.lib')]
    command=arguments
    for old,out in zip(('/OUT:./chrome.dll','/PDB:./chrome.dll.pdb','/IMPLIB:./chrome.dll.lib'),outputs):
        command=ch.replace_once(command,old,old.split(':',1)[0]+':"'+str(out)+'"')
    if arm.startswith('rad'):
        command=ch.replace_once(command,'@./chrome.dll.rsp','@"'+str(adapted)+'"')
        command+=' /rad_env_lib:no /rad_time_stamp:1785646800'
        command+=' /rad_large_pages' if arm=='rad-large-pages' else ' /rad_large_pages:no'
    command=subprocess.list2cmdline([str(binary)])+' '+command
    sample=dict(arm=arm,round=round_index,directory=str(destination),command=command)
    (destination/'command.txt').write_text(command+'\n')
    with (destination/'link.log').open('wb') as log:
        start=time.perf_counter()
        process=subprocess.run(command,cwd=build,stdout=log,stderr=subprocess.STDOUT,timeout=600)
        sample.update(seconds=time.perf_counter()-start,exit_code=process.returncode)
    c.save(destination/'sample.json',sample)
    if process.returncode:
        sample['failure']=f'Link failed: {process.returncode}'
        return sample
    sample['outputs']=[c.record(x) for x in outputs]
    validation=ch.run_probes(repo,destination,build,[arm],destination,'sample',destination)[arm]
    assert ch.matches_validation(sample,validation)
    validation['passed']=True
    sample['validation']=validation
    actual=[c.record(x) for x in outputs]
    assert actual==sample['outputs']
    runtime_dll=Path(validation['runtime']['runtime'])/'chrome.dll'
    assert runtime_dll.parent.parent==Path(r'D:\bald-results')
    assert runtime_dll.parent.name.startswith('runtime-'+arm+'-')
    runtime_record=c.record(runtime_dll)
    assert runtime_record['sha256']==actual[0]['sha256']
    sample['reclamation']={'independently_verified':actual,'runtime_copy':runtime_record,'removed':[]}
    c.save(destination/'sample.json',sample)
    for target in [*outputs,runtime_dll]:
        target.unlink();sample['reclamation']['removed'].append(str(target))
    c.save(destination/'sample.json',sample)
    return sample

try:
    with ExitStack() as locks:
        for location in (root, root/'.bald-iteration', build):
            locks.enter_context(ch.exclusive_build(location))
        for name in ('sqlite','ripgrep','godot','clang','lld','blender','chromium'):
            print('START',name,datetime.now(timezone.utc).isoformat(),flush=True)
            verify_tools()
            if name=='chromium':
                _,arguments,response,response_text,inputs=ch.capture_inputs(build,evidence)
                adapted=directory/'chromium-rad.rsp'
                adapted.write_text(ch.replace_once(response_text,'/OPT:NOLLDTAILMERGE',''),encoding='utf-8')
                context=ci.validation_context(repo,build,ch.inventory(inputs),response,evidence)
                # Full content inventory in addition to the established metadata inventory.
                pinned=[c.record(x) for x in sorted(set(inputs))]
                workload={'validation_context':context,'input_files':len(pinned),'input_content_sha256':it.digest(pinned)}
                watched=[*inputs,response]
            else:
                manifest_path=root/f'{name}-capture/capture.json'
                manifest=json.loads(manifest_path.read_text())
                c.verify_inputs(manifest)
                c.save(directory/f'{name}-manifest.json',manifest)
                workload={'manifest_file':c.record(manifest_path),'input_content_sha256':manifest['input_content_sha256']}
                watched=[manifest_path,*[Path(x['path']) for x in manifest['inputs']]]
            initial=it.inventory(watched)
            workload.update(samples=[],disabled={},execution_order=b.comparison_orders(8),complete=False)
            report['workloads'][name]=workload;c.save(path,report)
            for round_index,order in enumerate(workload['execution_order'],start=-1):
                for arm in order:
                    if arm in workload['disabled']:continue
                    assert it.inventory(watched)==initial
                    assert shutil.disk_usage(directory).free>12*1024**3
                    idle=ch.quiet_cpu()
                    destination=directory/name/f'{round_index+1:02}-{arm}'
                    if name=='chromium':
                        sample=chromium_sample(arm,bins[arm],destination,round_index,arguments,adapted)
                    else:
                        sample=b.run_sample(manifest,arm,bins[arm],destination,round_index,p,lldb,python_home)
                    sample['pre_sample_cpu_percent']=idle
                    workload['samples'].append(sample);c.save(path,report)
                    if arm=='rad-large-pages' and "large pages aren't enabled" in (destination/'link.log').read_text(errors='replace').lower():
                        sample['failure']='RAD large-page fallback'
                    if sample.get('failure') or not sample.get('validation',{}).get('passed'):
                        workload['disabled'][arm]=sample.get('failure','Validation failed')
                    elif name!='chromium':
                        it.reclaim(sample,destination/'app.exe',path,report)
                    workload['summary']=b.summarize(workload['samples'],8)
                    c.save(destination/'sample.json',sample);c.save(path,report)
                    print(name,arm,round_index,f'{sample["seconds"]:.6f}',sample.get('failure','VALIDATED'),flush=True)
            assert it.inventory(watched)==initial
            if name=='chromium':
                assert [c.record(x) for x in sorted(set(inputs))]==pinned
                assert ci.validation_context(repo,build,ch.inventory(inputs),response,evidence)==context
            else:c.verify_inputs(manifest)
            verify_tools()
            workload['complete']=True;c.save(path,report)
        report['complete']=True
except Exception as error:
    report['failure']=repr(error)
    raise
finally:
    report['finished_utc']=datetime.now(timezone.utc).isoformat()
    c.save(path,report)
    print('REPORT',path,'COMPLETE',report['complete'],flush=True)
