"""Run with taskset -c 24 python3 PATH/bench.py; requires clang++-18/llvm-config-18."""
import json
from pathlib import Path
import shlex
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT/'scripts'))
from lto_protocol import encode

flags = shlex.split(subprocess.check_output([
    'llvm-config-18', '--cxxflags', '--ldflags', '--libs', 'support', '--system-libs'], text=True))
with tempfile.TemporaryDirectory() as scratch:
    p = Path(scratch)
    subprocess.run(['clang++-18', str(HERE/'decode.cpp'),
                    '-I'+str(ROOT/'crates/bald-llvm-lto/worker'), *flags,
                    '-std=c++17', '-O2', '-o', str(p/'decode')], check=True)
    for named in [False, True]:
        name = 'named' if named else 'ordered'
        symbols = {f'symbol_{i}':7 for i in range(1000)} if named else [7]*1000
        request = dict(protocol=1,opt=2,cgo=2,threads=2,partitions=1,modules=[
            dict(path=f'module-{i}.bc',identifier=f'module-{i}.bc',symbols=symbols)
            for i in range(1000)])
        binary = encode(request)
        if not named:
            for module in request['modules']:
                module['symbols'] = '7'*1000  # Previous packed/base32 representation.
        previous = json.dumps(request, separators=(',',':')).encode()
        (p/'request.bin').write_bytes(binary)
        (p/'request.json').write_bytes(previous)
        data = subprocess.check_output([str(p/'decode'),str(p/'request.json'),str(p/'request.bin')],text=True)
        (HERE/(name+'-decode-us.csv')).write_text(data)
        rows = [list(map(float,line.split(','))) for line in data.splitlines()]
        medians = [statistics.median(row[i] for row in rows) for i in range(2)]
        print(name, dict(json_bytes=len(previous),binary_bytes=len(binary),
                         json_us=medians[0],binary_us=medians[1],speedup=medians[0]/medians[1]))
