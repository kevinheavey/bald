"""Compare randomized COMMON layouts and runtime reads with GNU ld."""
import argparse
from pathlib import Path
import random
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('bald', type=Path)
parser.add_argument('--cases', type=int, default=200)
parser.add_argument('--seed', type=int, default=10112027)
args = parser.parse_args()
bald = str(args.bald.resolve())
rng = random.Random(args.seed)
counts = {'final': 0, 'partial': 0}

def run(command, expected=0):
    result = subprocess.run(command, capture_output=True, text=True, timeout=30)
    if result.returncode != expected:
        raise RuntimeError(f'{command}: expected {expected}, got {result.returncode}\n{result.stderr}')
    return result.stdout


def symbols(path):
    table = run(['readelf', '-sW', str(path)])
    return {fields[7]: (int(fields[1], 16), fields[6])
            for line in table.splitlines() if len(fields := line.split()) >= 8
            and fields[7] in ('datum', 'result')}


with tempfile.TemporaryDirectory(prefix='bald-common-search-') as directory:
    root = Path(directory)
    for index in range(args.cases):
        partial = bool(rng.getrandbits(1))
        alignment = rng.choice([1, 2, 4, 8, 16, 32, 64])
        body_alignment = rng.choice([1, 4, 8, 16, 32, 64])
        prefix = rng.randrange(1, 48)
        offset = rng.randrange(0, 15) * 4
        address = (0x1000 if partial else 0x402000) + rng.randrange(0, 32)
        source = root / 'input.s'
        source.write_text(f'.text\n.globl _start\n_start: movl $42,datum+{offset}(%rip)\n'
                          f'mov result+{offset}(%rip),%edi\nmov $60,%eax\nsyscall\n'
                          f'.comm datum,64,{alignment}\n')
        obj = root / 'input.o'
        run(['as', '-o', str(obj), str(source)])
        script = root / 'script.ld'
        script.write_text('SECTIONS { . = 0x400000; .text : { *(.text) } '
                          f'.bss {address} : {{ '+ 'BYTE(0); ' * prefix +
                          f'. = ALIGN({body_alignment}); *(COMMON) }} '
                          'result = datum; }\n')
        expected = None
        for producer in ('ld', bald):
            linked = root / 'linked.o'
            command = [producer] + (['-r', '-d'] if partial else [])
            run(command + ['-T', str(script), '-o', str(linked), str(obj)])
            observed = symbols(linked)
            # Section numbers may differ, but neither symbol may be ABS/COM.
            assert all(section.isdecimal() for _, section in observed.values()), observed
            values = {name: value for name, (value, _) in observed.items()}
            if expected is None:
                expected = values
            assert values == expected, (index, partial, script.read_text(), values, expected)
            if partial:
                for consumer in ('ld', bald):
                    executable = root / 'final.out'
                    run([consumer, '-o', str(executable), str(linked)])
                    run([str(executable)], expected=42)
            else:
                run([str(linked)], expected=42)
        counts['partial' if partial else 'final'] += 1
print(f'{args.cases} randomized COMMON layouts, seed {args.seed}: {counts}, GNU/Bald values and runtime reads agree')
