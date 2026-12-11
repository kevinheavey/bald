#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Link CMake for ten non-x86-64 ELF targets and compare linkers.

The x86-64, AArch64 and RISC-V suites cover Bald's main targets. This one
covers the rest of its ELF targets: i386, ARM, ppc32, ppc64 (both byte
orders), s390x, LoongArch, m68k, SPARC64 and SH-4. Each target gets a
release (-O2) and a debug (-O0 -g) build of CMake 3.31.10 (bundled
libraries, about 700 C/C++ objects) from Debian trixie's GCC 14 cross
compilers.

`prepare` builds the container image, compiles the 20 workloads and records
each final link's linker command line (the GCC driver's own, minus its LTO
plugin). `run` times the linkers inside the same container, because the
captured commands name the cross sysroots' paths. The linkers are x86-64
binaries running natively; QEMU only runs each output once (`cmake
--version`) before timing. An arm that fails to link or whose output fails
that check is reported and left out of the timing.

`prepare` first tries the published captures (`artifacts.py fetch`, release
`captures-linux-x64`), whose name carries the recipe's hash, and compiles
only when none matches; `--build` always compiles. `pack` stages what the
links read, with CMake's and its bundled libraries' notices, for
`artifacts.py publish`. The captured links also read the image's cross
sysroots, which are not published: the image installs from a fixed Debian
snapshot, and `run` refuses an image whose packages differ from the ones
that prepared the captures.

Arms are a JSON object mapping a name to a command: a host path is mounted
into the container, and a bare name is a tool from the image (`ld.lld-22`,
or `{triple}-ld.bfd` for GNU ld). `--base` names the arms ratios divide by,
in order of preference: the first that linked a workload is its base.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time
import urllib.request

import bench_env
import bench_stats

TARGETS = {
    'i686-linux-gnu': 'qemu-i386',
    'arm-linux-gnueabihf': 'qemu-arm',
    'powerpc64le-linux-gnu': 'qemu-ppc64le',
    'powerpc64-linux-gnu': 'qemu-ppc64',
    'powerpc-linux-gnu': 'qemu-ppc',
    's390x-linux-gnu': 'qemu-s390x',
    'loongarch64-linux-gnu': 'qemu-loongarch64',
    'm68k-linux-gnu': 'qemu-m68k',
    'sparc64-linux-gnu': 'qemu-sparc64',
    'sh4-linux-gnu': 'qemu-sh4',
}
VARIANTS = {'rel': ('Release', '-O2'), 'dbg': ('Debug', '-O0 -g')}
CMAKE = 'cmake-3.31.10'
CMAKE_URL = f'https://github.com/Kitware/CMake/releases/download/v3.31.10/{CMAKE}.tar.gz'
CMAKE_SHA256 = 'cf06fadfd6d41fa8e1ade5099e54976d1d844fd1487ab99942341f91b13d3e29'
SNAPSHOT = '20261211T000000Z'
SOURCES = [
    line
    for archive, suites in (('debian', 'trixie trixie-updates'), ('debian-security', 'trixie-security'))
    for line in ('Types: deb', f'URIs: http://snapshot.debian.org/archive/{archive}/{SNAPSHOT}', f'Suites: {suites}',
                 'Components: main', 'Signed-By: /usr/share/keyrings/debian-archive-keyring.gpg',
                 'Check-Valid-Until: no', '')
][:-1]
DOCKERFILE = f'''FROM debian:trixie@sha256:3cda3ca472ce45507a5109c6a3907093e24d9ae67d55954c9a07a45665dafba2
RUN printf '%s\\n' {' '.join(map(shlex.quote, SOURCES))} > /etc/apt/sources.list.d/debian.sources \\
  && apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \\
  cmake ninja-build python3 qemu-user lld-22 {' '.join(f'g++-{t}' for t in TARGETS)} \\
  && rm -rf /var/lib/apt/lists/*
'''
IMAGE = 'bald-cross-arch:' + hashlib.sha256(DOCKERFILE.encode()).hexdigest()[:12]
WORK = '/work'
SCRIPTS = '/bald-scripts'
ARTIFACTS = Path(__file__).with_name('artifacts.py')
FETCH_UNAVAILABLE = 3  # artifacts.py: not published for this name


def docker(directory: Path, command: list[str], mounts: list[tuple[str, str]] = ()) -> list[str]:
    volumes = [f'{directory.resolve()}:{WORK}', f'{Path(__file__).resolve().parent}:{SCRIPTS}:ro']
    volumes += [f'{host}:{inside}:ro' for host, inside in mounts]
    return ['docker', 'run', '--rm', '--init', '--user', f'{os.getuid()}:{os.getgid()}',
            *(arg for volume in volumes for arg in ('-v', volume)), IMAGE, *command]


def build_script(triple: str, variant: str) -> str:
    """Configure and build bin/cmake, then record its link command."""
    build_type, flags = VARIANTS[variant]
    build = f'{WORK}/build/{triple}-{variant}'
    toolchain = '\n'.join([
        'set(CMAKE_SYSTEM_NAME Linux)',
        f'set(CMAKE_C_COMPILER {triple}-gcc)',
        f'set(CMAKE_CXX_COMPILER {triple}-g++)',
        f'set(CMAKE_CROSSCOMPILING_EMULATOR {TARGETS[triple]};-L;/usr/{triple})',
        f'set(CMAKE_FIND_ROOT_PATH /usr/{triple})',
        'set(CMAKE_FIND_ROOT_PATH_MODE_PROGRAM NEVER)',
        'set(CMAKE_FIND_ROOT_PATH_MODE_LIBRARY ONLY)',
        'set(CMAKE_FIND_ROOT_PATH_MODE_INCLUDE ONLY)',
    ])
    suffix = build_type.upper()
    configure = [
        'cmake', '-G', 'Ninja', f'{WORK}/src/{CMAKE}', f'-DCMAKE_TOOLCHAIN_FILE={build}/toolchain.cmake',
        f'-DCMAKE_BUILD_TYPE={build_type}', f'-DCMAKE_C_FLAGS_{suffix}={flags}',
        f'-DCMAKE_CXX_FLAGS_{suffix}={flags}', '-DCMAKE_USE_OPENSSL=OFF', '-DBUILD_TESTING=OFF',
        '-DBUILD_CursesDialog=OFF', '-DBUILD_QtDialog=OFF', '-DCMAKE_USE_SYSTEM_LIBRARIES=OFF',
    ]
    return '\n'.join([
        'set -eu',
        f'rm -rf {build} && mkdir -p {build} && cd {build}',
        f'printf %s {shlex.quote(toolchain)} > toolchain.cmake',
        f'{shlex.join(configure)} > configure.log 2>&1',
        'ninja bin/cmake > build.log 2>&1',
        'ninja -t commands bin/cmake | tail -n 1 > link-command.sh',
    ])


def capture(build: Path) -> list[str]:
    """The linker's argv for the final link, from GCC's `-###` output."""
    shell = build.joinpath('link-command.sh').read_text()
    driver = next(shlex.split(part) for part in shell.split('&&') if '-g++' in part)
    probe = subprocess.run([*driver, '-###'], cwd=build, capture_output=True, text=True, check=True)
    line = next(line for line in probe.stderr.splitlines() if '/collect2 ' in line)
    tokens, args = shlex.split(line)[1:], []
    while tokens:
        token = tokens.pop(0)
        if token == '-plugin':
            tokens.pop(0)
        elif token == '-o':
            tokens.pop(0)
            args += ['-o', '{output}']
        elif not token.startswith('-plugin-opt='):
            args.append(token)
    return args


def recipe() -> str:
    """What decides the captures: the image, the builds and CMake's source."""
    builds = [build_script(triple, variant) for triple in TARGETS for variant in VARIANTS]
    return hashlib.sha256('\0'.join([DOCKERFILE, CMAKE_SHA256, *builds]).encode()).hexdigest()[:16]


def artifact_name() -> str:
    return f'cmake-cross-arch-{recipe()}'


def packages() -> str:
    """The image's installed packages, which the captured links' sysroots come from."""
    listing = subprocess.run(['dpkg-query', '-W', '-f', '${Package} ${Version} ${Architecture}\\n'],
                             capture_output=True, text=True, check=True).stdout
    return hashlib.sha256(''.join(sorted(listing.splitlines(keepends=True))).encode()).hexdigest()


def fetch(directory: Path) -> bool:
    """Unpack the published captures for this recipe into `directory`."""
    scratch = directory / '.fetch'
    shutil.rmtree(scratch, ignore_errors=True)
    result = subprocess.run(['uv', 'run', '--script', str(ARTIFACTS), 'fetch', artifact_name(),
                             '--platform', 'linux-x64', '--root', str(scratch)])
    if result.returncode == FETCH_UNAVAILABLE:
        return False
    result.check_returncode()
    for entry in (scratch / artifact_name()).iterdir():
        shutil.move(entry, directory / entry.name)
    shutil.rmtree(scratch)
    return True


def prepare(directory: Path, build: bool) -> None:
    directory.mkdir(parents=True, exist_ok=True)
    # The tag hashes the Dockerfile, whose packages come from a fixed snapshot.
    if subprocess.run(['docker', 'image', 'inspect', IMAGE], capture_output=True).returncode:
        subprocess.run(['docker', 'build', '-q', '-t', IMAGE, '-'], input=DOCKERFILE, text=True, check=True)
    manifest = directory / 'manifest.json'
    if not build and manifest.is_file() and json.loads(manifest.read_text()).get('recipe') == recipe():
        print(f'{directory} holds this recipe\'s captures already', flush=True)
        return
    if not build and not (directory / 'build').exists() and fetch(directory):
        return
    archive = directory / f'src/{CMAKE}.tar.gz'
    if not archive.exists():
        archive.parent.mkdir(exist_ok=True)
        with urllib.request.urlopen(CMAKE_URL) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != CMAKE_SHA256:
            raise SystemExit(f'{CMAKE_URL}: unexpected SHA-256')
        archive.write_bytes(data)
    subprocess.run(['tar', 'xzf', archive.name], cwd=archive.parent, check=True)
    for triple in TARGETS:
        for variant in VARIANTS:
            print(f'building {triple}-{variant}', flush=True)
            subprocess.run(docker(directory, ['bash', '-c', build_script(triple, variant)]), check=True)
    subprocess.run(docker(directory, ['python3', f'{SCRIPTS}/{Path(__file__).name}', 'capture']), check=True)


def capture_all() -> None:
    workloads = []
    for triple in TARGETS:
        for variant in VARIANTS:
            build = Path(WORK) / 'build' / f'{triple}-{variant}'
            workloads.append(dict(name=f'{triple}-{variant}', triple=triple, cwd=str(build), args=capture(build)))
    tools = {
        name: subprocess.run([name, '--version'], capture_output=True, text=True).stdout.splitlines()[0]
        for name in ('x86_64-linux-gnu-gcc', 'i686-linux-gnu-gcc', 'ld.lld-22', 'qemu-i386')
        if subprocess.run(['which', name], capture_output=True).returncode == 0
    }
    manifest = dict(schema='bald.cross-arch.1', image=IMAGE, recipe=recipe(), packages=packages(), cmake=CMAKE,
                    tools=tools, workloads=workloads)
    Path(WORK, 'manifest.json').write_text(json.dumps(manifest, indent=1) + '\n')


def arm_commands(arms: dict[str, list[str]]) -> tuple[dict[str, list[str]], list[tuple[str, str]]]:
    """Mount host-path arms into the container; keep image tools as named."""
    inside, mounts = {}, []
    for index, (name, command) in enumerate(arms.items()):
        program = command[0]
        if os.sep in program:
            host = str(Path(program).resolve())
            program = f'/arms/{index}/{Path(host).name}'
            mounts.append((host, program))
        inside[name] = [program, *command[1:]]
    return inside, mounts


def run(directory: Path, arms_path: Path, threads: str, rounds: int, output: Path, bases: list[str],
        only: list[str]) -> None:
    arms, mounts = arm_commands(json.loads(arms_path.read_text()))
    output = output.resolve()
    request = dict(arms=arms, threads=threads, rounds=rounds, bases=bases, only=only)
    inside = ['python3', f'{SCRIPTS}/{Path(__file__).name}', 'measure', json.dumps(request)]
    result = subprocess.run(docker(directory, inside, mounts), check=True, capture_output=True, text=True).stdout
    output.write_text(result)
    report(json.loads(result))


def measure(request: dict) -> None:
    manifest = json.loads(Path(WORK, 'manifest.json').read_text())
    if manifest.get('packages') != packages():
        raise SystemExit('this image\'s packages differ from the ones that prepared the captures: '
                         'prepare again with --build, or use the image named in manifest.json')
    environment = bench_env.cold_link_environment()
    outputs = Path(WORK) / 'out'
    outputs.mkdir(exist_ok=True)
    rows = []
    for workload in manifest['workloads']:
        if request['only'] and not any(part in workload['name'] for part in request['only']):
            continue
        triple = workload['triple']
        commands = {}
        for name, command in request['arms'].items():
            command = [part.replace('{triple}', triple) for part in command]
            # GNU ld has no thread option.
            if request['threads'] != 'default' and not command[0].endswith(f'{triple}-ld.bfd'):
                command.append(f'--threads={request["threads"]}')
            output = outputs / f'{workload["name"]}.{name}'
            commands[name] = ([*command, *(a.replace('{output}', str(output)) for a in workload['args'])], output)
        status = {name: check(command, output, workload) for name, (command, output) in commands.items()}
        live = [name for name in commands if status[name] == 'ok']
        samples = {name: [] for name in live}
        orders = bench_stats.balanced_arm_orders(live, request['rounds'], workload['name']) if len(live) > 1 else (
            [tuple(live)] * request['rounds'])
        for order in orders:
            for name in order:
                command, output = commands[name]
                output.unlink(missing_ok=True)
                start = time.perf_counter()
                subprocess.run(command, cwd=workload['cwd'], env=environment, check=True,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                samples[name].append(time.perf_counter() - start)
        for _, output in commands.values():
            output.unlink(missing_ok=True)
        base = next((name for name in request['bases'] if name in live), None)
        ratios = {name: bench_stats.paired_ratio(samples[base], samples[name])
                  for name in live if base and name != base}
        rows.append(dict(workload=workload['name'], status=status, base=base, samples=samples, ratios=ratios))
        print(f'{workload["name"]}: {", ".join(f"{n} {min(s) * 1000:.0f} ms" for n, s in samples.items())}',
              file=sys.stderr, flush=True)
    json.dump(dict(schema='bald.cross-arch-run.1', image=manifest['image'], request=request, rows=rows), sys.stdout,
              indent=1)


def check(command: list[str], output: Path, workload: dict) -> str:
    output.unlink(missing_ok=True)
    environment = bench_env.cold_link_environment()
    link = subprocess.run(command, cwd=workload['cwd'], env=environment, capture_output=True, text=True)
    if link.returncode:
        lines = (link.stderr or link.stdout).strip().splitlines()
        return 'link failed: ' + (lines[0] if lines else f'exit {link.returncode}')
    triple = workload['triple']
    smoke = subprocess.run([TARGETS[triple], '-L', f'/usr/{triple}', str(output), '--version'],
                           capture_output=True, text=True, timeout=300)
    if smoke.returncode or CMAKE.split('-')[1] not in smoke.stdout:
        return f'output failed to run (exit {smoke.returncode})'
    return 'ok'


def stage(directory: Path, out: Path) -> Path:
    """Hard-link what the captured links read into `out/NAME`, with notices."""
    manifest = json.loads((directory / 'manifest.json').read_text())
    if manifest.get('recipe') != recipe():
        raise SystemExit('manifest.json was captured by another recipe: run capture or prepare --build first')
    root = out / artifact_name()
    if root.exists():
        raise SystemExit(f'{root} exists')
    for workload in manifest['workloads']:
        build = Path(workload['cwd'].replace(WORK, str(directory.resolve()), 1))
        relative = build.relative_to(directory.resolve())
        for arg in workload['args']:
            if not arg.startswith(('-', '/')) and (build / arg).is_file():
                target = root / relative / arg
                target.parent.mkdir(parents=True, exist_ok=True)
                try:
                    os.link(build / arg, target)
                except OSError:
                    shutil.copy2(build / arg, target)
        # The links write --dependency-file into this directory.
        (root / relative / 'Source/CMakeFiles/cmake.dir').mkdir(parents=True, exist_ok=True)
    shutil.copyfile(directory / 'manifest.json', root / 'manifest.json')
    return root


def notices(directory: Path) -> list[Path]:
    """CMake's notice and those of the third-party libraries it bundles."""
    source = directory / 'src' / CMAKE
    names = ('copying', 'copyright', 'license', 'notice')
    found = [source / 'Copyright.txt', source / 'Source/kwsys/Copyright.txt']
    for library in sorted((source / 'Utilities').glob('cm*')):
        if library.is_dir():
            found += sorted(path for path in library.iterdir()
                            if path.is_file() and path.name.lower().startswith(names))
    return found


def pack(directory: Path, out: Path) -> None:
    root = stage(directory, out / 'stage')
    license_dir = root.parent / 'notices'
    shutil.rmtree(license_dir, ignore_errors=True)
    for path in notices(directory):
        relative = path.relative_to(directory / 'src' / CMAKE)
        target = license_dir / str(relative).replace('/', '__')
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    subprocess.run(['uv', 'run', '--script', str(ARTIFACTS), 'pack-linux-capture', root.name, str(root),
                    '--platform', 'linux-x64', '--out', str(out), '--license', str(license_dir)], check=True)


def report(result: dict) -> None:
    """Median milliseconds per arm, and each arm's time over the base arm's
    (geometric mean of paired ratios, 95% interval): above 1 is slower."""
    arms = list(result['request']['arms'])
    print('| Workload | ' + ' | '.join(arms) + ' |')
    print('|---|' + '---:|' * len(arms))
    for row in result['rows']:
        cells = []
        for name in arms:
            if name not in row['samples']:
                cells.append('fails' if row['status'].get(name, 'ok') != 'ok' else '')
                continue
            median = sorted(row['samples'][name])[len(row['samples'][name]) // 2] * 1000
            ratio = row['ratios'].get(name)
            cells.append(f'{median:.0f}' + (f' ({ratio[0]:.2f} [{ratio[1]:.2f}, {ratio[2]:.2f}])' if ratio else ''))
        print(f'| {row["workload"]} | ' + ' | '.join(cells) + ' |')
    for row in result['rows']:
        for name, status in row['status'].items():
            if status != 'ok':
                print(f'{row["workload"]}: {name}: {status}')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    preparing = commands.add_parser('prepare')
    preparing.add_argument('--directory', type=Path, required=True)
    preparing.add_argument('--build', action='store_true', help='compile even if the captures are published')
    packing = commands.add_parser('pack', help='pack prepared captures for artifacts.py publish')
    packing.add_argument('--directory', type=Path, required=True)
    packing.add_argument('--out', type=Path, required=True)
    timing = commands.add_parser('run')
    timing.add_argument('--directory', type=Path, required=True)
    timing.add_argument('--arms', type=Path, required=True)
    timing.add_argument('--threads', default='default', help="'default' or a count passed as --threads=N")
    timing.add_argument('--rounds', type=int, default=15)
    timing.add_argument('--output', type=Path, required=True)
    timing.add_argument('--base', default='bald', help='comma-separated base arms, in order of preference')
    timing.add_argument('--only', action='append', default=[], help='workload name substring (repeatable)')
    commands.add_parser('capture')
    commands.add_parser('measure').add_argument('request')
    args = parser.parse_args()
    if args.command == 'prepare':
        prepare(args.directory, args.build)
    elif args.command == 'pack':
        pack(args.directory, args.out)
    elif args.command == 'run':
        run(args.directory, args.arms, args.threads, args.rounds, args.output, args.base.split(','), args.only)
    elif args.command == 'capture':
        capture_all()
    else:
        measure(json.loads(args.request))


if __name__ == '__main__':
    main()
