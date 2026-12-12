#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Prepare pinned quick-building native Windows application links.

Each recipe builds a public program in minutes and captures one final link,
as prepare-windows-apps.py does for Godot, ripgrep and SQLite. Run via uv in
scripts/windows-env.ps1; bench-windows-apps.py then replays the captures.

With --all-links, a CPython or Cargo recipe instead captures every link of its
build (<name>-links/links/*/capture.json, in start order) for
bench-windows-link-sets.py. Use a separate --root: the build must link afresh.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

import windows_app_common as common
from script_support import load_script, save_json

RELWITHDEBINFO = ['-DCMAKE_BUILD_TYPE=RelWithDebInfo', '-DCMAKE_MSVC_DEBUG_INFORMATION_FORMAT=Embedded',
                  '-DCMAKE_C_FLAGS_RELWITHDEBINFO=/O2 /Ob2 /DNDEBUG /Z7 /Gy /Gw',
                  '-DCMAKE_CXX_FLAGS_RELWITHDEBINFO=/O2 /Ob2 /DNDEBUG /Z7 /Gy /Gw',
                  '-DCMAKE_EXE_LINKER_FLAGS_RELWITHDEBINFO=/DEBUG:FULL /INCREMENTAL:NO /OPT:REF,ICF',
                  '-DCMAKE_SHARED_LINKER_FLAGS_RELWITHDEBINFO=/DEBUG:FULL /INCREMENTAL:NO /OPT:REF,ICF']
RECIPES = {
    'zstd': {
        'url': 'https://github.com/facebook/zstd.git', 'tag': 'v1.5.7',
        'revision': 'f8745da6ff1ad1e7bab384bd1f9d742439278e99',
        'cmake_source': 'build/cmake', 'target': 'zstd', 'output': 'zstd.exe',
        'cmake_args': ['-DZSTD_BUILD_SHARED=OFF', '-DZSTD_BUILD_TESTS=OFF', '-DZSTD_PROGRAMS_LINK_SHARED=OFF',
                       '-DZSTD_MULTITHREAD_SUPPORT=ON'],
        'source_file': 'programs/zstdcli.c',
    },
    # MSVC cl.exe /Zi objects (compiler type-server PDBs) linked into a DLL.
    'cpython': {
        'url': 'https://github.com/python/cpython.git', 'tag': 'v3.13.18',
        'revision': '0d4bd512fc429e3d4eacdd113c975e161f21644d',
        'output': 'python313.dll', 'source_file': 'Modules/main.c',
    },
    # A DLL with exports (libcurl.dll), run through the curl.exe importing it.
    'curl': {
        'url': 'https://github.com/curl/curl.git', 'tag': 'curl-8_23_0',
        'revision': '3163ec065643ba20709f190111f42c3e1fe95273',
        'cmake_source': '.', 'target': 'curl', 'output': 'libcurl.dll', 'host': 'src/curl.exe',
        'cmake_args': ['-DBUILD_SHARED_LIBS=ON', '-DBUILD_STATIC_LIBS=OFF', '-DBUILD_CURL_EXE=ON',
                       '-DCURL_USE_SCHANNEL=ON', '-DCURL_USE_LIBPSL=OFF', '-DUSE_LIBIDN2=OFF', '-DCURL_ZLIB=OFF',
                       '-DCURL_BROTLI=OFF', '-DCURL_ZSTD=OFF', '-DUSE_NGHTTP2=OFF', '-DCURL_DISABLE_LDAP=ON',
                       '-DBUILD_TESTING=OFF', '-DENABLE_CURL_MANUAL=OFF', '-DBUILD_LIBCURL_DOCS=OFF',
                       '-DBUILD_MISC_DOCS=OFF'],
        'source_file': 'lib/transfer.c',
    },
    # A large Rust binary: uv's profiling profile is release with full debug
    # information and no LTO. Cargo's default 16 codegen units replace its 1.
    'uv': {
        'url': 'https://github.com/astral-sh/uv.git', 'tag': '0.13.13',
        'revision': 'f213d1e48907decaf429002021f5f8a0c282c074',
        'cargo': ['build', '--locked', '--profile', 'profiling', '--bin', 'uv'], 'output': 'uv.exe',
        'cargo_env': {'CARGO_PROFILE_PROFILING_CODEGEN_UNITS': '16', 'CARGO_INCREMENTAL': '0',
                      'RUSTFLAGS': '-C link-arg=/DEBUG:FULL -C link-arg=/INCREMENTAL:NO -C link-arg=/OPT:REF,ICF'},
        'source_file': 'crates/uv/src/lib.rs',
    },
    # A Rust developer's edit loop: Cargo's dev profile as is (incremental
    # compilation's many codegen units, full debug information, and rustc's
    # own /OPT:REF,NOICF), with the toolchain ruff pins.
    'ruff': {
        'url': 'https://github.com/astral-sh/ruff.git', 'tag': '0.14.9',
        'revision': '3f63ea4b504d50eaf3c479de68e4017d2434a160',
        'cargo': ['build', '--locked', '--bin', 'ruff'], 'output': 'ruff.exe', 'cargo_env': {},
        'source_file': 'crates/ruff/src/lib.rs',
    },
    # Mid-size C++ compiled by MSVC cl.exe (/Z7) rather than clang-cl.
    'cmake': {
        'url': 'https://github.com/Kitware/CMake.git', 'tag': 'v3.31.12',
        'revision': '6acf7153156bb45038be62e79a32ed5a6ea2d00e',
        'cmake_source': '.', 'target': 'cmake', 'output': 'cmake.exe', 'compiler': 'cl',
        'cmake_args': ['-DBUILD_TESTING=OFF', '-DBUILD_CursesDialog=OFF', '-DBUILD_QtDialog=OFF'],
        'source_file': 'Source/cmakemain.cxx',
    },
    # The same, as a Visual Studio developer's Debug build links it: CMake's
    # Debug flags with edit-and-continue objects (/ZI) naming compiler PDBs,
    # and /DEBUG /INCREMENTAL as CMake passes them.
    'cmake-debug': {
        'url': 'https://github.com/Kitware/CMake.git', 'tag': 'v3.31.12',
        'revision': '6acf7153156bb45038be62e79a32ed5a6ea2d00e',
        'cmake_source': '.', 'target': 'cmake', 'output': 'cmake.exe', 'compiler': 'cl',
        'configuration': ['-DCMAKE_BUILD_TYPE=Debug', '-DCMAKE_MSVC_DEBUG_INFORMATION_FORMAT=EditAndContinue'],
        'cmake_args': ['-DBUILD_TESTING=OFF', '-DBUILD_CursesDialog=OFF', '-DBUILD_QtDialog=OFF'],
        'source_file': 'Source/cmakemain.cxx',
    },
    # A large template-heavy C++ program: the DuckDB shell without extensions,
    # compiled by MSVC as upstream's Windows releases are (clang-cl 22 rejects it).
    'duckdb': {
        'url': 'https://github.com/duckdb/duckdb.git', 'tag': 'v1.5.6',
        'revision': '069cc9f9b5be802405797faecc284961b07c70ef',
        'cmake_source': '.', 'target': 'shell', 'output': 'duckdb.exe', 'compiler': 'cl',
        'cmake_args': ['-DBUILD_EXTENSIONS=', '-DSKIP_EXTENSIONS=parquet;jemalloc;core_functions;json',
                       '-DBUILD_UNITTESTS=OFF', '-DBUILD_SHELL=ON', '-DENABLE_EXTENSION_AUTOLOADING=OFF',
                       '-DENABLE_EXTENSION_AUTOINSTALL=OFF'],
        'source_file': 'tools/shell/shell.cpp',
    },
    # A second large Rust program, generic- and macro-heavy: rust-analyzer's
    # release profile with full debug information and no LTO, as uv's.
    'rust-analyzer': {
        'url': 'https://github.com/rust-lang/rust-analyzer.git', 'tag': '2026-12-07',
        'revision': 'ab4c80c6aaef780c7f046b53bf5ecb54be4715ea',
        'cargo': ['build', '--locked', '--release', '--bin', 'rust-analyzer'],
        # Cargo's build directory names the linked binary after its crate.
        'output': 'rust_analyzer.exe',
        # It needs Rust 1.98; the host's default toolchain is older.
        'cargo_env': {'RUSTUP_TOOLCHAIN': '1.100.0',
                      'CARGO_PROFILE_RELEASE_DEBUG': 'full', 'CARGO_PROFILE_RELEASE_LTO': 'false',
                      'CARGO_PROFILE_RELEASE_CODEGEN_UNITS': '16', 'CARGO_PROFILE_RELEASE_INCREMENTAL': 'false',
                      'CARGO_INCREMENTAL': '0',
                      'RUSTFLAGS': '-C link-arg=/DEBUG:FULL -C link-arg=/INCREMENTAL:NO -C link-arg=/OPT:REF,ICF'},
        'source_file': 'crates/rust-analyzer/src/bin/main.rs',
    },
    # Abseil-heavy C++ compiled by MSVC: protoc with the Abseil release
    # protobuf's CMake would fetch (cmake/dependencies.cmake), pinned here.
    'protoc': {
        'url': 'https://github.com/protocolbuffers/protobuf.git', 'tag': 'v33.6',
        'revision': '6e1998413a5bca7c058b85999667893f167434bc',
        'fetch_content': {'ABSL': {'url': 'https://github.com/abseil/abseil-cpp.git', 'tag': '20250512.1',
                                   'revision': '76bb24329e8bf5f39704eb10d21b9a80befa7c81'}},
        'cmake_source': '.', 'target': 'protoc', 'output': 'protoc.exe', 'compiler': 'cl',
        'cmake_args': ['-Dprotobuf_BUILD_TESTS=OFF', '-Dprotobuf_BUILD_SHARED_LIBS=OFF',
                       '-Dprotobuf_FORCE_FETCH_DEPENDENCIES=ON', '-Dprotobuf_BUILD_CONFORMANCE=OFF',
                       '-Dprotobuf_BUILD_EXAMPLES=OFF', '-Dprotobuf_WITH_ZLIB=OFF', '-Dprotobuf_INSTALL=OFF'],
        'source_file': 'src/google/protobuf/compiler/main.cc',
    },
    # A small MSVC C++ link, where process start and teardown weigh most.
    'ninja': {
        'url': 'https://github.com/ninja-build/ninja.git', 'tag': 'v1.13.2',
        'revision': '3441b633c2fe2c494e958780ba0f4227b1327634',
        'cmake_source': '.', 'target': 'ninja', 'output': 'ninja.exe', 'compiler': 'cl',
        'cmake_args': ['-DBUILD_TESTING=OFF'],
        'source_file': 'src/ninja.cc',
    },
}
# The upstream Release build compiles /GL and links /LTCG. Keep every other
# upstream choice (/Zi, /OPT:REF,NOICF); turn off only whole-program code
# generation, which the corpus excludes and lld-link cannot read.
CMAKE_CHECK = '''cmake_policy(VERSION 3.31)
math(EXPR value "6 * 7")
string(REGEX REPLACE "^([a-z]+)-.*$" "\\\\1" word "bald-linker")
list(APPEND items 3 1 2)
list(SORT items)
string(JOIN "," joined ${items})
if(NOT word STREQUAL "bald" OR NOT joined STREQUAL "1,2,3")
  message(FATAL_ERROR "unexpected ${word} ${joined}")
endif()
string(SHA256 digest "bald")
if(NOT digest MATCHES "^62cc")
  message(FATAL_ERROR "unexpected digest ${digest}")
endif()
message(STATUS "BALD_CMAKE_OK:${value}")
'''
PROTOC_CHECK = '''syntax = "proto3";
package bald;
message Probe {
  int32 value = 1;
  string text = 2;
  repeated Probe children = 3;
  map<string, int64> counts = 4;
}
'''
# Two dependent edges run through cmd, so the build needs no other tool
# and reads nothing beside the manifest.
NINJA_CHECK = '''rule write
  command = cmd /c echo bald> $out
  description = WRITE $out
rule copy
  command = cmd /c copy /y $in $out >nul
  description = COPY $out
build out-a.txt: write
build out-b.txt: copy out-a.txt
default out-b.txt
'''
RUST_ANALYZER_CHECK = '''pub fn answer() -> u32 {
    let value: u32 = 40;
    value + 2
}

pub fn broken() -> u32 {
    "not a number"
}
'''
CPYTHON_OVERRIDES = '''<Project>
  <ItemDefinitionGroup>
    <ClCompile><WholeProgramOptimization>false</WholeProgramOptimization></ClCompile>
    <Link><LinkTimeCodeGeneration>Default</LinkTimeCodeGeneration></Link>
    <Lib><LinkTimeCodeGeneration>false</LinkTimeCodeGeneration></Lib>
  </ItemDefinitionGroup>
</Project>
'''


def fixtures(root: Path, name: str) -> Path:
    directory = root / f'{name}-fixtures'
    directory.mkdir(exist_ok=True)
    if name == 'zstd':
        lines = [f'{i:05d} the quick brown fox jumps over the lazy dog βeta\n' for i in range(4000)]
        (directory / 'sample.txt').write_text(''.join(lines), encoding='utf-8')
        (directory / 'corrupt.zst').write_bytes(b'\x28\xb5\x2f\xfd' + b'not a zstd frame' * 4)
    if name == 'curl':
        (directory / 'message.txt').write_text('bald curl fixture\nβeta line\n', encoding='utf-8')
    if name == 'uv':
        (directory / 'requirements.in').write_text('# no dependencies\n', encoding='utf-8')
    if name == 'cmake':
        (directory / 'check.cmake').write_text(CMAKE_CHECK, encoding='utf-8')
    if name == 'protoc':
        (directory / 'bald.proto').write_text(PROTOC_CHECK, encoding='utf-8')
        (directory / 'invalid.proto').write_text('syntax = "proto3";\nmessage Broken { int32 x = ; }\n',
                                                 encoding='utf-8')
    if name == 'ninja':
        (directory / 'build.ninja').write_text(NINJA_CHECK, encoding='utf-8')
    if name == 'rust-analyzer':
        (directory / 'Cargo.toml').write_text('[package]\nname = "bald-check"\nversion = "0.1.0"\nedition = "2021"\n',
                                              encoding='utf-8')
        (directory / 'src').mkdir(exist_ok=True)
        (directory / 'src/lib.rs').write_text(RUST_ANALYZER_CHECK, encoding='utf-8')
    if name == 'cpython':
        (directory / 'check.py').write_text('''import ctypes, hashlib, json, re, sqlite3, sys, zlib
assert sys.version_info[:2] == (3, 13), sys.version
data = json.loads('{"value": 40, "text": "\\u03b2eta"}')
assert data["text"] == "\\u03b2eta" and re.fullmatch(r"\\d+", str(data["value"]))
assert zlib.decompress(zlib.compress(b"bald" * 64)) == b"bald" * 64
assert hashlib.sha256(b"bald").hexdigest().startswith("62cc")
assert ctypes.sizeof(ctypes.c_void_p) == 8
db = sqlite3.connect(":memory:")
db.execute("create table t(x)"); db.executemany("insert into t values(?)", [(1,), (1,)])
try:
    {}["missing"]
except KeyError as error:
    assert error.__traceback__ is not None
print("BALD_CPYTHON_OK:", data["value"] + db.execute("select sum(x) from t").fetchone()[0])
''', encoding='utf-8')
    return directory


def checkout(name: str, recipe: dict, root: Path, prepare) -> Path:
    source = root / name
    if not source.exists():
        prepare.run(['git', 'clone', '--depth', '1', '--branch', recipe['tag'], recipe['url'], str(source)],
                    root, root / f'{name}-fetch.log')
    if subprocess.check_output(['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip() != recipe['revision']:
        raise ValueError(f'{name}: source revision differs; use a separate corpus root')
    # CPython's build fetches externals into an ignored directory; tracked files stay pristine.
    if subprocess.check_output(['git', '-C', str(source), 'status', '--porcelain', '--untracked-files=no'],
                               text=True).strip():
        raise ValueError(f'{name}: source checkout is dirty')
    return source


def capture_target(name: str, recipe: dict, root: Path, all_links: bool) -> dict:
    if all_links:
        return {'BALD_CAPTURE_NAME': name, 'BALD_CAPTURE_MATCH': '*', 'BALD_CAPTURE_DIRECTORY': str(root / f'{name}-links')}
    return {'BALD_CAPTURE_MATCH': recipe['output'], 'BALD_CAPTURE_DIRECTORY': str(root / f'{name}-capture')}


def prepare_cpython(recipe: dict, root: Path, llvm: Path, jobs: int, prepare,
                    all_links: bool = False) -> tuple[Path, list, dict]:
    source = checkout('cpython', recipe, root, prepare)
    prepare.shim(root)
    overrides = root / 'cpython-overrides.props'
    overrides.write_text(CPYTHON_OVERRIDES, encoding='utf-8')
    properties = [f'/p:ForceImportAfterCppTargets={overrides}', f'/p:LinkToolPath={root / "capture-bin"}',
                  '/p:LinkToolExe=link.exe', '/p:TrackFileAccess=false', f'/m:{jobs}',
                  # 3.13 pins VS 2022's v143; the host has VS 2026's v145.
                  '/p:BasePlatformToolset=v145']
    # build.bat needs each '='-bearing MSBuild option quoted exactly once.
    wrapper = root / 'cpython-build.cmd'
    wrapper.write_text('@call "{}" -p x64 -c Release -e {}\r\n'.format(
        source / 'PCbuild/build.bat', ' '.join(f'"{p}"' for p in properties)), encoding='utf-8')
    command = ['cmd', '/d', '/c', str(wrapper)]
    record = {'source': {key: recipe[key] for key in ('url', 'tag', 'revision')}, 'build': wrapper.read_text(),
              'overrides': CPYTHON_OVERRIDES, 'compiler': 'MSVC cl.exe from the loaded Visual Studio environment',
              'reference_linker': common.record(llvm / 'bin/lld-link.exe')}
    python = root / 'python/Scripts/python.exe'
    env = prepare.capture_environment(root, 'cpython', llvm, python)
    env.update(capture_target('cpython', recipe, root, all_links), BALD_CAPTURE_PREPARATION=json.dumps(record))
    # build.bat runs its helper scripts by bare name from PCbuild.
    env.pop('NoDefaultCurrentDirectoryInExePath', None)
    prepare.run(command, source, root / 'cpython-build.log', env)
    output = source / 'PCbuild/amd64'
    host = {'executable': str(output / 'python.exe'),
            'environment': {'PYTHONHOME': str(source), 'PYTHONPATH': str(output), 'PYTHONNOUSERSITE': '1'}}
    # /Zi objects name compiler PDBs that a replay must read too.
    extra = [output / 'python.exe', *sorted((source / 'PCbuild/obj').glob('313amd64_Release/pythoncore/*.pdb'))]
    return source, command, {'output_name': recipe['output'], 'host': host, 'extra_inputs': extra}


def prepare_cargo(name: str, recipe: dict, root: Path, llvm: Path, jobs: int, prepare,
                  all_links: bool = False) -> tuple[Path, list]:
    source = checkout(name, recipe, root, prepare)
    prepare.shim(root)
    command = ['cargo', *recipe['cargo'], '-j', str(jobs)]
    record = {'source': {key: recipe[key] for key in ('url', 'tag', 'revision')}, 'build': command,
              'environment': recipe['cargo_env'], 'compiler': {'rustc': subprocess.check_output(['rustc', '-Vv'], text=True,
                                                               env={**os.environ, **recipe['cargo_env']})},
              'reference_linker': common.record(llvm / 'bin/lld-link.exe')}
    env = prepare.capture_environment(root, name, llvm, root / 'python/Scripts/python.exe')
    env.update(recipe['cargo_env'], **capture_target(name, recipe, root, all_links),
               BALD_CAPTURE_PREPARATION=json.dumps(record),
               CARGO_TARGET_X86_64_PC_WINDOWS_MSVC_LINKER=str(root / 'capture-bin/link.exe'))
    prepare.run(command, source, root / f'{name}-build.log', env)
    return source, command


def prepare_cmake(name: str, recipe: dict, root: Path, llvm: Path, jobs: int, prepare) -> tuple[Path, list]:
    python = prepare.cmake_python(root, name)
    source = checkout(name, recipe, root, prepare)
    prepare.shim(root)
    build = root / f'{name}-build'
    cmake = python.parent / 'cmake.exe'
    # MSVC cl.exe from the loaded Visual Studio environment, or LLVM's clang-cl.
    compiler = 'cl.exe' if recipe.get('compiler') == 'cl' else str(llvm / 'bin/clang-cl.exe')
    # Dependencies a CMake project would fetch, checked out at pinned
    # revisions instead: the build never downloads anything itself.
    fetched = [f'-DFETCHCONTENT_SOURCE_DIR_{key}=' + str(checkout(f'{name}-{key.lower()}', dependency, root, prepare))
               for key, dependency in recipe.get('fetch_content', {}).items()]
    configure = [str(cmake), '-G', 'Ninja', '-S', str(source / recipe['cmake_source']), '-B', str(build),
                 *recipe.get('configuration', RELWITHDEBINFO), '-DCMAKE_C_COMPILER=' + compiler, '-DCMAKE_CXX_COMPILER=' + compiler,
                 '-DCMAKE_LINKER=' + str(root / 'capture-bin/lld-link.exe'), '-DFETCHCONTENT_FULLY_DISCONNECTED=ON',
                 *fetched, *recipe['cmake_args']]
    env = prepare.capture_environment(root, name, llvm, python)
    env['PATH'] = str(python.parent) + os.pathsep + env['PATH']
    env.update(BALD_CAPTURE_NAME=name, BALD_CAPTURE_MATCH=recipe['output'],
               BALD_CAPTURE_DIRECTORY=str(root / f'{name}-capture'),
               BALD_CAPTURE_PREPARATION=json.dumps(preparation(name, recipe, llvm, configure)))
    prepare.run(configure, root, root / f'{name}-configure.log', env)
    command = [str(cmake), '--build', str(build), '--target', recipe['target'], '-j', str(jobs), '--', '-d', 'keeprsp']
    prepare.run(command, root, root / f'{name}-build.log', env)
    return source, command


def preparation(name: str, recipe: dict, llvm: Path, configure: list) -> dict:
    compiler = Path(shutil.which('cl.exe')) if recipe.get('compiler') == 'cl' else llvm / 'bin/clang-cl.exe'
    return {'source': {key: recipe[key] for key in ('url', 'tag', 'revision')}, 'configure': configure,
            'fetch_content': recipe.get('fetch_content', {}),
            'compiler': common.record(compiler),
            'reference_linker': common.record(llvm / 'bin/lld-link.exe'), 'cmake': '3.31.6', 'ninja': '1.11.1.4'}


def recipe_source(recipe: dict) -> dict:
    return {key: recipe[key] for key in ('url', 'tag', 'revision')}


def prepare_link_set(name: str, recipe: dict, root: Path, llvm: Path, jobs: int, prepare) -> None:
    directory = root / f'{name}-links'
    path = directory / 'set.json'
    if path.is_file():
        common.verify_inputs(json.loads(path.read_text()))
        print('PREPARED', path, flush=True)
        return
    if (directory / 'links').exists():
        raise ValueError(f'{directory}: an unfinished capture exists; remove it and its build to recapture')
    extra = []
    if name == 'cpython':
        source, command, _ = prepare_cpython(recipe, root, llvm, jobs, prepare, all_links=True)
        # /Zi objects name compiler PDBs that a replay must read too.
        extra = sorted((source / 'PCbuild/obj').rglob('*.pdb'))
    elif 'cargo' in recipe:
        source, command = prepare_cargo(name, recipe, root, llvm, jobs, prepare, all_links=True)
    else:
        raise ValueError(f'{name}: link sets need a CPython or Cargo recipe')
    # One record per file for the whole set: links share libraries and PDBs.
    records = {str(p): common.record(p) for p in extra}
    links = []
    for link in sorted(p.name for p in (directory / 'links').iterdir()):
        manifest_path = directory / 'links' / link / 'capture.json'
        manifest = json.loads(manifest_path.read_text())
        if manifest.get('reference_exit_code') != 0:
            raise ValueError(f'{name}: reference link failed: {manifest_path}')
        for library_directory in map(Path, manifest['library_directories']):
            for library in [*library_directory.glob('*.lib'), *library_directory.glob('*.pdb')]:
                if str(library) not in records:
                    records[str(library)] = common.record(library)
        records.update((item['path'], item) for item in manifest['inputs'])
        manifest.update(prepared=True, source={**manifest['preparation']['source'], 'directory': str(source)})
        save_json(manifest_path, manifest)
        links.append(f'links/{link}')
    inputs = sorted(records.values(), key=lambda item: item['path'])
    save_json(path, {'schema': common.SCHEMA, 'name': name, 'prepared': True, 'build_command': command,
                     'source': {**recipe_source(recipe), 'directory': str(source)},
                     'preparation_script': common.record(Path(__file__).resolve()), 'links': links,
                     'inputs': inputs, 'input_content_sha256': common.content_identity(inputs)})
    print('LINK SET', path, len(links), 'links', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(r'D:\bald-workloads'))
    parser.add_argument('--llvm', type=Path, default=Path(r'C:\bald-tools\llvm-22.1.8'))
    # The developer-build captures (Cargo dev, MSVC Debug) are for edit-loop
    # studies, not the fresh-link comparison: only when asked for.
    parser.add_argument('--only', nargs='+', choices=list(RECIPES),
                        default=[name for name in RECIPES if name not in ('ruff', 'cmake-debug')])
    parser.add_argument('--jobs', type=int, default=24)
    parser.add_argument('--all-links', action='store_true',
                        help='Capture every link of a CPython or Cargo build as a link set')
    args = parser.parse_args()
    if os.name != 'nt':
        parser.error('Prepare on native Windows after loading windows-env.ps1')
    prepare = load_script('prepare-windows-apps.py', 'prepare_apps')
    root = args.root.resolve()
    root.mkdir(parents=True, exist_ok=True)
    # The capture shim runs capture-windows-link.py with the root's Python.
    if not (root / 'python/Scripts/python.exe').is_file():
        prepare.run(['uv', 'venv', '--managed-python', '--python', '3.13', str(root / 'python')], root,
                    root / 'python-setup.log')
    if args.all_links:
        for name in args.only:
            prepare_link_set(name, RECIPES[name], root, args.llvm, args.jobs, prepare)
        return
    for name in args.only:
        recipe = RECIPES[name]
        manifest_path = root / f'{name}-capture/capture.json'
        if manifest_path.exists() and json.loads(manifest_path.read_text()).get('prepared'):
            common.verify_inputs(json.loads(manifest_path.read_text()))
            print('PREPARED', manifest_path, flush=True)
            continue
        extra = {}
        if name == 'cpython':
            source, command, extra = prepare_cpython(recipe, root, args.llvm, args.jobs, prepare)
        elif 'cargo' in recipe:
            source, command = prepare_cargo(name, recipe, root, args.llvm, args.jobs, prepare)
        else:
            source, command = prepare_cmake(name, recipe, root, args.llvm, args.jobs, prepare)
            if 'host' in recipe:
                host = root / f'{name}-build' / recipe['host']
                extra = {'output_name': recipe['output'], 'host': {'executable': str(host)}, 'extra_inputs': [host]}
        if not manifest_path.exists():
            raise ValueError(f'No final {name} link was captured; inspect the build linker configuration')
        manifest = json.loads(manifest_path.read_text())
        if manifest.get('reference_exit_code') != 0:
            raise ValueError(f'{name}: reference link failed')
        fixture = fixtures(root, name)
        prepare.prepared_manifest(manifest, manifest['preparation'], source, command, fixture, __file__)
        if extra:
            manifest.update(output_name=extra['output_name'], host=extra['host'])
        inputs = [p for p in sorted(fixture.iterdir()) if p.is_file()]
        prepare.save_capture(manifest_path, manifest, [*extra.get('extra_inputs', []), *inputs,
                                                       source / recipe['source_file']])


if __name__ == '__main__':
    main()
