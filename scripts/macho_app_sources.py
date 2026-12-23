"""Programs that scripts/difftest-macho-apps.py builds from source for macOS.

The published captures are all arm64, so these are x86-64: C and C++ projects
compiled by the host's Clang, and Rust ones by the pinned toolchain. On Linux no Apple
file is used. The macOS headers and libc++ come from Zig's PyPI wheel, which
holds only what Apple published as open source.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import urllib.request
import zipfile

TARGET = 'x86_64-apple-macos11'
HEADERS = ('https://files.pythonhosted.org/packages/0c/b7/ecfdce6368cc3664d301f7f52db4fe1004aa7da7a12c4a9bf1de534ff6ab/'
           'ziglang-0.13.0-py3-none-manylinux_2_12_x86_64.manylinux2010_x86_64.musllinux_1_1_x86_64.whl',
           '3ce0c9f16547e5d61b32e0d226926e9a2552ef4b91fccf7ab5ea1a623a77824b')


@dataclass(frozen=True)
class Project:
    """Sources to compile, by glob, and the options of the link."""
    url: str
    sha256: str
    directory: str
    sources: tuple[str, ...]
    flags: tuple[str, ...] = ()
    link: tuple[str, ...] = ()
    skip: tuple[str, ...] = ()
    # What the project's own build would generate: a path, its text, and a file whose bytes replace @@ in it.
    generate: tuple[tuple[str, str, str | None], ...] = ()


@dataclass(frozen=True)
class Crate:
    """A program from crates.io, built with `cargo build PROFILE`."""
    url: str
    sha256: str
    directory: str
    program: str
    profile: tuple[str, ...]


def crate(name: str, version: str, sha256: str, program: str, *profile: str) -> Crate:
    return Crate(f'https://static.crates.io/crates/{name}/{name}-{version}.crate', sha256,
                 f'{name}-{version}', program, profile)


RIPGREP = ('ripgrep', '14.1.1', 'f77b8032dc584527975f34aa5a897d0ef5a785573fda778771a614ff9da501d9', 'rg')
FD = ('fd-find', '10.2.0', 'de08defa195af894cc295a43bfc65ba28903e492fd5f32f7a24bf75eafd9bf34', 'fd')
LUA = dict(url='https://www.lua.org/ftp/lua-5.4.7.tar.gz',
           sha256='9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30', directory='lua-5.4.7')
SOURCES: dict[str, Project | Crate] = {
    'lua-x86_64': Project(**LUA, sources=('src/*.c',), flags=('-DLUA_USE_MACOSX',), skip=('luac.c',)),
    # Exports come from the command line, and the names left undefined from the program that loads it.
    'liblua-x86_64': Project(**LUA, sources=('src/*.c',), flags=('-DLUA_USE_MACOSX', '-fno-common', '-g'),
                             skip=('luac.c', 'lua.c'),
                             link=('-dylib', '-install_name', '@rpath/liblua.dylib', '-exported_symbol', '_lua*',
                                   '-dead_strip')),
    'sqlite-x86_64': Project('https://www.sqlite.org/2024/sqlite-amalgamation-3460100.zip',
                             '77823cb110929c2bcb0f5d48e4833b5c59a8a6e40cdea3936b99e199dbbe5784',
                             'sqlite-amalgamation-3460100', ('*.c',), ('-DSQLITE_ENABLE_FTS5',)),
    'zstd-x86_64': Project('https://github.com/facebook/zstd/releases/download/v1.5.6/zstd-1.5.6.tar.gz',
                           '8c29e06cf42aacc1eafc4077ae2ec6c6fcb96a626157e0593d5e82a34fd403c1', 'zstd-1.5.6',
                           ('lib/*/*.c', 'lib/*/*.S', 'programs/*.c'), ('-DZSTD_MULTITHREAD', '-g')),
    'ninja-x86_64': Project('https://github.com/ninja-build/ninja/archive/refs/tags/v1.12.1.tar.gz',
                            '821bdff48a3f683bc4bb3b6f0b5fe7b2d647cf65d52aeb63328c91a6c6df285a', 'ninja-1.12.1',
                            ('src/*.cc',), ('-g',),
                            skip=('*test.cc', '*win32.cc', '*.in.cc', 'browse.cc', 'hash_collision_bench.cc')),
    # Large, and throws exceptions across its files.
    'wasm-opt-x86_64': Project('https://github.com/WebAssembly/binaryen/archive/refs/tags/version_119.tar.gz',
                               '9c2614212f628fad451b847ffa0ce2fc59339453f4ea1bacf4417590caa5fc71',
                               'binaryen-version_119',
                               ('src/[!t]*/*.cpp', 'src/tools/wasm-opt.cpp', 'src/tools/fuzzing/*.cpp',
                                'third_party/llvm-project/*.cpp'),
                               ('-I.', '-Isrc', '-Ithird_party/llvm-project/include', '-Ithird_party/FP16/include',
                                '-DBUILD_LLVM_DWARF', '-DNDEBUG', '-D_GNU_SOURCE', '-D__STDC_LIMIT_MACROS',
                                '-D__STDC_CONSTANT_MACROS'),
                               generate=(('config.h', '#define PROJECT_VERSION "119"\n', None),
                                         ('src/passes/WasmIntrinsics.cpp',
                                          '#include "passes/intrinsics-module.h"\n'
                                          'static const char module[] = {@@0};\n'
                                          'namespace wasm { const char *IntrinsicsModuleWast = module; }\n',
                                          'src/passes/wasm-intrinsics.wat'))),
    'rg-debug-x86_64': crate(*RIPGREP),
    'rg-release-x86_64': crate(*RIPGREP, '--release'),
    'fd-debug-x86_64': crate(*FD),
}


def download(url: str, sha256: str, directory: Path) -> Path:
    """Unpack an archive into `directory` once."""
    if not directory.is_dir():
        with urllib.request.urlopen(url) as reply:
            data = reply.read()
        found = hashlib.sha256(data).hexdigest()
        if found != sha256:
            raise SystemExit(f'{url}: SHA-256 {found}, expected {sha256}')
        partial = directory.with_name(directory.name + '.partial')
        shutil.rmtree(partial, ignore_errors=True)
        if url.endswith(('.zip', '.whl')):
            zipfile.ZipFile(io.BytesIO(data)).extractall(partial)
        else:
            with tarfile.open(fileobj=io.BytesIO(data)) as archive:
                archive.extractall(partial, filter='data')
        partial.rename(directory)
    return directory


def compile_project(name: str, project: Project, work: Path) -> list[str]:
    source = download(project.url, project.sha256, work / 'sources' / project.directory) / project.directory
    for path, text, embedded in project.generate:
        if embedded:
            text = text.replace('@@', ''.join(f'{byte},' for byte in (source / embedded).read_bytes()))
        (source / path).write_text(text)
    if sys.platform == 'darwin':
        libc = ['-isysroot', subprocess.check_output(['xcrun', '--show-sdk-path'], text=True).strip()]
        return link_arguments(project, compile_all(name, project, source, work, libc, ['-std=c++17']))
    headers = download(*HEADERS, work / 'sources' / 'ziglang') / 'ziglang/lib'
    libc = ['-nostdlibinc', '-isystem', headers / 'libc/include/any-macos-any']
    libcxx = ['-nostdinc++', '-isystem', headers / 'libcxx/include', '-isystem', headers / 'libcxxabi/include',
              '-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_NONE', '-D_LIBCPP_PSTL_CPU_BACKEND_SERIAL',
              '-std=c++17']
    return link_arguments(project, compile_all(name, project, source, work, libc, libcxx))


def compile_all(name: str, project: Project, source: Path, work: Path, libc: list, libcxx: list) -> list[str]:
    objects = work / 'objects' / name
    objects.mkdir(parents=True, exist_ok=True)
    files = {path for pattern in project.sources for path in source.glob(pattern)
             if not any(path.match(skip) for skip in project.skip)}

    def build(path: Path) -> str:
        output = objects / (str(path.relative_to(source)).replace('/', '_') + '.o')
        if not output.is_file():
            cxx = path.suffix in ('.cc', '.cpp')
            partial = output.with_suffix('.partial')
            result = subprocess.run(list(map(str, [
                'clang++' if cxx else 'clang', '-target', TARGET, '-O1', '-w', *(libcxx if cxx else []), *libc,
                *project.flags, '-c', path, '-o', partial])), cwd=source, capture_output=True, text=True)
            if result.returncode:
                raise SystemExit(f'{name}: {path}\n{result.stderr[-2000:]}')
            partial.rename(output)
        return str(output)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return list(pool.map(build, sorted(files)))


def link_arguments(project: Project, objects: list[str]) -> list[str]:
    libraries = ['-lc++'] if any(path.endswith(('.cc.o', '.cpp.o')) for path in objects) else []
    return ['-arch', 'x86_64', '-platform_version', 'macos', '11.0', '11.0', *project.link, *objects, *libraries,
            '-lSystem']


def shim() -> int:
    """Stand in for rustc's linker: keep the arguments and the objects that rustc deletes."""
    keep = Path(os.environ['MACHO_APP_LINKS'])
    arguments = sys.argv[1:]
    output = Path(arguments[arguments.index('-o') + 1])
    directory = keep / output.name.split('-')[0]
    shutil.rmtree(directory, ignore_errors=True)
    directory.mkdir(parents=True)
    kept, words = [], iter(arguments)
    for word in words:
        if word in ('-flavor', '-o'):
            next(words)
        elif word.startswith('/') and Path(word).is_file():
            copy = directory / f'{len(kept)}-{Path(word).name}'
            shutil.copyfile(word, copy)
            kept.append(str(copy))
        else:
            kept.append(word)
    (directory / 'args.json').write_text(json.dumps(kept))
    # Cargo only needs the file to exist: the program cannot run here.
    output.write_bytes(b'')
    output.chmod(0o755)
    return 0


def build_crate(name: str, spec: Crate, work: Path, channel: str) -> list[str]:
    links = work / 'objects' / name
    recorded = links / spec.program / 'args.json'
    if not recorded.is_file():
        source = download(spec.url, spec.sha256, work / 'sources' / spec.directory) / spec.directory
        subprocess.run(['rustup', 'target', 'add', '--toolchain', channel, 'x86_64-apple-darwin'], check=True,
                       capture_output=True)
        linker = work / 'link-shim'  # rustc infers the flavor from other names
        linker.write_text(f'#!/bin/sh\nexec {sys.executable} {Path(__file__).resolve()} "$@"\n')
        linker.chmod(0o755)
        environment = {**os.environ, 'RUSTUP_TOOLCHAIN': channel, 'MACHO_APP_LINKS': str(links),
                       'CARGO_TARGET_DIR': str(work / 'cargo' / name), 'CARGO_INCREMENTAL': '0',
                       'CARGO_TARGET_X86_64_APPLE_DARWIN_RUSTFLAGS': f'-C linker={linker} -C linker-flavor=ld64.lld',
                       'MACOSX_DEPLOYMENT_TARGET': '11.0'}
        if sys.platform != 'darwin':
            environment['SDKROOT'] = '/'  # only its version is read, for the platform command
        environment.pop('RUSTFLAGS', None)
        result = subprocess.run(['cargo', 'build', '--locked', '--target', 'x86_64-apple-darwin', *spec.profile],
                                cwd=source, env=environment, capture_output=True, text=True)
        if result.returncode or not recorded.is_file():
            raise SystemExit(f'{name}: {result.stderr[-3000:]}')
    return json.loads(recorded.read_text())


def build(name: str, work: Path, channel: str) -> list[str]:
    """The link's arguments, without the output and the SDK."""
    source = SOURCES[name]
    if isinstance(source, Crate):
        return build_crate(name, source, work, channel)
    return compile_project(name, source, work)


if __name__ == '__main__':
    sys.exit(shim())
