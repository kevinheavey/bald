"""Text-based Mach-O stubs (.tbd) that let a link run without Apple's SDK files.

A stub keeps what the loader and the linker see of a library (install name,
versions, re-exports, umbrella and client restrictions) and exports only the
symbols a program binds to it. scripts/prepare-linux-cross.py writes synthetic
stubs for its Rust cross-links; scripts/capture-macos-cross.py cuts real SDK
stubs down to what each captured link imports.
"""
from __future__ import annotations

import re
import subprocess
from collections.abc import Callable

# An export entry's lists, and the symbol names each item stands for.
SYMBOL_LISTS = {
    'symbols': lambda name: (name,),
    'weak-symbols': lambda name: (name,),
    'thread-local-symbols': lambda name: (name,),
    'objc-classes': lambda name: (f'_OBJC_CLASS_$_{name}', f'_OBJC_METACLASS_$_{name}'),
    'objc-eh-types': lambda name: (f'_OBJC_EHTYPE_$_{name}',),
    'objc-ivars': lambda name: (f'_OBJC_IVAR_$_{name}',),
}
# `$ld$` actions that change the whole library for older deployment targets.
LIBRARY_ACTIONS = ('install_name', 'compatibility_version')
UNDEFINED = (re.compile(r'undefined symbol: (\S+)'),  # LLD
             re.compile(r'^\s+"(.+)", referenced from:', re.M))  # Apple ld


def parse(text: str) -> list[dict]:
    """The documents of a TBD v4 file, every scalar kept as its source text."""
    import yaml

    class Loader(yaml.BaseLoader):
        pass

    Loader.add_constructor('!tapi-tbd', lambda loader, node: loader.construct_mapping(node, deep=True))
    documents = [document for document in yaml.load_all(text, Loader=Loader) if document]
    for document in documents:
        if document.get('tbd-version') != '4':
            raise ValueError(f"TBD version {document.get('tbd-version')} is not supported")
    return documents


def _scalar(value: str) -> str:
    return value if re.fullmatch(r'[A-Za-z0-9._-]+', value) else "'" + value.replace("'", "''") + "'"


def _flow(values: list[str]) -> str:
    return '[ ' + ', '.join(map(_scalar, values)) + ' ]'


def render(documents: list[dict]) -> str:
    """TBD v4 text for `documents` (maps of scalars, lists, and lists of maps)."""
    out = []
    for document in documents:
        out.append('--- !tapi-tbd')
        for key, value in document.items():
            if isinstance(value, str):
                out.append(f'{key}: {_scalar(value)}')
            elif value and isinstance(value[0], dict):
                out.append(f'{key}:')
                for entry in value:
                    lead = '  - '
                    for field, item in entry.items():
                        out.append(f'{lead}{field}: {_flow(item) if isinstance(item, list) else _scalar(item)}')
                        lead = '    '
            elif value:
                out.append(f'{key}: {_flow(value)}')
        out.append('...')
    return '\n'.join(out) + '\n'


def synthetic(install: str, symbols: list[str], targets: list[str]) -> str:
    """A one-document stub exporting `symbols`."""
    document = {'tbd-version': '4', 'targets': targets, 'install-name': install, 'current-version': '1'}
    if symbols:
        document['exports'] = [{'targets': targets, 'symbols': sorted(symbols)}]
    return render([document])


def _ld_symbol(name: str) -> str | None:
    """The symbol a `$ld$` directive applies to; None when it applies to the library."""
    parts = name.split('$', 4)
    if len(parts) < 5 or parts[2] in LIBRARY_ACTIONS:
        return None
    if parts[2] == 'previous':
        # $ld$previous$<install name>$<compat>$<platform>$<start>$<end>$<symbol>$
        symbol = name.split('$', 8)[8].rstrip('$')
        return symbol or None
    return parts[4]


def exported(document: dict, target: str) -> set[str]:
    """Every symbol name `document` exports or re-exports for `target`."""
    names = set()
    for section in ('exports', 'reexports'):
        for entry in document.get(section, []):
            if target in entry.get('targets', []):
                for key, expand in SYMBOL_LISTS.items():
                    for item in entry.get(key, []):
                        names.update(expand(item))
    return names


def cut(document: dict, wanted: set[str], target: str) -> dict:
    """`document` for `target` alone, exporting only the names in `wanted`."""
    def keep(name: str, expand) -> bool:
        if name.startswith('$ld$'):
            symbol = _ld_symbol(name)
            return symbol is None or symbol in wanted
        return any(n in wanted for n in expand(name))

    result = {}
    for key, value in document.items():
        if key in ('undefineds', 'uuids'):
            continue  # what the library imports, and its build identity: not seen by clients
        if key == 'targets':
            result[key] = [target]
        elif isinstance(value, list) and value and isinstance(value[0], dict):
            entries = []
            for entry in value:
                if target not in entry.get('targets', []):
                    continue
                entry = {**entry, 'targets': [target]}
                if key in ('exports', 'reexports'):
                    for field, expand in SYMBOL_LISTS.items():
                        if field in entry:
                            entry[field] = [n for n in entry[field] if keep(n, expand)]
                            if not entry[field]:
                                del entry[field]
                    if len(entry) == 1:
                        continue
                entries.append(entry)
            if entries:
                result[key] = entries
        else:
            result[key] = value
    return result


def undefined_symbols(stderr: str) -> set[str]:
    return {name for pattern in UNDEFINED for name in pattern.findall(stderr)}


def link_until_defined(command: list[str], add: Callable[[set[str]], bool]) -> subprocess.CompletedProcess:
    """Run `command` until it links, giving each round's undefined symbols to `add`,
    which rewrites the stubs and returns whether it could supply any of them."""
    while True:
        result = subprocess.run(command, capture_output=True, text=True)
        missing = undefined_symbols(result.stderr)
        if result.returncode == 0 or not missing or not add(missing):
            return result
