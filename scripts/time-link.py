"""Time one link a build runs, for bench-incremental-windows-apps.py's Cargo arms.

rustc runs this through the capture shim (`capture-bin/link.exe`, which
passes `--` and its own arguments): it runs BALD_TIMED_LINKER with
`--stats` and the same arguments, passes its output and exit code through,
and writes the link's output path, wall time, exit code and Bald's
`--stats` lines as a JSON file of its own in the directory BALD_TIMED_LOG.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import time


def output_of(arguments: list[str]) -> str:
    """The /OUT: of a link, reading one level of response files."""
    values = []
    for value in arguments:
        if value.startswith('@') and Path(value[1:]).is_file():
            raw = Path(value[1:]).read_bytes()
            text = raw.decode('utf-16') if raw.startswith((b'\xff\xfe', b'\xfe\xff')) else raw.decode('utf-8', 'replace')
            values += [line.strip().strip('"') for line in text.splitlines()]
        else:
            values.append(value)
    outputs = [value[5:] for value in values if value[:5].lower() in ('/out:', '-out:')]
    return outputs[-1] if outputs else ''


def main() -> int:
    arguments = sys.argv[1:]
    if arguments[:1] == ['--']:
        arguments = arguments[1:]
    linker = os.environ['BALD_TIMED_LINKER']
    started = time.perf_counter()
    process = subprocess.run([linker, '--stats', *arguments], capture_output=True)
    seconds = time.perf_counter() - started
    stderr = process.stderr.decode('utf-8', 'replace')
    # Bald's statistics are for the log, not for rustc to show as warnings.
    stats = [line for line in stderr.splitlines() if line.startswith('bald: ')]
    shown = '\n'.join(line for line in stderr.splitlines() if not line.startswith('bald: '))
    # One file per link: Cargo runs links at once, and appends to one file
    # interleaved.
    directory = Path(os.environ['BALD_TIMED_LOG'])
    directory.mkdir(parents=True, exist_ok=True)
    record = {'output': output_of(arguments), 'seconds': seconds, 'exit_code': process.returncode, 'stats': stats}
    (directory / f'{time.time_ns():020}-{os.getpid()}.json').write_text(json.dumps(record), encoding='utf-8')
    sys.stdout.buffer.write(process.stdout)
    if shown:
        sys.stderr.write(shown + '\n')
    return process.returncode


if __name__ == '__main__':
    sys.exit(main())
