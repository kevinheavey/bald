#!/usr/bin/env python3
"""Update proofs whose generated block and local numbers moved.

    scripts/renumber-aeneas-proofs.py FORK [--patch] [--since COMMIT]

FORK is the built Aeneas fork, as for check-aeneas.sh. The tool generates the
control programs of the working tree and, for each one that differs from its
digest in control.sha256, the version that the proofs were written for. It
works out where each block and local went, rewrites the numbers in the proofs
in place and updates the digests.

It exits with 1, and leaves the digests alone, while any number needs a
decision. Those are listed with the old and new code. Edit the declaration
that each one is in, then run the tool again: it does not renumber a file
twice. Lean still has to accept the result (check-aeneas.sh FORK --control).

--patch updates the proofs of the patch manifests instead
(LinkMutation*, LinkValidation*, LinkBuilder*). Their programs have no
recorded digests, so the old version is taken from the last commit that
changed those proofs, or from --since.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import renumber_control as rc

ROOT = Path(__file__).resolve().parent.parent
CONTROL = 'verification/aeneas/control'
DIGESTS = f'{CONTROL}/control.sha256'
CACHE = ROOT / 'target/control-programs'
PATCH = {'patch-commit.manifest': ['bald-output-patch', 'bald-output-io', 'bald-fast-relink'],
         'patch-validation.manifest': ['bald-output-patch-validate', 'bald-input-cache-patch']}
# Commits to try, before the one that recorded a digest, for the code it describes.
TRIES = 8


def git(*args, check=True):
    return subprocess.run(['git', '-C', ROOT, *args], check=check, capture_output=True, text=True).stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module(package):
    return 'Control_' + package.replace('-', '_')


def generate(fork, tree, out, packages=(), patch=False):
    """Write the control programs of a source tree to a directory."""
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    calls = ['control_programs "$tree" "$@"']
    if patch:
        calls = [f'patch_programs "$tree" {m} {" ".join(p)}' for m, p in PATCH.items()]
    script = 'source "$1/scripts/aeneas-control.sh"; fork=$2 tree=$3; shift 3; export LC_ALL=C; control_environment\n' \
        'out=$PWD aeneas=$fork/bin/aeneas charon=$fork/charon/bin/charon\n' + '\n'.join(calls)
    env = os.environ | {'CARGO_TARGET_DIR': str(ROOT / 'target/aeneas-control'), 'CHARON_TOOLCHAIN_IS_IN_PATH': '1'}
    log = out / 'log'
    with log.open('w') as f:
        done = subprocess.run(['bash', '-euo', 'pipefail', '-c', script, 'generate', ROOT, fork, tree, *packages],
                              cwd=out, env=env, stdout=f, stderr=subprocess.STDOUT)
    if done.returncode:
        lines = [re.sub(r'\x1b\[\d+m', '', x) for x in log.read_text().splitlines()]
        wrong = [x for x in lines if re.search(r'\berror\b', x, re.I)]
        return '\n'.join((wrong or lines)[-25:]) + f'\nThe programs could not be generated. The full log is {log}'
    for f in out.glob('*.ullbc'):
        f.unlink()
    return None


def at_commit(fork, commit, out, packages=(), patch=False):
    with tempfile.TemporaryDirectory(prefix='control-') as d:
        tree = Path(d) / 'tree'
        git('worktree', 'add', '--detach', str(tree), commit)
        try:
            return generate(fork, tree, out, packages, patch)
        finally:
            git('worktree', 'remove', '--force', str(tree))


def closure(package):
    """The directories of a package and the workspace packages it needs."""
    meta = json.loads(subprocess.run(['cargo', 'metadata', '--format-version=1', '--no-deps', '--offline'], cwd=ROOT,
                                     check=True, capture_output=True, text=True).stdout)
    known = {p['name']: p for p in meta['packages']}
    seen, todo = set(), [package]
    while todo:
        p = todo.pop()
        if p in known and p not in seen:
            seen.add(p)
            todo += [d['name'] for d in known[p]['dependencies'] if d['kind'] != 'dev']
    return [os.path.relpath(Path(known[p]['manifest_path']).parent, ROOT) for p in sorted(seen)]


def candidates(package, wanted):
    """Commits that may contain the code a digest describes, likeliest first."""
    recorded = [c for c in git('log', '--format=%H', f'-S{wanted}', '--', DIGESTS).split() if wanted in git('show', f'{c}:{DIGESTS}')]
    yield from recorded
    # Someone can record a digest and land it on top of code that moved on.
    for c in recorded:
        for d in git('log', f'-{TRIES}', '--format=%H', c, '--', *closure(package)).split():
            yield d + '^'


def baselines(fork, stale):
    """The generated file for each recorded digest, checked against it."""
    found, tried, failed = {}, {}, {}
    CACHE.mkdir(parents=True, exist_ok=True)
    kept = lambda p: CACHE / f'{stale[p]}.lean'

    def collect():
        for p in stale:
            if p not in found and kept(p).exists() and digest(kept(p)) == stale[p]:
                found[p] = kept(p)
    collect()
    for package, wanted in stale.items():
        for c in candidates(package, wanted):
            if package in found:
                break
            commit = git('rev-parse', '--verify', '-q', f'{c}^{{commit}}', check=False).strip()
            if not commit or package in tried.setdefault(commit, set()):
                continue
            names = ''.join(git('show', f'{commit}:{f}') for f in git('ls-tree', '--name-only', commit, f'{CONTROL}/').split() if f.endswith('.txt'))
            here = [p for p in stale if p not in found and p not in tried[commit] and re.search(rf'^{p.removeprefix("bald-")} ', names, re.M)]
            if package not in here:
                continue
            tried[commit].update(here)
            print(f'Generating {len(here)} old program(s) at {commit[:9]}', flush=True)
            out = CACHE / 'old'
            error = at_commit(fork, commit, out, here)
            if error:
                failed[package] = error
            for p in here:
                f = out / f'{module(p)}.lean'
                if f.exists():
                    shutil.copy(f, CACHE / f'{digest(f)}.lean')
            collect()
        if package not in found:
            print(f'No commit tried generates the recorded digest of {package} ({wanted[:12]}).\n'
                  'The Aeneas pin may have changed its output, or the history may be shallow\n'
                  '(git fetch --deepen=500). Compare this program by hand.', file=sys.stderr)
            if package in failed:
                print(failed[package], file=sys.stderr)
            sys.exit(2)
    return found


def sources():
    """The proof files by module name."""
    out = {}
    for d in ('verification', 'verification/aeneas', CONTROL):
        for p in sorted((ROOT / d).glob('*.lean')):
            out.setdefault(p.stem, p)
    return out


def imports(path):
    return re.findall(r'^import (\S+)', path.read_text(), re.M)


def relevant(paths, changed):
    """Files that reach a changed module, and what they import."""
    direct = {n: set(imports(p)) for n, p in paths.items()}
    reach = set(changed)
    while True:
        more = {n for n, i in direct.items() if n not in reach and i & reach}
        if not more:
            break
        reach |= more
    todo, out = [n for n in reach if n in paths], set()
    while todo:
        n = todo.pop()
        if n not in out:
            out.add(n)
            todo += [i for i in direct[n] if i in paths]
    return out


def units_with(text, name, other):
    """For each declaration that renumbering changed: is this the version in a text?"""
    return [(a.text, b.text) for a, b in zip(rc.File(name, text).units, rc.File(name, other).units) if a.text != b.text]


def renumber(paths, programs):
    """Rewrite the proofs. Returns the items that are still open, and the rest."""
    names = relevant(paths, {k for k, v in programs.items() if any(p.changed for p in v.values())})
    tree = {n: paths[n].read_text() for n in names}
    proofs, base, finished = rc.Proofs(tree, programs), dict(tree), set()
    history = lambda n: ['HEAD'] + git('log', '-6', '--format=%H', '--', str(paths[n].relative_to(ROOT))).split()
    show = lambda c, n: git('show', f'{c}:{paths[n].relative_to(ROOT)}', check=False)
    for f in proofs.affected():
        old, new = rc.Rewrite(proofs, f).follows()
        if new > old:
            finished.add(f.name)
        elif old == new and tree[f.name] != show('HEAD', f.name) != '':
            # Nothing cited tells the versions apart. Did this tool write the file?
            head = show('HEAD', f.name)
            text = rc.Proofs(tree | {f.name: head}, programs).run()[0].get(f.name, head)
            moved = units_with(head, f.name, text)
            if sum(b in tree[f.name] for _, b in moved) > sum(a in tree[f.name] for a, _ in moved):
                finished.add(f.name)
    for n in finished:
        # The version before renumbering tells which numbers needed a decision.
        for c in history(n):
            text = show(c, n)
            if text and text != tree[n]:
                trial = rc.Proofs(tree | {n: text}, programs)
                old, new = rc.Rewrite(trial, trial.files[n]).follows()
                if old >= new:
                    base[n] = text
                    break
    proofs = rc.Proofs(base, programs)
    out, items = proofs.run()
    opened, rest, ready = [], [], {}
    for i in items:
        if i.file in finished:
            if base[i.file] == tree[i.file]:
                continue
            units = proofs.files[i.file].units
            if i.file not in ready:
                ready[i.file] = rc.File(i.file, out[i.file]).units
            # Editing the declaration settles what was asked about it.
            if ready[i.file][units.index(i.unit)].text not in tree[i.file]:
                continue
        (opened if i.urgent else rest).append(i)
    count = 0
    for n, text in out.items():
        if n not in finished and text != tree[n]:
            paths[n].write_text(text)
            count += sum(a != b for a, b in zip(tree[n].split('\n'), text.split('\n')))
            print(f'Renumbered {paths[n].relative_to(ROOT)}')
    print(f'{count} line(s) renumbered' + (f', {len(finished)} file(s) already done' if finished else ''))
    return opened, rest


def report(items, paths, programs, shown):
    lines = {}
    for i in items:
        lines.setdefault((i.file, i.line), []).append(i)
    for (file, line), here in lines.items():
        print(f'\n{paths[file].relative_to(ROOT)}:{line}: ' + '; '.join(
            dict.fromkeys(i.text + (f' ({", ".join(k[1] for k in i.functions)})' if i.functions else '') for i in here)))
        for i, k in [(i, k) for i in here if i.block is not None for k in i.functions]:
            q = programs[k[0]][k[1]] if k[0] else None
            if q is None or i.block >= len(q.old.rows) or (k, i.block) in shown:
                continue
            shown.add((k, i.block))
            new = q.block(i.block)
            print(f'  {k[1]} before, block {i.block}:\n    ' + q.old.text(i.block).strip().replace('\n', '\n    '))
            print(f'  {k[1]} after, ' + (f'block {new}:\n    ' + q.new.text(new).strip().replace('\n', '\n    ') if new is not None else 'gone'))


def summary(programs):
    """The blocks that only one version has."""
    for m, functions in sorted(programs.items()):
        for name, q in sorted(functions.items()):
            if q.changed:
                kept = set(q.blocks.values()) | set(q.edited.values())
                solid = lambda f: [n for n, r in enumerate(f.rows) if r != 'none']
                gone = [n for n in solid(q.old) if q.block(n) is None]
                more = [n for n in solid(q.new) if n not in kept]
                some = lambda x: ', '.join(map(str, x[:12])) + (', ...' if len(x) > 12 else '') or 'none'
                print(f'{m} {name}: removed blocks {some(gone)}; added {some(more)}; altered {some([q.block(n) for n in sorted(q.edited)])}')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('fork', type=lambda p: Path(p).resolve())
    parser.add_argument('--patch', action='store_true')
    parser.add_argument('--since', metavar='COMMIT')
    args = parser.parse_args()
    if args.since and not args.patch:
        parser.error('--since needs --patch: the digests identify the other programs')
    head = subprocess.run(['git', '-C', args.fork, 'rev-parse', 'HEAD'], check=True, capture_output=True, text=True).stdout.strip()
    if f'pin={head}\n' not in (ROOT / 'scripts/check-aeneas.sh').read_text():
        sys.exit(f'{args.fork} is not at the commit that check-aeneas.sh pins')
    paths = sources()
    new = CACHE / 'new'
    print('Generating the programs of the working tree', flush=True)
    error = generate(args.fork, ROOT, new, patch=args.patch)
    if error:
        sys.exit(error)
    files = {p.stem: p for p in sorted(new.glob('Control_*.lean'))}
    if args.patch:
        users = [p for p in paths.values() if set(imports(p)) & files.keys() and p.stem.startswith('Link')]
        since = args.since or git('log', '-1', '--format=%H', '--', *(str(p.relative_to(ROOT)) for p in users)).strip()
        print(f'Comparing with {since[:9]}' + ('' if args.since else ', the last commit to change these proofs. Give --since if they were already failing there'), flush=True)
        error = at_commit(args.fork, since, CACHE / 'old', patch=True)
        if error:
            sys.exit(error)
        old = {n: CACHE / 'old' / f'{n}.lean' for n in files}
    else:
        recorded = {n.removesuffix('.lean'): h for h, n in (x.split() for x in (ROOT / DIGESTS).read_text().splitlines())}
        package = lambda n: n.removeprefix('Control_').replace('_', '-')
        stale = {package(n): recorded[n] for n, p in files.items() if n in recorded and digest(p) != recorded[n]}
        print(f'{len(stale)} of {len(files)} programs changed')
        for word, names in ('no longer generated', recorded.keys() - files.keys()), ('new', files.keys() - recorded.keys()):
            for n in sorted(names):
                print(f'{n} is {word}. Write or remove its proofs by hand')
        if not stale and recorded.keys() == files.keys():
            print('The digests are up to date')
            return
        old = {module(p): f for p, f in baselines(args.fork, stale).items()}
    programs, lost = {}, []
    for n, p in files.items():
        now = rc.load(p)
        programs[n], gone = rc.compare(rc.load(old[n]), now) if n in old and old[n].exists() else ({k: rc.Same(v) for k, v in now.items()}, [])
        lost += [f'{n} no longer has {k}' for k in gone]
    summary(programs)
    print(*lost, sep='\n', end='\n' if lost else '')
    opened, rest = renumber(paths, programs)
    shown = set()
    if rest:
        print('\nWorth reading. Lean decides whether these still hold:')
        report(rest, paths, programs, shown)
    if opened:
        print('\nTHESE NEED A DECISION:')
        report(opened, paths, programs, shown)
        print(f'\n{len({(i.file, i.line) for i in opened})} line(s) open. Edit the declaration that each one is in so that it follows the new code, then run this again.\n'
              'If a number is already right, name its function in the same expression.' + ('' if args.patch else '\nThe digests were not updated.')
              + f'\nThe generated programs are in {CACHE.relative_to(ROOT)}.')
        sys.exit(1)
    if not args.patch:
        (ROOT / DIGESTS).write_text(''.join(f'{digest(p)}  {p.name}\n' for p in files.values()))
        print(f'Updated {DIGESTS}')
    print(f'Now run scripts/check-aeneas.sh {args.fork} --{"reference" if args.patch else "control"}')


if __name__ == '__main__':
    main()
