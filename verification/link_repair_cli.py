"""Check both Lean writers from the same command, advancing one previous file."""
from pathlib import Path
import re
import subprocess

from link_reference_tools import check_link, require, run


class History:
    def __init__(self, ref, link=None, *, options=()):
        self.ref = ref
        self.options = options
        # The command that writes files, if `ref` only checks them.
        self.link = link or (ref,)
        self.prior = Path("previous")
        self.prior.write_bytes(b"arbitrary old file" * 2048)
        self.fresh = Path("new")
        self.changes = []
        self.nulls = 0

    def edit(self, args, *, same=False, execute=False, stores=None):
        args = [*self.options, *args]
        old = self.prior.read_bytes()
        repaired = Path("repaired")
        run(*self.link, "-o", self.fresh, *args)
        report = run(*self.link, "--repair", self.prior, "-o", repaired, *args)
        require(self.prior.read_bytes() == old, "repair overwrote old publication")
        require(repaired.read_bytes() == self.fresh.read_bytes(), f"stale repair for {args}")
        check_link(self.ref, repaired, *args)
        m = re.fullmatch(r"Repaired (\d+) -> (\d+) bytes with (\d+) stores\.\n", report)
        size = self.fresh.stat().st_size
        require(m and tuple(map(int, m.groups()[:2])) == (len(old), size), report)
        require((int(m[3]) == 0) == same, (args, report))
        if stores is not None:
            require(int(m[3]) == stores, (args, report, stores))
        if execute:
            run("./repaired")
        self.changes.append(size - len(old))
        self.nulls += same
        repaired.replace(self.prior)
        self.fresh.unlink()
        return self.prior

    def reject(self, args, reason):
        args = [*self.options, *args]
        before = self.prior.read_bytes()
        results = []
        for option in ([], ["--repair", self.prior]):
            p = subprocess.run([*self.link, *option, "-o", self.fresh, *args],
                               text=True, capture_output=True, timeout=60)
            require(p.returncode > 0 and reason in p.stderr, (p.stderr, args))
            require(not self.fresh.exists() and self.prior.read_bytes() == before,
                    "published on failure")
            results.append(p.stderr)
        require(results[0] == results[1], "different repair diagnostic")

    def report(self, kind):
        require(min(self.changes) < 0 < max(self.changes), "expected growing and shrinking images")
        print(f"Repaired {len(self.changes)} {kind}, {self.nulls} with zero stores.")
