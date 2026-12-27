"""Dedicated MIR control entry for DriverMergeErrorExtract. Run with pinned Lean on PATH.

Like bind_orphans.py, this lowering is trusted. Read normal edges only. Track
ownership of the two input fields through collect, Rest and definition_errors.
Reject unaccounted uses, including extra mutable borrows. The callees between
merge and sort may run loops: overapproximate the trace of their Vec writes
by arbitrary finite sequences of the operations found, with arbitrary payloads.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import check, emit_mir

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "verification/aeneas"
ENTRY = "DriverMergeErrorExtract"
PACKAGES = ("resolve-run", "resolve-assign", "resolve-defsym", "resolve-symver",
            "resolve-tls", "args-diagnostics")
VEC = "std::vec::Vec<bald_args_diagnostics::ResolveError>"


class Body:
    def __init__(self, mir, name):
        found = re.findall(r"^fn ((?:[^\n(]*::)?" + re.escape(name) + r"\([^\n]*)\n(.*?)^}", mir, re.M | re.S)
        check(len(found) == 1, name)
        self.head, body = found[0]
        self.blocks = {int(n): [s.strip().removesuffix(";") for s in lines.splitlines()]
                       for n, lines in re.findall(r"^    bb(\d+): \{\n(.*?)\n    \}", body, re.M | re.S)}
        check(len(self.blocks) == len(re.findall(r"^    bb\d+: ", body, re.M)), "unparsed block")
        self.lines = {(n, i): s.split(" -> [return:")[0]
                      for n, block in self.blocks.items() for i, s in enumerate(block)}
        self.used = set()
        self.order = []
        self.forbidden = set()
        self.names = {}

    def read(self, pattern, ordered=True):
        # Bind local numbers at definitions, require the same operands at uses.
        def local(m):
            key = m[1]
            return re.escape(self.names[key]) if key in self.names else rf"(?P<{key}>_\d+)"
        regex = re.sub(r"@(\w+)", local, pattern.replace("VEC", VEC))
        hits = [(k, m) for k, s in self.lines.items() if (m := re.fullmatch(regex, s))]
        check(len(hits) == 1, (self.head[:60], pattern, len(hits)))
        k, m = hits[0]
        self.used.add(k)
        if ordered:
            self.order.append(k)
        self.names.update(m.groupdict())
        return m

    def seal(self, names, fields=None):
        # A disjoint field of an aggregate is irrelevant. A use of the
        # whole aggregate (including passing it to a new function) is not.
        for key in names.split():
            reg = self.names.get(key, key)
            check(re.fullmatch(r"_\d+", reg), key)
            for k, s in self.lines.items():
                if k in self.used:
                    continue
                if fields and key in fields:
                    s = re.sub(rf"\(\*{reg}\)\.(?!{fields[key]}:)\d+:", "", s)
                    s = re.sub(rf"\b{reg}\.(?!{fields[key]}:)\d+:", "", s)
                check(not re.search(rf"\b{reg}\b", s), (key, s))

    def paths(self, choices=None, start=0):
        # Check every path, including both sides of SMALL_GLOBALS. For the
        # refusal path choose nonempty at both tests and false at noinhibit.
        choices = choices or {}
        todo = [(start, 0)]
        seen = set()
        returned = False
        while todo:
            n, i = todo.pop()
            if (n, i) in seen:
                continue
            seen.add((n, i))
            block = self.blocks[n]
            for j in range(len(block)):
                check((n, j) not in self.forbidden, ("unexpected on refusal path", block[j]))
                if (n, j) in self.order:
                    check(i < len(self.order) and self.order[i] == (n, j), ("order", block[j]))
                    i += 1
            end = block[-1]
            if end == "return":
                check(i == len(self.order), ("skipped", self.lines[self.order[i]]) if i < len(self.order) else i)
                returned = True
                continue
            if n in choices:
                edges = [choices[n]]
            elif end.startswith("switchInt"):
                edges = re.findall(r": bb(\d+)", end)
            else:
                edges = re.findall(r"(?:return: |goto -> |success: )bb(\d+)", end)
            check(edges, end)
            todo.extend((int(edge), i) for edge in edges)
        check(returned, "no normal return")


def merge(mir):
    b = Body(mir, "merge_mid")
    b.read(r"@shards = move \(_1\.2: std::vec::Vec<bald_resolve_shard_state::ShardOut<'_>>\)")
    b.read(r"@globalErrors = move \(_1\.4: VEC\)")
    b.read(r"@shared = &@shards")
    b.read(r"@slice = <Vec<ShardOut<'_>> as Deref>::deref\(copy @shared\)")
    b.read(r"_\d+ = ShardLists::gather\(copy @slice\)")
    # Normalize moves and the exclusive borrow to the two projected inputs.
    values = {b.names["shards"]: "shards", b.names["globalErrors"]: "globalErrors"}
    iterator = r"@it = <Vec<ShardOut<'_>> as IntoIterator>::into_iter\(move @src\)"
    capture = r"@closure = (?P<site>\{closure@[^}]+\}) \{ errors: move @borrow \}"
    b.read(iterator, False)
    b.read(capture, False)
    src = b.read(r"@src = move (?P<source>_\d+)")
    check(src["source"] == b.names["shards"], "iterator source")
    b.read(iterator)
    dst = b.read(r"@borrow = &mut (?P<target>_\d+)")
    check(dst["target"] == b.names["globalErrors"], "closure accumulator")
    b.read(capture)
    b.read(r"@mapped = <std::vec::IntoIter<ShardOut<'_>> as Iterator>::map::<[^()]+, @site>\(move @it, move @closure\)")
    b.read(r"_\d+ = <Map<std::vec::IntoIter<ShardOut<'_>>, @site> as Iterator>::collect::<Vec<[^()]+>>\(move @mapped\)")
    b.read(r"@out = move @globalErrors")
    b.read(r"_0 = MergedResolution::<'_> \{ [^{}]+, errors: move @out, [^{}]+ \}")
    b.seal("_0 _1 shards globalErrors shared slice src it borrow closure mapped out", {"_1": "(2|4)"})
    b.paths()
    c = Body(mir, "merge_mid::{closure#0}")
    check(b.names["site"] in c.head, "wrong map closure")
    c.read(r"@dst = no_retag copy \(\(\*_1\)\.0: &mut VEC\)")
    c.read(r"@payload = move \(_2\.1: VEC\)")
    call = c.read(r"_\d+ = <Vec<ResolveError> as Extend<ResolveError>>::(?P<op>\w+)::<Vec<ResolveError>>"
                  r"\(copy (?P<receiver>_\d+), move (?P<arg>_\d+)\)")
    operands = {c.names["dst"]: "acc", c.names["payload"]: "payload"}
    check(call["receiver"] == c.names["dst"] and call["arg"] == c.names["payload"], "extend operands")
    check(call["op"] == "extend", "unrecognized closure effect")
    step = f'{operands[call["receiver"]]} ++ {operands[call["arg"]]}'
    c.seal("_1 _2 dst payload", {"_2": "1"})
    c.paths()
    return f"""def merge_mid (globalErrors : List E) (shards : List (List E)) : List E :=
  {values[src["source"]]}.foldl (fun acc payload => {step}) {values[dst["target"]]}
"""


def writes(files, arena):
    """Follow the exclusive borrows. Only the leaves may write the Vec."""
    run = files["resolve-run"]
    name, = re.findall(r"^fn (resolve_finish::\{closure#\d+\})\(_1: " + re.escape(arena), run, re.M)
    b = Body(run, name)
    b.read(r"@rest = no_retag copy \(_1\.5: &mut steps::Rest<'_, '_>\)")
    b.read(r"_\d+ = settle::<'_, Rest<'_, '_>>\([^()]+, copy @rest\)")
    b.seal("_1 rest", {"_1": "5"})

    assign = files["resolve-assign"]
    b = Body(assign, "settle")
    b.read(r"_\d+ = take_bounds::<'_, O>\([^()]+, copy _7\)")
    for method in ("before_numbers", "before_forced", "after_forced", "bind", "alias"):
        b.read(r"_\d+ = <O as Others<'_>>::" + method + r"\(copy _7, [^()]+\)")
    b.seal("_7")
    b = Body(assign, "take_bounds")
    b.read(r"_\d+ = <O as Others<'_>>::target_bounds\(copy _5, [^()]+\)")
    b.seal("_5")
    for method in ("target_bounds", "before_numbers", "after_forced"):
        Body(run, method).seal("_1", {"_1": "10"})
    for method, callee in [("bind", "fold_versions"), ("alias", "resolve_defsym_aliases"),
                           ("before_forced", "Installer::<'_, '_>::before_forced")]:
        b = Body(run, method)
        tracked = "_1 ref"
        if method == "before_forced":
            b.read(r"@borrow = &mut \(\(\*_1\)\.10: VEC\)")
            b.read(r"@pair = \(move @borrow, move _\d+\)")
            b.read(r"@ref = move \(@pair\.0: &mut VEC\)")
            tracked += " borrow pair"
        else:
            b.read(r"@ref = &mut \(\(\*_1\)\.10: VEC\)")
        b.read(r"_\d+ = " + callee + r"\([^()]+, copy @ref" + (r", copy _\d+" if method == "before_forced" else "") + r"\)")
        b.seal(tracked, {"_1": "10", "pair": "0"})

    defs = files["resolve-defsym"]
    b = Body(defs, "resolve_defsym_aliases")
    b.read(r"@env = (?P<site>\{closure@[^}]+\}) \{ [^{}]+, errors: copy _7 \}")
    b.read(r"_\d+ = LinkStorage::with_arena::<'_, \(\), @site>\(copy _1, move @env\)")
    b.seal("_7 env")
    alias = Body(defs, "resolve_defsym_aliases::{closure#0}")
    check(b.names["site"] in alias.head, "alias closure")
    alias.read(r"@ref = no_retag copy \(_1\.11: &mut VEC\)")
    alias.seal("_1", {"_1": "11"})

    def uses(body, reg, *calls):
        actual = []
        for k, line in body.lines.items():
            if not re.search(rf"\b{reg}\b", line) or k in body.used:
                continue
            hit = re.fullmatch(r"_\d+ = ([^()]+)\(([^()]+)\)", line)
            check(hit, line)
            fn, args = hit.groups()
            index = {"Vec::<ResolveError>::push": 0, "report_duplicate": 1,
                     "Aliases::merge_definition": 6, "version_nodes": 6}.get(fn)
            check(index is not None and args.split(", ")[index] == f"copy {reg}"
                  and len(re.findall(rf"\b{reg}\b", line)) == 1, line)
            actual.append(fn)
        check(sorted(actual) == sorted(calls), (actual, calls))
        return actual

    sym = files["resolve-symver"]
    report = "report_duplicate"
    uses(Body(defs, "before_forced"), "_6", "version_nodes", report)
    uses(Body(defs, "version_nodes"), "_7", report)
    uses(Body(sym, "fold_versions"), "_5", *(["Aliases::merge_definition"] * 4 + [report] * 2))
    uses(Body(sym, "merge_definition"), "_7", report)
    push = "Vec::<ResolveError>::push"
    ops = uses(alias, alias.names["ref"], push)
    ops += uses(Body(files["args-diagnostics"], report), "_2", push)
    ops += uses(Body(run, "check"), "_6", push)
    ops += uses(Body(files["resolve-tls"], "diagnose_tls_mismatches"), "_7", push, push)
    op, = set(ops)
    return {push: "fun acc e => acc ++ [e]"}[op]


def finish(files):
    b = Body(files["resolve-run"], "resolve_finish")
    b.read(r"@options = copy \(_4\.0: &ResolveOptions<'_>\)", False)
    b.read(r"@keep = copy \(\(\*@options\)\.11: bool\)", False)
    b.read(r"@symbols = copy \(\(\*@options\)\.17: bald_args_elf::SymbolPolicy\)", False)
    for key in ("options", "symbols", "keep"):
        reg = b.names[key]
        check(sum(s.startswith(reg + " = ") for s in b.lines.values()) == 1, key)
        check(not any(re.search(rf"&mut {reg}\b", s) or "&mut (" + reg + "." in s for s in b.lines.values()), key)
    symbol = b.names["symbols"]
    check(not any(s.startswith(f"({symbol}.4: bool) = ") for s in b.lines.values()), "ld_lld store")
    # Start at the move into merge_mid, after the fallible preflight.
    b.read(r"@mid = move _3")
    b.read(r"@merged = merge_mid\(move @mid, copy _\d+\)")
    b.read(r"@errors = move \(@merged\.4: VEC\)")
    b.read(r"@init = move @errors")
    b.read(r"@rest = Rest::<'_, '_> \{ [^{}]+, errors: move @init, [^{}]+ \}")
    b.read(r"@borrow = &mut @rest")
    b.read(r"@env = (?P<site>\{closure@[^}]+\}) \{ [^{}]+, rest: move @borrow \}")
    b.read(r"_\d+ = LinkStorage::with_arena::<'_, \(\), @site>\(copy _\d+, move @env\)")
    step = writes(files, b.names["site"])
    b.read(r"@vec = move \(@rest\.10: VEC\)")
    b.seal("mid merged errors init rest borrow env", {"merged": "4", "rest": "10"})

    # Every other mutable borrow before is_empty goes to one of these
    # push-only callees. The retain borrow must be off the strict path.
    for key, call in [("orphans", "check"), ("tls", "diagnose_tls_mismatches")]:
        b.read(r"_\d+ = " + call + r"\([^()]+, copy @" + key + (r", copy _\d+" if key == "orphans" else "") + r"\)", False)
        b.read("@" + key + " = &mut @vec", False)
    allowed = b.used.copy()
    b.read(r"_\d+ = Vec::<ResolveError>::retain::<[^()]+>\(move @retain, move _\d+\)", False)
    b.read(r"@retain = &mut @vec", False)
    success = b.read(r"_0 = Result::<Resolution<'_>, anyhow::Error>::Ok\(move _\d+\)", False)
    drop = b.read(r"drop\(@vec\)", False)
    b.read(r"_0 = <Result<[^()]+>::from_residual\(copy _\d+\)", False)
    b.forbidden = b.used - allowed
    tests = [k for k, s in b.lines.items() if s.endswith(" = &" + b.names["vec"])]
    check(len(tests) == 2, "empty tests")
    choices = {}
    empty_paths = []

    def branch(cond):
        match = b.read(r"switchInt\(" + cond + r"\) -> \[0: bb(\d+), otherwise: bb(\d+)\]")
        block = b.order[-1][0]
        choices[block] = match[1]
        if cond.endswith("Empty"):
            empty_paths.append((b.order.copy(), {**choices, block: match[2]}))

    def nonempty(k, key):
        b.names[key] = b.lines[k].split()[0]
        b.read("@" + key + " = &@vec")
        b.read("@" + key + r"Empty = Vec::<ResolveError>::is_empty\(move @" + key + r"\)")
        branch("move @" + key + "Empty")

    nonempty(tests[0], "first")
    b.read(r"@slice = <Vec<ResolveError> as DerefMut>::deref_mut\(move @sortRef\)", False)
    b.read(r"@sortRef = &mut @vec")
    b.read(r"@slice = <Vec<ResolveError> as DerefMut>::deref_mut\(move @sortRef\)")
    b.read(r"_\d+ = slice::<impl \[ResolveError\]>::sort\(copy @slice\)")
    branch("copy @keep")
    nonempty(tests[1], "last")
    b.read(r"@payload = move @vec")
    b.read(r"@message = Diagnostics::definition_errors\(copy _2, move @payload, move @lld\)", False)
    b.read(r"@lld = copy \(@symbols\.4: bool\)")
    b.read(r"@message = Diagnostics::definition_errors\(copy _2, move @payload, move @lld\)")
    b.read(r"@err = resolution::<String>\(move @message\)")
    b.read(r"_0 = Result::<Resolution<'_>, anyhow::Error>::Err\(move @err\)")
    b.seal("_0 vec orphans tls retain first firstEmpty sortRef slice last lastEmpty payload lld message err")
    b.paths(choices, b.order[0][0])
    # Each empty edge reaches Ok. Require it and the drop in order,
    # forbidding all operations of the skipped suffix on these paths.
    normal = b.order
    forbidden = b.forbidden
    ok = [next(k for k, s in b.lines.items() if s == m.group()) for m in (success, drop)]
    for prefix, edges in empty_paths:
        b.order = prefix + ok
        b.forbidden = (forbidden | set(normal)) - set(b.order)
        b.paths(edges, b.order[0][0])
    return f"""
def resolve_finish (sort : Permute E) (globalErrors : List E) (shards : List (List E))
    (later : List E) : Option (Bool × List E) :=
  let errors := merge_mid globalErrors shards
  let errors := later.foldl ({step}) errors
  if errors.isEmpty then none else
    let sorted := (sort errors).val
    if sorted.isEmpty then none else some (false, sorted)
"""


def layouts():
    # rustc prints projected fields by declaration index.
    for crate, file, record, fields in [
        ("resolve-shards", "lib", "ResolveMid", {2: "shard_out", 4: "errors"}),
        ("resolve-shard-state", "lib", "ShardOut", {1: "errors"}),
        ("resolve-shard-state", "lib", "MergedResolution", {4: "errors"}),
        ("resolve-run", "steps", "Rest", {10: "errors"}),
        ("resolve-run", "lib", "ResolveInputs", {0: "options"}),
        ("resolve-run", "lib", "ResolveOptions", {11: "noinhibit_exec", 17: "symbols"}),
        ("args-elf", "lib", "SymbolPolicy", {4: "ld_lld"}),
    ]:
        source = (ROOT / f"crates/bald-{crate}/src/{file}.rs").read_text()
        body, = re.findall(r"^pub(?:\(crate\))? struct " + record + r"\b[^\n]*\{\n(.*?)^}", source, re.M | re.S)
        names = re.findall(r"^    pub (\w+):", body, re.M)
        check(all(names[i] == name for i, name in fields.items()), record)


def lower(files):
    return merge(files["resolve-run"]) + finish(files)


def controls(files, expected):
    # Mutate the extracted MIR, never the working tree.
    run = "resolve-run"
    body = Body(files[run], "resolve_finish")
    keep = body.read(r"@keep = copy \(\(\*_\d+\)\.11: bool\)").group("keep")
    policy = body.read(r"@policy = copy \(\(\*_\d+\)\.17: bald_args_elf::SymbolPolicy\)").group("policy")
    vec = body.read(r"@vec = move \(_\d+\.10: VEC\)").group()
    sink = body.read(r"@msg = Diagnostics::definition_errors\(copy _2, move @payload, move @lld\)")
    success = body.read(r"_0 = Result::<Resolution<'_>, anyhow::Error>::Ok\(move _\d+\)").group()
    refusal = body.read(r"_0 = Result::<Resolution<'_>, anyhow::Error>::Err\(move _\d+\)").group()

    def flipped(test):
        stmt = body.blocks[test][-1]
        zero, other = re.findall(r": (bb\d+)", stmt)
        return run, stmt, stmt.replace(": " + zero + ", otherwise: " + other, ": " + other + ", otherwise: " + zero)

    keep_test, = [k[0] for k, s in body.lines.items() if s.startswith(f"switchInt(copy {keep})")]
    guards = [k[0] for k, s in body.lines.items() if "Vec::<ResolveError>::is_empty" in s]
    last = int(re.search(r"return: bb(\d+)", body.blocks[guards[-1]][-1])[1])
    cases = [
        (run, "(_1.4: " + VEC, "(_1.3: " + VEC),
        (run, "(_2.1: " + VEC, "(_2.2: " + VEC),
        (run, ">>::extend::<Vec<ResolveError>>", ">>::discard::<Vec<ResolveError>>"),
        (run, "as Iterator>::collect::<Vec<hashbrown::table::HashTable", "as Iterator>::next::<Vec<hashbrown::table::HashTable"),
        (run, vec, vec + ";\n        _999 = &mut " + body.names["vec"]),
        (run, vec, vec + ";\n        " + body.names["vec"] + " = Vec::<ResolveError>::new()"),
        ("resolve-tls", "Vec::<ResolveError>::push(", "Vec::<ResolveError>::clear("),
        flipped(keep_test),
        flipped(last),
        (run, success, success.replace("::Ok", "::Err")),
        (run, sink.group(), sink.group().replace(sink["payload"], "_999")),
        (run, vec, vec + f";\n        ({policy}.4: bool) = const true"),
        (run, refusal, refusal.replace("::Err", "::Ok")),
    ]
    for crate, before, after in cases:
        check(before in files[crate] and before != after, before)
        try:
            altered = lower({**files, crate: files[crate].replace(before, after, 1)})
        except ValueError:
            continue
        check(altered != expected, f"missed mutation: {before}")
    print(f"rejected {len(cases)} MIR mutations", flush=True)


def run(tmp, checks):
    print(f"{ENTRY} debug assertions and overflow checks {checks}", flush=True)
    os.environ.update(CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=checks, CARGO_PROFILE_DEV_OVERFLOW_CHECKS=checks)
    files = {}
    for package in PACKAGES:
        path = tmp / f"{package}.mir"
        emit_mir("bald-" + package, path)
        files[package] = path.read_text()
    source = (PROOFS / f"{ENTRY}.lean").read_text()
    before, marked = source.split("-- BEGIN MIR\n")
    expected, after = marked.split("-- END MIR")
    generated = lower(files)
    check(generated == expected, "review changed merge or refusal projection")
    controls(files, expected)
    (tmp / f"{ENTRY}.lean").write_text(before + generated + after)
    for module in (ENTRY, ENTRY + "Finish", ENTRY + "Controls"):
        if module != ENTRY:
            (tmp / f"{module}.lean").write_text((PROOFS / f"{module}.lean").read_text())
        subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean"],
                       cwd=tmp, env=dict(os.environ, LEAN_PATH=str(tmp)), check=True)


if __name__ == "__main__":
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], cwd=ROOT, check=True)
    layouts()
    os.environ.pop("BALD_MIR_DIR", None)  # Never reuse a dump across modes.
    for flag in ("true", "false"):
        with tempfile.TemporaryDirectory() as work:
            run(Path(work), flag)
