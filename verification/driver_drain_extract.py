"""Run python3 verification/driver_drain_extract.py with pinned Lean on PATH.

Like parse_origin.py, translate a closed slice of fresh Cargo MIR. Only normal
returns are in scope. The digest covers even the instructions erased by the
projection. Review every operand and edge before updating a pin. In particular
the report loop consumes the detached Vec and never sees the shard borrow.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from proof_mir import ROOT, check, emit_mir

HERE = Path(__file__).resolve().parent
NAME = "resolve_mid_exclusions"


def function(mir, name):
    bodies = re.findall(r"^fn " + re.escape(name) + r"\(.*?^\}", mir, re.M | re.S)
    check(len(bodies) == 1, name)
    return bodies[0]


def digest(parts):
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()


def extract(shards, walk, pin):
    body = function(shards, NAME)
    rows, = re.findall(r"debug shard_out => (_\d+);", body)
    check("debug duplicate_warnings => _8;" in body and "debug error_limit => _11;" in body, "policy")
    check(re.findall(r"^ +(_8 = .*);$", body, re.M) ==
          ["_8 = copy (_6.2: std::option::Option<&bald_args_diagnostics::Diagnostics>)"], "option binding")
    blocks = {int(n): " ".join(c.split()) for n, c in
              re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S)}
    serial, parallel = [n for n, c in blocks.items() if c.startswith(rows + " = ") and
                        "collect::<Vec<ShardOut<'_>>>" in c]
    # Relative numbering starts at the serial collect. Include both collects,
    # their join, all normal blocks through return and the clashed drop.
    code = {i: blocks[serial + i] for i in [*range(56), 70]}
    # In resolve_shard, after walk_shard, only field 7 (places) is
    # borrowed before field 6 (errors) moves into the returned ShardOut.
    worker = function(shards, NAME + "::{closure#5}")
    check("debug clashes => _23;" in worker and "_32 = &mut _23;" in worker and
          re.search(r"walk_shard::.*copy _32\) ->", worker) and
          "_57 = move (_23.6: std::vec::Vec<bald_args_diagnostics::ResolveError>);" in worker and
          "_0 = ShardOut::<'_> { map: move _56, errors: move _57," in worker, "walk publication")
    closures = [function(shards, NAME + "::{closure#" + str(i) + "}") for i in (8, 9)]
    places = [function(walk, "add_places" + suffix) for suffix in
              ["", *(f"::{{closure#{i}}}" for i in range(6))]]
    field = "&mut ((*_2).1: std::vec::Vec<bald_args_diagnostics::ResolveError>)"
    check("_0 = " + field in closures[0] and "_3 = " + field in closures[1] and
          "std::mem::take::<Vec<ResolveError>>(copy _3)" in closures[1], "ShardOut.errors projections")
    for closure, site in zip(closures, [15, 26]):
        location, = re.findall(r"_1: &mut (\{closure@[^}]+\})", closure)
        check("::flat_map" in code[site] and "const ZeroSized: " + location in code[site], "flat_map")
    check("_40 = &mut ((*_26).0: std::string::String);" in places[0] and
          "String::push_str(move _40, copy _41)" in places[0], "ResolveError.message")
    for key, parts in [("slice", code.values()), ("worker", [worker]),
                       ("closures", closures), ("places", places)]:
        actual = digest(parts)
        check(actual == pin[key], f"{key} MIR drift: {actual}")
    return serial, parallel, rows, code


def translate(serial, parallel, rows, code):
    """Follow MIR successors, substituting for the live projected locals.
    Inline joins. The only cycle is next/report on the already taken errors.
    Project that loop at its exit, retaining the pre-sort collection as a trace.
    """
    def target(c):
        n, = re.findall(r"(?:return: |goto -> )bb(\d+)", c)
        return int(n) - serial

    def arms(c):
        return {label: int(n) - serial for label, n in re.findall(r"(\d+|otherwise): bb(\d+)", c)}

    check(target(code[1]) == target(code[parallel - serial + 1]) == 6, "collect join")
    check("::is_empty(" in code[7] and "Option::<&Diagnostics>::is_some(" in code[17] and
          "discriminant(_8)" in code[23], "guards")
    check(all("&mut " + rows + ";" in code[i] for i in (13, 24)), "shard borrows")
    check("::zip" in code[16] and "::collect::<Vec<ResolveError>>" in code[27], "consumers")
    check(arms(code[33])["1"] == 34 and "bald_elf_error_policy::report(" in code[36] and
          [target(code[i]) for i in [34, 36, 37]] == [36, 37, 32], "warning loop")
    # Neither the cleanup of clashed nor the remaining drops touch the result.
    check(set(arms(code[47]).values()) == {48, 70} and target(code[70]) == 48 and
          all(target(code[i]) == i + 1 for i in range(48, 55)) and code[55] == "return;", "return")
    returned, = re.findall(r"shard_out: move (_\d+),", code[47])
    check(f"{returned} = move {rows};" in code[46] and "Vec::<ResolveError>::new()" in code[46],
          "ResolveMid.shard_out move")

    def follow(i, state="rows", limit=None, trace="none"):
        c = code[i]
        if i in (8, 18, 23):
            cond = {8: "clashedEmpty", 18: "duplicate_warnings.isSome",
                    23: "duplicate_warnings.isSome"}[i]
            targets = arms(c)
            yes = follow(targets.get("1", targets["otherwise"]), state, limit, trace)
            no = follow(targets["0"], state, limit, trace)
            return f"(if {cond} then {yes} else {no})"
        if i in (19, 20):
            rhs, = re.findall(r" = (.*?);", c)
            limit = {"const 0_usize": "0", "copy _11": "error_limit"}[rhs]
        if " = add_places::" in c:
            check(limit is not None, "missing limit")
            state = f"(appendPlaces text {limit} {state})"
        if "::collect::<Vec<ResolveError>>" in c:
            taken = f"(collectTaken {state})"
            state, trace = taken + ".1", "some " + taken + ".2"
        if i == 33:
            return follow(arms(c)["0"], state, limit, trace)
        if " = ResolveMid::" in c:
            return f"(⟨{state}, []⟩, {trace})"
        return follow(target(c), state, limit, trace)

    return """import DriverDrainExtractOps
namespace DriverDrainExtract

def resolve_shard_out {K : Type} (clashes_errors : List (ResolveError K)) : ShardOut K :=
  ⟨clashes_errors⟩

def resolve_mid_exclusions {K D : Type} (duplicate_warnings : Option D)
    (clashedEmpty : Bool) (error_limit : Nat) (text : Suffix) (rows : List (ShardOut K)) :
    ResolveMid K × Option (List (ResolveError K)) :=
  """ + follow(target(code[0])) + "\n\nend DriverDrainExtract\n"


def verify(directory, catalog, source, reject=None):
    for module in catalog["modules"]:
        path = directory / f"{module}.lean"
        if module == "DriverDrainExtractMir":
            path.write_text(source)
        else:
            shutil.copyfile(HERE / "aeneas" / path.name, path)
        run = subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{module}.olean", path.name],
                             cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject and module == "DriverDrainExtract":
            lines = path.read_text().splitlines()
            start, = [i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {reject} ")]
            end = lines.index("", start) + 1
            errors = re.findall(rf"^{path.name}:(\d+):\d+: error:", run.stdout, re.M)
            check(run.returncode == 1 and any(start <= int(i) < end for i in errors), run.stdout)
            print(f"rejected changed warning edge in {reject}")
            return
        print(run.stdout, end="")
        run.check_returncode()
    audits = re.findall(r"'DriverDrainExtract\.(\w+)' depends on axioms: \[(.*?)\]", run.stdout)
    check([name for name, _ in audits] == catalog["audit"], "missing audit")
    for name, axioms in audits:
        check(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)


def controls(directory, pin, shards, walk, extracted):
    serial, parallel, rows, code = extracted
    # Structural controls exercise changes to both field accesses, the move
    # and the helper. No altered Rust or generated modules in the checkout.
    for old, new in [("errors: move _57,", "errors: move _27,"),
                     ("((*_2).1: std::vec::Vec<bald_args_diagnostics::ResolveError>", "((*_2).0: Vec<_>"),
                     ("std::mem::take::<Vec<ResolveError>>", "std::mem::replace::<Vec<ResolveError>>"),
                     ("shard_out: move ", "shard_out: copy "),
                     ("String::push_str(move _40", "String::clear(move _40")]:
        changed = (shards.replace(old, new), walk.replace(old, new))
        check(changed != (shards, walk), old)
        try:
            extract(*changed, pin)
        except ValueError as err:
            print(f"rejected {old}: {err}")
        else:
            raise ValueError(f"accepted {new}")

    # After the digest check, send each discriminant to the opposite path.
    # These are control-flow faults, not claims of well-typed Rust mutants.
    for tag, theorem in [("0", "strict"), ("1", "warning")]:
        guard = code[23]
        other, = re.findall(rf"\b{1-int(tag)}: (bb\d+)", guard)
        changed = re.sub(rf"\b{tag}: bb\d+", f"{tag}: {other}", guard)
        source = translate(serial, parallel, rows, {**code, 23: changed})
        verify(directory, pin, source, theorem)


def main():
    catalog = tomllib.loads(Path(__file__).with_suffix(".toml").read_text())[NAME]
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ["RUSTUP_TOOLCHAIN"] = catalog["toolchain"]
    subprocess.run(["rustc", "--version"], check=True)
    for mode in ("true", "false"):
        print(f"overflow checks and debug assertions: {mode}", flush=True)
        os.environ.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0",
                          CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            parts = []
            for pkg in ("shards", "walk"):
                path = directory / f"{pkg}.mir"
                emit_mir("bald-resolve-" + pkg, path)
                parts.append(path.read_text())
            pin = dict(catalog, slice=catalog[mode])
            extracted = extract(*parts, pin)
            controls(directory, pin, *parts, extracted)
            verify(directory, catalog, translate(*extracted))


if __name__ == "__main__":
    main()
