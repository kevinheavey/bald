"""Run python3 -B verification/driver_post_defaults.py with pinned stable Rust.

Regenerate the control slice in DriverPostDefaultsMir from development MIR.
Check PostApply's entire closure and option projection in the same extraction.
Holes include the active adjustment arms. Assume normal standard library
operations, absence of early facts, and successful intervening file operations.
"""
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

import driver_post_apply as apply
from proof_mir import ROOT, check

PACKAGES = [*apply.ENTRY["packages"], "bald-elf-provide-facts", "bald-elf-partial-policy", "bald-script-page-types"]
PROGRAM = ROOT / "verification/aeneas/DriverPostDefaultsMir.lean"


def reviewed(mir, name, rows, digest):
    blocks = apply.blocks(mir, name)
    text = "\n".join(blocks[i] for i in rows)
    check(hashlib.sha256(text.encode()).hexdigest() == digest, f"{name} normal blocks")
    return blocks


def slots():
    for struct, index, label in [("ElfArgs", 2, "linking"), ("ElfArgs", 3, "dynamic"),
                                 ("ElfArgs", 5, "script"), ("LinkingArgs", 21, "ld_lld"),
                                 ("ScriptArgs", 4, "script_sections"), ("DynamicArgs", 8, "version_exports_section")]:
        check(apply.field_names("args-elf", struct)[index] == label, label)


def lower(finish, facts, policy, pages, flag):
    # Anchor the semantic lowering to all statements of each reviewed block.
    # The caller records all three fallback operands, not just the tests.
    checked = flag == "true"
    capture = 382 if checked else 377
    caller = reviewed(finish, "finish_link_expanded", [*range(15, 48), capture],
                      "d94abccebde410201d9ed8564f3993fa037a261bd3efc683ea2a689bb1bac15e" if checked else
                      "7f5c95158e23e214baa9eec7e043f7f4abc8030f8208c6f91eaaff41ac287ece")
    common = 1674 if checked else 1660
    check(f"args__common: copy _{common}, args__elf: copy _{common+1}" in caller[capture], "closure")
    check(caller[capture].count("((*_112).") >= 2 and "_112 = &_113;" in caller[47], "adjusted borrow")
    check("unwrap_or(move _93, copy _68)" in caller[35] and "((*_92).1:" in caller[46], "fallback")
    # The only definitions of the borrowed pair and its referent up to capture.
    for reg in [112, 113]:
        check([i for i, row in caller.items() if re.search(rf"(?<!\w)_{reg} = ", row)] == [47], reg)
    wrap = reviewed(facts, "adjusted", [0, 58, 59, 60, 93, 94, 95, 100],
                    "e2c4881af9e7ebb9be50040b9ea762804a5d29104b04e7ac0d1b467fa689a7e1")
    version = reviewed(policy, "version_exports", [0, 1, 2, 4, 41],
                       "73499087b8832d43a76768164159bb95b0eeb102b57a57c1a1ccdb5d50f1389a")
    typed = reviewed(pages, "resolve", [0, 2, 17],
                     "8a3e8ba2037271c2750e66d47635edbc0ff6723afd946ba488b814a094f0a409")
    rows = ["def program : Fn → Nat → Option Step"]
    for fn, blocks, rules in [
        ("adjusted", wrap, {0: "lld", 58: "", 59: "emptyLto", 60: "script", 93: "lld",
                            94: "", 95: "provide", 100: "absent"}),
        ("exports", version, {0: "", 1: "", 2: "version", 4: "", 41: "absent"}),
        ("resolve", typed, {0: "script", 2: "", 17: "absent"}),
        ("caller", caller, {**dict.fromkeys(range(18, 47), ""), 18: "@adjusted", 21: "lld", 25: "ctfError",
                            26: None, 28: "@exports", 30: "failed", 32: None, 41: "@resolve",
                            43: "failed", 45: None, 47: "borrow"}),
    ]:
        for pc, op in rules.items():
            if op is None:
                continue
            row = blocks[pc]
            if op in ("absent", "borrow"):
                inst = "." + op
            elif not op or op.startswith("@"):
                [dest] = re.findall(r"(?:return: |goto -> )bb(\d+)", row)
                inst = f".call .{op[1:]} {dest}" if op else f".jump {dest}"
            else:
                edge = dict(re.findall(r"(0|1|otherwise): bb(\d+)", row))
                inst = f".test .{op} {edge['0']} {edge.get('1', edge['otherwise'])}"
            rows.append(f"  | .{fn}, {pc} => some ({inst})")
    return "\n".join([*rows, "  | _, _ => none", ""])


def verify(mirs, flag):
    slots()
    apply.verify(*mirs[:3])
    expected = PROGRAM.read_text().split("-- BEGIN MIR\n")[1].split("-- END MIR")[0]
    check(lower(*mirs[2:], flag) == expected, "adjustment projection")
    for index, old, new in [
        (0, "unwrap_or(move _93, copy _68)", "unwrap_or(move _93, copy _5)"),
        (0, "_112 = &_113;", "_112 = &_69;"),
        (0, "((*_112).0:", "((*_68).0:"),
        (1, "0: bb58, otherwise: bb1", "0: bb1, otherwise: bb58"),
        (1, "_0 = move _9;", "_0 = move _8;"),
        (2, "0: bb4, otherwise: bb10", "0: bb3, otherwise: bb10"),
        (3, "0: bb2, otherwise: bb18", "0: bb1, otherwise: bb18"),
    ]:
        changed = list(mirs[2:])
        check(old in changed[index], old)
        changed[index] = changed[index].replace(old, new)
        try:
            lower(*changed, flag)
        except ValueError as err:
            check("normal blocks" in str(err), err)
            continue
        raise ValueError("missed " + old)
    print(f"overflow and debug assertions {flag}: PostApply and adjustments matched, 7 mutations rejected")


if __name__ == "__main__":
    pin = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    check(subprocess.check_output(["rustc", "-V"], cwd=ROOT, text=True).split()[1] == pin, pin)
    for mode in ["true", "false"]:
        with tempfile.TemporaryDirectory() as tmp:
            verify(list(apply.extract(Path(tmp), PACKAGES, mode)), mode)
