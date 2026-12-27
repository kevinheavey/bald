"""Check the normal MIR slice in DriverPcMetadataMir, through the mark call.

Run from the checkout with python3 verification/driver_pc_metadata.py.
Then compile the DriverPcMetadata modules against the PcHosts clean trees.
The instruction numbers are local to the pinned compiler. The fingerprint
includes all instructions on both selected paths, including erased copies,
captures, mutable references and unwind targets. Review before updating.
We trust the normal MIR projection, discriminants, standard library laws
and normal completion of allocation, borrows, drops and incidental operations.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import ROOT, check, emit_mir
import driver_pc_metadata_properties as properties
import driver_pc_metadata_storage as storage


HERE = Path(__file__).parent
PACKAGES = """elf-types args-elf-formats script-linker-made args-elf gnu-property-metadata
gnu-properties layout-bin-attrs layout-bin-hosted layout-bin-names layout-bin-sframe
layout-bin""".split()


def functions(folder, crate, pattern):
    source = (folder / f"bald-{crate}.mir").read_text()
    return [f for f in re.findall(r"^(?:fn |const ).*?^}", source, re.M | re.S)
            if re.search(pattern, f.splitlines()[0])]


def require(body, *parts):
    for part in parts:
        check(part in body, f"missing MIR operand {part}")


def arm(body, value):
    edges = dict(re.findall(r"(\d+|otherwise): bb(\d+)", body))
    return int(edges[str(value)] if str(value) in edges else edges["otherwise"])


def successor(body):
    target, = re.findall(r"(?:return: |goto -> )bb(\d+)", body)
    return int(target)


def helpers(folder):
    # Restrict to the target selected by both ELF64 little-endian files.
    arch = functions(folder, "elf-types", r"::is_(?:aarch64|x86_family|x86_64)\(")
    bodies = {}
    for f in arch:
        name = f.splitlines()[0].split("::")[-1].split("(")[0]
        b = storage.blocks(f)
        if name in bodies:
            continue  # rustc also emits the CTFE body, with storage markers
        bodies[name] = b
    for name, value in [("is_aarch64", "false"), ("is_x86_64", "true")]:
        b = bodies[name]
        require(b[0], "discriminant(_1); switchInt(move _2)")
        require(b[arm(b[0], 0)], f"_0 = const {value};")
    family = bodies["is_x86_family"]
    require(family[arm(family[0], 0)], "_2 = const false;")
    require(family[arm(family[3], 0)], "_0 = Arch::is_x86_64(copy _1)")
    orphan, = functions(folder, "args-elf", r"::default\(\) -> OrphanHandling ")
    require(orphan, "_0 = OrphanHandling::Place;")
    # Default.mode = None. Neither of the two filter predicates is run.
    default, tags, note = functions(folder, "args-elf-formats", r"::default\(\) -> Memtag |::tags\(|::note_bits\(")
    require(default, "_1 = <Option<MemtagMode> as Default>::default()", "_0 = Memtag { mode: move _1,")
    require(tags, "_2 = copy ((*_1).0:", "_0 = Option::<MemtagMode>::filter", "(move _2, const ZeroSized:")
    b = storage.blocks(note)
    storage.call(b, 0, "_5 = Memtag::tags(copy _1)")
    storage.call(b, 1, "_4 = Option::<MemtagMode>::filter", "(move _5, move _6)")
    storage.call(b, 2, "as Try>::branch(move _4)")
    require(b[3], "discriminant(_3); switchInt(move _8)")
    require(b[arm(b[3], 1)], "_0 = <Option<u32> as FromResidual", "from_residual(const Option::<!>::None)")
    # The short-circuited string tests that classify property and attribute inputs.
    names = functions(folder, "layout-bin-names", r"^(?:fn |const )is_(?:gnu_property|riscv_attributes)_section")
    literals = [s for f in names for s in re.findall(r'const b"([.\w]+)"', f)]
    check(literals == [".note.gnu.property", ".gnu.attributes", ".ARM.attributes", ".riscv.attributes"], literals)
    require(names[0], "is_gnu_property_section::promoted[0]", "_0 = <&[u8] as PartialEq")
    attr = storage.blocks(names[2])
    for i, p, j in [(0, 2, 2), (2, 1, 7), (7, 0, 10)]:
        storage.call(attr, i, f"is_riscv_attributes_section::promoted[{p}]", ">>::eq(")
        check(arm(attr[i + 1], 0) == j, "attribute mismatch")
    require(attr[10], "_0 = const false;")
    closures = functions(folder, "layout-bin", r"^fn bin_finish::\{closure#(?:31|34|35)\}\(|^const bin_finish::\{closure#34\}::promoted")
    landing, discarded, discard, keep = closures
    require(landing, "GnuProperty> as Deref", ">::iter(copy _7)", "as Iterator>::any")
    require(discarded, "Option::<&Sections>::and_then", "promoted[0]", "PartialEq>::eq")
    require(discard, "::Discard;", "::Some(move _2)")
    require(keep, 'const b".note.gnu.build-id"', "::call(copy _9, move _4)", "_0 = Not(copy _3);")
    check(arm(storage.blocks(keep)[1], 0) == 4, "scriptless build ID")
    return arch + [orphan, default, tags, note] + names + closures


# Normal-path specializations. A checked guard is emitted when the
# tested value is still dynamic. Try::Continue follows a successful bind.
BRANCH = {
    393: ("copy _30", 0, "guard (!site.scripted)"),
    396: ("copy _29", 0, "guard (!site.relocatable)"),
    404: ("move _631", 0, ""),
    405: ("move _634", 0, ""),
    407: ("move _635", 0, "guard (!site.sealSet)"),
    412: ("move _649", 1, "guard (attributes == 0)"),
    413: ("copy _30", 0, ""),
    446: ("move _695", 1, ""),
    539: ("move _839", 0, ""),
    542: ("move _842", 1, ""),
    550: ("move _854", 1, "guard (count == 0)"),
    563: ("move _875", 0, ""),
    565: ("move _876", 1, ""),
    566: ("move _879", 0, "guard (site.orphan == 0)"),
    569: ("move _878", 0, ""),
    581: ("move _902", 0, ""),
    584: ("move _911", 0, "if site.buildId then return .buildId out rows"),
    595: ("move _934", 0, ""),
    598: ("move _942", 0, ""),
}

# Typed operand checks in addition to the full path fingerprint.
USES = {
    0: ("_8 = copy ((_2.4:", "_13 = copy (_2.8:", "_15 = move (_3.0:", "_16 = move (_3.1:",
        "_18 = move (_3.3:", "_20 = move (_3.5:", "_21 = move (_3.6:", "_29 = copy (_13.1:",
        "_31 = &(_13.5:", "_30 = Option::<&Sections>::is_some(move _31)"),
    1: ("_32 = copy (_13.6:",),
    397: ("_619 = &mut _15;", "_621 = copy (_13.2:", "_620 = Not(move _621);",
          "_618 = set_aside(copy _619, move _620, copy _30)"),
    400: ("_626 = &_20;", "deref(copy _626)"),
    401: ("_1160 = no_retag copy (_13.29:", "_627 = copy (_13.25:", "_629 = copy (_13.28:",
          "_630 = copy (_13.2:", "Target::new(move _629, move _630)"),
    402: ("bald_gnu_properties::merge(copy _1, copy _6, copy _8, copy _625, copy _1160, move _627, move _628)",),
    405: ("_622 = move _633;", "_634 = copy (_13.2:"),
    407: ("discriminant((_13.27:",),
    409: ("_640 = &mut _622;", "_641 = copy (_13.26:", "_647 = &_20;", "is_empty(move _647)"),
    410: ("_645 = Not(move _646);", "finish_stack(copy _640, move _641, move _642, move _643, move _644, move _645)"),
    411: ("_648 = Option::<Summary>::None;", "_650 = &_21;", "is_empty(move _650)"),
    445: ("_696 = &_21;", "is_empty(move _696)"),
    447: ("_694 = Option::<MetadataSection<Vec<u8>>>::None;",),
    538: ("_840 = copy (_13.28:", "Arch::is_aarch64(move _840)"),
    541: ("_843 = copy (_13.28:", "Arch::is_x86_family(move _843)"),
    543: ("::GNU_PROPERTY_X86_FEATURE_1_AND", "::GNU_PROPERTY_X86_FEATURE_1_IBT", "Some(move _844)"),
    548: ("_852 = &_622;", "gnu_properties: move _852", "_849 = Option::<(u32, u32)>::is_some_and"),
    549: ("_855 = &_622;", "_854 = Vec::<bald_layout_records::GnuProperty>::is_empty(move _855)"),
    553: ("_853 = Option::<MetadataSection<Vec<bald_layout_records::GnuProperty>>>::None;",),
    566: ("discriminant((_13.18:",),
    567: ("_878 = const false;",),
    578: ("_899 = &mut _16;", "deref_mut(copy _899)"),
    579: ("_900 = &mut _15;", "_901 = copy (_13.30:",
          "bald_layout_bin_sframe::merge(copy _1, copy _8, copy _898, copy _900, move _901)"),
    582: ("_895 = move _904;", "_906 = &(_13.5:", "Option::<&BuildId>::filter", "(copy _32, move _908)"),
    584: ("discriminant(_907)",),
    585: ("_914 = &mut _15;", "_915 = copy (_13.2:", "BuildId::len(copy _912)"),
    586: ("build_id_note(copy _914, move _915, move _916)",),
    590: ("_910 = Option::<MetadataSection<BuildId>>::None;",),
    591: ("_925 = copy (_13.23:", "_924 = Option::<&str>::filter"),
    592: ("_932 = &mut _15;", "_923 = Option::<&str>::map", "(move _924, move _930)"),
    593: ("::transpose(move _923)",),
    596: ("_920 = move _936;", "_940 = &(_13.24:", "Arch::is_aarch64(move _943)"),
    600: ("_941 = const false;",),
    601: ("_939 = Memtag::note_bits(move _940, move _941)",),
    602: ("_938 = Option::<u32>::filter", "(move _939, move _944)"),
    603: ("_947 = &mut _15;", "_937 = Option::<u32>::map", "(move _938, move _946)"),
    604: ("_956 = &_948;", "_958 = &mut _18;", "deref_mut(copy _958)"),
    605: ("_960 = &mut (_15.1:", "deref_mut(copy _960)"),
    606: ("mark_metadata_storage(copy _8, copy _956, copy _957, copy _959)",),
}


def record(body):
    # Follow the moves into the aggregate. A false binding is the
    # corresponding None arm, not a conclusion about the input section.
    slots = {"_910": "bid", "_920": "pkg", "_937": "tag", "_853": "prop",
             "_694": "attrs", "_648": "arm", "_895": "frame.isSome", "_849": "pads"}
    for dst, src in re.findall(r"(_\d+) = (?:move|copy) (_\d+);", body):
        if src in slots:
            slots[dst] = slots[src]
    fields, = re.findall(r"_948 = MetadataLayout \{ (.*?) \};", body)
    parts = re.findall(r"(\w+): (?:copy|move) (_\d+)", fields)
    check([k for k, _ in parts] == ["build_id", "package", "memtag", "gnu_property", "riscv_attributes",
                                     "arm_attributes", "sframe", "landing_pads"], fields)
    check(all(x in slots for _, x in parts), fields)
    return "let metadata : Metadata := ⟨" + ", ".join(slots[x] for _, x in parts) + "⟩"


def project(b):
    # Normal returns of the calls are binds. Group the property merge
    # and finish_stack because the only intervening update is guarded off.
    code = {
        397: ["guard (!site.lld)", "let (hosted, out) ← setAside out"],
        410: ["let count ← Properties.merge machines inputs site.donors site.stack site.cet"],
        411: ["let arm := false"], 447: ["let attrs := false"],
        548: ["guard (count == 0)", "let pads := false"],
        553: ["let prop := false"],
        579: ["let (frame, out, rows) ← sframe out rows"],
        590: ["let bid := false"],
        591: ["guard (!site.package)"], 593: ["let pkg := false"],
        601: ["guard (!site.memtagMode)"], 603: ["let tag := false"],
        604: [record(b[604])],
        606: ["let out ← mark plans out", "return .marked out rows hosted metadata"],
    }
    for i, parts in USES.items():
        require(b[i], *parts)
    check(arm(b[584], 1) == 585 and successor(b[585]) == 586, "build-id mutation arm")
    seen = [0, 1, 585, 586]
    lines = ["def binFinish (site : Site) (machines : List Nat) (inputs attributes : Nat)",
             "    (plans : List Unit) (out : OutSecs) (rows : Rows) : Option Exit := do"]
    i = 393
    while i != 607:
        check(i not in seen, f"cycle at bb{i}")
        seen.append(i)
        action = code.get(i, [])
        if i in BRANCH:
            operand, tag, cmd = BRANCH[i]
            require(b[i], f"switchInt({operand})")
            dest = arm(b[i], tag)
            if cmd:
                action = [cmd]
        else:
            dest = successor(b[i])
        if action:
            lines.append(f"  -- bb{i} → bb{dest}")
            lines.extend("  " + line for line in action)
        i = dest
    check((set(code) | set(BRANCH) | set(USES)) <= set(seen), "skipped effect or guard")
    return "\n".join(lines) + "\n", seen


def decode(folder):
    main, = functions(folder, "layout-bin", r"^fn bin_finish\(")
    b = storage.blocks(main)
    projected, seen = project(b)
    # Pin all statement operands and all edges traversed, including the
    # scriptless Some(build_id) exit. No reliance on other bin_finish regions.
    body = [f"bb{i}: {b[i]}" for i in seen] + helpers(folder)
    return b, projected, hashlib.sha256("\n".join(body).encode()).hexdigest()


PINS = {
    "checked": "4583b756b17dda13ff256db684794c313c14e8399c1801dabdc6048d65a871bd",
    "unchecked": "898dab739c98905adaf85c5b90dcb625d765accbcac6686f7b6d20793c9e21a5",
}


def verify(folder):
    properties.verify(folder)
    storage.verify(folder)
    b, projected, digest = decode(folder)
    check(digest == PINS[folder.name], f"bin_finish or helper drift {digest}")
    source = (HERE / "aeneas/DriverPcMetadataMir.lean").read_text()
    expected, = re.findall(r"-- Begin normal MIR\n(.*?)-- End normal MIR", source, re.S)
    check(projected == expected, "stale bin_finish projection")
    # After pin checks, independently challenge decoding and data flow.
    for i, old, new in [
        (393, "0: bb396", "0: bb394"),
        (397, "Not(move _621)", "move _621"),
        (400, "&_20", "&_21"),
        (410, "move _641", "move _642"),
        (446, "otherwise: bb447", "otherwise: bb448"),
        (542, "otherwise: bb543", "otherwise: bb544"),
        (550, "otherwise: bb553", "otherwise: bb554"),
        (579, "copy _900", "copy _898"),
        (584, "1: bb585", "1: bb590"),
        (591, "_13.23:", "_13.24:"),
        (601, "move _941", "const true"),
        (604, "_954 = move _895", "_954 = move _853"),
        (606, "copy _959", "copy _957"),
    ]:
        check(b[i].count(old) == 1, old)
        try:
            changed, _ = project(b | {i: b[i].replace(old, new)})
        except ValueError:
            continue
        check(changed != expected, f"accepted bb{i} mutation")
    print(folder.name, "bin_finish normal edges, aggregate, helper MIR and 13 controls passed", flush=True)


def main():
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ.update(RUSTUP_TOOLCHAIN="1.100.0", CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
    for mode, flag in [("checked", "true"), ("unchecked", "false")]:
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag)
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / mode
            folder.mkdir()
            for package in PACKAGES:
                emit_mir("bald-" + package, folder / f"bald-{package}.mir")
            verify(folder)


if __name__ == "__main__":
    main()
