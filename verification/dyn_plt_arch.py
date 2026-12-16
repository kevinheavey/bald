"""Extract PLT instruction fields and compare them to Bald executables across 20 targets."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_parity import build_probe, fixture

HERE = Path(__file__).resolve().parent
DEST = HERE / "DynPltArchRust.lean"
PIN = "336edd8e80075e76491f94b6142862ab3896c630f6881674f334baaa192c04a1"
SOURCES = {
    "bald-output-plt": "write_plt_aarch64 write_plt_riscv64 write_plt_loongarch write_plt_arm "
                       "write_plt_sh4 write_plt_s390x write_plt_ppc32 write_plt_sparc64 write_plt_m68k "
                       "write_lazy_entries write_plt_i386_classic write_plt_i386_ibt arm_plt_split",
    "bald-riscv-encoding": "patch_hi20 patch_lo12_i",
    "bald-aarch64-encoding": "patch_adr",
    "bald-elf-loongarch": "page hi20 j20 k12 plt_entry plt0",
    "bald-elf-ppc32": "ha lo address_stub load_stub",
    "bald-elf-ppc64": "ha lo",
    "bald-output-plt-ppc64": "write_stub write_notoc_stub branch write_plt",
    "bald-output-plt-ppc64/v1": "write_stub write_plt",
    "bald-x86-retpoline": "write_i386_entry i386_lazy_slot",
    "bald-output-dyn-tables/plt/split_ibt": "write",
    "bald-elf-sparc64": "small_plt_entry large_plt_entry",
}


def source():
    parts = []
    for key, names in SOURCES.items():
        crate, _, module = key.partition("/")
        text = (HERE.parent / "crates" / crate / "src" / ((module or "lib") + ".rs")).read_text()
        for name in names.split():
            m = re.search(r"\bfn " + name + r"(?:<|\().*?\n}", text, re.S)
            if not m:
                raise ValueError(f"missing function {name}")
            parts.append(m[0])
        if crate == "bald-elf-ppc32":
            parts.append(re.search(r"impl Stub<.*? for Slot \{.*?\n}", text, re.S)[0])
        if crate == "bald-elf-loongarch":
            for field in ["PLT_ENTRY", "PLT_ENTRY_LD_W", "BREAK", "PLT0", "PLT0_32"]:
                parts.append(re.search(r"const " + field + r": .*? = (?:\[.*?\]|\w+);", text, re.S)[0])
    return re.sub(r"\s+", " ", re.sub("//[^\n]*", "", "\n".join(parts)))


def digest(raw):
    return hashlib.sha256(raw.encode()).hexdigest()


def generate(raw):
    # Re-express field insertion on disjoint constant templates as
    # multiplication and addition. Unsigned truncation is Euclidean mod.
    def body(name):
        return raw.split("fn " + name, 1)[1].split(" fn ", 1)[0]

    def num(x):
        return int(x.replace("_", ""), 0)

    def hx(x):
        return f"0x{num(x):x}"

    def hexes(s):
        return [hx(v) for v in re.findall(r"0x[\da-fA-F_]+", s)]

    def pattern(s, pat):
        m = re.search(pat, s)
        if not m:
            raise ValueError(pat)
        return list(map(num, m.groups()))

    rv = body("write_plt_riscv64")
    narrow, wide = hexes(rv.split("let p0")[0])[3::4]
    high, jump, nop = hexes(rv.split("write_lazy_entries")[1])
    hi = body("patch_hi20")
    carry, shift, mask = pattern(hi, r"value \+ (\w+)\) >> (\d+)\) as u32 & (\w+)")
    high_shift, = pattern(hi, r"hi << (\d+)")
    low_mask, low_shift = pattern(body("patch_lo12_i"), r"value as u32 & (\w+)\) << (\d+)")
    la = raw.split("const PLT_ENTRY:")[1]
    la_hi, la_ld, la_jump = hexes(la.split("];")[0])
    la_narrow, trap = hexes(la)[3:5]
    la_carry, la_page, la_mask = pattern(body("hi20"), r"wrapping_add\((\w+)\).*? >> (\d+)\) & (\w+)")
    j_mask, j_shift = pattern(body("j20"), r"value & (\w+)\) as u32\) << (\d+)")
    k_mask, k_shift = pattern(body("k12"), r"value & (\w+)\) as u32\) << (\d+)")
    adr = body("patch_adr")
    small, left, right, big, pos = pattern(adr, r"immediate & (\w+)\) << (\d+)\).*?immediate >> (\d+)\) & (\w+)\) << (\d+)")
    aa = raw.split("fn write_plt_aarch64")[1].split("fn write_plt_riscv64")[0]
    adrp, ldr, add = [x for x in hexes(aa) if num(x) > 0xffff][:3]
    scale, displacement = pattern(aa, r"off & 0xfff\) >> (\d+)\) as u32\) << (\d+)")
    branch = hexes(aa)[-1]
    arm = body("write_plt_arm")
    thumb, top, upper, middle, load, normal = [x for x in hexes(arm.split("let off = off as u32")[1]) if num(x) > 0xffff][:6]
    # The slot stub and direct branch now choose different registers by type.
    if "address_stub::<Slot, _>" not in body("load_stub") or "let rd = S::SCRATCH;" not in body("address_stub"):
        raise ValueError("PPC32 slot register selection")
    rd, = pattern(raw, r"for Slot \{ const SCRATCH: u32 = (\d+);")
    addis, addi = map(num, hexes(body("address_stub")))
    first, dst, src = map(int, re.findall(r"rd << (\d+)", body("address_stub")))
    p32 = [hex(addis | rd << first), hex(addi | rd << dst | rd << src)]
    p64 = hexes(body("write_stub"))
    v1 = hexes(raw.split("fn write_stub(")[1].split(" fn ")[0])
    adjust, split = pattern(body("ha"), r"wrapping_add\((\w+)\) >> (\d+)")
    prefix = hexes(body("write_notoc_stub"))[1:4:2]
    small_plt = hexes(body("small_plt_entry"))
    large_plt = hexes(body("large_plt_entry"))
    sh = body("write_plt_sh4")
    s390 = body("write_plt_s390x")
    half, = pattern(s390, r"as i64 >> (\d+)")
    m68 = hexes(body("write_plt_m68k").split("out[e..e + 14]")[1])
    x86 = body("write_plt_i386_classic")
    ibt = body("write_plt_i386_ibt")
    classic = x86.split("for i in")[1]
    op, pic, _, absolute, push, jump_op = hexes(classic)
    rel_size, = pattern(classic, r"i as u64 \* (\d+)\) as u32")
    end, = pattern(classic, r"entry_addr as i64 \+ (\d+)")
    ibt_end, = pattern(ibt, r"delta \+ (\d+)\) as i64")
    split_end, = pattern(raw.split("fn write(")[1], r"wrapping_sub\(resolver \+ (\d+)\)")
    ret = body("write_i386_entry")
    thunk, = pattern(ret, r"plt \+ (0x\w+)")
    far = body("arm_plt_split")
    pos_a, neg_a, pos_b, neg_b, _, _, limit, pos_l, neg_l = hexes(far)
    rot, rot_half, size, width = pattern(far, r"\((\d+) - shift\) / (\d+) % (\d+)\) << (\d+)")
    return f"""-- Generated from the production PLT writers by verification/dyn_plt_arch.py.
import Std

namespace Relr.Dynamic.PltArch.Rust

def rv (narrow : Bool) (pc slot : Int) : List Int :=
  let v := slot - pc
  [{high} + ((v + {carry}) / {2**shift} % {mask+1}) * {2**high_shift},
   (if narrow then {narrow} else {wide}) + v % {low_mask+1} * {2**low_shift}, {jump}, {nop}]

def la (narrow : Bool) (pc slot : Int) : List Int :=
  let hi := ((slot + {la_carry}) / {2**la_page} - pc / {2**la_page}) % {la_mask+1}
  [{la_hi} + hi % {j_mask+1} * {2**j_shift},
   (if narrow then {la_narrow} else {la_ld}) + slot % {k_mask+1} * {2**k_shift}, {la_jump}, {trap}]

def a64 (pc slot : Int) : List Int :=
  let v := slot / 4096 - pc / 4096
  [{adrp} + 16 + v % {small+1} * {2**left} + v / {2**right} % {big+1} * {2**pos},
   {ldr} + 17 + 16*32 + slot % 4096 / {2**scale} * {2**displacement},
   {add} + 16 + 16*32 + slot % 4096 * 1024, {branch}]

def arm (long : Bool) (entry slot : Int) : List Int :=
  let d := (slot - (entry + 12)) % 4294967296
  let tail := [{middle} + d / 4096 % 256, {load} + d % 4096]
  {thumb} :: (if long then [{top} + d / 268435456, {upper} + d / 1048576 % 256]
    else [{normal} + d / 1048576]) ++ tail

def ha (v : Int) := (v + {adjust}) / {2**split} % 65536

def p32 (pc slot : Int) : List Int :=
  let v := slot - (pc + 8)
  [{p32[0]} + ha v, {p32[1]} + v % 65536]

def toc (v1 : Bool) (base slot : Int) : List Int :=
  let v := slot - base
  if v1 then [{v1[0]} + ha v, {v1[1]} + v % 65536]
  else [{p64[0]} + ha v, {p64[1]} + v % 65536 / 4 * 4]

def branch (pc tail : Int) := {hexes(body('branch'))[0]} + (tail - pc) % 67108864 / 4 * 4

def power10 (pc slot : Int) : List Int :=
  let v := slot - pc
  [{prefix[0]} + v / 65536 % 262144, {prefix[1]} + v % 65536]

def sparc (plt pc : Int) : List Int :=
  [{small_plt[0]} + (pc - plt) % {num(small_plt[1])+1},
   {small_plt[2]} + (plt + 32 - (pc + 4)) / 4 % {num(small_plt[3])+1}]

def large (pc data : Int) := {large_plt[2]} + (data - (pc + 4)) % {num(large_plt[3])+1}

def sh (pic : Bool) (got i : Int) : List Int :=
  let off := (3 + i) * 4
  [{hexes(sh.split("if pic { insns")[1])[0]}, (if pic then off else got + off) % 4294967296, i * 12 % 4294967296]

def s390 (pc slot : Int) : List Int :=
  [{hexes(s390.split("out[e..e + 32]")[1])[0]}, {hexes(s390.split("out[e..e + 32]")[1])[1]},
   (slot - pc) / {2**half} % 4294967296]

def m68 (pc slot : Int) : List Int :=
  [{', '.join(m68[2:6])}, (slot - (pc + 8)) % 4294967296]

def x86 (pic : Bool) (got i plt entry bytes : Int) : List Int :=
  let off := (3+i)*4
  [{op}, if pic then {pic} else {absolute}, (if pic then off else got+off) % 4294967296,
   {push}, (i*{rel_size}) % 4294967296, {jump_op}, (plt - (entry + bytes)) % 4294967296]

def x86Size (ibt separate : Bool) : Int :=
  if separate then {split_end} else if ibt then {ibt_end} else {end}

def retpoline (pic : Bool) (plt entry : Int) : List Int :=
  let load := if pic then 7 else 6
  let spin := if pic then 18 else 17
  [(plt+{thunk}-(entry+load+5)) % 4294967296, (plt+spin-(entry+load+10)) % 4294967296,
   (plt-(entry+load+20)) % 4294967296]

def armOp (first plus : Bool) (byte k : Int) :=
  let op : Int := if first then (if plus then {pos_a} else {neg_a})
                  else (if plus then {pos_b} else {neg_b})
  op + (({rot} - k*2) / {rot_half} % {size}) * {2**width} + byte

def armLast (l : Int) :=
  if l ≥ 0 then {pos_l} + l else {neg_l} - l

def armFits (l : Int) := -{limit} ≤ l ∧ l ≤ {limit}

end Relr.Dynamic.PltArch.Rust
"""


def validate(raw):
    if digest(raw) != PIN:
        raise ValueError("unreviewed production PLT writer or helper")
    if DEST.read_text() != generate(raw):
        raise ValueError("stale Rust PLT projection")


def controls(raw):
    changes = [
        ("0xff, 0xa3", "0xff, 0xa2"), ("plt + 0x20", "plt + 0x21"),
        ("0xe24f_c000", "0xe28f_c000"),
        ("value + 0x800", "value + 0x400"), ("hi << 12", "hi << 11"),
        ("0x000e_0367", "0x000e_0167"), ("0x1a00_000f", "0x1a00_0010"),
        ("immediate & 3", "immediate & 1"), ("0xe28c_ca00", "0xe28c_cb00"),
        ("0x3c0c_0000", "0x3c0d_0000"), ("0x3068_0000", "0x3069_0000"),
        ("SCRATCH: u32 = 11", "SCRATCH: u32 = 12"), ("rd << 16", "rd << 17"),
        ("as i64 >> 1)", "as i64 >> 2)"), ("0xd004", "0xd003"),
        ("0x0410_0000", "0x0411_0000"), ("0x4e, 0xfb", "0x4e, 0xfa"),
    ]
    for before, after in changes:
        moved = raw.replace(before, after)
        if generate(moved) == generate(raw) or digest(moved) == PIN:
            raise ValueError(f"insensitive projection at {before}")
    print(f"Rejected {len(changes)} changed production PLT fields")


def describe(root, path):
    text = subprocess.check_output(["readelf", "-SW", path], text=True)
    sections = {}
    for line in text.splitlines():
        m = re.match(r"\s*\[\s*\d+\]\s+(\.\S+)\s+\S+\s+(\w+)\s+(\w+)\s+(\w+)", line)
        if m:
            sections[m[1]] = tuple(int(x,16) for x in m.groups()[1:])
    name = path.parent.name
    code = ".glink" if name.startswith("Ppc") else ".plt"
    table = ".plt" if name.startswith("Ppc") else ".got.plt"
    addr, start, size = sections[code]
    gp = sections.get(table, (0,))[0]
    # Flip a bit in an instruction or displacement (m68k has an embedded literal).
    changed = {
        "X86": 18 if size == 32 else 50, "Ppc32": 64, "Ppc64": 68, "Ppc64Be": 68, "Ppc64V1": 84,
        "Arm": 24, "ArmBe": 24, "M68k": 28, "Sparc64": 128,
        "Sh4": 48, "Sh4Be": 48,
    }.get(name, 32)
    sec = sections.get(".plt.sec", (0,))[0]
    return f"{path.relative_to(root)} {addr} {size} {sections['.got'][0]} {gp} {sec} {start+changed}"


def replay(root, linker):
    probe = root / "probe"
    build_probe(HERE / "dyn_parity_probe.rs", probe, {"bald_elf_arch_dynamic", "bald_elf_types"})
    rows = subprocess.check_output([probe], text=True).splitlines()
    index = []
    for row in rows:
        name = row.split()[0]
        if name == "X86_64":
            continue
        fixture(root, linker, row)
        work = root / name
        index.append(describe(root, work / "exe"))
        if name == "X86":
            for target, options in [("ibt", ["--flavor", "ld.bfd", "-m", "elf_i386", "-z", "ibtplt"]),
                                    ("ret", ["-z", "retpolineplt"])]:
                subprocess.run([linker, *options, "--hash-style=both", "-z", "lazy",
                                "-o", target, "exe.o", "provider.so"], cwd=work, check=True)
                index.append(describe(root, work / target))
        if name in ("Arm", "ArmBe"):
            extra = ["--be8"] if name == "ArmBe" else []
            subprocess.run([linker, *extra, "--long-plt", "--hash-style=both", "-z", "lazy",
                            "-o", "long", "exe.o", "provider.so"], cwd=work, check=True)
            index.append(describe(root, work / "long"))
    build_probe(HERE / "dyn_plt_arch_probe.rs", root / "writer", {
        "bald_address_domains","bald_elf_arch_dynamic","bald_elf_ppc64","bald_elf_types",
        "bald_input_types","bald_layout_merge_types","bald_layout_types","bald_output_plt",
        "bald_output_plt_ppc64","bald_output_section_bits"})
    (root/"writers").write_bytes(subprocess.check_output([root/"writer"]))
    (root / "index").write_text("\n".join(index))
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    HERE / "DynPltArchReplay.lean", root], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    raw = source()
    if args.check or args.linker:
        validate(raw)
        controls(raw)
    else:
        if digest(raw) != PIN:
            raise ValueError("unreviewed production PLT writer or helper")
        DEST.write_text(generate(raw))
    if args.linker:
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), args.linker.resolve())
