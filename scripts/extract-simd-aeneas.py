"""Create standalone proof inputs from the production Rust sources."""
from pathlib import Path
import subprocess
import sys

crates = Path(sys.argv[1]).resolve() / "crates"


def source(crate, file="lib"):
    return (crates / ("bald-" + crate) / "src" / (file + ".rs")).read_text()


def between(text, start, end):
    left = text.index(start)
    return text[left:text.index(end, left)]


def function(text, name):
    # Top-level functions terminate at the first unindented closing brace.
    return between(text, "fn " + name, "\n}") + "\n}\n"


scan = source("input-name")
start = scan.rindex("#[cfg(", 0, scan.index("fn nul_len_avx2("))
Path("kernels.rs").write_text(
    scan[start:scan.index("/// Find a NUL", start)] + function(scan, "nul_mask(")
)

avx = source("output-gdb-hash", "avx2")
scalar = between(source("output-gdb-hash"), "fn scalar_hash(", "#[cfg(test)]")
tables = between(avx, "const POWERS:", "#[inline(always)]")
inner = between(scalar, "const POWERS:", "    let term")
local = between(avx, "const LO:", "        let (chunks, tail)")
# Evaluate const items using rustc, retaining every runtime operation, including
# indexing into the power tables. These are compile-time loops in Rust.
Path("tables.rs").write_text(tables + """
fn main() {
    """ + local + """
    println!("{POWERS:?}\\n{BIAS}\\n{LO:?}\\n{HI:?}");
    {
        """ + inner + """
        println!("{POWERS:?}");
    }
}
""")
subprocess.run(["rustc", "--edition=2024", "tables.rs"], check=True)
powers, bias, lo, hi, small = subprocess.check_output(["./tables"], text=True).splitlines()
body = avx[avx.index("#[inline(always)]"):].rstrip().removesuffix("}")
body = body.replace("fearless_simd::kernel! {", "").replace("pub(super)", "pub")
body = body.replace(local, f"const LO: [u32; 8] = {lo};\nconst HI: [u32; 8] = {hi};\n")
scalar = scalar.replace(inner, f"const POWERS: [u32; 9] = {small};\n")
Path("hash.rs").write_text(avx.splitlines()[0] + "\n" +
    f"const POWERS: [u32; 17] = {powers};\nconst BIAS: u32 = {bias};\n" + body + scalar)

# For the remaining sites, check the SIMD expressions with the dispatch
# token and already decoded archive offset supplied by the caller.
coff = between(source("coff-directives"), "fn plain_len(", "// The caller")
merge = between(source("layout-bin-merge-scan"), "fn load_merge_hash_scan_16(", "    #[cfg(not(")
archive = between(source("input-archive-index", "index_offsets"), "let wanted =", "break;")
masks = """use fearless_simd::{Bytes, SimdBase, SimdMask, u8x16, u32x4, u64x2, x86::Sse2};

pub fn coff(s: Sse2, data: &[u8], at: usize) -> u64 {
""" + between(coff, "let bytes =", "if mask !=") + """mask
}

pub fn merge(s: Sse2, data: &[u8; 16]) -> usize {
""" + between(merge, "let mask =", "    };") + "}\n"
for width in (32, 64):
    op = between(archive, f"u{width}x", ")\n") + ")"
    decode = f'u{width}::from_ne_bytes(pattern.try_into().expect("GNU offset width"))'
    if op.count(decode) != 1:
        raise ValueError("review archive offset decoding")
    masks += f"""
pub fn archive{width}(s: Sse2, bytes: &[u8], at: usize, pattern: u{width}) -> u64 {{
    let wanted = {op.replace(decode, "pattern")};
    """ + between(archive, "let equal =", "if equal !=") + "equal\n}\n"
Path("masks.rs").write_text(masks)


def checked(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"Review SIMD extraction of {old!r}")
    return text.replace(old, new)


def dispatch(fn):
    check = 'let s = Level::baseline().as_sse2().expect("SSE2 is baseline on x86-64");'
    fn = checked(checked(fn, check, ""), "Level, ", "")
    return fn.replace("(", "(s: fearless_simd::x86::Sse2, ", 1)


# Extract the complete callers as well as the isolated mask expressions.
coff = source("coff-directives")
special = between(coff, "const fn separator", "/// The bytes of")
Path("special.rs").write_text(special + 'fn main() { println!("{SPECIAL:?}"); }')
subprocess.run(["rustc", "--edition=2024", "special.rs"], check=True)
flags = subprocess.check_output(["./special"], text=True).strip()
archive = source("input-archive-index", "index_offsets")
merge = source("layout-bin-merge-scan")
nuls = source("binary-read", "nul_strings")
core = source("layout-bin-merge-core")

# Specialize the generic byte-order trait to the only read in merge_hash_tail.
endian = source("binary-read", "endian")
for marker in (
    "pub type Le = Order<false>;",
    "const ENDIAN: Endian = if BIG { Endian::Big } else { Endian::Little };",
    "Endian::Little => Self::from_le_bytes(bytes),",
    """fn get_at<T: Int>(b: &[u8], at: usize) -> T {
        let Ok(raw) = b[at..at + T::SIZE].try_into() else { unreachable!() };
        T::from_bytes(raw, Self::ENDIAN)
    }""",
):
    if endian.count(marker) != 1:
        raise ValueError("Review the Le::get_at::<u64> specialization")
tail = checked(function(core, "merge_hash_tail("), "Le::get_at::<u64>", "word_at", 2)

# The pinned backend needs a named loop result and an explicit closure
# capture for H2. Keep both values of the flag in the same theorem.
if merge.count("use bald_binary_read::nul_strings::NulStrings as MergeStringData;") != 1:
    raise ValueError("Review the merge scanner input type")
scanner = function(merge, "scan_merge_string_hash<")
scanner = checked(scanner, "<const H2: bool>(", "(h2: bool, s: fearless_simd::x86::Sse2, ")
scanner = checked(scanner, "if H2", "if h2", 4)
scanner = checked(scanner, "load_merge_hash_scan_16(", "load_merge_hash_scan_16(s, ", 3)
scanner = checked(scanner, "-> (usize, u64, u64)", "-> ScanResult")
scanner = checked(scanner, "(len, finish_merge_string_hash", "ScanResult((len, finish_merge_string_hash")
scanner = checked(scanner, "else { 0 })", "else { 0 }))")

with Path("callers.rs").open("w") as f:
    f.write(f"static SPECIAL: [bool; 256] = {flags};\n")
    f.write(dispatch(function(coff, "plain_len(")))
    f.write(dispatch(function(merge, "load_merge_hash_scan_16(")))
    f.write(dispatch(function(merge, "wide_zeros_16(")))
    f.write(dispatch(function(archive, "end<")))
    f.write(between(nuls, "#[derive(Clone, Copy)]", "impl<'a> NulStrings"))
    f.write("use NulStrings as MergeStringData;\nimpl<'a> NulStrings<'a> {\n")
    for method in ("bytes", "first_nul_from"):
        f.write(between(nuls, f"pub fn {method}(", "\n    }") + "\n    }\n")
    f.write("}\n")
    f.write(between(merge, "const FX_MERGE_K:", "#[inline]\nfn load_merge_hash_scan_16"))
    f.write(between(core, "pub const HASH2_SEED1:", "/// Both fragment hashes"))
    f.write(function(core, "hash2_finish("))
    f.write(function(merge, "finish_merge_string_hash("))
    f.write(tail)
    f.write("fn word_at(data: &[u8;16], i: usize) -> u64 { u64::from_le_bytes(data[i..i+8].try_into().unwrap()) }\n")
    f.write("struct ScanResult((usize, u64, u64));\n")
    f.write(scanner)

# Compare against the pinned rustc-hash source. Keep only the inherent
# constructor and the methods reached by default, one write, and finish.
fx = Path("rustc-hash-2.1.3/src/lib.rs").read_text()
with Path("callers.rs").open("a") as f:
    f.write(checked(function(core, "merge_hash2("), "Le::get_at::<u64>", "read_word", 2))
    f.write("fn read_word(data: &[u8], i: usize) -> u64 { u64::from_le_bytes(data[i..i+8].try_into().unwrap()) }\n")
    f.write(between(fx, "pub struct FxHasher {", "impl FxHasher {"))
    f.write("impl FxHasher {\n")
    for method in ("default", "add_to_hash", "write", "write_u64", "finish"):
        f.write(between(fx, f"fn {method}(", "\n    }") + "\n    }\n")
    f.write("}\n")
    f.write(between(fx, "const SEED1:", "fn hash_bytes("))
    f.write(function(fx, "hash_bytes("))
    f.write("""
fn fx_hash(data: &[u8]) -> u64 {
    let mut h = FxHasher::default();
    h.write(data);
    h.finish()
}
""")

# Select the safe XXH3 operations before the AVX-512 representation boundary.
wide = source("input-copy-hash", "avx512")
Path("lanes.rs").write_text(
    between(wide, "type Lanes =", ";\n\n").rstrip() + ";\n"
    + function(wide, "accumulate(")
    + function(wide, "scramble(")
    + function(wide, "copy_line(")
)

# Keep the original tag definitions, unchecked reads, assertions and both loops.
# Remove the unrelated bytemuck derives and methods on other graph types.
edges = source("gc-edges")
gc = source("gc-pre")
Path("rank.rs").write_text(
    checked(between(edges, "#[repr(transparent)]", "/// A validated per-file"),
            ", bytemuck::Pod, bytemuck::Zeroable", "")
    + between(edges, "impl GcEdge {", "    #[inline]\n    pub fn global_symbol")
    + between(edges, "    #[inline]\n    pub fn global_dense", "    #[inline]\n    pub fn target(")
    + "}\n"
    + between(gc, "#[derive(Clone, Copy)]\nstruct DenseRanks", "/// Build the per-word")
    + function(gc, "rank_and_renumber_inner(")
)

# Isolate the input-word and NH key read. The probe passes an arbitrary
# index to the actual closure under its original upper bound on name length.
key = between(scan, "pub fn name_key(", "/// Route sample")
guard = between(key, "len <= NH_CHUNK_WORDS", " {")
Path("keyed.rs").write_text(
    between(scan, "const NH_CHUNK_WORDS:", "impl NameHashKeys")
    + "fn read(keys: &NameHashKeys, name: &[u8], i: usize) -> Option<u64> {\n"
    + between(key, "    let len = name.len();", "    let confirm")
    + f"    if {guard} {{\n"
    + between(key, "        let words = name.as_chunks", "        let mut wi")
    + between(key, "        let keyed =", "        let mut acc")
    + "        Some(keyed(i))\n    } else { None }\n}\n"
)
