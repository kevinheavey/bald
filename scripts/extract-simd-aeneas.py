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


scan = source("input-name")
start = scan.rindex("#[cfg(", 0, scan.index("fn nul_len_avx2("))
Path("kernels.rs").write_text(scan[start:scan.index("/// Find a NUL", start)])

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
