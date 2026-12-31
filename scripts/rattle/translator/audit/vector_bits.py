"""Compare vector payloads in optimized Rust and the generated Rattle library."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from research import binary
from verified import TARGET, WORKSPACE, generation, package


def dependency(run):
    units = generation(run, ["bald-coff-types"])
    key = "bytemuck"
    source = package(units[key]["label"], key)
    evidence, = [row for row in units[key]["transformations"] if row["rule"] == "nominal vector types"]
    if evidence != json.loads((source / "vector-dependency.json").read_bytes()):
        raise ValueError("mismatched vector evidence")
    # An independent description of the x86-64 register types. Check that
    # no unsupported lane or numerically similar type has been substituted.
    expected = {}
    for width in (128, 256, 512):
        size = width // 8
        for suffix, lane in (("", "f32"), ("d", "f64"), ("i", "i64"), ("bh", "u16")):
            expected[f"__m{width}{suffix}"] = dict(lane=lane, count=width // int(lane[1:]),
                                                  size=size, align=size)
    if evidence["vectors"] != expected or evidence["debug"] != ["__m128i", "__m256i", "__m512i"]:
        raise ValueError("unexpected vector layout")
    label = evidence["library"]
    package(label, "rt_simd")
    return label, [(name, row["size"]) for name, row in expected.items()]


def integer_format(name, width):
    # Check named tuples and the flags propagated to each signed lane.
    data = bytes((64 + k * 53) % 256 for k in range(width))
    values = [int.from_bytes(data[k:k+8], "little", signed=True) for k in range(0, width, 8)]
    expected = {
        "?": ", ".join(map(str, values)),
        "#?": "\n" + "".join(f"    {x},\n" for x in values),
        "x?": ", ".join(f"{x % 2**64:x}" for x in values),
        "X?": ", ".join(f"{x % 2**64:X}" for x in values),
        "+20?": ", ".join(f"{x:+20d}" for x in values),
    }
    checks = []
    for flags, inside in expected.items():
        text = json.dumps(f"{name}({inside})")
        checks.append(f'assert_eq!(format!("{{:{flags}}}", a), {text});')
    return "if pass == 64 {\n            " + "\n            ".join(checks) + "\n        }"


def source(types):
    # Non-inlined calls in each language's own ABI. No assumption that Rust
    # and Rattle would pass register arguments identically over an FFI.
    functions = []
    calls = []
    for i, (name, size, count) in enumerate([*( (n,s,1) for n,s in types ), ("__m128i", 16, 8)]):
        width = count * size
        ty = name if count == 1 else f"[{name}; {count}]"
        formatting = integer_format(name, width) if name.endswith("i") and count == 1 else ""
        functions.append(f"""
#[inline(never)]
fn pass_{i}(v: {ty}) -> {ty} {{
    core::hint::black_box(v)
}}

fn test_{i}() {{
    assert!(core::mem::size_of::<{ty}>() == {width});
    assert!(core::mem::align_of::<{ty}>() == {size});
    let mut data = [0u8; {width}];
    let edge: [u8; 16] = [0, 0, 0, 128, 1, 0, 192, 127, 1, 0, 0, 0, 0, 0, 248, 127];
    for pass in 0..258usize {{
        for k in 0..{width}usize {{
            data[k] = if pass == 256 {{ edge[k % 16] }}
                else if pass == 257 {{ 0xff }} else {{ (pass + k * 53) as u8 }};
        }}
        // Every bit pattern is valid for these fixed-width vector lanes.
        let v = unsafe {{ core::mem::transmute::<[u8; {width}], {ty}>(data) }};
        let a = pass_{i}(v);
        let b = pass_{i}(v);
        {formatting}
        let first = unsafe {{ core::mem::transmute::<{ty}, [u8; {width}]>(a) }};
        let second = unsafe {{ core::mem::transmute::<{ty}, [u8; {width}]>(b) }};
        assert!(first == data && second == data);
    }}
    println!("{name} {width} 258");
}}
""")
        calls.append(f"test_{i}();")
    return "".join(functions) + "fn main() {\n" + "\n".join(calls) + "\n}\n"


def main(run):
    label, types = dependency(run)
    body = source(types)
    expected = "".join(f"{n} {s} 258\n" for n,s in [*types, ("__m128i",128)]).encode()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="vector_") as stage):
        rust = Path(tmp) / "control"
        code = rust.with_suffix(".rs")
        code.write_text("use core::arch::x86_64::*;\n" + body)
        subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-O", code, "-o", rust], check=True)
        payload = ("use rt_simd::x86_64::*;\n" + body).encode()
        rattle, proved = binary(Path(stage), "vector_bits", payload, [label])
        for exe in (rust, rattle):
            for _ in range(2):
                result = subprocess.run([exe], check=True, capture_output=True)
                if result.stdout != expected or result.stderr:
                    raise ValueError(f"unexpected vector observation from {exe}")
        if dependency(run) != (label, types):
            raise ValueError("generated inputs changed")
        print(json.dumps(dict(label=label, types=len(types), patterns=(len(types)+1)*258, debug_checks=15,
                              body=sha256(body.encode()).hexdigest(), verdict=proved)))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
