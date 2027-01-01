"""Keep the release compression tests and their real Par entry points."""
from collections import Counter
import json
import re

import be64_source
import elf32_source
import native_compression
import section_source
from section_source import checked, once
import shard_release as release
from shard_release import section
from verified import package
import zlib_split_source
import zstd_reader

CRATES = release.REPO / "crates"
DECODE = "bald_input_decompress"
ELF = "bald_input_elf32"
SUPPORT = "bald_test_support_par"
ENCODE = "bald_debug_compress"
DEPS = {
    SUPPORT: ["bald-par", "rayon"],
    DECODE: ["anyhow", "bald-binary-read", "bald-elf-abi", "bald-elf-types", "bald-error", "bald-par",
             "libdeflater", "memchr", "miniz_oxide", "rayon", "rustc_hash", "ruzstd", "zlib_rs", "zstd_safe"],
    ENCODE: ["adler2", "bald-binary-read", "bald-par", "memchr", "miniz_oxide", "rayon", "ruzstd", "zstd_safe"],
    ELF: ["anyhow", "bald-binary-read", "bald-elf-abi", "bald-elf-types", "bald-elf-byteorder",
          "bald-elf-loongarch", "bald-error", "bald-par", "bald-reloc-wire", DECODE, "bytemuck", "rustc_hash"],
}
FEATURES = {SUPPORT: [], DECODE: ["native-zlib", "native-zstd"], ELF: [], ENCODE: ["native-zstd"]}
PATHS = {name: CRATES / name.replace("_", "-") / "src/lib.rs" for name in DEPS}
COUNTS = {DECODE: 10, ELF: 4, ENCODE: 9}


def support():
    # Cargo uses all of bald-test-support-par. The focused harnesses only
    # need these two entry points. The Par, pool, join and iterator methods
    # beneath them are all from the generated release libraries.
    raw = checked(PATHS[SUPPORT], "3ae8eb5a3636032436e3473a5c4af1c1a15c76238e7add0793555f42cc78ecb4")
    checked(PATHS[SUPPORT].with_name("affinity.rs"), "dfb489164f1e8c9ecbd54dd790cef52fc1dd29e8853f72b6de8fc0215a91ee4c")
    return ("use bald_par::Par;\n" + section(raw, "pub fn par<R>", "\n}") + "\n}\n"
            + section(raw, "pub fn install<R: Send>", "\n}") + "\n}\n")


def sections():
    # Both policy bits default to false. Exactly one test requests
    # deferred debug data. The production arena remains in the Rust run.
    checked(CRATES / "bald-input-storage/src/lib.rs", "41ce31ef228bcc035ae13ff51ef7fcc001380302c12e53f5cc3d99cdfc7fd766")
    checked(CRATES / "bald-input-policy/src/lib.rs", "bbee30fab90ff24b807668b81713f47881d97570217c02fd20294041bd9d2511")
    raw = checked(PATHS[DECODE].with_name("sections.rs"), section_source.SECTIONS)
    types = checked(CRATES / "bald-elf-types/src/lib.rs", release.FILES["elf-types"])
    parser = section_source.parser(release.REPO, types, translated_pool=True)
    tests = raw[raw.index("#[cfg(test)]"):]
    tests = once(tests, "Inputs, LinkStorage,", "Inputs,")
    tests = once(tests, """let storage = LinkStorage::new();
            storage.set_section_policy(false, true);""", "let storage = crate::policy(true, false);")
    tests = once(tests, "let storage = LinkStorage::new();", "let storage = crate::policy(false, false);")
    if not parser.endswith("}") or tests.count("#[test]") != 2:
        raise ValueError("review section tests")
    return parser[:-1] + "\n" + tests + "}\n"


def records(code):
    abi = checked(CRATES / "bald-elf-abi/src/lib.rs", release.FILES["elf-abi"])
    fields = dict(re.findall(r"^    pub (sh_\w+): (u32|u64),$", section(abi, "pub struct Shdr {", "\n}"), re.M))
    reads, writes = Counter(), Counter()

    def load(match):
        reads[match[1]] += 1
        return f".{match[1]}.__bald_load_integer()"

    def store(match):
        key, value = match.groups()
        writes[key] += 1
        return f"{key}: bald_elf_abi::__BaldWire{fields[key].upper()}::__bald_store_integer({value}),"

    code = re.sub(r"\.(sh_\w+)\b", load, code)
    code = re.sub(r"\b(sh_\w+): ([^,\n]+),", store, code)
    code = once(code, "header.sh_size.__bald_load_integer() -= 4;",
                "header.sh_size = bald_elf_abi::__BaldWireU64::__bald_store_integer("
                "header.sh_size.__bald_load_integer() - 4);")
    if (reads != dict(sh_flags=6, sh_type=3, sh_size=3, sh_name=2, sh_addralign=1, sh_offset=1)
            or len(fields) != 10 or writes != {**dict.fromkeys(fields, 2), "sh_flags": 4, "sh_name": 3, "sh_size": 3}
            or fields["sh_size"] != "u64"):
        raise ValueError(("review test header operations", reads, writes))
    # std::ptr::eq on slices compares both the pointer and metadata.
    return once(code, "std::ptr::eq(a, b)", "a.len() == b.len() && a.as_ptr() == b.as_ptr()")


def decoder(labels):
    raw = zlib_split_source.decoder()
    # Omit only the arena-requiring public retain wrapper. Restore
    # section_data and all eight inline unit tests with their native cfgs.
    body = raw[:raw.index("use bald_input_storage::LinkStorage;")] + raw[raw.index("/// Logical size"):]
    body = once(body, "pub mod sections;", "")
    if body.count("#[test]") != 8:
        raise ValueError("review decoder tests")
    result = zstd_reader.project(body + "\n" + sections())
    if labels is None:
        return result
    outputs = native_compression.byte_sinks(package(labels["zstd_safe"], "zstd_safe"))
    return native_compression.slice_calls(records(result), outputs)


def elf_tests(packed):
    raw = checked(PATHS[ELF], release.FILES["input-elf32"])
    tests = raw[raw.index("#[cfg(test)]"):]
    tests = once(tests, "let storage = LinkStorage::new();\n            //",
                 "let storage = ImagePolicy { relocatable: true };\n            //")
    tests = once(tests, "            storage.set_relocatable_output(true);\n", "")
    if tests.count("#[test]") != 4 or tests.count("let storage = LinkStorage::new();") != 2:
        raise ValueError("review ELF32 tests")
    tests = tests.replace("let storage = LinkStorage::new();", "let storage = ImagePolicy { relocatable: false };")
    tests = once(tests, "bald_input_be64::transcode(par, &storage,", "bald_input_be64::transcode(par,")
    tests = once(tests, "(widened, 40)", "(&widened, 40)")
    tests = once(tests, "(widened, shoff", "(&widened, shoff")
    if packed:
        fields = Counter()

        def load(match):
            fields[match[1]] += 1
            return f".{match[1]}.__bald_load_integer()"

        keys = ("e_type", "e_shoff", "sh_offset", "st_name", "st_shndx", "st_value", "r_offset", "r_info", "r_addend")
        tests = re.sub(r"\.(" + "|".join(keys) + r")\b", load, tests)
        if fields != {**dict.fromkeys(keys, 1), "sh_offset": 4}:
            raise ValueError(("review ELF32 packed reads", fields))
    return tests


def elf(packed):
    # Link the same standalone projected decompressor in the two focused
    # runs. Use the complete BE64 projection for the second class.
    image = elf32_source.projection(release.REPO, translated_pool=True)
    if packed:
        image = elf32_source.packed(image, release.REPO, external_reloc=True)
    image = section(image, "use anyhow::{Context", "\n}\nuse widening::widen_object;")
    image = once(image, "use bald_error_core::{ErrorKind, marker_kind}; use crate as bald_input_decompress;", "")
    image = once(image, section(image, "pub fn widen_object(", "// Always inlined:"), "")
    be = section(be64_source.project(packed), "mod be64 {", "use be64::InPlace")
    # The full caller passes these on to the PPC64-only operation. In
    # this projection that operation fails explicitly instead.
    boundary = 'panic!("PPC64 rewriting outside focused client")'
    be = once(be, boundary, "let _ = (code_aliases, lld);\n        " + boundary)
    image = once(image, section(image, "mod bald_input_be64 {", "use bald_binary_read::endian"),
                 once(be, "mod be64 {", "mod bald_input_be64 {"))
    return image + "\n" + elf_tests(packed)


def stored():
    return checked(PATHS[ENCODE].with_name("stored.rs"), release.STORED)


def store():
    return checked(PATHS[ENCODE].with_name("store.rs"),
                   "0832d0fb7a74048adfb4302f8cc67774daa0ef4869a8043391663ad0a4f984a5")


def encoder(*, exact):
    # Reuse depends on the persistent cache. Keep all direct encoder,
    # stored-block and input-reference tests. The Rust baseline runs the
    # six original reuse tests separately too.
    path = PATHS[ENCODE]
    code = checked(path, release.FILES["debug-compress"])
    checked(path.with_name("reuse.rs"), "21f9e3e7b11d4ba04ffdc3717596e1204121416bc5931d5372ac40fb677ad8b3")
    checked(path.parent / "reuse/tests.rs", "6704e0ea50b94ed1e8088d0ddb4613a9fdbde478fc8f74a81b368519ca4e1aba")
    tests = checked(path.parent / "store/tests.rs", "fb197b9b82d154cceadf098062b1e48480e60b886f4e71ab84b1c94ee394f552")
    records = once(store(), "mod tests;", "mod tests {\n" + tests + "\n}")
    code = once(code, "pub mod reuse;", "")
    code = once(code, "mod store;", "mod store {\n" + records + "\n}")
    code = once(code, "mod stored;", "mod stored {\n" + stored() + "\n}")
    code = once(code, "#[cfg(kani)]\nmod proofs;", "")
    if (code.count("#[test]") != 9 or code.count("assert!(actual.capacity() <= expected.capacity());") != 1):
        raise ValueError("review compression test inventory")
    if exact:
        # Rust allocates seven on slice.to_vec(). Stock Rattle extends
        # an empty Vec and gets eight. Subsequent reserve doubles it
        # to sixteen while clone() starts at seven and grows to fourteen.
        # Match Rust's initial allocation. Keep the assertion verbatim.
        code = once(code, r'b"prefix\0".to_vec()', r'''{
                    let prefix = b"prefix\0";
                    let mut v = Vec::with_capacity(prefix.len());
                    v.extend_from_slice(prefix);
                    v
                }''')
    return code


def sources(labels=None):
    return {SUPPORT: support(), DECODE: decoder(labels), ELF: elf(labels is not None), ENCODE: encoder(exact=True)}


def stage(root, labels, code):
    targets = dict(labels)
    for name, dependencies in DEPS.items():
        path = root / name
        (path / "src").mkdir(parents=True)
        (path / "src/lib.rs").write_text(code[name])
        libs = json.dumps(["//library/std", *(targets[k] for k in dependencies)])
        tests = [] if name == SUPPORT else [targets[SUPPORT]]
        rules = ('load("//bazel:rules.bzl", "rattle_library", "rattle_test")\n'
                 f'rattle_library(name="{name}", crate_edition="2024", const_eval=True, debug_assertions=False, '
                 f'crate_features={json.dumps(FEATURES[name])}, deps={libs}, test_deps={json.dumps(tests)})\n')
        if tests:
            rules += (f'rattle_test(name="suite", crate=":{name}", proved=False, cc_deps=[], '
                      'foreign_stack=2*1024*1024, o3=True, fallback=False)\n')
        (path / "BUILD.bazel").write_text(rules)
        targets[name] = f"//{root.name}/{name}"
        if name == ENCODE:
            # The unmodified capacity assertion must still reject the
            # stock test setup. Recheck this when the standard library changes.
            stock = root / "stock" / name
            (stock / "src").mkdir(parents=True)
            (stock / "src/lib.rs").write_text(encoder(exact=False))
            (stock / "BUILD.bazel").write_text(rules)
