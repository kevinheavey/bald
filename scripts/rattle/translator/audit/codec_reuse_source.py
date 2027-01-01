"""Call the actual cache encoder against a sequence of previous records."""
from pathlib import Path
import json
import bald_codec_source
from section_source import checked, once
from shard_release import section, extracts

CASE = Path(__file__).with_name("codec_reuse")
EXTRA = ["bald_relink_reuse", "bald_input_cache_state", "bald_env", "twox_hash"]
DEPS = ["adler2", "bald-binary-read", "bald-par", "memchr", "miniz_oxide", "rayon", "ruzstd", "twox_hash", "zstd_safe"]


def read(name):
    return (CASE / (name + ".rs")).read_text()


def boundary():
    crates = bald_codec_source.CRATES
    raw = checked(crates / "bald-relink-reuse/src/lib.rs", "95acd79c2fcb6644162c5b56b4b94ba47531c946c2462896401d02ab03024f9e")
    wire = checked(crates / "bald-relink-store/src/lib.rs", "8d60897b9a94fb9e8a460b5fb6331d38f280829983293e1bf96e5706e1f0bbbb")
    fields = [
        "mod bald_relink_reuse {",
        section(wire, "pub const LIMIT:", "const ENTRY:"),
        section(raw, "enum Payload {", "fn report_line("),
        section(raw, "#[derive(Default)]\npub struct Key", "    /// Encode a long list"),
        section(raw, "    pub fn word(", "    /// Encode a value"),
        section(raw, "    pub fn finish(self)", "/// Appends whatever"),
        once(read("observed"), "@RECORD@", section(raw, "    pub fn record_shared(", "    pub fn save(")),
        "}",
    ]
    return "\n".join(fields)


def reuse():
    raw = checked(bald_codec_source.PATHS[bald_codec_source.ENCODE].with_name("reuse.rs"),
                  "21f9e3e7b11d4ba04ffdc3717596e1204121416bc5931d5372ac40fb677ad8b3")
    prefix = section(raw, "use bald_binary_read", "pub struct Cache")
    prefix = once(prefix, "use bald_input_cache_state::CacheRead;", "use crate::bald_relink_reuse;")
    prefix = once(prefix, "use bald_par::{Once, Par};", "use bald_par::Par;")
    return "\n".join([
        "pub mod reuse {", prefix,
        "pub struct Cache;",
        "impl Cache {",
        "    pub fn replay(par: &Par, data: &[u8], level: u8, session: &Session) -> Vec<u8> {",
        "        if level == 255 { Self::cached_zstd(par, data, session) }",
        "        else { Self::cached_zlib(par, data, level, session) }",
        "    }",
        section(raw, "    #[inline(never)]\n    fn cached_zlib(", "    pub fn zstd("),
        section(raw, "    #[inline(never)]\n    fn cached_zstd(", "impl Drop for Cache"),
        "}",
    ])


def output():
    store = bald_codec_source.store().split("#[cfg(test)]")[0]
    return ("mod store {\n" + store + "\n}\n"
            "pub fn packed(source: &[u8], bytes: &[u8]) -> Vec<u8> {\n"
            "    store::pack(source, bytes).unwrap_or_default()\n}\n")


def sources():
    original = "\n".join([read("client"), "mod output {", output(), "}", read("original")])
    encoder = extracts()[4]
    if not encoder.endswith("}"):
        raise ValueError("review encoder wrapper")
    project = "\n".join([read("client"), boundary(), encoder[:-1], output(), reuse(), "}", read("projected")])
    return original, project


def stage(root, labels, code):
    (root / "src").mkdir()
    (root / "src/main.rs").write_text(code)
    libs = json.dumps(["//library/std", *(labels[k] for k in DEPS)])
    (root / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="cache", crate_edition="2024", crate_features=["native-zstd"], '
        'const_eval=True, debug_assertions=False, cc_deps=[], foreign_stack=2*1024*1024, '
        f'proved=False, o3=True, fallback=False, deps={libs})\n')
