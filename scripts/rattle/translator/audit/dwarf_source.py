"""Use the validator's original expansion, compression and DWARF comparisons."""
from pathlib import Path

from section_source import checked, once
from verified import ROOT

CASE = Path(__file__).with_name("dwarf")
REPO = ROOT.parents[2]
FILES = {
    "compression/lib": "4145341c275c91fa8f7a66c74d663034dc2646699edbeda004c88a0d647db13e",
    "compression/fields": "f2926985899b05da329d3ef2f2f32b8de38ee8506a266699a0b47bfae74d440f",
    "compression/codec": "f23c16e87b88e26359001ca299435366a1048661f6196e8f49ad5ccde646074a",
    "compression/replaced": "6c77f72ab221bec095f19f2ac30edba16001895c4a05cd15af475290340aab54",
    "elf/lib": "ee10bbaf9f35d8f690845b9103673f704117303e3a5b45404809b852f2fe4399",
    "invocation/lib": "92e0227825082608a00d4e4633a22c9efae8db213d9e7e93df4d8435b00e4743",
    "bindings/debug": "a060cb7a582a47030043261f0005974b5b7a44abe96b5c709ee061348df4be6a",
}


def sources():
    return {key: checked(REPO / "crates" / ("bald-validate-" + crate) / "src" / (file + ".rs"), digest)
            for key, digest in FILES.items() for crate, file in [key.split("/")]}


def region(text, start, end):
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(("ambiguous validator boundary", start, end))
    return text[text.index(start):text.index(end, text.index(start))]


def module(name, source):
    return "mod " + name + " {\n" + source + "\n}\n"


def build():
    raw = sources()
    driver = (CASE / "drive.rs").read_text()
    # Give the shared driver access to the private decode method from
    # inside its own module. Do not change its visibility or its body.
    codec = raw["compression/codec"] + (CASE / "direct.rs").read_text()
    original = "\n".join([
        module("codec", codec),
        (CASE / "original.rs").read_text(),
        driver,
    ])
    elf = raw["elf/lib"]
    # The caller supplies parsed records. Retain their actual declarations
    # and conversions but leave object file I/O and argument capture outside.
    records = region(elf, "#[derive(Debug)]\npub enum ReadError", "impl Symbol<'_> {") + region(
        elf, "#[derive(Debug, Clone, Copy)]\npub struct Rela", "fn symbols<'a>")
    debug = region(raw["bindings/debug"], "pub fn is_debug(", "fn debug_table(")
    binding = "pub " + module("debug", "use crate::bald_validate_elf::Section;\n" + debug)
    invocation = raw["invocation/lib"]
    flags = region(invocation, "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum Driver",
                   "#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub enum Symbolic")
    members = [s for s in invocation.splitlines() if s.startswith(("    pub driver:", "    pub unchecked:"))]
    if members != ["    pub driver: Driver,", "    pub unchecked: Vec<String>,"]:
        raise ValueError("review compression option inputs")
    flags += "pub struct Invocation {\n" + "\n".join(members) + "\n}\n"
    flags += region(invocation, "pub fn compression(", "impl Invocation {")
    # Keep every path in prepare(), including relocation processing,
    # contributions of replaced objects and merged debug string checks.
    # Address resolution after compression validation has other inputs.
    fields = region(raw["compression/fields"], "use bald_validate_elf::", "/// A shared library: no PT_INTERP.")
    fields = once(fields, "use bald_validate_placement::Locations;", "use bald_validate_bindings::debug::is_debug;")
    local = "use crate::{bald_validate_elf, bald_validate_bindings};\n"
    main = raw["compression/lib"]
    main = once(main, "pub mod codec;", module("codec", codec + local))
    main = once(main, "pub mod fields;", module("fields", fields + local))
    main = once(main, "mod replaced;", module("replaced", raw["compression/replaced"] + local))
    focused = "\n".join([
        main,
        module("bald_validate_elf", records),
        module("bald_validate_bindings", binding),
        module("bald_validate_invocation", flags),
        (CASE / "focused.rs").read_text(),
        driver,
    ])
    return original, focused
