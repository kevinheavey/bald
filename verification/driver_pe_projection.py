"""Typed PeArgs places shared by the two GNU parser MIR checks."""
import re

from proof_mir import ROOT, check


# Include witnesses for stale slots. In particular neither of the two
# optional flags before no_default_libraries is a Boolean MIR operand.
TYPES = {
    "msvc_c2": "bool", "msvc_bc26": "bool", "msvc_cache_disabled": "bool",
    "msvc_profile": "Option<MsvcProfile>",
    "lto_tuning": "bald_llvm_lto_types::Tuning", "machine": "Option<u16>",
    "provisional_sysroot_dirs": "Vec<PathBuf>",
    "excluded_modules": "Vec<String>", "leading_underscore": "Option<bool>",
    "large_address_aware": "Option<bool>", "no_default_libraries": "bool",
    "lld_link": "bool", "native_msvc": "bool", "terminal_server_aware": "Option<bool>",
}


def slots(source):
    """Count declaration indices, failing closed on cfg or unparsed fields."""
    body, = re.findall(r"^pub struct PeArgs \{\n(.*?)^}", source, re.M | re.S)
    fields = {}
    for line in body.splitlines():
        line = line.partition("//")[0].strip()
        if not line:
            continue
        field = re.fullmatch(r"pub (\w+): ((?:[\w<>(), &']|::)+),", line)
        check(field, f"unsupported PeArgs declaration: {line}")
        name, ty = field.groups()
        check(name not in fields, f"duplicate PeArgs.{name}")
        fields[name] = len(fields), ty
    for name, ty in TYPES.items():
        check(name in fields and fields[name][1] == ty, f"expected PeArgs.{name}: {ty}")
    return {name: fields[name][0] for name in TYPES}


SLOTS = slots((ROOT / "crates/bald-args-pe/src/lib.rs").read_text())


def place(local, name):
    ty = TYPES[name]
    mir = {
        "bool": "bool",
        "Option<u16>": "std::option::Option<u16>",
        "Option<bool>": "std::option::Option<bool>",
        "Vec<String>": "std::vec::Vec<std::string::String>",
    }[ty]
    return f"((_{local}.9: bald_args_pe::PeArgs).{SLOTS[name]}: {mir})"
