"""Check the GNU C contract shared by the signal installer, handler and thread mask guard."""
import re

STAGE = "bald-output-stage"
EXIT = "bald-process-lifetime"
VERSION = "GLIBC_2.2.5"


def signatures(abi):
    declarations = abi["declarations"]
    for key, item in {
            "PROT_READ": "pub const PROT_READ: i32 = 1;", "PROT_WRITE": "pub const PROT_WRITE: i32 = 2;",
            "MAP_SHARED": "pub const MAP_SHARED: i32 = 1;",
            "MAP_FAILED": "pub const MAP_FAILED: *mut ::core::ffi::c_void = (!0usize) as *mut ::core::ffi::c_void;",
            "c_int": "pub use ::core::ffi::c_int;", "c_ulong": "pub use ::core::ffi::c_ulong;",
            "pid_t": "pub type pid_t = i32;"}.items():
        if declarations[key]["item"] != item or declarations[key]["symbol"] is not None:
            raise ValueError(f"changed alias or map constant {key}")
    constants = {"SIGBUS": 7, "SIGHUP": 1, "SIGINT": 2, "SIGTERM": 15, "SIG_BLOCK": 0, "SIG_SETMASK": 2,
                 "SYS_rt_sigprocmask": 14, "F_SETLEASE": 1024, "F_WRLCK": 1, "F_UNLCK": 2, "SIGCHLD": 17,
                 "SIG_DFL": 0, "SIG_ERR": (1 << 64) - 1}
    for name, value in constants.items():
        ty = "usize" if name in ("SIG_DFL", "SIG_ERR") else "i64" if name.startswith("SYS_") else "i32"
        item = declarations[name]
        if item["item"] != f"pub const {name}: {ty} = {value};" or item["symbol"] is not None:
            raise ValueError(f"changed constant {name}")
    for name, signature in {
            "mmap": "(v0: *mut ::core::ffi::c_void, v1: usize, v2: i32, v3: i32, v4: i32, v5: i64) -> *mut ::core::ffi::c_void",
            "sigaction": "(v0: i32, v1: *const crate::sigaction, v2: *mut crate::sigaction) -> i32",
            "signal": "(v0: i32, v1: usize) -> usize", "raise": "(v0: i32) -> i32", "_exit": "(v0: i32) -> !",
            "unlink": "(v0: *const i8) -> i32"}.items():
        entry = declarations[name]
        expected = dict(version=VERSION, ifunc=False, weak=name not in ("raise", "_exit"))
        if (entry["symbol"] != expected or entry.get("variadic")
                or entry["item"] != f'unsafe extern "C" {{ pub fn {name}{signature}; }}'):
            raise ValueError(f"unexpected declaration for {name}")
    for name, size, offsets in [("sigset_t", 128, {"__val": 0}),
                                 ("sigaction", 152, {"sa_sigaction": 0, "sa_mask": 8, "sa_flags": 136,
                                                     "sa_restorer": 144})]:
        fields = declarations["type::sigaction" if name == "sigaction" else name]["item"]
        layout = [f"size_of::<{name}>() == {size}", f"align_of::<{name}>() == 8"]
        layout.extend(f"offset_of!({name}, {field}) == {at}" for field, at in offsets.items())
        if (fields.count(f"#[repr(C)]\npub struct {name} {{") != 1
                or any(fields.count(f"const _: () = assert!(::core::mem::{test});") != 1 for test in layout)):
            raise ValueError(f"changed layout for {name}")
    forwarded = abi["forwarded_consumers"][EXIT]
    if (forwarded["via"] != ["nix"]
            or forwarded["uses"] != ["SIGCHLD", "SIG_DFL", "SIG_ERR", "_exit", "c_int", "raise", "signal"]
            or not {"type::sigaction", "sigset_t", "unlink"} <= set(abi["consumers"]["nix"]["uses"])):
        raise ValueError("unexpected signal re-export")
    uses = abi["consumers"][STAGE]["uses"]
    fixed = (set(constants) - {"SIGCHLD", "SIG_DFL", "SIG_ERR"}) | {
        "c_int", "c_ulong", "pid_t", "sigaction", "sigset_t", "type::sigaction"}
    if not fixed <= set(uses) or len(uses) != len(fixed) + 3:
        raise ValueError("unexpected staging imports")
    return variadic({name: declarations[name] for name in set(uses) - fixed})


def variadic(imports):
    aliases = {}
    for name, d in imports.items():
        shape = d["variadic"]
        origin = shape["link_name"]
        if origin not in ("syscall", "fcntl") or not re.fullmatch(origin + r"_rattle_va_\d+", name):
            raise ValueError("unexpected variadic import")
        signature = tuple(shape["promoted"])
        fixed = ["i64"] if origin == "syscall" else ["i32", "i32"]
        words = ", ".join(f"v{i}: {ty}" for i, ty in enumerate([*fixed, *signature]))
        item = (f'unsafe extern "C" {{ #[link_name = "{origin}"] pub fn {name}({words}) -> {fixed[0]}; }}')
        if (shape["fixed"] != len(fixed) or shape["rust_item"] != f"pub use self::{origin} as {name};"
                or d["item"] != item or d["symbol"] != dict(ifunc=False, version=VERSION, weak=origin == "fcntl")
                or signature in aliases):
            raise ValueError(f"wrong variadic shape for {name}")
        aliases[signature] = name
    get = ("i32", "&u64", "&mut u64", "usize")
    put = ("i32", "&u64", "*mut u64", "usize")
    if (aliases.keys() != {get, put, ("i32",)} or not aliases[("i32",)].startswith("fcntl_")
            or not all(aliases[k].startswith("syscall_") for k in [get, put])):
        raise ValueError("expected the two mask calls and one lease signature")
    return aliases[get], aliases[put], aliases[("i32",)]


def shared_graph(abi, proof, entries, units, graph):
    evidence = abi["consumers"][STAGE]["checks"]["shared_records"]
    chain = evidence["via"]
    expected = {"nix", "bald-path-exchange", EXIT, "getrandom", "tempfile", "bald-thread-reservoir",
                "bald-execution", "bald-output-reservation"}
    staged = proof["shared_records"]
    if (len(chain) != len(expected) or set(chain) != expected
            or evidence["declarations"] != {"nix": ["sigaction", "sigset_t"]}
            or evidence["sources"] != {k: units[k.replace("-", "_")]["original_sha256"] for k in expected}
            or evidence["library_mir"].keys() != expected or staged["declarations"] != evidence["declarations"]
            or staged["dependencies"] != {k: entries[k]["label"] for k in expected}
            or len(staged["staged_mir_sha256"]) != 2
            or not all(re.fullmatch("[0-9a-f]{64}", d) for d in staged["staged_mir_sha256"])):
        raise ValueError("changed shared signal records or sources")
    done = set()
    for key in chain:
        digest = evidence["library_mir"][key]
        if not (expected.intersection(graph[key]) <= done and re.fullmatch("[0-9a-f]{64}", digest)):
            raise ValueError("invalid shared record dependency order or compiler check")
        if key in abi["consumers"] and abi["consumers"][key]["checks"]["mir_sha256"][0] != digest:
            raise ValueError("changed direct consumer of shared records")
        for edit in entries[key]["transformations"] or []:
            if edit.get("rule") == "application binding re-export" and edit["library"]["mir_sha256"] != digest:
                raise ValueError("changed module re-export for shared records")
        done.add(key)
