use std::fs;
use std::path::{Path, PathBuf};

use super::repairs::{Gate, Observation, Runtime, Trial, path};

const MODES: [&str; 2] = ["gnu", "lld"];
const ENTRY: &[u8] =
    b".globl _start\n.text\n_start: mov $7,%edi; mov $60,%eax; syscall\n.section .note.GNU-stack,\"\",@progbits\n";
const LAYOUT: &[u8] = b"ENTRY(_start) SECTIONS { . = 0x400000; .text : { *(.text) } . = 0x401000; .data : { ";
const DECOY: &[u8] = b"decoy";
const VALUES: [(&str, &[u8], &[u8]); 7] = [
    ("empty", b"", b"\0"),
    ("ascii", b"hello", b"hello\0"),
    ("unicode", "café".as_bytes(), "café\0".as_bytes()),
    ("replacement", "�".as_bytes(), "�\0".as_bytes()),
    ("ff", b"x\xffz", b"x\xffz\0"),
    ("80", b"x\x80z", b"x\x80z\0"),
    ("c3", b"x\xc3z", b"x\xc3z\0"),
];
const NUL_VALUES: [(&str, &[u8], &[u8]); 6] = [
    ("nul-first", b"\0ab", b"\0"),
    ("nul-middle", b"a\0b", b"a\0"),
    ("nul-last", b"ab\0", b"ab\0"),
    ("nul-repeated", b"a\0b\0c", b"a\0"),
    ("escaped-zero", br"a\000b", b"a\0b\0"),
    ("escaped-byte", br"a\377b", b"a\xffb\0"),
];

fn bool_name(value: bool) -> &'static str {
    if value { "True" } else { "False" }
}

fn quoted(bytes: &[u8]) -> Vec<u8> {
    [b"\"", bytes, b"\""].concat()
}

fn include(file: &Path, suffix: &[u8]) -> Vec<u8> {
    [b"INCLUDE \"", file.as_os_str().as_encoded_bytes(), b"\"", suffix].concat()
}

fn version_flags<'a>(route: &str, direct: &'a Path, inline: &'a Path, include: &'a Path) -> Vec<&'a str> {
    let mut flags = vec!["-shared", "-soname", "fixture.so"];
    let selection = match route {
        "standalone" => &["--version-script", path(direct)][..],
        "direct" => &["-T", path(inline)][..],
        "include" => &["-T", path(include)][..],
        "positional" => &[path(inline)][..],
        _ => unreachable!("{route}"),
    };
    flags.extend(selection);
    flags
}

pub(super) fn version(gate: &mut Gate) {
    for mode in MODES {
        for route in ["standalone", "direct", "include", "positional"] {
            for (label, name, comment, version_name) in [
                ("ff", &b"probe_\xff"[..], &b""[..], &b"VER_\xff"[..]),
                ("ff-head", &b"\xffprobe"[..], &b""[..], &b"VER_\xff"[..]),
                ("c3", &b"\xc3probe"[..], &b""[..], &b"VER_\xc3"[..]),
                ("c3-tail", &b"probe_\xc3"[..], &b""[..], &b"VER_\xc3"[..]),
                ("ascii", &b"probe_ascii"[..], &b""[..], &b""[..]),
                ("unicode", "probe_é".as_bytes(), &b""[..], "VER_é".as_bytes()),
                ("replacement", "probe_�".as_bytes(), &b""[..], "VER_�".as_bytes()),
                ("hash", &b"probe_ascii"[..], &b"# raw \xff }\n"[..], &b""[..]),
                ("block", &b"probe_ascii"[..], &b"/* raw \xc3 } */"[..], &b""[..]),
            ] {
                for glob in [false, true] {
                    let selected = if glob && mode == "lld" { [name, b"_suffix"].concat() } else { name.to_vec() };
                    let token = match (glob, mode) {
                        (true, "lld") => [name, b"*"].concat(),
                        (true, _) => b"*probe*".to_vec(),
                        (false, _) => name.to_vec(),
                    };
                    let assembly = [
                        &b".text\n.byte 0x90\n.globl \""[..],
                        &selected,
                        b"\"\n.type \"",
                        &selected,
                        b"\",@function\n\"",
                        &selected,
                        b"\": mov $7,%eax; ret\n.globl decoy\n.type decoy,@function\ndecoy: mov $11,%eax; ret\n",
                        b".section .note.GNU-stack,\"\",@progbits\n",
                    ]
                    .concat();
                    let directory =
                        gate.directory(&format!("version-{mode}-{route}-{label}-{}", bool_name(glob)), &assembly);
                    let version =
                        if mode == "lld" && !version_name.is_empty() { quoted(version_name) } else { b"VER".to_vec() };
                    let direct = directory.join("version.ver");
                    let inline = directory.join("version.ld");
                    let included = directory.join("include.ld");
                    for (edit, chosen) in [token.as_slice(), DECOY, token.as_slice()].into_iter().enumerate() {
                        let pattern =
                            if glob && mode == "gnu" && chosen != DECOY { chosen.to_vec() } else { quoted(chosen) };
                        let body = [comment, &version, b" { global: ", &pattern, b"; local: *; };\n"].concat();
                        fs::write(&direct, &body).unwrap();
                        fs::write(&inline, [&b"VERSION {\n"[..], &body, b"}\n"].concat()).unwrap();
                        fs::write(&included, include(&inline, b"\n")).unwrap();
                        let lookup = if chosen == DECOY { DECOY } else { &selected };
                        gate.link(Trial {
                            family: "VERSION",
                            mode,
                            directory: &directory,
                            edit,
                            flags: &version_flags(route, &direct, &inline, &included),
                            observation: Observation::Shared { function: Some(lookup) },
                            runtime: Runtime::Shared {
                                symbol: lookup,
                                version: Some(&version),
                                result: if lookup == DECOY { 11 } else { 7 },
                            },
                            failed_message: None,
                            warning: None,
                        });
                    }
                }
            }
        }
    }
}

fn grammar_trial(gate: &mut Gate, mode: &str, route: &str, directory: &Path, anonymous: bool, bodies: &[&str]) {
    let direct = directory.join("grammar.ver");
    let inline = directory.join("grammar.ld");
    let included = directory.join("include.ld");
    for (edit, body) in bodies.iter().enumerate() {
        let node = if anonymous { "" } else { "V1" };
        let grammar = format!("{node} {{ {body} }};");
        fs::write(&direct, &grammar).unwrap();
        fs::write(&inline, format!("VERSION {{{grammar}}}")).unwrap();
        fs::write(&included, include(&inline, b"")).unwrap();
        gate.link(Trial {
            family: "version-grammar",
            mode,
            directory,
            edit,
            flags: &version_flags(route, &direct, &inline, &included),
            observation: Observation::Shared { function: None },
            runtime: Runtime::Shared { symbol: b"probe", version: None, result: 7 },
            failed_message: None,
            warning: None,
        });
    }
}

pub(super) fn grammar(gate: &mut Gate) {
    let bodies = [
        "",
        "plain;",
        "global: plain; local: decoy;",
        "global: ;",
        "local: ;",
        ";",
        "global: plain;;",
        "global: plain; local: ;",
        "global:",
        "local:",
        "global: plain; local:",
        "global: plain; global: decoy;",
        "local: plain; global: decoy;",
        "global: plain; local: decoy; global: other;",
        "plain; global: decoy;",
        "global: local: decoy;",
        r#"extern "C++" {};"#,
        r#"global: extern "C++" {;};"#,
        r#"global: extern "C++" {"foo()";;};"#,
        r#"global: extern "C++" {"foo()"};"#,
        r#"global: extern "C++" {"foo()";}; local: decoy;"#,
        "global: plain; local: decoy;",
    ];
    let mut assembly = String::from(".text\n.byte 0x90\n");
    for name in ["probe", "plain", "decoy", "other", "_Z3foov"] {
        assembly.push_str(&format!(".globl {name}\n.type {name},@function\n{name}: mov $7,%eax; ret\n"));
    }
    assembly.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    let semicolon = format!("{assembly}.text\n.globl \";\"\n.type \";\",@function\n\";\": mov $7,%eax; ret\n");
    for mode in MODES {
        for route in ["standalone", "direct", "include"] {
            for anonymous in [false, true] {
                let name = format!("grammar-{mode}-{route}-{}", bool_name(anonymous));
                let directory = gate.directory(&name, assembly.as_bytes());
                grammar_trial(gate, mode, route, &directory, anonymous, &bodies);
                let directory = gate.directory(&format!("{name}-semicolon-defined"), semicolon.as_bytes());
                grammar_trial(
                    gate,
                    mode,
                    route,
                    &directory,
                    anonymous,
                    &[r#"global: extern "C++" {;};"#, r#"global: extern "C++" {"foo()";;};"#],
                );
            }
        }
    }
}

fn asciz(gate: &mut Gate, mode: &str, route: &str) {
    for (label, value, expected) in VALUES.into_iter().chain(NUL_VALUES) {
        let directory = gate.directory(&format!("asciz-{mode}-{route}-{label}"), ENTRY);
        for (edit, (operand, emitted)) in
            [(value, expected), (&b"changed"[..], &b"changed\0"[..]), (value, expected)].into_iter().enumerate()
        {
            let emitted = if mode == "gnu" { emitted } else { b"" };
            let tail = 1 + emitted.len();
            let assembly = format!(
                ".globl _start\n.text\n_start: cmpb $0xa5, blob+{tail}(%rip)\njne fail\nmov $7,%edi\njmp done\n\
                 fail: mov $11,%edi\ndone: mov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n"
            );
            gate.compile(&directory, assembly.as_bytes());
            let body = directory.join("body.ld");
            let layout = directory.join("layout.ld");
            let contents = [&b"blob = .; BYTE(0x5a); ASCIZ \""[..], operand, b"\" tail = .; BYTE(0xa5);"].concat();
            fs::write(&body, &contents).unwrap();
            let command = if route == "direct" { contents } else { include(&body, b"") };
            fs::write(&layout, [LAYOUT, &command, b" } }"].concat()).unwrap();
            let data = [&b"\x5a"[..], emitted, b"\xa5"].concat();
            gate.link(Trial {
                family: "ASCIZ",
                mode,
                directory: &directory,
                edit,
                flags: &["-T", path(&layout)],
                observation: Observation::Data { expected: &data, tail: Some(tail as u64) },
                runtime: Runtime::ExitSeven,
                failed_message: None,
                warning: None,
            });
        }
    }
}

fn assertions(gate: &mut Gate, mode: &str, route: &str) {
    for context in ["top", "body", "expression"] {
        for (label, value, _) in VALUES {
            let directory = gate.directory(&format!("assert-{mode}-{route}-{context}-{label}"), ENTRY);
            for (edit, (condition, message)) in [(1, &b"initial"[..]), (0, value), (1, value)].into_iter().enumerate() {
                let prefix = if context == "expression" { "chosen = " } else { "" };
                let prefix = format!("{prefix}ASSERT({condition}, \"");
                let command = [prefix.as_bytes(), message, b"\");"].concat();
                let (top, inner) =
                    if context == "top" { (command.as_slice(), &[][..]) } else { (&[][..], command.as_slice()) };
                let script = [top, LAYOUT, b"BYTE(0x41); ", inner, b"BYTE(0x5a); } }"].concat();
                let body = directory.join("body.ld");
                let layout = directory.join("layout.ld");
                fs::write(&body, &script).unwrap();
                fs::write(&layout, if route == "direct" { script } else { include(&body, b"") }).unwrap();
                gate.link(Trial {
                    family: "ASSERT",
                    mode,
                    directory: &directory,
                    edit,
                    flags: &["-T", path(&layout)],
                    observation: Observation::Data { expected: b"AZ", tail: None },
                    runtime: Runtime::ExitSeven,
                    failed_message: (condition == 0).then_some(message),
                    warning: None,
                });
            }
        }
    }
}

pub(super) fn strings(gate: &mut Gate) {
    for mode in MODES {
        for route in ["direct", "include"] {
            asciz(gate, mode, route);
            assertions(gate, mode, route);
        }
    }
}

pub(super) fn build_ids(gate: &mut Gate) {
    let mut cases = Vec::new();
    for style in
        ["nonexistent", "0x", "0x1", "0x123", "0xgg", "0x12gg", "0X12", "none", "sha1", "md5", "0x12", "0x1234"]
    {
        for suffix in ["", " --fatal-warnings"] {
            cases.push(format!("--build-id={style}{suffix}"));
        }
    }
    cases.extend(
        [
            "--build-id=bad --build-id=0x12",
            "--build-id=bad --build-id=none",
            "--build-id=bad --build-id",
            "--build-id=0x12 --build-id=bad",
            "--build-id=bad -w",
            "-w --build-id=bad",
            "--build-id=bad --no-warnings",
            "--no-warnings --build-id=bad",
            "--build-id=bad --fatal-warnings -w",
            "--fatal-warnings --build-id=bad --no-fatal-warnings",
            "--build-id=0x12",
        ]
        .map(str::to_owned),
    );
    for mode in MODES {
        for partial in [false, true] {
            let directory = gate.directory(&format!("build-id-{mode}-{}", bool_name(partial)), ENTRY);
            let response: PathBuf = directory.join("options.rsp");
            for (edit, options) in cases.iter().enumerate() {
                fs::write(&response, options).unwrap();
                let selected =
                    options
                        .split_whitespace()
                        .rev()
                        .find_map(|option| {
                            if option == "--build-id" { Some("sha1") } else { option.strip_prefix("--build-id=") }
                        })
                        .unwrap();
                let valid = matches!(selected, "none" | "sha1" | "md5" | "0x12" | "0x1234");
                let warning = mode == "gnu"
                    && !valid
                    && !options.split_whitespace().any(|option| matches!(option, "-w" | "--no-warnings"));
                let descriptor_length = match selected {
                    "sha1" => Some(20),
                    "md5" => Some(16),
                    _ => None,
                };
                let at = format!("@{}", response.display());
                let flags = if partial { &["-r", at.as_str()][..] } else { &[at.as_str()][..] };
                gate.link(Trial {
                    family: "build-ID",
                    mode,
                    directory: &directory,
                    edit,
                    flags,
                    observation: Observation::BuildId { partial, descriptor_length },
                    runtime: if partial { Runtime::None } else { Runtime::ExitSeven },
                    failed_message: None,
                    warning: Some(warning),
                });
            }
        }
    }
}
