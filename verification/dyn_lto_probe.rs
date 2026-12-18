// Compare complete rows through Bald's public resolution path.
use bald_input_types::LazySym;
use bald_lto_abi::{LocalHandle, PluginId, PluginSym};
use bald_lto_comdat::Place;
use bald_lto_resolution::{ClaimMode, ClaimedFile, NativeSymbols, ResolutionOptions, build_resolutions};

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--codes") {
        for (name, code) in [
            ("UNDEF", bald_lto_abi::LDPR_UNDEF),
            ("PREVAILING_DEF", bald_lto_abi::LDPR_PREVAILING_DEF),
            ("PREVAILING_DEF_IRONLY", bald_lto_abi::LDPR_PREVAILING_DEF_IRONLY),
            ("PREEMPTED_REG", bald_lto_abi::LDPR_PREEMPTED_REG),
            ("PREEMPTED_IR", bald_lto_abi::LDPR_PREEMPTED_IR),
            ("RESOLVED_IR", bald_lto_abi::LDPR_RESOLVED_IR),
            ("RESOLVED_EXEC", bald_lto_abi::LDPR_RESOLVED_EXEC),
            ("RESOLVED_DYN", bald_lto_abi::LDPR_RESOLVED_DYN),
            ("PREVAILING_DEF_IRONLY_EXP", bald_lto_abi::LDPR_PREVAILING_DEF_IRONLY_EXP),
        ] {
            println!("{name} {code}");
        }
        return;
    }
    let mut seed = 0x278a566c1u64;
    for a in 0..5 {
        for b in 0..5 {
            for n in 0..4 {
                for probe in 0..3 {
                    for _ in 0..32 {
                        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        let mask = (seed >> 28) as usize;
                        run(a, b, n, probe, mask);
                    }
                }
            }
        }
    }
}

fn run(a: u8, b: u8, n: u8, probe: u8, mask: usize) {
    let bit = |i: usize| mask & (1 << i) != 0;
    let lld = bit(0);
    let make = |i: usize, kind: u8| {
        let mut file = ClaimedFile {
            id: PluginId(usize::from(bit(1) && i == 1) as _).claim(LocalHandle(i as _)),
            mode: ClaimMode::Loaded,
            name: "claim",
            position: Place { index: if i == 0 { 1 } else { 3 }, extracted: if bit(2) { (2 - i) as u32 } else { 0 } },
            symbols: vec![PluginSym {
                name: b"x".to_vec(),
                kind,
                visibility: 0,
                size: if bit(3 + i) { 8 } else { 4 },
                has_comdat: false,
            }],
            excluded: bit(5 + i),
        };
        if i == 1 {
            file.mode = match probe {
                1 => ClaimMode::GccProbe,
                2 => ClaimMode::LlvmProbe,
                _ => ClaimMode::Loaded,
            };
        }
        file
    };
    let claimed = [make(0, a), make(1, b)];
    let mut native = NativeSymbols::default();
    native.lld = lld;
    if bit(7) {
        native.dynamic.insert(b"x");
    }
    if bit(7) && bit(8) {
        native.dynamic_commons.insert(b"x");
    }
    if bit(9) {
        native.redefined.insert(b"x");
    }
    if bit(10) {
        native.shared_references.insert(b"x", 2);
    }
    if bit(11) {
        native.record(LazySym::WeakUndef(b"x"), "ref", Place::at(4), true);
    }
    if n != 0 {
        let s = match n {
            1 => LazySym::Def(b"x"),
            2 => LazySym::Common(b"x"),
            _ => LazySym::StrongDef(b"x"),
        };
        if bit(12) {
            native.after_plugin.insert(2);
        }
        native.record(s, "native", Place::at(2), bit(13));
    }
    let options = ResolutionOptions {
        exports_all: bit(14),
        preserve_all: bit(15),
        allow_multiple_definitions: bit(16),
        duplicate_warnings: None,
        lld,
        comdats: None,
        demangle: false,
        version_script: None,
        dynamic_list: None,
    };
    match build_resolutions(&claimed, &native, options) {
        Ok(r) => println!("{a} {b} {n} {probe} {mask} {} {}", r.rows()[0].1[0], r.rows()[1].1[0]),
        Err(_) => println!("{a} {b} {n} {probe} {mask} 0 0"),
    }
}
