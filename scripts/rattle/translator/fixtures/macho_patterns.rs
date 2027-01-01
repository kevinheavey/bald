//! Byte-valued Mach-O order records and export lists. An object prefix,
//! an architecture filter and a colon in the symbol have different roles.
use bald_args_macho::{MachoArgs, TargetArch, order_file_symbol};
use bald_symbol_pattern::bytes::{BytePattern, PatternSet};

fn order(input: &[u8]) {
    let args = MachoArgs { order_file: Some(vec![BytePattern::new(input.to_vec())]), ..Default::default() };
    let mut out = Vec::new();
    for arch in [
        TargetArch::Arm64,
        TargetArch::Arm64e,
        TargetArch::X86_64,
        TargetArch::X86_64h,
        TargetArch::Armv7,
        TargetArch::Armv7s,
        TargetArch::Armv7k,
    ] {
        let mut records = args.order_for_arch(arch).unwrap();
        let symbol = order_file_symbol(input, arch);
        if let Some(name) = symbol {
            assert!(input.as_ptr_range().contains(&name.as_ptr()));
            assert_eq!(records.len(), 1);
            let record = records.first().unwrap();
            assert!(record.as_bytes().windows(name.len()).any(|v| v == name));
        }
        out.push((symbol, records.pop().map(BytePattern::into_bytes)));
    }
    println!("order {out:?}");
}

fn exports(byte: u8) {
    let data = vec![b'_', byte, b'$'];
    let parsed = BytePattern::parse(data.clone());
    let valid = std::str::from_utf8(&data).is_ok();
    let raw = BytePattern::new(data.clone());
    let mut config = MachoArgs {
        reexported_symbols: Some(vec![BytePattern::from("_r*")]),
        exported_symbols: Some(vec![raw, BytePattern::from("_*c"), BytePattern::from("_x")]),
        ..Default::default()
    };
    assert_eq!(config.byte_policies_fit_snapshot(), valid);
    let exact = config.literal_export_names().map(<[u8]>::to_vec).collect::<Vec<_>>();
    assert_eq!(exact.len(), if b"*?[".contains(&byte) { 1 } else { 2 });
    let patterns = config.export_patterns().cloned().collect::<Vec<_>>();
    assert_eq!(patterns.len(), 4);
    config.exported_symbols = None;
    config.unexported_symbols = Some(vec![BytePattern::new(data.clone())]);
    assert_eq!(config.byte_policies_fit_snapshot(), valid);
    let list = PatternSet::new(&patterns);
    let mut hits = Vec::new();
    for symbol in [data.as_slice(), b"_", b"_\xff$", b"_\0$", b"_x", b"_abc", b"_r", b"_renamed"] {
        let yes = list.matches(symbol);
        assert_eq!(yes, patterns.iter().any(|p| p.matches(symbol)));
        hits.push((yes, parsed.as_ref().ok().map(|p| p.matches(symbol))));
    }
    println!("export {valid} {exact:?} {:?} {hits:?}", parsed.map(BytePattern::into_bytes));
}

fn main() {
    let lines: &[&[u8]] = &[
        b"",
        b" \r\n\t",
        b" x86_64:libfoo.a(input.o):_alpha  ",
        b"x86_64h:_alpha",
        b"arm64:input.o:_name:colon",
        b"arm64e:_a",
        b"armv7k:input.o:",
        b"i386:_missing",
        b"\xff:lib.a(x.o):_raw\xff",
        b"-[Class init:]",
        b"input.o:   ",
        b"lib.a(x.o):inner.o:_z",
        b"arm64:  ",
        b"x86_64::",
        b"ppc64:",
    ];
    for line in lines {
        order(line);
    }
    for b in 0..=255u8 {
        let mut line = b"arm64:lib.a(tmp.o):_".to_vec();
        line.extend_from_slice(&[b, b':', b'A', b]);
        order(&line);
        exports(b);
    }
}
