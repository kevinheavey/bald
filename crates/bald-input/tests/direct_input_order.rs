//! Check the direct-object branch used in DirectInputOrder against the GNU parser and actual expansion.
use bald_args::parse_with_diagnostics_and_program;
use bald_args_diagnostics::Diagnostics;
use bald_input::expand_inputs;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use bald_input_types::RawInput;
use std::ffi::OsStr;
use std::ops::ControlFlow;

fn object(tag: u8) -> Vec<u8> {
    // ELF64 ET_REL, null section and a one-byte string table.
    let mut data = vec![0; 193];
    data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    data[16] = 1;
    data[18] = 62;
    data[20] = 1;
    data[40] = 64;
    data[52] = 64;
    data[58] = 64;
    data[60] = 2;
    data[62] = 1;
    data[132] = 3;
    data[152] = 192;
    data[160] = 1;
    data[176] = 1;
    data.push(tag);
    data
}

fn opened(words: &[&str]) -> anyhow::Result<Vec<(String, Vec<u8>)>> {
    bald_test_support_par::par(|par| {
        let ControlFlow::Continue(args) = parse_with_diagnostics_and_program(
            par,
            &Diagnostics::default(),
            words.iter().copied(),
            Some(OsStr::new("ld.bfd")),
        )?
        else {
            panic!("expected a link")
        };
        assert!(!args.elf.linking.ld_lld);
        let storage = LinkStorage::new();
        let context = InputContext::new(&storage, Default::default(), false, false, None);
        let units = expand_inputs(par, &context, &args.common.inputs, &[], false, &mut [])?;
        Ok(units
            .iter()
            .map(|unit| {
                let RawInput::Object(file) = unit else { panic!("expected an object") };
                (file.name.to_owned(), file.data.to_vec())
            })
            .collect())
    })
}

#[test]
fn repeated_arguments_survive_in_place() {
    let dir = tempfile::tempdir().unwrap();
    let a = dir.path().join("a b.o");
    let b = dir.path().join("b.o");
    let (a, b) = (a.to_str().unwrap(), b.to_str().unwrap());
    std::fs::write(a, object(1)).unwrap();
    std::fs::write(b, object(2)).unwrap();
    // A late large input is eligible to open first on a multi-worker pool.
    let large = dir.path().join("large.o");
    let large = large.to_str().unwrap();
    std::fs::write(large, object(3)).unwrap();
    std::fs::OpenOptions::new().write(true).open(large).unwrap().set_len(16 << 20).unwrap();
    let mut many = [b, a, a, b].repeat(32);
    many.push(large);
    many.push(a);
    for words in [vec![b, a, b], vec![a, a, b], many] {
        let expected: Vec<_> = words.iter().map(|&p| (p.to_owned(), std::fs::read(p).unwrap())).collect();
        assert_eq!(opened(&words).unwrap(), expected);
    }
    assert!(opened(&[a, dir.path().join("missing.o").to_str().unwrap(), a]).is_err());
}
