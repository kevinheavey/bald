use bald_args_elf::LinkArgs;
use bald_elf_link_options::{LinkOptionsInputs, build};
use bald_elf_types::Arch;
use bald_layout_dyn_demand::ranks::{DsoRanks, FileRanks, InputRanks};

fn target(lld: bool, formats: &[&str], emulation: Option<Arch>) -> anyhow::Result<Arch> {
    let std::ops::ControlFlow::Continue(mut parsed) =
        bald_test_support_par::par(|par| bald_args::parse(par, ["empty.a"].into_iter())).unwrap()
    else {
        panic!("expected link arguments")
    };
    parsed.elf.linking.ld_lld = lld;
    parsed.elf.script.script_targets = formats.iter().map(|name| (*name).to_owned()).collect();
    parsed.elf.optimization.emulation = emulation;
    let args = LinkArgs { common: &parsed.common, elf: &parsed.elf };
    bald_test_support_par::par(|par| {
        build(
            par,
            LinkOptionsInputs {
                diagnostics: &Default::default(),
                early_defined: None,
                tuning: Default::default(),
                args: &args,
                files: &[],
                dsos: &[],
                needed: &Default::default(),
                ranks: InputRanks { files: FileRanks(&[]), dsos: DsoRanks(&[]) },
                excluded_lto_symbols: &Default::default(),
                has_lto: false,
                rpath: None,
                merge_strings_checked: false,
                lazy_target: None,
            },
        )
        .map(|options| options.target.arch)
    })
}

#[test]
fn lld_input_free_links_use_a_machine_specific_output_format() {
    for (format, expected) in [
        ("elf64-x86-64", Arch::X86_64),
        ("elf32-i386", Arch::X86),
        ("elf64-littleaarch64", Arch::Aarch64),
        ("elf64-bigaarch64", Arch::Aarch64Be),
        ("elf32-littleriscv", Arch::Riscv32),
        ("elf64-powerpcle", Arch::Ppc64),
        ("elf64-powerpc", Arch::Ppc64Be),
    ] {
        assert_eq!(target(true, &[format], None).unwrap(), expected, "{format}");
    }
}

#[test]
fn missing_or_machine_neutral_formats_do_not_guess_a_lld_target() {
    for formats in [
        &[][..],
        &["elf64-little"][..],
        &["unknown"][..],
        &["unknown", "elf64-x86-64"][..],
        &["elf64-little", "elf64-x86-64"][..],
    ] {
        assert!(target(true, formats, None).unwrap_err().to_string().contains("target emulation unknown"));
    }
    assert_eq!(target(true, &[], Some(Arch::Aarch64)).unwrap(), Arch::Aarch64);
    assert!(target(true, &["elf64-x86-64"], Some(Arch::Aarch64)).is_err());
}

#[test]
fn gnu_input_free_links_keep_the_default_machine() {
    assert_eq!(target(false, &[], None).unwrap(), Arch::X86_64);
    assert!(target(false, &["elf64-littleaarch64"], None).is_err());
}

#[test]
fn slots_only_for_final_incremental_elf_images() {
    use bald_elf_replace_admit::{incremental, slots};
    use bald_layout_control::Incremental;
    for (option, expected) in [
        ("-r", Incremental::Off),
        ("--oformat=binary", Incremental::Off),
        ("--eh-frame-hdr", Incremental::Slots),
        ("--emit-relocs", Incremental::Slots),
    ] {
        let std::ops::ControlFlow::Continue(mut parsed) =
            bald_test_support_par::par(|par| bald_args::parse(par, [option, "empty.a"].into_iter())).unwrap()
        else {
            panic!("expected link arguments")
        };
        for arch in [Arch::X86_64, Arch::M68k] {
            for enabled in [false, true] {
                parsed.elf.linking.incremental = enabled;
                let args = LinkArgs { common: &parsed.common, elf: &parsed.elf };
                let mode = bald_test_support_par::par(|par| incremental(par, &args, arch, &[]));
                assert_eq!(mode, if enabled { expected } else { Incremental::Off });
                assert_eq!(bald_test_support_par::par(|par| slots(par, &args, arch, &[])), mode == Incremental::Slots);
                assert_eq!(mode.enabled(), mode != Incremental::Off);
                assert_eq!(mode.uses_slots(), mode == Incremental::Slots);
            }
        }
    }
}

#[test]
fn unwind_metadata_allows_incremental_room_without_text_slots() {
    use bald_layout_control::Incremental;
    let std::ops::ControlFlow::Continue(mut parsed) =
        bald_test_support_par::par(|par| bald_args::parse(par, ["--eh-frame-hdr", "input.o"].into_iter())).unwrap()
    else {
        panic!("expected link arguments")
    };
    parsed.elf.linking.incremental = true;
    let args = LinkArgs { common: &parsed.common, elf: &parsed.elf };
    for (unwinds, expected) in [(false, Incremental::Slots), (true, Incremental::Replace)] {
        let storage = bald_input_storage::LinkStorage::new();
        let mut bytes = bald_test_support_elf_images::object_bytes(&[]);
        if unwinds {
            // The first non-null section header in this ELF64 fixture.
            bytes[132..136].copy_from_slice(&bald_elf_types::SHT_X86_64_UNWIND.to_le_bytes());
        }
        let file =
            bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &storage, "input.o", &bytes)).unwrap();
        let mode =
            bald_test_support_par::par(|par| bald_elf_replace_admit::incremental(par, &args, Arch::X86_64, &[file]));
        assert_eq!(mode, expected);
        assert!(mode.enabled());
        assert_eq!(mode.uses_slots(), !unwinds);
    }
}
