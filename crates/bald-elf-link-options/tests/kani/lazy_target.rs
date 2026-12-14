mod lazy_target {
    use super::Arch;
    use bald_elf_types::{EM_RISCV, EM_X86_64};

    // Model only views of unextracted units and the options used by
    // inference. Error formatting has no effect on the target decision.
    mod anyhow {
        macro_rules! bail {
            ($message:literal) => {
                return Err(())
            };
        }
        pub(super) use bail;
    }

    struct Linking {
        ld_lld: bool,
    }
    struct Options {
        roots: Linking,
    }
    struct Optimization {
        emulation: Option<Arch>,
    }
    struct Elf {
        linking: Linking,
        optimization: Optimization,
    }
    struct Args {
        elf: Elf,
    }
    struct File {
        e_machine: u16,
        elf32: bool,
        big_endian: bool,
    }
    #[derive(Clone, Copy)]
    enum ExtractionView<'a> {
        Object(&'a File),
        Summary {
            data: &'a [u8],
            lazy: bool,
        },
        #[allow(dead_code, reason = "no shared objects in the empty loaded set")]
        Dso(()),
    }
    impl<'a> ExtractionView<'a> {
        fn extraction_view(&self) -> Self {
            *self
        }
    }

    fn infer(units: &[ExtractionView<'_>], ld_lld: bool) -> Result<Arch, ()> {
        let options = Options { roots: Linking { ld_lld } };
        let raw = include!("../../../bald-elf-archive-prepare/src/lazy.rs");
        let lazy_target = raw.flatten().flatten();
        let args = Args { elf: Elf { linking: options.roots, optimization: Optimization { emulation: None } } };
        let files: &[File] = &[];
        let dsos: &[File] = &[];
        let script_arch = || None;
        Ok(include!("../../src/inference.rs"))
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn lazy_relocatable_identifies_target_without_extraction() {
        let ld_lld: bool = kani::any();
        let big: bool = kani::any();
        let elf32: bool = kani::any();
        let relocatable: bool = kani::any();
        let mut header = [0u8; 20];
        header[..4].copy_from_slice(b"\x7fELF");
        header[4] = if elf32 { 1 } else { 2 };
        header[5] = if big { 2 } else { 1 };
        let kind: u16 = if relocatable { 1 } else { 3 };
        let bytes = |v: u16| if big { v.to_be_bytes() } else { v.to_le_bytes() };
        header[16..18].copy_from_slice(&bytes(kind));
        header[18..20].copy_from_slice(&bytes(EM_RISCV));
        let dummy = File { e_machine: 0, elf32: false, big_endian: false };
        let first = if kani::any() {
            ExtractionView::Object(&dummy)
        } else {
            ExtractionView::Summary { data: &[], lazy: false }
        };
        let member = ExtractionView::Summary { data: &header, lazy: true };
        // A later relocatable must not override the first lazy target.
        let mut other = header;
        other[4] = 2;
        other[5] = 1;
        other[16..18].copy_from_slice(&1u16.to_le_bytes());
        other[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        let units = [first, member, ExtractionView::Summary { data: &other, lazy: true }];
        let start = usize::from(kani::any::<bool>());
        let end = if relocatable && kani::any() { 3 } else { 2 };
        let arch = infer(&units[start..end], ld_lld);
        let expected = match (elf32, big) {
            (true, true) => Arch::Riscv32Be,
            (true, false) => Arch::Riscv32,
            (false, true) => Arch::Riscv64Be,
            (false, false) => Arch::Riscv64,
        };
        if !ld_lld {
            assert!(arch == Ok(Arch::X86_64));
        } else if !relocatable {
            assert!(arch.is_err());
        } else {
            assert!(arch == Ok(expected));
        }
        kani::cover!(ld_lld && start == 1 && arch == Ok(Arch::Riscv32Be), "32-bit big-endian archive");
        kani::cover!(ld_lld && arch == Ok(Arch::Riscv64), "64-bit little-endian archive");
        kani::cover!(ld_lld && arch.is_err(), "no relocatable target");
        kani::cover!(!ld_lld && relocatable, "GNU mode ignores lazy target");
    }
}
