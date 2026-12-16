mod proofs {
    use super::{Artifact, IndexedBitcode, Path, Plan, Result};

    #[allow(dead_code, reason = "called by a Kani stub")]
    fn ordinary_process() -> bool {
        false
    }

    // LLVM supplies one classification per input. Keep both independent and
    // deterministic on repeated reads without modeling the bitstream parser.
    #[allow(dead_code, reason = "called by a Kani stub")]
    fn module_kind(bytes: &[u8]) -> Result<bool> {
        Ok(bytes[0] != 0)
    }

    #[allow(dead_code, reason = "called by a Kani stub")]
    fn output_path<T: ?Sized>(_: &T) -> String {
        "o".into()
    }

    fn check<const SAVE: bool>(first: bool, second: bool) {
        let list = "thinlto-index-only=L";
        let mut options = if SAVE {
            vec!["bald-lld-emit-llvm".into(), "emit-llvm".into(), list.into(), "save-temps".into()]
        } else {
            vec!["bald-lld-emit-llvm".into(), "emit-llvm".into(), list.into()]
        };
        let a = [u8::from(first)];
        let b = [u8::from(second)];
        let mut request = std::mem::ManuallyDrop::new(Plan::take(
            "p",
            &mut options,
            Path::new("o"),
            bald_lto_abi::OutputKind::Relocatable,
            &[],
        ));
        let plan = request.as_mut().unwrap();
        plan.inputs.push((0, "a".into(), &a));
        plan.inputs.push((1, "b".into(), &b));
        assert!(plan.only && !plan.compilation && plan.artifact == Artifact::IndexedBitcode);
        // The host needs the parsed list path for native-prefix handling too.
        assert!(plan.list.as_ref().is_some_and(|path| path.as_os_str().as_encoded_bytes() == b"L"));
        // The list operand has to reach LLVMgold on either execution path.
        assert!(options.len() == 2);
        assert!(options[usize::from(!SAVE)].as_bytes() == list.as_bytes());
        assert!(options[usize::from(SAVE)].as_bytes() == if SAVE { "save-temps" } else { "emit-llvm" }.as_bytes());
        assert!(plan.options == options);

        let Ok(mode) = plan.indexed() else { panic!("known module kinds") };
        let regular = !first || !second;
        assert!(matches!(mode, IndexedBitcode::Module) == (regular && !SAVE));
        assert!(matches!(mode, IndexedBitcode::Discard) == (!regular && !SAVE));
        assert!(matches!(mode, IndexedBitcode::SavedStages) == SAVE);
    }

    #[kani::proof]
    #[kani::stub(bald_env::isolated::active, ordinary_process)]
    #[kani::stub(bald_llvm_irsymtab::bitstream::is_thin, module_kind)]
    #[kani::stub(<std::path::Display as std::string::ToString>::to_string, output_path)]
    #[kani::unwind(21)]
    fn indexed_llvm_keeps_the_list_and_selects_regular_output() {
        let save: bool = kani::any();
        let first: bool = kani::any();
        let second: bool = kani::any();
        if save {
            check::<true>(first, second);
        } else {
            check::<false>(first, second);
        }
        kani::cover!(first && !second && save, "mixed partitions with saved stages");
        kani::cover!(!first && second && !save, "mixed partitions with direct bitcode");
        kani::cover!(first && second && !save, "empty regular module discarded");
        kani::cover!(first && second && save, "all ThinLTO with saved stages");
    }
}
