use super::{LinkOptions, Requests, Strip, table};

#[kani::proof]
fn stripping_another_debug_flag_preserves_strip_all() {
    let strip_all = kani::any();
    let strip_debug = kani::any();
    let mut strip = if strip_all {
        Strip::All
    } else if strip_debug {
        Strip::Debug
    } else {
        Strip::None
    };
    strip.strip_debug();
    assert_eq!(strip, if strip_all { Strip::All } else { Strip::Debug });
}

#[kani::proof]
#[kani::unwind(15)]
fn link_policy_and_all_conflicts() {
    let reloc = kani::any();
    let shared = kani::any();
    let pie = kani::any();
    let output = Requests { relocatable: reloc, shared, pie };
    let strip_all = kani::any();
    let strip_debug = kani::any();
    let named_entry = kani::any();
    let options = LinkOptions {
        strip: if strip_all {
            Strip::All
        } else if strip_debug {
            Strip::Debug
        } else {
            Strip::None
        },
        compress: kani::any(),
        missing_output: kani::any(),
        entry: if named_entry {
            Some("f")
        } else if kani::any() {
            Some("")
        } else {
            None
        },
        gc: kani::any(),
        force_undefined: kani::any(),
        shared_memory: kani::any(),
        global_base: kani::any(),
        table_base: kani::any(),
    };
    let policy = if kani::any() {
        table::Policy::Imported
    } else {
        table::Policy::Defined { export: kani::any(), growable: kani::any() }
    };
    let table_conflict = kani::any();
    let table = if table_conflict { table::Configured::ImportAndExport } else { table::Configured::Ready(policy) };
    let mut expected = [false; 13];
    expected[0] = options.compress && !(strip_debug || strip_all);
    expected[1] = shared && pie;
    expected[2] = options.missing_output;
    expected[3] = table_conflict;
    if reloc {
        expected[4..11].copy_from_slice(&[
            named_entry,
            options.gc == Some(true),
            options.compress,
            options.force_undefined,
            pie,
            options.shared_memory,
            options.global_base,
        ]);
    }
    if shared || pie {
        expected[11] = options.global_base;
        expected[12] = options.table_base;
    }
    let result = options.validate(output, table);
    assert_eq!(result.is_err(), expected.contains(&true));
    match result {
        Err(errors) => assert_eq!(errors.rules().map(|(applies, _)| applies), expected),
        Ok(validated) => {
            assert_eq!(validated.kind.relocatable(), reloc);
            assert_eq!(validated.kind.shared(), shared);
            assert_eq!(validated.kind.pic(), shared || pie);
            assert_eq!(validated.table, policy);
            assert_eq!(validated.gc, options.gc.unwrap_or(!reloc));
            assert!(!reloc || !validated.gc);
            assert_eq!(validated.sections.strips_debug(), strip_debug || strip_all);
            assert_eq!(validated.sections.strips_all(), strip_all);
            assert_eq!(validated.sections.compressed(), options.compress);
            assert!(!validated.sections.compressed() || (validated.sections.strips_debug() && !reloc));
        }
    }
}

#[kani::proof]
#[kani::unwind(15)]
fn relocatable_compression_reports_both_reasons() {
    let output = Requests { relocatable: true, ..Default::default() };
    let opts = LinkOptions { compress: true, ..Default::default() };
    let Err(errors) = opts.validate(output, table::Configured::Ready(table::Policy::default())) else {
        panic!("accepted compression with debug information in a relocatable link");
    };
    let limit = kani::any();
    let messages = super::Errors::with_workers(Some(errors), std::iter::empty::<&str>());
    let mut messages = crate::limit_errors(messages, limit);
    crate::proofs::same_text(
        messages.next().unwrap(),
        "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all",
    );
    crate::proofs::same_text(
        messages.next().unwrap(),
        if limit == 1 {
            "too many errors emitted, stopping now (use -error-limit=0 to see all errors)"
        } else {
            "-r -and --compress-relocations may not be used together"
        },
    );
    assert!(messages.next().is_none());
}
