use super::{Conflict, Flag, OutputKind, Requests};

// Decode the public outcome into the history it implies. All eight histories
// are distinct, including the three ways an active PIE request can conflict.
fn history(requests: Requests) -> (bool, bool, bool) {
    match requests.resolve() {
        Ok(OutputKind::Executable) => (false, false, false),
        Ok(OutputKind::Pie) => (false, false, true),
        Ok(OutputKind::Shared) => (false, true, false),
        Ok(OutputKind::Relocatable) => (true, false, false),
        Ok(OutputKind::RelocatableShared) => (true, true, false),
        Err(Conflict::PieWithShared) => (false, true, true),
        Err(Conflict::PieWithRelocatable) => (true, false, true),
        Err(Conflict::PieWithBoth) => (true, true, true),
    }
}

#[kani::proof]
fn output_kind_induction() {
    assert_eq!(history(Requests::default()), (false, false, false));
    let mut requests = Requests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let (had_relocatable, had_shared, had_pie) = history(requests);
    let flag = match kani::any::<u8>() {
        0 => Flag::Relocatable,
        1 => Flag::Shared,
        2 => Flag::Pie,
        _ => Flag::NoPie,
    };
    requests.apply(flag);
    let expected = (
        had_relocatable || matches!(flag, Flag::Relocatable),
        had_shared || matches!(flag, Flag::Shared),
        matches!(flag, Flag::Pie) || (had_pie && !matches!(flag, Flag::NoPie)),
    );
    assert_eq!(history(requests), expected);
    assert_eq!(requests.prefer_shared_libraries(), expected.1 || expected.2);
    if let Ok(kind) = requests.resolve() {
        assert_eq!(kind.relocatable(), expected.0);
        assert_eq!(kind.shared(), expected.1);
        assert_eq!(kind == OutputKind::Pie, expected.2);
        assert_eq!(kind.pic(), requests.prefer_shared_libraries());
    }
    kani::cover!(
        had_relocatable && had_shared && had_pie && requests.resolve() == Ok(OutputKind::RelocatableShared),
        "no-pie repairs both conflicts while retaining relocatable PIC output"
    );
}

// Equality of length and of every byte, without unwinding libc's memcmp.
fn same_text(actual: &str, expected: &str) {
    assert_eq!(actual.len(), expected.len());
    let at: usize = kani::any();
    if at < expected.len() {
        assert_eq!(actual.as_bytes()[at], expected.as_bytes()[at]);
    }
}

#[kani::proof]
fn output_kind_conflict_diagnostics() {
    let requests = Requests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let limit: usize = kani::any();
    let result = requests.resolve();
    assert_eq!(result.is_err(), requests.pie && (requests.shared || requests.relocatable));
    if let Err(conflict) = result {
        let (first, second) = conflict.messages(limit);
        let shared = "-shared and -pie may not be used together";
        let relocatable = "-r and -pie may not be used together";
        same_text(first, if requests.shared { shared } else { relocatable });
        assert_eq!(second.is_some(), requests.relocatable && requests.shared);
        if let Some(second) = second {
            if limit == 1 {
                same_text(second, "too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
            } else {
                same_text(second, relocatable);
            }
        }
        kani::cover!(limit == 0 && second.is_some(), "unlimited diagnostics report both PIE conflicts");
        kani::cover!(limit == 1 && second.is_some(), "a one-error limit reports truncation");
    }
}

// The reference configures forced imports before --version, then checks the
// explicit import/export pair when running a link. Even conflicting output
// requests can reach the first phase.
#[kani::proof]
fn table_request_phases_and_limits() {
    use crate::table;
    let output = Requests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let table = table::Requests { import: kani::any(), export: kani::any(), growable: kani::any() };
    let cooperative = kani::any();
    let minimum: u64 = kani::any();
    let export_all = kani::any();
    let forced_import = output.relocatable || output.pie || output.shared;
    let configuration_error = (table.export && forced_import) || (output.relocatable && table.growable);
    let configured = table.configure(output, cooperative);
    assert_eq!(configured.is_err(), configuration_error);
    if let Ok(configured) = configured {
        let link = configured.for_link();
        assert_eq!(link.is_err(), table.export && table.import);
        if let Ok(policy) = link {
            let imported = table.import || forced_import;
            assert_eq!(policy.imported(), imported);
            assert_eq!(policy.exported(false), !imported && (table.export || cooperative));
            assert_eq!(policy.exported(export_all), !imported && (table.export || cooperative || export_all));
            assert_eq!(policy.maximum(minimum), (!imported && !table.growable).then_some(minimum));
            kani::cover!(
                cooperative && table.import && !policy.exported(true),
                "cooperative imported table stays private"
            );
            kani::cover!(
                minimum == u64::MAX && policy.maximum(minimum) == Some(minimum),
                "full-width fixed table limit"
            );
        }
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn interface_conflict_order_and_error_limit() {
    use crate::table;
    let output = Requests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let table = table::Requests { import: kani::any(), export: kani::any(), growable: kani::any() };
    let limit: usize = kani::any();
    let memory_export = kani::any();
    let mut memory = crate::memory::Requests::default();
    if memory_export {
        memory.export(None);
    }
    let cooperative = kani::any();
    let shared_memory = kani::any();
    let configured = output.interfaces(memory, table, crate::ThreadRequests { cooperative, shared_memory });
    let rules = [
        ((output.shared || output.pie) && table.export, "-shared/-pie is incompatible with --export-table"),
        (output.relocatable && table.export, "--relocatable is incompatible with --export-table"),
        (output.relocatable && table.growable, "--relocatable is incompatible with --growable-table"),
        (output.shared && memory_export, "--export-memory is incompatible with --shared"),
        (cooperative && shared_memory, "--cooperative-threading is incompatible with --shared-memory"),
    ];
    assert_eq!(configured.is_err(), rules.iter().any(|(applies, _)| *applies));
    let conflicts = match configured {
        Ok(interfaces) => {
            assert_eq!(interfaces.threading == crate::Threading::SharedMemory, shared_memory);
            assert_eq!(interfaces.threading == crate::Threading::Cooperative, cooperative);
            assert_eq!(interfaces.threading == crate::Threading::Single, !cooperative && !shared_memory);
            if let Ok(policy) = interfaces.table.for_link() {
                let imported = table.import || output.relocatable || output.shared || output.pie;
                assert_eq!(policy.exported(false), !imported && (cooperative || table.export));
            }
            return;
        }
        Err(conflicts) => conflicts,
    };
    let mut actual = crate::limit_errors(conflicts.messages(), limit);
    let mut count = 0;
    for (applies, expected) in rules {
        if applies {
            let message = actual.next().unwrap();
            if count == limit && limit != 0 {
                same_text(message, "too many errors emitted, stopping now (use -error-limit=0 to see all errors)");
                break;
            }
            same_text(message, expected);
            count += 1;
        }
    }
    assert!(actual.next().is_none());
    kani::cover!(count == 5, "all five table, memory and threading conflicts are reported");
}

#[kani::proof]
fn table_extent_matches_wide_arithmetic() {
    let base: u64 = kani::any();
    let entries: u64 = kani::any();
    let wide: bool = kani::any();
    let expected = u128::from(base) + u128::from(entries);
    let limit = if wide { u128::from(u64::MAX) } else { u128::from(u32::MAX) };
    let extent = crate::table::Extent::new(base, entries, wide);
    assert_eq!(extent.is_ok(), expected <= limit);
    if let Ok(extent) = extent {
        assert_eq!(u128::from(extent.minimum()), expected);
        assert_eq!(extent.base(), base);
        let offset: u64 = kani::any();
        let kind: u8 = kani::any();
        let coordinate = extent.relocation(offset, kind);
        assert_eq!(coordinate.is_some(), offset < entries && matches!(kind, 1 | 2 | 12 | 18 | 19 | 24));
        if let Some(value) = coordinate {
            let absolute = u128::from(base) + u128::from(offset);
            assert!(absolute < expected);
            assert_eq!(u128::from(value), if matches!(kind, 1 | 2 | 18 | 19) { absolute } else { u128::from(offset) });
            kani::cover!(base != 0 && offset == 0 && value == 0, "a relative slot omits the nonzero table base");
        }
    }
}

// The numeric and interface phases can contribute up to five diagnostics each.
// Check that the shared budget preserves the entire prefix, including across
// the boundary between the two phases.
#[kani::proof]
#[kani::unwind(12)]
fn combined_configuration_error_budget() {
    let numbers = usize::from(kani::any::<u8>());
    let interfaces = usize::from(kani::any::<u8>());
    kani::assume(numbers <= 5 && interfaces <= 5);
    let limit: usize = kani::any();
    let total = numbers + interfaces;
    let truncated = limit != 0 && limit < total;
    let prefix = if truncated { limit } else { total };
    let numeric = ["heap", "initial", "max", "page", "size"];
    let interface = ["pic", "export", "growth", "memory", "thread"];
    let input = numeric[..numbers].iter().chain(&interface[..interfaces]).copied();
    let mut messages = crate::limit_errors(input, limit);
    for i in 0..prefix {
        same_text(messages.next().unwrap(), if i < numbers { numeric[i] } else { interface[i - numbers] });
    }
    if truncated {
        same_text(
            messages.next().unwrap(),
            "too many errors emitted, stopping now (use -error-limit=0 to see all errors)",
        );
    }
    assert!(messages.next().is_none());
}
