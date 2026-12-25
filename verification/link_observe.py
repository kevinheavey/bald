"""Insert observers at the call boundaries of a private verification build.

The input to instrument is the production lib.rs. Require every insertion
point exactly once. Leave every production token and call operand in place.
The static and dynamic protocols use whitespace-free arguments.
"""

import link_patch_capture
import link_mutation_capture
import link_decision_capture
import link_relax_capture

CONFIG = '''
    {
        let (common, elf) = (args.common, args.elf);
        assert!(elf.linking.ld_lld && elf.linking.static_mode);
        assert_eq!(elf.linking.incremental, std::env::args_os().any(|a| a == "--incremental"));
        assert!(common.entry.explicit() && common.entry.as_bytes() == b"_start");
        assert!(common.output.as_os_str() == "out" && !common.relocatable);
        assert!(elf.dynamic.defsym_aliases.is_empty());
        let mut values = Vec::new();
        for (name, value) in &elf.dynamic.defsyms {
            assert_eq!(name, "setting");
            values.push(*value);
        }
        if let Some(layout) = &elf.script.script_sections {
            for assign in layout.effective_assignments() {
                assert_eq!(assign.name.as_bytes(), b"setting");
                assert!(!assign.provide && !assign.hidden);
                let bald_script_expr::Expr::Num(value) = assign.expr else { panic!("expected decimal assignment") };
                values.push(value);
            }
        }
        assert!(values.len() <= 1 && common.aux_files.len() <= 1);
        let script = common.aux_files.first().map_or("-", |p| p.to_str().unwrap());
        let value = values.first().map_or_else(|| "-".to_owned(), u64::to_string);
        let paths: Vec<_> = common.inputs.iter().map(|input| {
            assert!(input.direct && !input.lazy && !input.binary && !input.whole_archive);
            input.kind.file_path().unwrap()
        }).collect();
        eprintln!("BALD_OBS config {} {value} {script} {}", u8::from(elf.layout.gc_sections), paths.join(" "));
    }
'''

UNITS = '''
    let observed_units: Vec<_> = inputs.0.iter().enumerate().map(|(i, unit)| {
        let (kind, name, full_name, data) = match unit {
            RawInput::Object(object) => {
                assert!(unit.is_plain_input());
                ("object", object.name, object.name, object.data)
            }
            RawInput::Member(member) => {
                ("member", &member.name[..member.archive_name_len as usize], member.name, member.data)
            }
            RawInput::Dso(_) | RawInput::Lto(_) => panic!("unsupported static unit"),
        };
        std::fs::write(format!("obs-unit-{i}"), data).unwrap();
        eprintln!("BALD_OBS unit {kind} {name}");
        (full_name, data)
    }).collect();
'''

SELECTED = '''
    assert_eq!(prepared.files.len(), prepared.file_indices.len());
    assert!(prepared.dsos.is_empty());
    for (file, &i) in prepared.files.iter().zip(&prepared.file_indices) {
        let (name, data) = observed_units[i];
        assert_eq!(file.name, name);
        assert!(file.data == data);
    }
    let selected: Vec<_> = prepared.file_indices.iter().map(usize::to_string).collect();
    eprintln!("BALD_OBS selected {}", selected.join(" "));
'''

# Both observed calls are in the shared run closure of link_expanded.
PARALLEL_WINDOWS = "let parallel = bald_output_patch_windows::parallel_windows(par, &mut map, &operations);"
PREPARE_END = "            inputs,\n            layout_prepopulate,\n        )"
FINISH_END = "            driver.execution.layout_tuning,\n            prepared,\n        )"

PLAN = '''
    eprintln!("BALD_OBS plan {}", match &plan.verdict {
        FastVerdict::Full(_) => "full",
        FastVerdict::Null(_) => "null",
        FastVerdict::Patch(_) => "patch",
    });
'''

DEPENDENCIES = '''
                let observed = input_context.dependencies();
                let observed_paths: Vec<_> = observed.iter().map(|p| p.to_str().unwrap()).collect();
                eprintln!("BALD_OBS {}", std::iter::once("dependencies")
                    .chain(observed_paths).collect::<Vec<_>>().join(" "));
'''


def status(name, variable):
    return f'eprintln!("BALD_OBS {name} {{}}", if {variable}.is_ok() {{ "ok" }} else {{ "err" }});'


def option(name, variable):
    return f'''eprintln!("BALD_OBS {name} {{}}", match &{variable} {{
        Some(Ok(_)) => "ok", Some(Err(_)) => "err", None => "none",
    }});'''


def inspect(name):
    return (f'.inspect(|_| eprintln!("BALD_OBS {name} ok"))'
            f'.inspect_err(|_| eprintln!("BALD_OBS {name} err"))')


def instrument(crate: str, source: str, *, driver=(CONFIG, UNITS, SELECTED)) -> str:
    insertions = []

    def insert(anchor, code, *, before=False):
        if source.count(anchor) != 1:
            raise ValueError(f"{crate}: expected one {anchor!r}")
        offset = source.index(anchor) + (0 if before else len(anchor))
        insertions.append((offset, code))

    if crate == "bald-elf-driver":
        config, units, selected = driver
        insert("let check = |par: &bald_par::Par| cached_elf_relink", config, before=True)
        insert("    complete_fast_relink(\n", "    let observed_fast = ", before=True)
        insert("        driver.diagnostics,\n        args.common.stats,\n        timer,\n    )",
               ";\n    " + option("fast", "observed_fast") + "\n    observed_fast")
        insert("let mut prepared = prepare_link_expanded(", units, before=True)
        insert(PREPARE_END, inspect("prepare"))
        insert("prepared.write_workers = write_workers;", selected, before=True)
        insert(FINISH_END, inspect("finish"))
    elif crate == "bald-elf-archive-prepare":
        insert("    } = selection;", """
    for member in &order {
        eprintln!("BALD_ORDER {member}");
    }""")
    elif crate == "bald-resolve-extract-pipeline":
        insert("worklist.order.push(member);", """
        if let Some((symbol, bald_resolve_extract_types::WhyReferrer::File(index))) = cause {
            eprintln!("BALD_PULL {} {} {}", index.index(), member, String::from_utf8_lossy(symbol));
        } else {
            eprintln!("BALD_PULL - {} -", member);
        }""")
    elif crate == link_decision_capture.CRATE:
        insert(link_decision_capture.STATE_ANCHOR, link_decision_capture.STATE, before=True)
        insert(link_decision_capture.START, link_decision_capture.NOTE, before=True)
        insert(link_decision_capture.ANCHOR, "{ let comparison = ", before=True)
        insert(link_decision_capture.ANCHOR, ";" + link_decision_capture.CAPTURE + link_relax_capture.CAPTURE
               + "comparison }")
    elif crate == "bald-output-patch":
        link_mutation_capture.patch(insert)
        insert(link_patch_capture.ANCHOR, link_patch_capture.CAPTURE)
        insert(PARALLEL_WINDOWS, """
        {
            let exact = operations.iter().all(|op| matches!(op,
                ValidatedPatchOperation::Window(p) if p.slot().end() == p.output().end()));
            eprintln!("BALD_WINDOWS {parallel} {exact} {}", operations.len());
        }""")
    elif crate == "bald-elf-relink":
        link_mutation_capture.relink(insert)
        insert("if let Some(lazy) = plan.lazy {", PLAN, before=True)
        insert("lazy.apply(par, cache, output, transaction)", inspect("lazy"))
        insert("bald_elf_replace_relink::run(par, attempt, context, cache, output, transaction, diagnostics, timer)",
               inspect("replace"))
        insert("let Some(result) = result else {", option("mode", "result") + "\n    ", before=True)
    elif crate == "bald-native-runtime":
        insert("let one_shot = invocation.is_one_shot();", '''
    assert!(argv.iter().all(|arg| !arg.is_empty() && !arg.contains(char::is_whitespace)));
    eprintln!("BALD_OBS argv {}", argv.join(" "));''')
        insert("match link_result {", status("link", "link_result") + "\n        ", before=True)
        insert("input_context.record_cached_dependencies();", '\n                    eprintln!("BALD_OBS cached");')
        insert("let dependencies = report.then(|| input_context.dependencies());", DEPENDENCIES)
        insert("let outputs = output_transaction.paths();", status("complete", "completion") + "\n                ",
               before=True)
        insert("output_transaction.commit(par)", inspect("commit"))
    elif crate == "bald-link-outcome":
        insert("        phases,\n        elf,\n    )", inspect("reports"))
        insert("            output_transaction,\n            elf && blocked,\n        )", inspect("dependency"))
        insert("output_transaction.publish(par)", inspect("publish"))
        insert("transaction.rollback()", inspect("rollback"))
        insert("if bald_input_cache_state::fast_relink_committed(cache.read()) {",
               '\n        eprintln!("BALD_OBS abandon fast");')
        insert("bald_input_cache_store::disown_output_best_effort(cache);\n    }",
               ' else { eprintln!("BALD_OBS abandon cold"); }')
    else:
        raise ValueError(f"unsupported observer crate {crate}")
    for offset, code in sorted(insertions, reverse=True):
        source = source[:offset] + code + source[offset:]
    return source


def check_insertions():
    """Check both driver protocols and reject missing or repeated call sites."""
    from pathlib import Path
    from link_dynamic_sites import DRIVER

    crates = Path(__file__).resolve().parents[1] / "crates"
    source = (crates / "bald-elf-driver/src/lib.rs").read_text()
    dynamic = instrument("bald-elf-driver", source, driver=DRIVER)
    if any(dynamic.count(fragment) != 1 for fragment in DRIVER):
        raise ValueError("bald-elf-driver: expected each dynamic observer exactly once")

    anchors = (
        ("bald-elf-archive-prepare", "    } = selection;"),
        ("bald-resolve-extract-pipeline", "worklist.order.push(member);"),
        ("bald-elf-driver", "prepared.write_workers = write_workers;"),
        ("bald-elf-driver", PREPARE_END),
        ("bald-elf-driver", FINISH_END),
        (link_decision_capture.CRATE, link_decision_capture.ANCHOR),
        (link_decision_capture.CRATE, link_decision_capture.STATE_ANCHOR),
        (link_decision_capture.CRATE, link_decision_capture.START),
        ("bald-output-patch", link_patch_capture.ANCHOR),
        ("bald-output-patch", PARALLEL_WINDOWS),
        ("bald-output-patch", link_mutation_capture.STAGE),
        ("bald-output-patch", link_mutation_capture.DROP),
        ("bald-output-patch", link_mutation_capture.STAMP),
        ("bald-elf-relink", link_mutation_capture.PLAN),
        ("bald-elf-relink", link_mutation_capture.RESULT),
        ("bald-elf-relink", "lazy.apply(par, cache, output, transaction)"),
        ("bald-native-runtime", "output_transaction.commit(par)"),
        ("bald-link-outcome", "transaction.rollback()"),
    )
    for crate, anchor in anchors:
        source = (crates / crate / "src/lib.rs").read_text()
        instrument(crate, source)
        for replacement in ("", anchor + anchor):
            try:
                instrument(crate, source.replace(anchor, replacement))
            except ValueError as err:
                if str(err) != f"{crate}: expected one {anchor!r}":
                    raise
            else:
                raise ValueError(f"{crate}: accepted invalid observer site")
    print(f"Rejected {2 * len(anchors)} missing or duplicated production observer sites", flush=True)
