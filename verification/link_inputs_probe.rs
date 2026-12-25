//! Run as ld.lld with the original argv from one static snapshot.
use bald_args_elf::LinkArgs;
use bald_input_format::InputFormat;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use bald_input_types::RawInput;
use bald_script_expr::Expr;
use std::ops::ControlFlow;
use std::path::PathBuf;

fn main() {
    let cli = bald_response::Arguments::load().unwrap();
    assert!(std::env::args().skip(1).eq(cli.iter()));
    let output = PathBuf::from(std::env::var_os("INPUT_REPORT").unwrap());
    bald_par::Par::enter(|par| {
        let mut link = Some(InputFormat::Elf).into();
        let (ControlFlow::Continue(args), _) = bald_args::parse_link(
            par,
            &Default::default(),
            cli.iter(),
            cli.program(),
            bald_args_incremental::hints(true),
            &mut link,
            false,
        )
        .unwrap() else {
            panic!("expected static link")
        };
        let (common, elf) = (&args.common, &args.elf);
        assert!(elf.linking.ld_lld && elf.linking.static_mode && elf.linking.incremental);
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
                let Expr::Num(value) = assign.expr else { panic!("expected decimal assignment") };
                values.push(value);
            }
        }
        assert!(values.len() <= 1 && common.aux_files.len() <= 1);
        let script = common.aux_files.first().map_or("-", |p| p.to_str().unwrap());
        let value = values.first().map_or_else(|| "-".to_owned(), u64::to_string);
        let storage = LinkStorage::new();
        storage.set_section_policy(elf.layout.gc_sections, common.strip_debug || common.strip_all);
        storage.validate_lld_inputs(elf.linking.ld_lld);
        let context = InputContext::new(&storage, Default::default(), false, false, None).with_lld(elf.linking.ld_lld);
        let expanded =
            bald_elf_driver_inputs::expand_inputs(par, &context, &LinkArgs { common, elf }, false, &|_| None).unwrap();
        assert!(expanded.scripts.is_empty());
        let mut objects = Vec::new();
        let mut archive = None;
        let mut members = 0;
        for (index, unit) in expanded.units.iter().enumerate() {
            let bytes = match unit {
                RawInput::Object(object) => {
                    assert!(archive.is_none() && unit.is_plain_input());
                    objects.push(object.name);
                    object.data
                }
                RawInput::Member(member) => {
                    let owner = &member.name[..member.archive_name_len as usize];
                    assert_eq!(*archive.get_or_insert(owner), owner);
                    members += 1;
                    member.data
                }
                RawInput::Dso(_) | RawInput::Lto(_) => panic!("unsupported static input"),
            };
            std::fs::write(output.join(index.to_string()), bytes).unwrap();
        }
        let direct = common.inputs.iter().map(|input| {
            assert!(input.direct && !input.lazy && !input.binary && !input.whole_archive);
            input.kind.file_path().unwrap()
        });
        assert!(direct.eq(objects.iter().copied().chain(archive)));
        let gc = u8::from(elf.layout.gc_sections);
        println!("{gc} {value} {script} {} {members} {}", archive.unwrap_or("-"), objects.join(" "));
    });
}
