use bald_args_elf::Bsymbolic;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::{
    EM_AARCH64, EM_PPC64, STB_GLOBAL, STB_GNU_UNIQUE, STB_WEAK, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_OBJECT,
    STT_TLS,
};
use bald_input_name::{NameHashContext, NameHashKeys};
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{GlobalId, InputSymbolId};
use bald_layout_dyn_common::binding::BindingPolicy;
use bald_resolve_types::{Definition, Global, Resolution, ScriptSection, ScriptSymbol};
use bald_test_support_resolution::empty_resolution;
use bald_version_script::DynamicList;
use rustc_hash::FxHashSet;

fn resolution<'a>(keys: &'a NameHashKeys, definition: Definition, visibility: u8) -> Resolution<'a> {
    let mut global = Global::undefined(b"kept");
    global.def = definition;
    global.visibility = visibility;
    empty_resolution(keys, vec![global])
}
fn policy(lld: bool, excluded: &FxHashSet<Vec<u8>>) -> BindingPolicy<'_> {
    BindingPolicy {
        shared: true,
        bsymbolic: Bsymbolic::Off,
        dynamic_list: None,
        dynamic_list_symbolic: false,
        dynamic_data: false,
        version_script: None,
        exclude_libs: &[],
        lld,
        excluded_lto_symbols: excluded,
    }
}
/// One ordinary ELF definition: classification reads its actual type and binding.
fn object(machine: u16, binding: u8, kind: u8) -> Vec<u8> {
    let names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let mut bytes = vec![0; 448 + names.len()];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut bytes, 16, 1u16);
    Le::put_at::<u16>(&mut bytes, 18, machine);
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 40, 64u64);
    Le::put_at(&mut bytes, 52, 64u16);
    Le::put_at(&mut bytes, 58, 64u16);
    Le::put_at(&mut bytes, 60, 5u16);
    Le::put_at(&mut bytes, 62, 4u16);
    for (index, name, ty, offset, size, align) in [
        (1, 1u32, 1u32, 384u64, 4u64, 4u64),
        (2, 7, 2, 392, 48, 8),
        (3, 15, 3, 440, 6, 1),
        (4, 23, 3, 448, names.len() as u64, 1),
    ] {
        let at = 64 + index * 64;
        Le::put_at::<u32>(&mut bytes, at, name);
        Le::put_at::<u32>(&mut bytes, at + 4, ty);
        Le::put_at::<u64>(&mut bytes, at + 24, offset);
        Le::put_at::<u64>(&mut bytes, at + 32, size);
        Le::put_at::<u64>(&mut bytes, at + 48, align);
    }
    Le::put_at(&mut bytes, 136, 6u64);
    Le::put_at(&mut bytes, 232, 3u32);
    Le::put_at(&mut bytes, 236, 1u32);
    Le::put_at(&mut bytes, 248, 24u64);
    Le::put_at(&mut bytes, 416, 1u32);
    bytes[420] = binding << 4 | kind;
    Le::put_at(&mut bytes, 422, 1u16);
    Le::put_at(&mut bytes, 432, 4u64);
    bytes[440..446].copy_from_slice(b"\0kept\0");
    bytes[448..].copy_from_slice(names);
    bytes
}

#[test]
fn default_export_binding_preserves_visibility_and_symbol_types() {
    let storage = LinkStorage::new();
    let keys = NameHashContext::default();
    let excluded = FxHashSet::default();
    let id = GlobalId::from_usize_unchecked(0);
    for kind in [STT_NOTYPE, STT_FUNC, STT_OBJECT, STT_TLS, STT_GNU_IFUNC] {
        for binding in [STB_GLOBAL, STB_WEAK, STB_GNU_UNIQUE] {
            let bytes = object(EM_AARCH64, binding, kind);
            let file = bald_test_support_par::par(|par| parse_object(par, &storage, "binding.o", &bytes)).unwrap();
            for lld in [false, true] {
                for visibility in [0, 3] {
                    let resolution = resolution(
                        keys.keys(),
                        Definition::Section(InputSymbolId::from_usize_unchecked(0, 1)),
                        visibility,
                    );
                    // A protected definition binds locally in both modes, for
                    // all five types (GNU ld 2.44 kept AArch64's symbolic).
                    let expected = visibility == 0;
                    assert_eq!(
                        policy(lld, &excluded).preemptible_export::<true>(&[file], &resolution, id),
                        expected,
                        "lld={lld} kind={kind} binding={binding} visibility={visibility}"
                    );
                }
            }
        }
    }
}

#[test]
fn symbolic_and_dynamic_lists_still_select_their_exceptions() {
    let storage = LinkStorage::new();
    let keys = NameHashContext::default();
    let excluded = FxHashSet::default();
    let id = GlobalId::from_usize_unchecked(0);
    let mut included = DynamicList::default();
    included.add_str("kept");
    let mut excluded_names = DynamicList::default();
    excluded_names.add_str("other");
    for kind in [STT_FUNC, STT_OBJECT] {
        for binding in [STB_GLOBAL, STB_WEAK] {
            let bytes = object(EM_AARCH64, binding, kind);
            let file = bald_test_support_par::par(|par| parse_object(par, &storage, "symbolic.o", &bytes)).unwrap();
            let resolution = resolution(keys.keys(), Definition::Section(InputSymbolId::from_usize_unchecked(0, 1)), 0);
            for lld in [false, true] {
                let base = policy(lld, &excluded);
                assert!(!BindingPolicy { bsymbolic: Bsymbolic::All, ..base }.preemptible_export::<true>(
                    &[file],
                    &resolution,
                    id
                ));
                assert_eq!(
                    BindingPolicy { bsymbolic: Bsymbolic::NonWeak, ..base }.preemptible_export::<true>(
                        &[file],
                        &resolution,
                        id
                    ),
                    binding == STB_WEAK
                );
                assert!(
                    BindingPolicy { bsymbolic: Bsymbolic::All, dynamic_list: Some(&included), ..base }
                        .preemptible_export::<true>(&[file], &resolution, id)
                );
                assert!(
                    !BindingPolicy { bsymbolic: Bsymbolic::All, dynamic_list: Some(&excluded_names), ..base }
                        .preemptible_export::<true>(&[file], &resolution, id)
                );
                assert!(BindingPolicy { dynamic_list: Some(&excluded_names), ..base }.preemptible_export::<true>(
                    &[file],
                    &resolution,
                    id
                ));
                assert!(!BindingPolicy { dynamic_list_symbolic: true, ..base }.preemptible_export::<true>(
                    &[file],
                    &resolution,
                    id
                ));
                assert!(
                    BindingPolicy { dynamic_list_symbolic: true, dynamic_list: Some(&included), ..base }
                        .preemptible_export::<true>(&[file], &resolution, id)
                );
            }
        }
    }
}

#[test]
fn gnu_backend_tls_keeps_its_symbolic_and_dynamic_list_rules() {
    let storage = LinkStorage::new();
    let keys = NameHashContext::default();
    let excluded = FxHashSet::default();
    let id = GlobalId::from_usize_unchecked(0);
    let mut included = DynamicList::default();
    included.add_str("kept");
    for machine in [EM_AARCH64, EM_PPC64] {
        let bytes = object(machine, STB_GLOBAL, STT_TLS);
        let file = bald_test_support_par::par(|par| parse_object(par, &storage, "tls.o", &bytes)).unwrap();
        let resolution = resolution(keys.keys(), Definition::Section(InputSymbolId::from_usize_unchecked(0, 1)), 0);
        let base = policy(false, &excluded);
        assert!(base.preemptible_export::<true>(&[file], &resolution, id));
        assert_eq!(
            BindingPolicy { bsymbolic: Bsymbolic::All, ..base }.preemptible_export::<true>(&[file], &resolution, id),
            machine == EM_AARCH64
        );
        assert!(
            BindingPolicy { bsymbolic: Bsymbolic::All, dynamic_list: Some(&included), ..base }
                .preemptible_export::<true>(&[file], &resolution, id)
        );
    }
}

#[test]
fn missing_raw_metadata_script_types_and_start_stop_keep_their_binding() {
    let keys = NameHashContext::default();
    let excluded = FxHashSet::default();
    let id = GlobalId::from_usize_unchecked(0);
    for definition in [
        Definition::Common { size: 4, align: 4 },
        Definition::Absolute { value: 7, size: 4, sym_type: STT_FUNC, version_name: false },
        Definition::LinkerDefined,
        Definition::WeakUndef,
    ] {
        for lld in [false, true] {
            for visibility in [0, 3] {
                let resolution = resolution(keys.keys(), definition, visibility);
                assert_eq!(policy(lld, &excluded).preemptible_export::<true>(&[], &resolution, id), visibility == 0);
            }
        }
    }
    let mut scripted = resolution(keys.keys(), Definition::LinkerDefined, 3);
    scripted.script_symbols.push(ScriptSymbol {
        thumb: false,
        global: id,
        sym_type: STT_FUNC,
        section: ScriptSection::Evaluated,
        alias: None,
    });
    assert!(!policy(false, &excluded).preemptible_export::<true>(&[], &scripted, id));
    assert!(!policy(true, &excluded).preemptible_export::<true>(&[], &scripted, id));
    scripted.globals[0].visibility = 0;
    scripted.start_stop_defined.push(id);
    assert!(!policy(false, &excluded).preemptible_export::<true>(&[], &scripted, id));
    assert!(policy(true, &excluded).preemptible_export::<true>(&[], &scripted, id));
}

/// A valid ELF32 ARM metadata fixture, with one actual global definition.
fn arm_object(binding: u8, kind: u8) -> Vec<u8> {
    let names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let mut bytes = vec![0; 294 + names.len()];
    bytes[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    Le::put_at(&mut bytes, 16, 1u16);
    Le::put_at::<u16>(&mut bytes, 18, bald_elf_types::EM_ARM);
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 32, 52u32);
    Le::put_at::<u32>(&mut bytes, 36, 0x0500_0000u32);
    Le::put_at(&mut bytes, 40, 52u16);
    Le::put_at(&mut bytes, 46, 40u16);
    Le::put_at(&mut bytes, 48, 5u16);
    Le::put_at(&mut bytes, 50, 4u16);
    for (index, name, ty, offset, size, align) in [
        (1, 1u32, 1u32, 252u32, 4u32, 4u32),
        (2, 7, 2, 256, 32, 4),
        (3, 15, 3, 288, 6, 1),
        (4, 23, 3, 294, names.len() as u32, 1),
    ] {
        let at = 52 + index * 40;
        Le::put_at::<u32>(&mut bytes, at, name);
        Le::put_at::<u32>(&mut bytes, at + 4, ty);
        Le::put_at::<u32>(&mut bytes, at + 16, offset);
        Le::put_at::<u32>(&mut bytes, at + 20, size);
        Le::put_at::<u32>(&mut bytes, at + 32, align);
    }
    Le::put_at(&mut bytes, 100, 6u32);
    Le::put_at(&mut bytes, 156, 3u32);
    Le::put_at(&mut bytes, 160, 1u32);
    Le::put_at(&mut bytes, 168, 16u32);
    Le::put_at(&mut bytes, 272, 1u32);
    Le::put_at(&mut bytes, 280, 4u32);
    bytes[284] = binding << 4 | kind;
    Le::put_at(&mut bytes, 286, 1u16);
    bytes[288..294].copy_from_slice(b"\0kept\0");
    bytes[294..].copy_from_slice(names);
    bytes
}

#[test]
fn gnu_arm_ifunc_binding_keeps_function_weak_and_dynamic_list_rules() {
    let storage = LinkStorage::new();
    let keys = NameHashContext::default();
    let excluded = FxHashSet::default();
    let id = GlobalId::from_usize_unchecked(0);
    let mut included = DynamicList::default();
    included.add_str("kept");
    for binding in [STB_GLOBAL, STB_WEAK] {
        for kind in [STT_FUNC, STT_GNU_IFUNC] {
            let bytes = arm_object(binding, kind);
            let file = bald_test_support_par::par(|par| parse_object(par, &storage, "arm.o", &bytes)).unwrap();
            let resolution = resolution(keys.keys(), Definition::Section(InputSymbolId::from_usize_unchecked(0, 1)), 0);
            let base = policy(false, &excluded);
            for has_plt in [false, true] {
                let preemptible = |policy: BindingPolicy<'_>| {
                    if has_plt {
                        policy.preemptible_export::<true>(&[file], &resolution, id)
                    } else {
                        policy.preemptible_export::<false>(&[file], &resolution, id)
                    }
                };
                assert!(!preemptible(BindingPolicy { bsymbolic: Bsymbolic::Functions, ..base }));
                assert!(!preemptible(BindingPolicy { bsymbolic: Bsymbolic::All, ..base }));
                assert_eq!(
                    preemptible(BindingPolicy { bsymbolic: Bsymbolic::NonWeakFunctions, ..base }),
                    binding == STB_WEAK
                );
                assert!(preemptible(BindingPolicy {
                    bsymbolic: Bsymbolic::Functions,
                    dynamic_list: Some(&included),
                    ..base
                }));
            }
        }
    }
    // The called-IFUNC exception remains a GNU AArch64 backend rule.
    let bytes = object(EM_AARCH64, STB_GLOBAL, STT_GNU_IFUNC);
    let file = bald_test_support_par::par(|par| parse_object(par, &storage, "aarch64.o", &bytes)).unwrap();
    let resolution = resolution(keys.keys(), Definition::Section(InputSymbolId::from_usize_unchecked(0, 1)), 0);
    let base = BindingPolicy { bsymbolic: Bsymbolic::Functions, ..policy(false, &excluded) };
    assert!(base.preemptible_export::<true>(&[file], &resolution, id));
    assert!(!base.preemptible_export::<false>(&[file], &resolution, id));
}

#[test]
fn gnu_protected_word_binding_is_local_on_every_target() {
    let storage = LinkStorage::new();
    let keys = NameHashContext::default();
    let excluded = FxHashSet::default();
    let id = GlobalId::from_usize_unchecked(0);
    for machine in [bald_elf_types::EM_X86_64, bald_elf_types::EM_PPC64] {
        for kind in [STT_OBJECT, STT_FUNC] {
            let bytes = object(machine, STB_GLOBAL, kind);
            let file = bald_test_support_par::par(|par| parse_object(par, &storage, "protected.o", &bytes)).unwrap();
            let resolution = resolution(keys.keys(), Definition::Section(InputSymbolId::from_usize_unchecked(0, 1)), 3);
            assert!(
                !policy(false, &excluded).preemptible_export::<true>(&[file], &resolution, id),
                "machine={machine}, kind={kind}",
            );
            assert!(!policy(true, &excluded).preemptible_export::<true>(&[file], &resolution, id));
        }
    }
}

#[test]
fn first_typed_declaration_uses_separate_regular_and_shared_positions() {
    use bald_dynamic::{DsoRef, DsoRefKind, SharedObject};
    use bald_layout_dyn_common::undefined::lld_type;
    use bald_layout_dyn_demand::ranks::{DsoRanks, FileRanks, InputRanks};
    use bald_test_support_elf_images::shared_image;

    assert_eq!(size_of::<InputRanks>(), size_of::<(&[usize], &[usize])>());
    let storage = LinkStorage::new();
    let mut bytes = object(EM_AARCH64, STB_GLOBAL, STT_FUNC);
    Le::put_at(&mut bytes, 422, 0u16); // SHN_UNDEF
    let image = shared_image(0x11);
    let regular = bald_test_support_par::par(|par| parse_object(par, &storage, "decl.o", &bytes)).unwrap();
    let mut shared = bald_test_support_par::par(|par| {
        SharedObject::parse(par, &storage, "decl.so".into(), "decl.so", &image, false)
    })
    .unwrap();
    shared.refs.push(DsoRef {
        variant_cc: false,
        name: b"kept",
        kind: DsoRefKind::Strong,
        sym_type: STT_OBJECT,
        versioned: false,
        symbol_index: 1,
    });
    let id = GlobalId::from_u32(0);
    let mut globals = [id];
    let mut symbols = resolution(storage.name_hash().keys(), Definition::WeakUndef, 0);
    symbols.file_globals.push(&mut globals);
    let dsos = [shared];
    let selected = |files: &[usize], providers: &[usize]| {
        lld_type(&[regular], &dsos, &symbols, id, InputRanks { files: FileRanks(files), dsos: DsoRanks(providers) })
    };
    assert_eq!(selected(&[1], &[2]), STT_FUNC);
    assert_eq!(selected(&[2], &[1]), STT_OBJECT);
    assert_eq!(selected(&[], &[1]), STT_FUNC);
    assert_eq!(selected(&[1], &[]), STT_OBJECT);
    assert_eq!(selected(&[], &[]), STT_OBJECT);
}

#[test]
fn version_spelling_requires_the_same_symbol_and_base_name() {
    use bald_layout_dyn_common::export_versions::exported_spelling;
    let storage = LinkStorage::new();
    let bytes = object(EM_AARCH64, STB_GLOBAL, STT_FUNC);
    let file = bald_test_support_par::par(|par| parse_object(par, &storage, "def.o", &bytes)).unwrap();
    let id = GlobalId::from_u32(0);
    let other = GlobalId::from_u32(1);
    let def = Definition::Section(InputSymbolId::from_usize_unchecked(0, 1));
    for (name, same, expected) in [
        (b"kept@@V".as_slice(), true, other),
        (b"kept@V", true, other),
        (b"other@@V", true, id),
        (b"kept@@V", false, id),
    ] {
        let mut alias = Global::undefined(b"kept");
        alias.def = def;
        alias.version_alias = true;
        let mut selected = Global::undefined(name);
        selected.def = if same { def } else { Definition::Section(InputSymbolId::from_usize_unchecked(0, 0)) };
        let mut globals = [other];
        let mut symbols = empty_resolution(storage.name_hash().keys(), vec![alias, selected]);
        symbols.file_globals.push(&mut globals);
        assert_eq!(exported_spelling(&[file], &symbols, id), expected);
        symbols.defsym_aliases.push(id);
        assert_eq!(exported_spelling(&[file], &symbols, id), id);
    }
}

#[test]
fn selected_input_section_tracks_the_winner_and_rejects_missing_definitions() {
    use bald_input_types::InputSectionId;
    let storage = LinkStorage::new();
    let bytes = object(EM_AARCH64, STB_GLOBAL, STT_FUNC);
    let file = bald_test_support_par::par(|par| parse_object(par, &storage, "chosen.o", &bytes)).unwrap();
    let files = [&*file, &*file];
    let mut globals = [GlobalId::from_u32(0)];
    let mut symbols =
        resolution(storage.name_hash().keys(), Definition::Section(InputSymbolId::from_usize_unchecked(1, 1)), 0);
    assert_eq!(symbols.input_section(&files, 0, 1), None);
    symbols.file_globals.push(&mut globals);
    assert_eq!(symbols.input_section(&files, 0, 0), None);
    assert_eq!(symbols.input_section(&files, 0, 1), Some(InputSectionId::from_usize_unchecked(1, 1)));
    assert_eq!(symbols.input_section(&files, 0, 2), None);
    symbols.globals[0].def = Definition::WeakUndef;
    assert_eq!(symbols.input_section(&files, 0, 1), None);
}
