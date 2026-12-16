use bald_args_elf::HashStyle;
use bald_elf_types::STT_FUNC;
use bald_input_name::NameHashContext;
use bald_input_types::GlobalId;
use bald_layout_dyn_select::{ImportFlags, RefFlags};
use bald_resolve_types::{Definition, DynamicSource, Global};
use bald_test_support_resolution::empty_resolution;
use rustc_hash::FxHashMap;
use std::{hint::black_box, time::Instant};

use support::build;

#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

mod support {
    include!("../tests/support/mod.rs");
}

fn main() {
    bald_bumpalloc::configure_one_shot_process();
    bald_bumpalloc::prefer_huge_pages();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    bald_test_support_par::install(&pool, |_| run());
}

fn run() {
    let args: Vec<_> = std::env::args().filter(|s| s != "--bench").collect();
    let case = args.get(1).map(String::as_str).unwrap_or("256-mixed");
    let iterations: usize = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(100);
    let (count, shape) = case.split_once('-').unwrap();
    let count: usize = count.parse().unwrap();
    let (shape, style) =
        if let Some(shape) = shape.strip_suffix("-sysv") { (shape, HashStyle::Sysv) } else { (shape, HashStyle::Gnu) };
    let names: Vec<_> = (0..count).map(|i| format!("symbol_{i:08x}").into_bytes()).collect();
    let keys = NameHashContext::default();
    keys.install(&[0; bald_input_name::NH_KEY_WORDS]);
    let mut globals = Vec::new();
    let mut exports = Vec::new();
    let mut flags = FxHashMap::default();
    for (i, name) in names.iter().enumerate() {
        let id = GlobalId::from_usize_unchecked(i);
        let mut global = Global::undefined(name);
        let exported = (shape == "exports" || shape == "export-only") || shape == "overlap" && i % 3 == 0;
        global.def = if exported {
            exports.push(id);
            Definition::LinkerDefined
        } else {
            Definition::Dynamic { source: DynamicSource::UNRESOLVED, sym_type: STT_FUNC, size: 0, weak: false }
        };
        let canonical = shape == "canonical" || shape == "mixed" && i % 2 == 0;
        flags.insert(
            id,
            RefFlags(if exported {
                RefFlags::GOT
            } else if canonical {
                RefFlags::DIRECT
            } else {
                RefFlags::PLT_CALL
            }),
        );
        globals.push(global);
    }
    let resolution = empty_resolution(keys.keys(), globals);
    let order: Vec<_> =
        (0..if shape == "export-only" { 0 } else { count }).map(GlobalId::from_usize_unchecked).collect();
    let flags = ImportFlags::Sparse(flags);
    let output = build(&resolution, &order, &flags, &exports, style);
    let mut ordinary = Vec::new();
    let mut canonical = Vec::new();
    for &id in &order {
        if matches!(resolution.globals[id.index()].def, Definition::LinkerDefined) {
            continue;
        }
        if shape == "canonical" || shape == "mixed" && id.index() % 2 == 0 {
            canonical.push(id);
        } else {
            ordinary.push(id);
        }
    }
    assert_eq!(&output.dynsyms[..ordinary.len()], ordinary);
    assert_eq!(output.gnu_hash_symoffset.index(), ordinary.len() + 1);
    if style == HashStyle::Sysv {
        let expected: Vec<_> = ordinary.iter().chain(&canonical).chain(&exports).copied().collect();
        assert_eq!(output.dynsyms, expected);
    }
    for (index, (&id, offset)) in output.dynsyms.iter().zip(&output.dynsym_name_offs).enumerate() {
        let tail = &output.dynstr[offset.index()..];
        let end = tail.iter().position(|&byte| byte == 0).unwrap();
        assert_eq!(&tail[..end], names[id.index()]);
        assert_eq!(output.dynsym_map.index(id).index(), index + 1);
        assert_eq!(
            output.canonical_plts.contains(&id),
            !matches!(resolution.globals[id.index()].def, Definition::LinkerDefined)
                && (shape == "canonical" || shape == "mixed" && id.index() % 2 == 0)
        );
    }
    let mut fingerprint = 0u64;
    for &byte in &output.dynstr {
        fingerprint = fingerprint.wrapping_mul(31).wrapping_add(u64::from(byte));
    }
    for id in &output.dynsyms {
        fingerprint = fingerprint.wrapping_mul(31).wrapping_add(u64::from(id.get()));
    }
    let size = output.dynsyms.len();
    drop(output);
    let start = Instant::now();
    for _ in 0..iterations {
        black_box(build(black_box(&resolution), black_box(&order), black_box(&flags), black_box(&exports), style));
    }
    println!(
        "{{\"case\":\"{case}\",\"iterations\":{iterations},\"ns\":{},\"size\":{size},\"fingerprint\":{fingerprint}}}",
        start.elapsed().as_nanos()
    );
}
