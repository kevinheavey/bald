//! Translate one Bald crate to a Blood package. See DESIGN.md.
//!
//! `rust-to-blood CRATE_DIR OUT_DIR [--env NAME=VALUE]... [DEPENDENCY]... [RUSTC_ARG...]`
//!
//! A dependency is `--merge CRATE_DIR [--feature NAME]... [--env NAME=VALUE]...`.
#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_lexer;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod aho;
mod any;
mod arena;
mod arm_parts;
mod array_keys;
mod behind;
mod borrows;
mod bounds;
mod built_rows;
mod called_from;
mod callers;
mod carried;
mod caught;
mod children;
mod chosen_iter;
mod clones;
mod closed_locks;
mod collections;
mod commutes;
mod copied;
mod copied_list;
mod crc;
mod demangle;
mod disjoint;
mod dynamic;
mod effects;
mod entries;
mod errors;
mod exprs;
mod fallible;
mod features;
mod fields;
mod fmt;
mod found;
mod freed;
mod gaps;
mod gather;
mod guarded_pair;
mod guards;
mod hash_items;
mod hashing;
mod host;
mod image;
mod in_pool;
mod ints;
mod iters;
mod kept_iters;
mod kept_parts;
mod kinds;
mod landing;
mod later;
mod lazy;
mod left;
mod lent;
mod lent_list;
mod lent_rows;
mod libm;
mod lifetimes;
mod locks;
mod maps;
mod merge;
mod models;
mod moved;
mod no_functions;
mod nth;
mod object_functions;
mod once;
mod once_refs;
mod open_enums;
mod or_insert;
mod order;
mod outside;
mod own_keys;
mod own_option;
mod own_order;
mod owned_part;
mod parallel;
mod parts;
mod paths;
mod pats;
mod payloads;
mod perhaps;
mod pieces;
mod place;
mod pod;
mod pointers;
mod raw_entries;
mod receivers;
mod ref_cells;
mod regions;
mod released;
mod replaced;
mod room;
mod runs;
mod same_address;
mod scopes;
mod searched;
mod searchers;
mod searches;
mod seeded;
mod shared;
mod spread;
mod statics;
mod stored_fns;
mod system;
mod tables;
mod texts;
mod threads;
mod times;
mod tr;
mod turns;
mod twins;
mod two_ways;
mod unset;
mod utf16;
mod waits;
mod ways;
mod whole_lists;
mod writers;
mod zips;

use rustc_attr_ir::AttributeKind;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt};
use std::path::{Path, PathBuf};

const RUNTIME: &str = include_str!("../runtime/rs.blood");

struct Translate {
    package: String,
    /// The dependencies that are compiled as modules.
    merged: Vec<String>,
    out: PathBuf,
    refused: usize,
    /// Whether everything refused is in benchmarks, but for functions without a caller.
    benches_only: bool,
    uncalled: bool,
}

struct Test {
    path: String,
    function: String,
    expected: Option<Option<String>>,
    ignored: bool,
}

impl Translate {
    /// Translate everything, with the locks of `cells` as cells.
    fn translated<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        cells: Vec<ty::Ty<'tcx>>,
    ) -> (tr::Tr<'tcx>, Vec<Test>, Vec<(String, String)>) {
        let mut tr = tr::Tr::new(tcx, self.package.clone(), self.merged.clone(), cells);
        tr.check_storage();
        let mut tests = Vec::new();
        let mut benches = Vec::new();
        for id in tcx.hir_crate_items(()).definitions() {
            if tcx.def_kind(id) != DefKind::Fn {
                continue;
            }
            let path = tcx.def_path_str(id.to_def_id());
            if path.starts_with("bench_") && path.ends_with("::main") {
                benches.push((path, id));
            }
        }
        for (path, id) in test_functions(tcx) {
            let expected = rustc_attr_ir::find_attr!(tcx, id, AttributeKind::ShouldPanic { reason, .. } => reason.map(|r| r.to_string()));
            let ignored = rustc_attr_ir::find_attr!(tcx, id, AttributeKind::Ignore { .. });
            tests.push(Test { path, function: tr.root(id), expected, ignored });
        }
        let benches: Vec<_> = benches.into_iter().map(|(path, id)| (path, tr.root(id))).collect();
        tr.public_roots();
        run(&mut tr);
        (tr, tests, benches)
    }

    /// The generic functions that refused ones call, as a package of their own. See `callers`.
    fn called_by_refused<'tcx>(&self, of: &tr::Tr<'tcx>) -> Option<tr::Tr<'tcx>> {
        let mut tr = tr::Tr::new(of.tcx, self.package.clone(), self.merged.clone(), of.cells.clone());
        let mut seen = std::collections::HashSet::new();
        tr.follow_calls([of.refused_instances(), of.written_out()].concat(), &mut seen);
        while tr.is_asked() {
            run(&mut tr);
            tr.follow_calls(tr.refused_instances(), &mut seen);
        }
        (!tr.fns.is_empty()).then_some(tr)
    }

    /// Write a package, with what `check.py` has to know about its functions.
    fn write_package(&self, out: &Path, tr: &mut tr::Tr<'_>, tests: &[(String, String)], benches: &[(String, String)]) {
        let library = tr.finish();
        let src = out.join("src");
        std::fs::create_dir_all(&src).unwrap();
        let name = &self.package;
        let symbols = [("rs.Mode", "\"chmod\""), (place::PLACE, "\"memset\""), (libm::LIBM, "\"pow\", \"log2\"")];
        let symbols: Vec<_> = symbols.into_iter().filter(|s| tr.uses(s.0)).map(|s| s.1).collect();
        let ffi = if !symbols.is_empty() {
            format!(", ffi: Ffi {{ symbols: [{}] }}", symbols.join(", "))
        } else if tr.runs_children() || tr.uses("std.os.Libc") {
            ", ffi: Ffi {}".to_owned()
        } else {
            String::new()
        };
        write(&out.join("package.blood"), &format!("Package {{ name: \"{name}\", entry: \"{name}.main\"{ffi} }}\n"));
        write(&src.join("rs.blood"), &tr.runtime(RUNTIME));
        write(&src.join("lib.blood"), &library);
        write(&src.join("main.blood"), &tr.main(tests, benches));
        write(&out.join("origins.tsv"), &lines(tr.origins()));
        write(&out.join("instances.tsv"), &lines(tr.instance_lines()));
    }
}

impl Callbacks for Translate {
    fn after_analysis<'tcx>(&mut self, _: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let (mut tr, tests, mut benches) = self.translated(tcx, Vec::new());
        // See `locks`: some locks may have to be cells.
        let gained =
            |tr: &tr::Tr<'tcx>| (tests.iter().filter(|t| !tr.failed.contains(&t.function)).count(), tr.fns.len());
        let (mut cells, mut wanted) = (Vec::new(), tr.wanted.clone());
        // What is refused behind the locks, where cells alone are no gain.
        let mut behind = Vec::new();
        loop {
            wanted.retain(|of| !cells.contains(of));
            if wanted.is_empty() {
                break;
            }
            for of in wanted.drain(..) {
                if !cells.contains(&of) {
                    cells.push(of);
                }
            }
            let again = self.translated(tcx, cells.clone());
            wanted = again.0.wanted.clone();
            if gained(&again.0) > gained(&tr) {
                (tr, _, benches) = again;
                behind.clear();
            } else {
                behind = again.0.errors;
            }
        }
        let known = tr.errors.len();
        self.uncalled = tr.report_uncalled() > 0;
        self.refused = tr.errors.len();
        self.benches_only = tr.errors[..known]
            .iter()
            .all(|(span, _)| tcx.sess.source_map().span_to_diagnostic_string(*span).contains("/benches/"));
        benches.retain(|b| !tr.failed.contains(&b.1));
        let mut seen = std::collections::BTreeSet::new();
        for (span, message) in &tr.errors {
            let at = tcx.sess.source_map().span_to_diagnostic_string(*span);
            if seen.insert(format!("{at}: unsupported: {message}")) {
                eprintln!("{at}: unsupported: {message}");
            }
        }
        for (span, message) in behind {
            let at = tcx.sess.source_map().span_to_diagnostic_string(span);
            let line = format!("{at}: unsupported: {message}");
            if !seen.contains(&line) {
                eprintln!("{line} (seen with the locks as cells)");
            }
        }
        let kept: Vec<_> = (tests.iter())
            .filter(|t| !tr.failed.contains(&t.function))
            .map(|t| (t.path.clone(), t.function.clone()))
            .collect();
        // Before the package is written, which adds to its functions.
        let called = self.called_by_refused(&tr);
        self.write_package(&self.out, &mut tr, &kept, &benches);
        let beside = self.out.join("callers");
        let _ = std::fs::remove_dir_all(&beside);
        if let Some(mut called) = called {
            self.write_package(&beside, &mut called, &[], &[]);
            let place = |span| tcx.sess.source_map().span_to_diagnostic_string(span);
            let refused: std::collections::BTreeSet<_> = called
                .errors
                .iter()
                .map(|(span, message)| format!("{}: unsupported: {message}", place(*span)))
                .collect();
            write(&beside.join("refused.txt"), &lines(refused.into_iter().collect()));
        }
        let list: String = tests
            .iter()
            .map(|t| {
                let expected = match &t.expected {
                    None => "-".to_owned(),
                    Some(reason) => {
                        let reason = reason.clone().unwrap_or_default();
                        format!("panic:{}", reason.replace('\\', "\\\\").replace('\n', "\\n").replace('\t', "\\t"))
                    }
                };
                let state = match t.ignored {
                    true => "ignored",
                    false if tr.failed.contains(&t.function) => "refused",
                    false => "run",
                };
                format!("{}\t{state}\t{expected}\n", t.path)
            })
            .collect();
        write(&self.out.join("tests.tsv"), &list);
        write(&self.out.join("reached.txt"), &lines(tr.reached().into_iter().collect()));
        write(&self.out.join("refused.txt"), &seen.into_iter().map(|line| line + "\n").collect::<String>());
        Compilation::Stop
    }
}

/// Translate all that was asked for.
fn run(tr: &mut tr::Tr<'_>) {
    tr.run();
    tr.check_trapped();
    tr.check_quiet();
    tr.check_held();
    tr.check_blocked();
}

fn lines(all: Vec<String>) -> String {
    all.into_iter().map(|line| line + "\n").collect()
}

/// The functions that the test harness was given, in source order.
fn test_functions(tcx: TyCtxt<'_>) -> Vec<(String, rustc_span::def_id::LocalDefId)> {
    let mut markers = std::collections::BTreeSet::new();
    for id in tcx.hir_crate_items(()).definitions() {
        if let Some(name) = rustc_attr_ir::find_attr!(tcx, id, AttributeKind::RustcTestMarker(name) => *name) {
            markers.insert(name.to_string());
        }
    }
    let mut found = Vec::new();
    for id in tcx.hir_crate_items(()).definitions() {
        if tcx.def_kind(id) == DefKind::Fn {
            let path = tcx.def_path_str(id.to_def_id());
            if markers.contains(&path) {
                found.push((path, id));
            }
        }
    }
    found
}

fn write(path: &Path, text: &str) {
    std::fs::write(path, text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
}

fn rust_files(directory: &Path) -> Vec<PathBuf> {
    let mut files: Vec<_> = std::fs::read_dir(directory)
        .into_iter()
        .flatten()
        .map(|entry| entry.unwrap().path())
        .map(|path| if path.join("main.rs").exists() { path.join("main.rs") } else { path })
        .filter(|path| path.extension().is_some_and(|e| e == "rs"))
        .collect();
    files.sort();
    files
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, krate, out, extra @ ..] = &args[..] else {
        eprintln!("usage: rust-to-blood CRATE_DIR OUT_DIR [RUSTC_ARG...]");
        std::process::exit(2);
    };
    let krate = std::fs::canonicalize(krate).unwrap();
    let out = PathBuf::from(out);
    std::fs::create_dir_all(&out).unwrap();
    let package = krate.file_name().unwrap().to_str().unwrap().replace('-', "_");

    // One root for the library, its integration tests and its benchmarks.
    let library = krate.join("src/lib.rs");
    let source = std::fs::read_to_string(&library).unwrap();
    // The harness and the tests need `std`, which adds only names to such a crate.
    let mut root = source.replacen("#![no_std]", "//![no_std]", 1);
    root.push_str(&format!("\nextern crate self as {package};\n"));
    for (kind, directory) in [("it", "tests"), ("bench", "benches")] {
        for file in rust_files(&krate.join(directory)) {
            // `tests/NAME.rs` or `tests/NAME/main.rs`
            let named = if file.ends_with("main.rs") { file.parent().unwrap() } else { &file };
            let stem = named.file_stem().unwrap().to_str().unwrap().replace('-', "_");
            root.push_str(&format!("#[path = {:?}] #[allow(warnings)] mod {kind}_{stem};\n", file.to_str().unwrap()));
        }
    }
    let input = krate.join("src/lib.rs");
    // SAFETY: no other thread runs yet.
    unsafe {
        std::env::set_var("CARGO_MANIFEST_DIR", &krate);
        std::env::set_var("CARGO_PKG_NAME", krate.file_name().unwrap());
    }
    let (mut crates, mut given) = (Vec::new(), Vec::new());
    let mut extra = extra.iter();
    while let Some(arg) = extra.next() {
        let mut value = || extra.next().unwrap_or_else(|| panic!("a value after {arg}"));
        match arg.as_str() {
            "--merge" => {
                let directory = std::fs::canonicalize(value()).unwrap();
                let name = directory.file_name().unwrap().to_str().unwrap().replace('-', "_");
                crates.push(merge::Dependency { name, directory, features: Vec::new(), env: Vec::new() });
            }
            "--feature" => {
                let feature = value();
                match crates.last_mut() {
                    // Such code is instructions that Blood can't call, beside a plain way to the same result.
                    _ if feature == "simd" => {}
                    Some(merged) => merged.features.push(feature.clone()),
                    None => given.push(format!("--cfg=feature={feature:?}")),
                }
            }
            "--env" => {
                let (key, value) = value().split_once('=').expect("--env NAME=VALUE");
                match crates.last_mut() {
                    Some(merged) => merged.env.push((key.into(), value.into())),
                    // SAFETY: no other thread runs yet.
                    None => unsafe { std::env::set_var(key, value) },
                }
            }
            _ => given.push(arg.clone()),
        }
    }
    for merge::Dependency { name, directory, .. } in &crates {
        root.push_str(&format!("#[path = {:?}] #[allow(warnings)] mod {name};\n", directory.join("src/lib.rs")));
    }
    if !crates.is_empty() && !root.contains("\nextern crate alloc;") {
        root.push_str("extern crate alloc;\n");
    }
    root.push_str(&format!("#[allow(warnings)] const fn {}() -> ! {{ loop {{}} }}\n", merge::UNCLEAR));
    let names: Vec<String> = crates.iter().map(|c| c.name.clone()).collect();
    let merged =
        merge::Merged { root: input.clone(), text: root, package: package.clone(), crates, unclear: Vec::new() };
    let mut rustc: Vec<String> =
        ["rust-to-blood", "--edition=2024", "--test", "--cap-lints=allow", "-Zno-steal-thir", "-Copt-level=3"]
            .map(str::to_owned)
            .to_vec();
    rustc.extend(["--crate-name".to_owned(), package.clone(), input.to_str().unwrap().to_owned()]);
    rustc.push("-Zcrate-attr=allow(warnings)".to_owned());
    rustc.extend(given);
    struct Driver {
        translate: Translate,
        merged: merge::Merged,
        /// Whether to look for functions to leave out.
        first: bool,
        unclear: Vec<merge::Unclear>,
    }
    impl Callbacks for Driver {
        fn config(&mut self, config: &mut rustc_interface::interface::Config) {
            config.file_loader = Some(Box::new(merge::Files { merged: self.merged.clone() }));
        }
        fn after_expansion<'tcx>(
            &mut self,
            _: &rustc_interface::interface::Compiler,
            tcx: TyCtxt<'tcx>,
        ) -> Compilation {
            if self.first {
                self.unclear = merge::unclear(tcx, &self.merged.crates);
            }
            if self.unclear.is_empty() || !self.first { Compilation::Continue } else { Compilation::Stop }
        }
        fn after_analysis<'tcx>(&mut self, c: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
            self.translate.after_analysis(c, tcx)
        }
    }
    let translate = Translate { package, merged: names, out, refused: 0, benches_only: false, uncalled: false };
    let mut driver = Driver { translate, first: !merged.crates.is_empty(), merged, unclear: Vec::new() };
    let done = rustc_driver::catch_fatal_errors(|| rustc_driver::run_compiler(&rustc, &mut driver));
    if done.is_err() && driver.unclear.is_empty() {
        std::process::exit(101);
    }
    if !driver.unclear.is_empty() {
        eprintln!("compiled again without {} functions", driver.unclear.len());
        driver.merged.unclear = std::mem::take(&mut driver.unclear);
        driver.first = false;
        rustc_driver::run_compiler(&rustc, &mut driver);
    }
    let driver = driver.translate;
    if driver.refused != 0 {
        eprintln!("refused {} constructs", driver.refused);
        std::process::exit(match (driver.benches_only, driver.uncalled) {
            (false, _) => 1,
            (true, false) => 3,
            (true, true) => 4,
        });
    }
}
