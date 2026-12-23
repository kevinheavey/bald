//! Random combinations of wasm-ld options for one program.
use crate::program::{DATA, FUNCTIONS, Program, Shape};
use bald_test_support_fuzz::Rng;
use serde_json::{Value, json};

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Kind {
    Executable,
    Pie,
    Shared,
}

pub struct Link {
    /// The inputs are given in a response file.
    pub response: bool,
    pub kind: Kind,
    /// Some inputs go through `-r` first, linked by one of the linkers.
    pub partial: Option<Partial>,
    /// Some inputs are linked as the shared library `lib.so`, by one of the linkers.
    pub library: Option<Partial>,
    /// Whether Bald leaves room for edits: `None` lets it decide.
    pub incremental: Option<bool>,
    /// Everything but the output, and for a partial link the inputs left.
    pub arguments: Vec<String>,
}

pub struct Partial {
    pub by_bald: bool,
    pub inputs: Vec<String>,
    pub options: Vec<String>,
}

impl Partial {
    pub fn json(&self) -> Value {
        json!({ "by_bald": self.by_bald, "inputs": self.inputs, "options": self.options })
    }
}

struct Chooser<'a> {
    rng: &'a mut Rng,
    out: Vec<Vec<String>>,
}

impl Link {
    /// What an accepted link adds to the coverage of a run.
    pub fn features(&self) -> Vec<&'static str> {
        let kind = match (self.kind, &self.library) {
            (Kind::Executable, None) => "link_executable",
            (Kind::Executable, Some(_)) => "link_executable_library",
            (Kind::Pie, None) => "link_pie",
            (Kind::Pie, Some(_)) => "link_pie_library",
            (Kind::Shared, None) => "link_shared",
            (Kind::Shared, Some(_)) => "link_shared_library",
        };
        let partial = self.partial.as_ref().map(|_| "link_partial");
        [kind].into_iter().chain(partial).collect()
    }

    /// Whether the last of the options that start with `option` ends in one of `values`.
    fn last(&self, option: &str, values: &[&str]) -> bool {
        let value = self.arguments.iter().rev().find_map(|a| a.strip_prefix(option));
        value.is_some_and(|value| values.contains(&value))
    }
    fn has(&self, options: &[&str]) -> bool {
        self.arguments.iter().any(|a| options.contains(&a.as_str()))
    }
    /// Whether a test's results may differ, for a reason that `crates/bald-wasm/PARITY.md` gives.
    pub fn expects(&self, test: &str, theirs: &Value, ours: &Value, hidden_data: bool) -> bool {
        let strings = ["_string", "_string_table", "_comdat_data"].iter().any(|feature| test.ends_with(feature));
        // wasm-ld 23 misplaces merged strings.
        (strings && self.kind != Kind::Executable && self.has(&["--no-merge-data-segments"]))
            // It adds a thread-local's offset twice.
            || (test.ends_with("_tls") && self.kind != Kind::Executable && !self.has(&["--shared-memory"]))
            // It gives missing hidden functions the address `__table_base`.
            || (test.ends_with("_call") && self.kind != Kind::Executable && ours == "-1")
            // It gives pointers to missing hidden data the address `__memory_base`.
            || (test.ends_with("_data_pointer") && self.kind != Kind::Executable && hidden_data)
            // It gives missing functions an address that traps, not a null one.
            || (theirs == "trap"
                && ours == "-1"
                && self.stubs())
    }
    /// Whether some inputs are linked only if something needs them.
    pub fn lazy(&self) -> bool {
        let partial = self.partial.iter().chain(&self.library).flat_map(|p| &p.inputs);
        self.arguments.iter().chain(partial).any(|a| a.ends_with(".a") || a.starts_with("-l") || a == "--start-lib")
    }
    /// Whether calls to missing functions go to a stub. In wasm-ld it may have a table slot.
    pub fn stubs(&self) -> bool {
        self.has(&["--warn-unresolved-symbols", "--unresolved-symbols=ignore-all"])
    }
    /// Whether wasm-ld keeps the discarded copies of COMDATs, which take memory.
    pub fn keeps_discarded(&self) -> bool {
        self.has(&["--no-gc-sections"]) || self.partial.is_some()
    }
    /// Whether Bald keeps the data of COMDATs in segments of their own.
    pub fn regroups(&self) -> bool {
        self.has(&["--emit-relocs"])
    }
    /// With so little stack, tests overwrite data or trap, which depends on the layout.
    pub fn starved(&self) -> bool {
        self.last("stack-size=", &["0", "16", "17", "1024"])
    }
    /// Node 24 cannot load modules with small pages.
    pub fn small_pages(&self) -> bool {
        self.last("--page-size=", &["1"])
    }
    /// Whether data may stand at address 0.
    pub fn null_data(&self) -> bool {
        self.last("stack-size=", &["0"]) || self.last("--global-base=", &["0"])
    }
}

impl Chooser<'_> {
    fn maybe(&mut self, p: f64, options: &[&str]) {
        if self.rng.chance(p) {
            let option = self.rng.choice(options);
            self.push(option);
        }
    }
    fn push(&mut self, option: &str) {
        self.out.push(option.split(' ').map(str::to_owned).collect());
    }
}

fn symbols(o: &mut Chooser<'_>, shape: &Shape) {
    let pool: Vec<&str> = FUNCTIONS
        .iter()
        .chain(&DATA)
        .copied()
        .chain(["absent", "seen", "calls", "count", "refs", "mine", "asm_init"])
        .collect();
    let linker = [
        "__heap_base",
        "__data_end",
        "__stack_pointer",
        "__wasm_call_ctors",
        "__start_entries",
        "__stop_entries",
        "__dso_handle",
        "__memory_base",
        "__table_base",
        "__indirect_function_table",
        "__stack_low",
        "__stack_high",
        "__global_base",
        "__heap_end",
        "__tls_base",
        "__tls_size",
        "__wasm_init_tls",
        "__wasm_first_page_end",
        "__rodata_start",
        "__rodata_end",
        "__init_tls_base",
        "__wasm_init_memory",
        "__wasm_apply_data_relocs",
    ];
    for _ in 0..o.rng.below(4) {
        let name = if o.rng.chance(0.3) { o.rng.choice(&linker) } else { o.rng.choice(&pool) };
        let option =
            o.rng.choice(&["--export=", "--export-if-defined=", "-u ", "--undefined=", "--export-if-defined="]);
        o.push(&format!("{option}{name}"));
    }
    if o.rng.chance(0.1) {
        let name = o.rng.choice(&pool[..4]);
        o.push(&format!("--wrap={name}"));
    }
    if !shape.undefined.is_empty() || o.rng.chance(0.2) {
        o.maybe(
            0.95,
            &[
                "--allow-undefined",
                "--import-undefined",
                "--unresolved-symbols=ignore-all",
                "--warn-unresolved-symbols",
                "--unresolved-symbols=import-dynamic",
                "--allow-undefined-file=allowed.txt",
                "--unresolved-symbols=report-all",
            ],
        );
    }
    if shape.duplicates {
        o.maybe(0.8, &["--allow-multiple-definition", "-z muldefs"]);
    } else {
        o.maybe(0.05, &["--allow-multiple-definition", "--no-allow-multiple-definition"]);
    }
    o.maybe(0.1, &["--export-all", "--export-all --no-gc-sections"]);
    o.maybe(0.15, &["--export-dynamic", "-E", "--no-export-dynamic"]);
}

fn memory(o: &mut Chooser<'_>, shape: &Shape, kind: Kind) {
    o.maybe(
        0.3,
        &[
            "-z stack-size=0",
            "-z stack-size=16",
            "-z stack-size=1024",
            "-z stack-size=65536",
            "-z stack-size=100000",
            "-z stack-size=1048576",
            "-z stack-size=17",
        ],
    );
    o.maybe(0.3, &["--stack-first", "--no-stack-first"]);
    if kind == Kind::Executable || o.rng.chance(0.1) {
        o.maybe(
            0.2,
            &[
                "--global-base=0",
                "--global-base=1",
                "--global-base=1024",
                "--global-base=4096",
                "--global-base=65535",
                "--global-base=1000000",
                "--global-base=1234567",
            ],
        );
        o.maybe(0.1, &["--table-base=1", "--table-base=2", "--table-base=100", "--table-base=0"]);
    }
    o.maybe(
        0.15,
        &[
            "--initial-memory=0",
            "--initial-memory=65536",
            "--initial-memory=131072",
            "--initial-memory=2097152",
            "--initial-memory=16777216",
            "--initial-memory=100000",
        ],
    );
    o.maybe(
        0.15,
        &[
            "--max-memory=65536",
            "--max-memory=2097152",
            "--max-memory=16777216",
            "--max-memory=4294967296",
            "--max-memory=100001",
            "--max-memory=0",
        ],
    );
    o.maybe(
        0.1,
        &[
            "--initial-heap=0",
            "--initial-heap=65536",
            "--initial-heap=16",
            "--initial-heap=1048576",
            "--initial-heap=100",
        ],
    );
    o.maybe(0.08, &["--no-growable-memory"]);
    o.maybe(0.05, &["--page-size=1", "--page-size=65536"]);
    o.maybe(0.15, &["--import-memory", "--import-memory=host,heap", "--import-memory=solo"]);
    if kind != Kind::Shared || o.rng.chance(0.1) {
        o.maybe(0.15, &["--export-memory", "--export-memory=public", "--no-export-memory"]);
        o.maybe(0.15, &["--export-table", "--growable-table", "--import-table", "--export-table --growable-table"]);
    }
    if shape.atomics && o.rng.chance(0.85) {
        o.push("--shared-memory");
        o.maybe(0.9, &["--max-memory=16777216", "--max-memory=33554432"]);
    }
}

fn output(o: &mut Chooser<'_>, kind: Kind) {
    o.maybe(0.2, &["--no-gc-sections", "--gc-sections", "--gc-sections --print-gc-sections"]);
    o.maybe(
        0.35,
        &[
            "--strip-all",
            "-s",
            "--strip-debug",
            "-S",
            "--strip-debug --keep-section=notes",
            "--strip-all --keep-section=notes",
            "--strip-all --keep-section=name",
        ],
    );
    o.maybe(0.15, &["--compress-relocations --strip-debug", "--compress-relocations --strip-all"]);
    o.maybe(0.2, &["-O0", "-O1", "-O2", "-O3"]);
    o.maybe(0.2, &["--no-merge-data-segments", "--merge-data-segments"]);
    o.maybe(0.1, &["--emit-relocs"]);
    o.maybe(0.1, &["--build-id", "--build-id=fast", "--build-id=sha1", "--build-id=0x12345678", "--build-id=none"]);
    o.maybe(0.05, &["--no-check-features", "--check-features"]);
    o.maybe(
        0.05,
        &[
            "--features=mutable-globals,bulk-memory,sign-ext",
            "--extra-features=tail-call",
            "--features=",
            "--extra-features=bulk-memory",
            "--features=atomics,bulk-memory,mutable-globals",
        ],
    );
    o.maybe(0.05, &["--no-demangle", "--demangle"]);
    o.maybe(0.05, &["--fatal-warnings", "--no-fatal-warnings"]);
    o.maybe(
        0.05,
        &["-Map=map.txt", "--Map=map.txt", "--why-extract=why.txt", "--trace", "--trace-symbol=s0", "--verbose"],
    );
    if kind == Kind::Shared {
        o.maybe(0.3, &["-Bsymbolic", "--soname=lib.so", "--no-shlib-sigcheck"]);
    }
}

/// Divide the inputs of a link in two, and put `output` in place of the first part.
fn split(rng: &mut Rng, wide: bool, items: &[Vec<String>], output: &str) -> (Partial, Vec<Vec<String>>) {
    let (mut first, mut rest) = (vec!["-L.".to_owned()], Vec::new());
    let mut objects = 0;
    for item in items {
        let object = item.last().is_some_and(|last| last.ends_with(".o"));
        if item[0] != "-L." && rng.chance(0.6) {
            objects += usize::from(object);
            first.extend(item.iter().cloned());
        } else {
            rest.push(item.clone());
        }
    }
    if objects == 0 {
        first.push("empty.o".into());
    }
    let mut options = Vec::new();
    if wide {
        options.extend(["-m".to_owned(), "wasm64".to_owned()]);
    }
    if rng.chance(0.2) {
        options.push(
            rng.choice(&["-S", "-s", "--no-merge-data-segments", "-O2", "--build-id", "--strip-debug"]).to_owned(),
        );
    }
    rest.insert(rng.below(rest.len() + 1), vec![output.into()]);
    (Partial { by_bald: rng.chance(0.7), inputs: first, options }, rest)
}

pub fn choose(rng: &mut Rng, program: &Program) -> Link {
    let shape = &program.shape;
    let kind = if shape.pic && rng.chance(0.7) { rng.choice(&[Kind::Pie, Kind::Shared]) } else { Kind::Executable };
    let (mut partial, mut library, mut items) = (None, None, program.items.clone());
    if rng.chance(0.25) {
        let (first, rest) = split(rng, shape.wide, &items, "partial.o");
        (partial, items) = (Some(first), rest);
    }
    if shape.pic && rng.chance(0.3) {
        let (first, rest) = split(rng, shape.wide, &items, "lib.so");
        (library, items) = (Some(first), rest);
    }
    let mut o = Chooser { rng, out: Vec::new() };
    symbols(&mut o, shape);
    memory(&mut o, shape, kind);
    output(&mut o, kind);
    o.rng.shuffle(&mut o.out);
    let mut options: Vec<String> = Vec::new();
    if shape.wide {
        options.extend(["-m".into(), "wasm64".into()]);
    }
    if library.is_some() && kind == Kind::Executable {
        options.push("-Bdynamic".into());
    }
    match kind {
        Kind::Executable => {
            options.push(if o.rng.chance(0.9) { "--no-entry" } else { "--entry=s0" }.into());
        }
        Kind::Pie => options.extend(["--pie".into(), "--no-entry".into()]),
        Kind::Shared => options.push("--shared".into()),
    }
    options.extend(o.out.concat());
    let mut arguments = items.concat();
    let at = if rng.chance(0.5) { 0 } else { arguments.len() };
    arguments.splice(at..at, options);
    let incremental = rng.choice(&[None, Some(true), Some(false), Some(false)]);
    Link { kind, response: rng.chance(0.1), partial, library, incremental, arguments }
}
