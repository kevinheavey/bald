//! Editable, acyclic, freestanding x86-64 translation units for a position
//! independent executable: thread-local arrays, tables of function pointers
//! (each a dynamic relocation), and calls into a shared library.
use bald_test_support_fuzz::Rng;
use std::collections::BTreeSet;
use std::fmt::Write;

const OPS: &[&str] = &["a += x * K;", "a ^= K;", "a -= x + K;", "a |= K;", "a += K;", "a ^= x << (K % 5);"];
/// What the shared library defines, as its importers declare it.
const IMPORTS: &[(&str, &str)] = &[
    ("lfun0", "int lfun0(int);"),
    ("lfun1", "int lfun1(int);"),
    ("lfun2", "int lfun2(int);"),
    ("lfun3", "int lfun3(int);"),
    ("ldata", "extern int ldata[4];"),
];
pub const LIBRARY: &str = "int lcount;
__attribute__((visibility(\"default\"))) int lfun0(int x) { return x * 3 + 1; }
__attribute__((visibility(\"default\"))) int lfun1(int x) { lcount++; return x ^ 0x55; }
__attribute__((visibility(\"default\"))) int lfun2(int x) { return x - 7 + lcount; }
__attribute__((visibility(\"default\"))) int lfun3(int x) { return (x << 2) | 1; }
__attribute__((visibility(\"default\"))) int ldata[4] = {11, 22, 33, 44};
";

fn op(rng: &mut Rng) -> String {
    rng.choice(OPS).replace('K', &rng.int(1, 999).to_string())
}

struct Function {
    name: String,
    /// Calls go only to functions of a higher serial: no recursion.
    serial: usize,
    body: Vec<String>,
    constant: usize,
    calls: Vec<String>,
    imports: Vec<&'static str>,
    /// Thread-local arrays it updates, each at an index.
    tls: Vec<(String, usize)>,
    /// Tables of function pointers it calls through.
    tables: Vec<String>,
    weak: bool,
    hidden: bool,
}

struct Tls {
    name: String,
    len: usize,
    init: bool,
    align: usize,
}

struct Table {
    name: String,
    entries: Vec<String>,
}

#[derive(Default)]
struct Unit {
    funcs: Vec<Function>,
    tls: Vec<Tls>,
    tables: Vec<Table>,
}

pub struct Program {
    units: Vec<Unit>,
    roots: BTreeSet<String>,
    serial: usize,
}

impl Program {
    pub fn generate(rng: &mut Rng) -> Self {
        let mut program = Self { units: Vec::new(), roots: BTreeSet::new(), serial: 0 };
        for unit in 0..rng.int(2, 4) {
            program.units.push(Unit::default());
            for _ in 0..rng.int(1, 4) {
                program.add_func(unit, rng);
            }
            for _ in 0..rng.int(0, 2) {
                program.add_tls(unit, rng);
            }
            for _ in 0..rng.int(0, 2) {
                program.add_table(unit);
            }
        }
        for (unit, index) in program.slots() {
            for _ in 0..rng.int(0, 2) {
                program.add_call(unit, index, rng);
            }
        }
        let names: Vec<String> = program.functions().cloned().collect();
        program.roots = rng.sample(&names, (names.len() / 2).max(1)).into_iter().collect();
        program
    }

    /// Every initialized function pointer in the uncollected profile
    /// requires a loader adjustment. Empty tables contain a literal zero.
    #[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
    pub fn pointers(&self) -> usize {
        self.units.iter().flat_map(|u| &u.tables).map(|t| t.entries.len()).sum()
    }

    pub fn units(&self) -> usize {
        self.units.len()
    }

    /// The names of the functions it defines.
    pub fn functions(&self) -> impl Iterator<Item = &String> {
        self.units.iter().flat_map(|unit| &unit.funcs).map(|function| &function.name)
    }

    /// Each thread-local array's name and the alignment its source asks for.
    pub fn thread_locals(&self) -> impl Iterator<Item = (&String, u64)> {
        self.units.iter().flat_map(|unit| &unit.tls).map(|tls| (&tls.name, tls.align as u64))
    }

    fn slots(&self) -> Vec<(usize, usize)> {
        (self.units.iter().enumerate()).flat_map(|(u, unit)| (0..unit.funcs.len()).map(move |f| (u, f))).collect()
    }

    fn next(&mut self) -> usize {
        self.serial += 1;
        self.serial
    }

    fn add_func(&mut self, unit: usize, rng: &mut Rng) {
        let serial = self.next();
        self.units[unit].funcs.push(Function {
            name: format!("f{serial}"),
            serial,
            body: (0..rng.int(1, 3)).map(|_| op(rng)).collect(),
            constant: rng.int(1, 50),
            calls: Vec::new(),
            imports: Vec::new(),
            tls: Vec::new(),
            tables: Vec::new(),
            weak: false,
            hidden: rng.chance(0.3),
        });
    }

    fn add_tls(&mut self, unit: usize, rng: &mut Rng) {
        let serial = self.next();
        let tls = Tls {
            name: format!("t{serial}"),
            len: rng.choice(&[1, 4, 64]),
            init: rng.chance(0.5),
            align: rng.choice(&[4, 16, 64]),
        };
        self.units[unit].tls.push(tls);
    }

    fn add_table(&mut self, unit: usize) {
        let serial = self.next();
        self.units[unit].tables.push(Table { name: format!("p{serial}"), entries: Vec::new() });
    }

    /// A call to a function defined later, in this unit or another.
    fn add_call(&mut self, unit: usize, index: usize, rng: &mut Rng) -> bool {
        let serial = self.units[unit].funcs[index].serial;
        let later: Vec<String> =
            (self.units.iter().flat_map(|u| &u.funcs)).filter(|f| f.serial > serial).map(|f| f.name.clone()).collect();
        if later.is_empty() {
            return false;
        }
        self.units[unit].funcs[index].calls.push(rng.choice(&later));
        true
    }

    fn tls_len(&self, name: &str) -> Option<usize> {
        self.units.iter().flat_map(|unit| &unit.tls).find(|tls| tls.name == name).map(|tls| tls.len)
    }

    /// Drop the uses of what an edit removed.
    fn repair(&mut self) {
        let serials: std::collections::HashMap<String, usize> =
            (self.units.iter().flat_map(|u| &u.funcs)).map(|f| (f.name.clone(), f.serial)).collect();
        let tls: BTreeSet<String> = self.units.iter().flat_map(|u| &u.tls).map(|t| t.name.clone()).collect();
        let tables: BTreeSet<String> = self.units.iter().flat_map(|u| &u.tables).map(|t| t.name.clone()).collect();
        for unit in &mut self.units {
            for function in &mut unit.funcs {
                let serial = function.serial;
                function.calls.retain(|call| serials.get(call).is_some_and(|&callee| callee > serial));
                function.tls.retain(|(name, _)| tls.contains(name));
                function.tables.retain(|name| tables.contains(name));
            }
            for table in &mut unit.tables {
                table.entries.retain(|entry| serials.contains_key(entry));
            }
        }
        self.roots.retain(|root| serials.contains_key(root));
        if self.roots.is_empty() {
            self.roots.insert(self.units[0].funcs[0].name.clone());
        }
    }

    /// One edit, by its name: `skip` where it found nothing to change.
    /// Small edits are common, so that patches as well as full links recur.
    pub fn edit(&mut self, rng: &mut Rng) -> &'static str {
        let slots = self.slots();
        let (u, f) = rng.choice(&slots);
        let names: Vec<String> = self.functions().cloned().collect();
        let all_tls: Vec<(String, usize)> =
            self.units.iter().flat_map(|unit| &unit.tls).map(|t| (t.name.clone(), t.len)).collect();
        let tables: Vec<(usize, usize)> =
            (self.units.iter().enumerate()).flat_map(|(u, unit)| (0..unit.tables.len()).map(move |t| (u, t))).collect();
        let units = self.units.len();
        let edit = match (rng.random() * 30.) as usize {
            0..=3 => {
                self.units[u].funcs[f].constant = rng.int(1, 50);
                "constant"
            }
            4..=6 => {
                let body = &mut self.units[u].funcs[f].body;
                let at = rng.below(body.len());
                body[at] = op(rng);
                "body"
            }
            7..=10 => {
                if self.add_call(u, f, rng) {
                    "add_call"
                } else {
                    "skip"
                }
            }
            11..=14 => {
                let calls = &mut self.units[u].funcs[f].calls;
                if calls.is_empty() {
                    "skip"
                } else {
                    calls.remove(rng.below(calls.len()));
                    "drop_call"
                }
            }
            15..=16 => {
                let imports = &mut self.units[u].funcs[f].imports;
                if !imports.is_empty() && rng.chance(0.5) {
                    imports.pop();
                    "drop_import"
                } else {
                    imports.push(rng.pick(IMPORTS).0);
                    "add_import"
                }
            }
            17..=18 => {
                let uses = &mut self.units[u].funcs[f].tls;
                if !uses.is_empty() && rng.chance(0.5) {
                    uses.pop();
                    "drop_tls_use"
                } else if all_tls.is_empty() {
                    "skip"
                } else {
                    let (name, len) = rng.choice(&all_tls);
                    uses.push((name, rng.below(len)));
                    "add_tls_use"
                }
            }
            19..=20 => {
                if tables.is_empty() {
                    self.add_table(rng.below(units));
                    "add_table"
                } else {
                    let (tu, t) = rng.choice(&tables);
                    let entries = &mut self.units[tu].tables[t].entries;
                    if !entries.is_empty() && rng.chance(0.4) {
                        entries.pop();
                        "drop_pointer"
                    } else {
                        entries.push(rng.choice(&names));
                        "add_pointer"
                    }
                }
            }
            21 => {
                if tables.is_empty() {
                    "skip"
                } else {
                    let (tu, t) = rng.choice(&tables);
                    let name = self.units[tu].tables[t].name.clone();
                    let uses = &mut self.units[u].funcs[f].tables;
                    if let Some(at) = uses.iter().position(|used| *used == name) {
                        uses.remove(at);
                        "drop_table_use"
                    } else {
                        uses.push(name);
                        "add_table_use"
                    }
                }
            }
            22 => {
                let name = self.units[u].funcs[f].name.clone();
                if self.roots.contains(&name) && self.roots.len() > 1 {
                    self.roots.remove(&name);
                    "drop_root"
                } else if self.roots.insert(name) {
                    "add_root"
                } else {
                    "skip"
                }
            }
            23 => {
                let function = &mut self.units[u].funcs[f];
                function.weak = !function.weak;
                "binding"
            }
            24 => {
                self.add_func(rng.below(units), rng);
                "add_func"
            }
            25 => {
                let funcs = &mut self.units[rng.below(units)].funcs;
                if funcs.len() > 1 {
                    funcs.remove(rng.below(funcs.len()));
                    "drop_func"
                } else {
                    "skip"
                }
            }
            26 => {
                self.add_tls(rng.below(units), rng);
                "add_tls"
            }
            27 => {
                let tls = &mut self.units[rng.below(units)].tls;
                if tls.is_empty() {
                    "skip"
                } else {
                    tls.remove(rng.below(tls.len()));
                    "drop_tls"
                }
            }
            28 => match self.units.iter_mut().flat_map(|unit| &mut unit.tls).nth(rng.below(all_tls.len().max(1))) {
                Some(tls) => {
                    tls.init = !tls.init;
                    "tls_init"
                }
                None => "skip",
            },
            _ => match self.units.iter_mut().flat_map(|unit| &mut unit.tls).nth(rng.below(all_tls.len().max(1))) {
                Some(tls) => {
                    tls.len = rng.choice(&[1, 4, 64, 300]);
                    "tls_size"
                }
                None => "skip",
            },
        };
        self.repair();
        edit
    }

    /// Unit `index`'s source. It declares only what it uses, so an edit
    /// leaves the other units' objects as they were.
    pub fn source(&self, index: usize) -> String {
        let unit = &self.units[index];
        let mut declared = BTreeSet::new();
        let mut head = String::new();
        let mut declare = |line: String| {
            if declared.insert(line.clone()) {
                head += &line;
                head.push('\n');
            }
        };
        let own_tls: BTreeSet<&str> = unit.tls.iter().map(|t| t.name.as_str()).collect();
        let own_tables: BTreeSet<&str> = unit.tables.iter().map(|t| t.name.as_str()).collect();
        let own_funcs: BTreeSet<&str> = unit.funcs.iter().map(|f| f.name.as_str()).collect();
        for table in &unit.tables {
            for entry in table.entries.iter().filter(|entry| !own_funcs.contains(entry.as_str())) {
                declare(format!("int {entry}(int);"));
            }
        }
        for function in &unit.funcs {
            for call in function.calls.iter().filter(|call| !own_funcs.contains(call.as_str())) {
                declare(format!("int {call}(int);"));
            }
            for import in &function.imports {
                declare(IMPORTS.iter().find(|(name, _)| name == import).unwrap().1.to_owned());
            }
            for (name, _) in function.tls.iter().filter(|(name, _)| !own_tls.contains(name.as_str())) {
                declare(format!("extern __thread int {name}[{}];", self.tls_len(name).unwrap()));
            }
            for name in function.tables.iter().filter(|name| !own_tables.contains(name.as_str())) {
                declare(format!("extern int (*const {name}[])(int); extern const int {name}_n;"));
            }
        }
        let mut source = head;
        // Forward declarations of its own functions, for calls and tables.
        for function in &unit.funcs {
            writeln!(source, "int {}(int);", function.name).unwrap();
        }
        for tls in &unit.tls {
            let init = if tls.init {
                let values: Vec<String> = (0..tls.len.min(4)).map(|i| (i + 3).to_string()).collect();
                format!(" = {{{}}}", values.join(", "))
            } else {
                String::new()
            };
            writeln!(source, "__attribute__((aligned({}))) __thread int {}[{}]{init};", tls.align, tls.name, tls.len)
                .unwrap();
        }
        for table in &unit.tables {
            let entries = if table.entries.is_empty() { "0".to_owned() } else { table.entries.join(", ") };
            writeln!(
                source,
                "int (*const {}[])(int) = {{ {entries} }}; const int {}_n = {};",
                table.name,
                table.name,
                table.entries.len().max(1)
            )
            .unwrap();
        }
        for function in &unit.funcs {
            if function.weak {
                source += "__attribute__((weak)) ";
            }
            if function.hidden {
                source += "__attribute__((visibility(\"hidden\"))) ";
            }
            write!(
                source,
                "int {}(int x) {{ int a = x + {}; {}",
                function.name,
                function.constant,
                function.body.join(" ")
            )
            .unwrap();
            for call in &function.calls {
                write!(source, " if (x < 1000) a += {call}(a & 255);").unwrap();
            }
            for import in &function.imports {
                if *import == "ldata" {
                    source += " a += ldata[a & 3];";
                } else {
                    write!(source, " a += {import}(a);").unwrap();
                }
            }
            for (name, at) in &function.tls {
                let at = at % self.tls_len(name).unwrap();
                write!(source, " {name}[{at}] += a; a ^= {name}[{at}];").unwrap();
            }
            for name in &function.tables {
                // A table may name the caller or what calls it: a callee given
                // 1000 or more calls nothing, so no call through one recurses.
                write!(
                    source,
                    " for (int i = 0; i < {name}_n; i++) if ({name}[i] && x < 1000) a += {name}[i](1000 + (a & 1023));"
                )
                .unwrap();
            }
            source += " return a; }\n";
        }
        source
    }

    /// `_start`, which prints what each root returns and exits.
    pub fn entry(&self) -> String {
        let mut text = String::new();
        for root in &self.roots {
            writeln!(text, "int {root}(int);").unwrap();
        }
        text += "static void put(unsigned v) { char b[11]; int n = 10; b[10] = '\\n'; \
                 do { b[--n] = '0' + v % 10; v /= 10; } while (v); \
                 __asm__ volatile(\"syscall\" :: \"a\"(1), \"D\"(1), \"S\"(b + n), \"d\"(11 - n) : \"rcx\", \"r11\", \"memory\"); }\n";
        text += "void _start(void) { unsigned r = 0;\n";
        for (i, root) in self.roots.iter().enumerate() {
            writeln!(text, "  r = r * 31 + {root}({}); put(r);", i + 1).unwrap();
        }
        text += "  __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(0)); __builtin_unreachable(); }\n";
        text
    }
}

#[test]
fn edits_keep_programs_acyclic_and_declared() {
    let mut rng = Rng::new(7);
    for _ in 0..50 {
        let mut program = Program::generate(&mut rng);
        for _ in 0..30 {
            program.edit(&mut rng);
            for unit in &program.units {
                for function in &unit.funcs {
                    let later = |name: &String| {
                        (program.units.iter().flat_map(|u| &u.funcs))
                            .any(|f| &f.name == name && f.serial > function.serial)
                    };
                    assert!(function.calls.iter().all(later), "{} calls back", function.name);
                }
            }
            assert!(!program.roots.is_empty());
            for index in 0..program.units() {
                let source = program.source(index);
                for (name, _) in program.units[index].funcs.iter().flat_map(|f| &f.tls) {
                    assert!(source.contains(&format!("{name}[")), "{name} undeclared in {source}");
                }
            }
        }
    }
}
