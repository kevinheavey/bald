//! Editable freestanding C units that refer to each other's functions and
//! data: direct calls, element reads and writes, data pointers and function
//! tables. Every name keeps its unit-independent serial across edits, so an
//! edit changes only what it names and a relink can patch it.
use bald_test_support_fuzz::Rng;
use std::fmt::Write;

const OPS: &[&str] =
    &["a += x * K;", "a ^= K;", "a -= x + K;", "a |= K;", "a &= 0xffffu ^ K;", "a += K;", "a ^= x << (K % 5);"];
/// Calls stop at this depth, so call trees stay small for the emulator.
const DEPTH: usize = 3;

fn op(rng: &mut Rng) -> String {
    rng.choice(OPS).replace('K', &rng.int(1, 9998).to_string())
}

#[derive(Debug)]
struct Function {
    serial: usize,
    body: Vec<String>,
    constant: usize,
    weak: bool,
    /// Functions with higher serials only, so calls never recurse.
    calls: Vec<usize>,
    /// (data serial, element) of an array.
    reads: Vec<(usize, usize)>,
}

#[derive(Clone, Debug)]
enum Kind {
    Init {
        values: Vec<usize>,
        align: usize,
    },
    /// Zero-filled; the functions that read it also write it.
    Zero {
        len: usize,
    },
    Const {
        values: Vec<usize>,
    },
    /// The address of an element of an array.
    Pointer {
        target: usize,
        index: usize,
    },
    Table {
        functions: Vec<usize>,
    },
}

#[derive(Debug)]
struct Data {
    serial: usize,
    kind: Kind,
}

impl Data {
    fn len(&self) -> Option<usize> {
        match &self.kind {
            Kind::Init { values, .. } | Kind::Const { values } => Some(values.len()),
            Kind::Zero { len } => Some(*len),
            Kind::Pointer { .. } | Kind::Table { .. } => None,
        }
    }
    fn declaration(&self, external: bool) -> String {
        let name = format!("d{}", self.serial);
        let storage = if external { "extern " } else { "" };
        let list = |values: &[usize]| values.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
        match (&self.kind, external) {
            (Kind::Init { values, .. }, true) => format!("extern unsigned {name}[{}];", values.len()),
            (Kind::Init { values, align }, false) => {
                format!("__attribute__((aligned({align}))) unsigned {name}[{}] = {{ {} }};", values.len(), list(values))
            }
            (Kind::Zero { len }, _) => format!("{storage}unsigned {name}[{len}];"),
            (Kind::Const { values }, true) => format!("extern const unsigned {name}[{}];", values.len()),
            (Kind::Const { values }, false) => {
                format!("const unsigned {name}[{}] = {{ {} }};", values.len(), list(values))
            }
            (Kind::Pointer { .. }, true) => format!("extern const unsigned *{name};"),
            (Kind::Pointer { target, index }, false) => format!("const unsigned *{name} = &d{target}[{index}];"),
            (Kind::Table { functions }, true) => {
                format!("extern unsigned (*{name}[{}])(unsigned, unsigned);", slots(functions))
            }
            (Kind::Table { functions }, false) => {
                let entries = functions.iter().map(|f| format!("f{f}")).collect::<Vec<_>>().join(", ");
                let entries = if entries.is_empty() { "0".to_owned() } else { entries };
                format!("unsigned (*{name}[{}])(unsigned, unsigned) = {{ {entries} }};", slots(functions))
            }
        }
    }
}

fn slots(functions: &[usize]) -> usize {
    functions.len().max(1)
}

#[derive(Default, Debug)]
struct Unit {
    functions: Vec<Function>,
    data: Vec<Data>,
}

#[derive(Default, Debug)]
pub struct Program {
    units: Vec<Unit>,
    next: usize,
}

impl Program {
    pub fn generate(rng: &mut Rng) -> Self {
        let mut program = Program::default();
        for _ in 0..rng.int(2, 4) {
            program.units.push(Unit::default());
        }
        for unit in 0..program.units.len() {
            for _ in 0..rng.int(1, 4) {
                program.add_function(unit, rng);
            }
            for _ in 0..rng.int(0, 3) {
                program.add_data(unit, rng);
            }
        }
        let serials: Vec<_> = program.functions().map(|f| f.serial).collect();
        for serial in serials {
            for _ in 0..rng.int(0, 2) {
                program.add_call(serial, rng);
            }
            if rng.chance(0.5) {
                program.add_read(serial, rng);
            }
        }
        program.repair(rng);
        program
    }

    pub fn units(&self) -> usize {
        self.units.len()
    }

    fn functions(&self) -> impl Iterator<Item = &Function> {
        self.units.iter().flat_map(|u| &u.functions)
    }
    fn function_mut(&mut self, serial: usize) -> Option<&mut Function> {
        self.units.iter_mut().flat_map(|u| &mut u.functions).find(|f| f.serial == serial)
    }
    fn data(&self) -> impl Iterator<Item = &Data> {
        self.units.iter().flat_map(|u| &u.data)
    }
    fn datum(&self, serial: usize) -> Option<&Data> {
        self.data().find(|d| d.serial == serial)
    }
    fn arrays(&self) -> Vec<(usize, usize)> {
        self.data().filter_map(|d| Some((d.serial, d.len()?))).collect()
    }
    fn serial(&mut self) -> usize {
        self.next += 1;
        self.next
    }

    fn add_function(&mut self, unit: usize, rng: &mut Rng) -> usize {
        let serial = self.serial();
        let body = (0..rng.int(1, 5)).map(|_| op(rng)).collect();
        let function = Function { serial, body, constant: rng.int(1, 40), weak: false, calls: vec![], reads: vec![] };
        self.units[unit].functions.push(function);
        serial
    }
    fn new_kind(rng: &mut Rng) -> Kind {
        let values = |rng: &mut Rng| (0..rng.int(1, 6)).map(|_| rng.int(0, 999)).collect();
        match rng.below(8) {
            0..=2 => Kind::Init { values: values(rng), align: rng.choice(&[4, 4, 16, 64]) },
            3 => Kind::Zero { len: rng.choice(&[1, 4, 100, 3000]) },
            4 => Kind::Const { values: values(rng) },
            5..=6 => Kind::Pointer { target: 0, index: 0 },
            // Pointers are aimed and tables filled once the datum exists.
            _ => Kind::Table { functions: vec![] },
        }
    }
    fn add_data(&mut self, unit: usize, rng: &mut Rng) {
        let serial = self.serial();
        let mut kind = Self::new_kind(rng);
        if let Kind::Table { functions } = &mut kind {
            let all: Vec<_> = self.functions().map(|f| f.serial).collect();
            *functions = (0..rng.int(1, 3)).map(|_| rng.choice(&all)).collect();
        }
        self.units[unit].data.push(Data { serial, kind });
    }
    fn add_call(&mut self, from: usize, rng: &mut Rng) -> bool {
        let targets: Vec<_> = self.functions().map(|f| f.serial).filter(|&s| s > from).collect();
        if targets.is_empty() {
            return false;
        }
        let target = rng.choice(&targets);
        self.function_mut(from).unwrap().calls.push(target);
        true
    }
    fn add_read(&mut self, from: usize, rng: &mut Rng) -> bool {
        let arrays = self.arrays();
        if arrays.is_empty() {
            return false;
        }
        let (array, len) = rng.choice(&arrays);
        let index = rng.below(len);
        self.function_mut(from).unwrap().reads.push((array, index));
        true
    }

    /// Drop or retarget every reference an edit invalidated.
    fn repair(&mut self, rng: &mut Rng) {
        let functions: Vec<_> = self.functions().map(|f| f.serial).collect();
        let arrays = self.arrays();
        let fits = |&(serial, index): &(usize, usize)| arrays.iter().any(|&(s, len)| s == serial && index < len);
        for unit in &mut self.units {
            for function in &mut unit.functions {
                function.calls.retain(|c| functions.contains(c));
                function.reads.retain(fits);
            }
            for data in &mut unit.data {
                match &mut data.kind {
                    Kind::Table { functions: entries } => entries.retain(|f| functions.contains(f)),
                    Kind::Pointer { target, index } if !fits(&(*target, *index)) => {
                        data.kind = match arrays.is_empty() {
                            true => Kind::Init { values: vec![7], align: 4 },
                            false => {
                                let (array, len) = rng.choice(&arrays);
                                Kind::Pointer { target: array, index: rng.below(len) }
                            }
                        };
                    }
                    Kind::Init { .. } | Kind::Zero { .. } | Kind::Const { .. } | Kind::Pointer { .. } => {}
                }
            }
        }
    }

    /// Whether every reference names something that exists: calls go to
    /// younger functions, element accesses stay in bounds.
    #[cfg(test)]
    pub fn well_formed(&self) -> bool {
        let fits = |&(serial, index): &(usize, usize)| self.arrays().iter().any(|&(s, len)| s == serial && index < len);
        let exists = |serial: &usize| self.functions().any(|f| f.serial == *serial);
        self.functions().all(|f| f.calls.iter().all(|&c| c > f.serial && exists(&c)) && f.reads.iter().all(fits))
            && self.data().all(|d| match &d.kind {
                Kind::Pointer { target, index } => fits(&(*target, *index)),
                Kind::Table { functions } => functions.iter().all(exists),
                Kind::Init { .. } | Kind::Zero { .. } | Kind::Const { .. } => true,
            })
    }

    /// One weighted edit, mostly small ones that patch in place. Returns
    /// its name, or "skip" when it found nothing to change.
    pub fn edit(&mut self, rng: &mut Rng) -> &'static str {
        let unit = rng.below(self.units.len());
        let edit = self.edit_unit(unit, rng);
        self.repair(rng);
        edit
    }

    fn edit_unit(&mut self, unit: usize, rng: &mut Rng) -> &'static str {
        let functions = self.units[unit].functions.len();
        let data = self.units[unit].data.len();
        let roll = rng.below(40);
        if functions == 0 && roll < 24 {
            return "skip";
        }
        let f = if functions > 0 { rng.below(functions) } else { 0 };
        let serial = self.units[unit].functions.get(f).map_or(0, |function| function.serial);
        match roll {
            0..=5 => {
                self.units[unit].functions[f].constant = rng.int(1, 40);
                "constant"
            }
            6..=10 => {
                // Same instruction shape, another immediate.
                let body = &mut self.units[unit].functions[f].body;
                let i = rng.below(body.len());
                let skeleton = |op: &str| op.replace(|c: char| c.is_ascii_digit(), "");
                let shape = skeleton(&body[i]);
                body[i] = loop {
                    let next = op(rng);
                    if skeleton(&next) == shape {
                        break next;
                    }
                };
                "immediate"
            }
            11..=13 => {
                let body = &mut self.units[unit].functions[f].body;
                if rng.chance(0.5) || body.len() == 1 {
                    body.push(op(rng));
                } else {
                    body.remove(rng.below(body.len()));
                }
                "body"
            }
            14 => {
                let function = &mut self.units[unit].functions[f];
                function.weak = !function.weak;
                "binding"
            }
            15..=16 => {
                if self.add_call(serial, rng) {
                    "add_call"
                } else {
                    "skip"
                }
            }
            17 => {
                let calls = &mut self.units[unit].functions[f].calls;
                if calls.is_empty() {
                    return "skip";
                }
                calls.remove(rng.below(calls.len()));
                "drop_call"
            }
            18..=19 => {
                if self.add_read(serial, rng) {
                    "add_read"
                } else {
                    "skip"
                }
            }
            20 => {
                let reads = &mut self.units[unit].functions[f].reads;
                if reads.is_empty() {
                    return "skip";
                }
                reads.remove(rng.below(reads.len()));
                "drop_read"
            }
            21 => {
                if functions == 1 || self.functions().count() < 3 {
                    return "skip";
                }
                self.units[unit].functions.remove(f);
                "drop_function"
            }
            22 => {
                let to = rng.below(self.units.len());
                if functions == 1 || to == unit {
                    return "skip";
                }
                let function = self.units[unit].functions.remove(f);
                self.units[to].functions.push(function);
                "move_function"
            }
            23..=24 => {
                let new = self.add_function(unit, rng);
                // Called by an older function, so still acyclic.
                let callers: Vec<_> = self.functions().map(|f| f.serial).filter(|&s| s < new).collect();
                if let Some(&caller) = callers.get(rng.below(callers.len().max(1))) {
                    self.function_mut(caller).unwrap().calls.push(new);
                }
                "add_function"
            }
            25..=26 => {
                self.add_data(unit, rng);
                "add_data"
            }
            27 => {
                if data == 0 {
                    return "skip";
                }
                self.units[unit].data.remove(rng.below(data));
                "drop_data"
            }
            _ if data == 0 => "skip",
            _ => self.edit_data(unit, rng.below(data), roll, rng),
        }
    }

    fn edit_data(&mut self, unit: usize, d: usize, roll: usize, rng: &mut Rng) -> &'static str {
        let functions: Vec<_> = self.functions().map(|f| f.serial).collect();
        let arrays = self.arrays();
        match (&mut self.units[unit].data[d].kind, roll) {
            (Kind::Init { values, .. } | Kind::Const { values }, 28..=33) => {
                let i = rng.below(values.len());
                values[i] = rng.int(0, 999);
                "data_value"
            }
            (Kind::Init { values, .. } | Kind::Const { values }, 34..=36) => {
                if rng.chance(0.5) || values.len() == 1 {
                    values.push(rng.int(0, 999));
                } else {
                    values.pop();
                }
                "data_size"
            }
            (Kind::Init { align, .. }, _) => {
                *align = rng.choice(&[4, 16, 64, 256]);
                "align"
            }
            (Kind::Zero { len }, _) => {
                *len = rng.choice(&[1, 4, 100, 3000, 5000]);
                "zero_size"
            }
            (Kind::Pointer { .. }, _) if arrays.is_empty() => "skip",
            (Kind::Pointer { target, index }, _) => {
                let (array, len) = rng.choice(&arrays);
                (*target, *index) = (array, rng.below(len));
                "retarget_pointer"
            }
            (Kind::Table { functions: entries }, _) => {
                if rng.chance(0.5) || entries.is_empty() {
                    entries.push(rng.choice(&functions));
                } else {
                    let i = rng.below(entries.len());
                    entries[i] = rng.choice(&functions);
                }
                "retarget_table"
            }
            (Kind::Const { .. }, _) => "skip",
        }
    }

    /// The source of unit `unit`: declarations of what it uses, then its
    /// own definitions.
    pub fn source(&self, unit: usize) -> String {
        let own = &self.units[unit];
        let mut source = String::new();
        for function in self.functions() {
            writeln!(source, "unsigned f{}(unsigned, unsigned);", function.serial).unwrap();
        }
        let used = |d: &Data| {
            own.functions.iter().any(|f| f.reads.iter().any(|&(s, _)| s == d.serial))
                || own.data.iter().any(|o| matches!(o.kind, Kind::Pointer { target, .. } if target == d.serial))
        };
        // Own data too: a pointer may name an array defined after it.
        for data in self.data().filter(|d| used(d)) {
            writeln!(source, "{}", data.declaration(true)).unwrap();
        }
        for data in &own.data {
            writeln!(source, "{}", data.declaration(false)).unwrap();
        }
        for function in &own.functions {
            if function.weak {
                source += "__attribute__((weak)) ";
            }
            write!(
                source,
                "unsigned f{}(unsigned x, unsigned d) {{ unsigned a = x + {}; ",
                function.serial, function.constant
            )
            .unwrap();
            source += &function.body.join(" ");
            if !function.calls.is_empty() {
                write!(source, " if (d < {DEPTH}) {{").unwrap();
                for call in &function.calls {
                    write!(source, " a += f{call}(a, d + 1);").unwrap();
                }
                source += " }";
            }
            for &(array, index) in &function.reads {
                if matches!(self.datum(array).map(|d| &d.kind), Some(Kind::Zero { .. })) {
                    write!(source, " d{array}[{index}] += a;").unwrap();
                }
                write!(source, " a ^= d{array}[{index}];").unwrap();
            }
            source += " return a; }\n";
        }
        source
    }

    /// The entry unit: `entry` calls every function and hashes every datum.
    pub fn entry_source(&self) -> String {
        let mut source = String::new();
        for function in self.functions() {
            writeln!(source, "unsigned f{}(unsigned, unsigned);", function.serial).unwrap();
        }
        for data in self.data() {
            writeln!(source, "{}", data.declaration(true)).unwrap();
        }
        source += "unsigned entry(void) {\n  unsigned r = 0;\n";
        for (i, function) in self.functions().enumerate() {
            writeln!(source, "  r = r * 31 + f{}({}, 0);", function.serial, i + 1).unwrap();
        }
        for data in self.data() {
            let name = format!("d{}", data.serial);
            match &data.kind {
                Kind::Init { values, .. } | Kind::Const { values } => {
                    writeln!(source, "  for (unsigned i = 0; i < {}; i++) r = r * 31 + {name}[i];", values.len())
                }
                Kind::Zero { len } => writeln!(source, "  r = r * 31 + {name}[0] + {name}[{}];", len - 1),
                Kind::Pointer { .. } => writeln!(source, "  r = r * 31 + *{name};"),
                Kind::Table { functions } => writeln!(
                    source,
                    "  for (unsigned i = 0; i < {}; i++) if ({name}[i]) r = r * 31 + {name}[i](i, {DEPTH} - 1);",
                    slots(functions)
                ),
            }
            .unwrap();
        }
        source += "  return r;\n}\n";
        source
    }
}
