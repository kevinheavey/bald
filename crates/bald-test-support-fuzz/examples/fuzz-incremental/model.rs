//! Editable, acyclic, freestanding x86-64 translation units.
use bald_test_support_fuzz::Rng;
use std::fmt::Write;

const OPS: &[&str] =
    &["a += x * K;", "a ^= K;", "a -= x + K;", "a |= K;", "a &= 0xffff ^ K;", "a += K;", "a ^= x << (K % 5);"];

fn op(rng: &mut Rng) -> String {
    rng.choice(OPS).replace('K', &rng.int(1, 9998).to_string())
}

struct Function {
    name: String,
    body: Vec<String>,
    constant: usize,
    weak: bool,
    hidden: bool,
    calls: Vec<String>,
    read: Option<usize>,
}

impl Function {
    fn new(name: String, hidden: bool, rng: &mut Rng) -> Self {
        Self {
            name,
            body: (0..rng.int(2, if hidden { 6 } else { 8 })).map(|_| op(rng)).collect(),
            constant: rng.int(1, 40),
            weak: false,
            hidden,
            calls: vec![],
            read: None,
        }
    }
}

pub struct Data {
    pub name: String,
    pub align: u64,
    values: Vec<usize>,
}

impl Data {
    fn new(name: String, added: bool, rng: &mut Rng) -> Self {
        Self {
            name,
            values: (0..rng.int(1, if added { 3 } else { 4 })).map(|_| rng.int(0, 99)).collect(),
            align: rng.choice(if added { &[1, 4, 16] } else { &[1, 1, 4, 16] }),
        }
    }
}

pub struct Unit {
    funcs: Vec<Function>,
    pub data: Vec<Data>,
}

impl Unit {
    /// The names of the functions it defines.
    pub fn functions(&self) -> impl Iterator<Item = &String> {
        self.funcs.iter().map(|function| &function.name)
    }

    pub fn source(&self) -> String {
        let mut source = String::new();
        for data in &self.data {
            if data.align > 1 {
                write!(source, "__attribute__((aligned({}))) ", data.align).unwrap();
            }
            let values = data.values.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
            writeln!(source, "int {}[{}] = {{ {values} }};", data.name, data.values.len()).unwrap();
        }
        for func in &self.funcs {
            for call in &func.calls {
                writeln!(source, "int {call}(int);").unwrap();
            }
            if func.weak {
                source += "__attribute__((weak)) ";
            }
            if func.hidden {
                source += "__attribute__((visibility(\"hidden\"))) ";
            }
            write!(source, "int {}(int x) {{ int a = x + {}; {}", func.name, func.constant, func.body.join(" "))
                .unwrap();
            for call in &func.calls {
                write!(source, " a += {call}(a);").unwrap();
            }
            if let Some(index) = func.read {
                write!(source, " a ^= {}[0];", self.data[index].name).unwrap();
            }
            source += " return a; }\n";
        }
        source
    }
}

pub fn generate(rng: &mut Rng) -> (Vec<Unit>, Vec<String>) {
    let mut entries = Vec::new();
    let mut units = Vec::new();
    for index in 0..rng.int(2, 4) {
        let funcs = (0..rng.int(1, 3))
            .map(|slot| {
                let name = format!("f{index}_{slot}");
                entries.push(name.clone());
                Function::new(name, false, rng)
            })
            .collect();
        let data = (0..rng.int(0, 2)).map(|slot| Data::new(format!("d{index}_{slot}"), false, rng)).collect();
        units.push(Unit { funcs, data });
    }
    for unit in &mut units {
        for func in &mut unit.funcs {
            if !unit.data.is_empty() && rng.chance(0.5) {
                func.read = Some(rng.below(unit.data.len()));
            }
        }
    }
    (units, entries)
}

pub fn entry_source(entries: &[String]) -> String {
    let mut text = String::new();
    for name in entries {
        writeln!(text, "int {name}(int);").unwrap();
    }
    text += "void _start(void) {\n  int r = 0;";
    for (i, name) in entries.iter().enumerate() {
        write!(text, " r ^= {name}({});", i + 1).unwrap();
    }
    text +=
        "\n  __asm__ volatile(\"mov $60, %%eax; mov %0, %%edi; syscall\" :: \"r\"(r & 255) : \"eax\", \"edi\");\n}\n";
    text
}

/// Keep small edits common so that patches, as well as full links, recur.
/// Draw from the same 30 weighted slots as Python's random.choices.
pub fn apply_edit(units: &mut [Unit], rng: &mut Rng) -> (usize, &'static str) {
    let i = rng.below(units.len());
    let Unit { funcs, data } = &mut units[i];
    let j = rng.below(funcs.len());
    let func = &mut funcs[j];
    let edit = match (rng.random() * 30.) as usize {
        0..=4 => {
            if rng.chance(0.5) {
                func.body.push(op(rng));
            } else if func.body.len() > 2 {
                func.body.remove(rng.below(func.body.len()));
            }
            "body"
        }
        5..=9 => {
            func.constant = rng.int(1, 40);
            "const"
        }
        10..=16 if data.is_empty() => "skip",
        10..=13 => {
            let idx = rng.below(data.len());
            let values = &mut data[idx].values;
            let k = rng.below(values.len());
            values[k] = rng.int(0, 99);
            "data_value"
        }
        14..=15 => {
            let idx = rng.below(data.len());
            let values = &mut data[idx].values;
            if rng.chance(0.5) {
                values.push(rng.int(0, 99));
            } else if values.len() > 1 {
                values.pop();
            }
            "data_size"
        }
        16 => {
            let align = rng.choice(&[1, 4, 16, 32]);
            let k = rng.below(data.len());
            data[k].align = align;
            "align"
        }
        17..=18 => {
            func.weak = !func.weak;
            "binding"
        }
        19..=20 => {
            func.hidden = !func.hidden;
            "visibility"
        }
        21..=22 => {
            // Forward-only edges prevent recursive calls.
            let (head, tail) = funcs.split_at_mut(j + 1);
            let calls = &mut head[j].calls;
            let candidates: Vec<_> = tail.iter().map(|f| &f.name).filter(|name| !calls.contains(name)).collect();
            if candidates.is_empty() {
                return (i, "skip");
            }
            calls.push(rng.choice(&candidates).clone());
            "add_call"
        }
        23..=24 => {
            if func.calls.is_empty() {
                return (i, "skip");
            }
            func.calls.remove(rng.below(func.calls.len()));
            "drop_call"
        }
        25 => {
            let name = format!("d{i}_{}_x{}", data.len(), rng.below(1000));
            data.push(Data::new(name, true, rng));
            "add_data"
        }
        26..=27 => {
            let name = format!("g{i}_{}", rng.below(100000));
            let new = Function::new(name.clone(), true, rng);
            let caller = rng.below(funcs.len());
            funcs[caller].calls.push(name);
            funcs.push(new);
            "add_func"
        }
        _ => {
            let removable: Vec<_> = (0..funcs.len()).filter(|&n| funcs[n].name.starts_with('g')).collect();
            if removable.is_empty() {
                return (i, "skip");
            }
            let removed = funcs.remove(rng.choice(&removable));
            for other in funcs {
                other.calls.retain(|name| name != &removed.name);
            }
            "drop_func"
        }
    };
    (i, edit)
}

/// A call from a function of one unit to an original function of a later
/// one: across objects, as a collecting link follows them, and acyclic.
/// Returns the caller's unit.
pub fn add_foreign_call(units: &mut [Unit], rng: &mut Rng) -> (usize, &'static str) {
    if units.len() < 2 {
        return (0, "skip");
    }
    let i = rng.below(units.len() - 1);
    let k = i + 1 + rng.below(units.len() - i - 1);
    // Only `apply_edit`'s own additions (`g...`) are ever removed.
    let callees: Vec<_> = units[k].funcs.iter().map(|f| f.name.clone()).filter(|n| !n.starts_with('g')).collect();
    let funcs = &mut units[i].funcs;
    let caller = rng.below(funcs.len());
    let callee = rng.choice(&callees);
    if funcs[caller].calls.contains(&callee) {
        return (i, "skip");
    }
    funcs[caller].calls.push(callee);
    (i, "foreign_call")
}

#[test]
fn replay_original_edit_sequence() {
    let mut rng = Rng::new(2025);
    let (mut units, entries) = generate(&mut rng);
    assert_eq!(entries, ["f0_0", "f1_0", "f1_1", "f2_0", "f2_1", "f2_2", "f3_0", "f3_1"]);
    let edits: Vec<_> = (0..15).map(|_| apply_edit(&mut units, &mut rng).1).collect();
    assert_eq!(
        edits,
        [
            "skip",
            "const",
            "add_call",
            "skip",
            "skip",
            "skip",
            "const",
            "skip",
            "add_func",
            "body",
            "add_data",
            "visibility",
            "const",
            "add_func",
            "const"
        ]
    );
}
