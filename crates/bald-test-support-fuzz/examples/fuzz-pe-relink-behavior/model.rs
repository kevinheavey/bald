//! Generated program model. Cloning preserves all edits except the random stream.
mod render;
use bald_test_support_fuzz::Rng;
use std::collections::BTreeMap;

pub struct Import {
    pub key: &'static str,
    pub dll: &'static str,
    pub name: &'static str,
    pub stdcall: Option<u32>,
    decl: &'static str,
    expr: &'static str,
}
pub const IMPORTS: &[Import] = &[
    Import { key: "abs", dll: "msvcrt", name: "abs", stdcall: None, decl: "int abs(int)", expr: "abs(-7)" },
    Import {
        key: "lstrlen",
        dll: "kernel32",
        name: "lstrlenA",
        stdcall: Some(4),
        decl: "int __stdcall lstrlenA(const char *)",
        expr: "lstrlenA(\"import\")",
    },
    Import {
        key: "pid",
        dll: "kernel32",
        name: "GetCurrentProcessId",
        stdcall: Some(0),
        decl: "unsigned __stdcall GetCurrentProcessId(void)",
        expr: "(int)GetCurrentProcessId()",
    },
    Import {
        key: "strcmp",
        dll: "msvcrt",
        name: "strcmp",
        stdcall: None,
        decl: "int strcmp(const char *, const char *)",
        expr: "strcmp(\"ab\", \"ac\")",
    },
    Import {
        key: "strlen",
        dll: "msvcrt",
        name: "strlen",
        stdcall: None,
        decl: "__SIZE_TYPE__ strlen(const char *)",
        expr: "(int)strlen(\"abcde\")",
    },
    Import {
        key: "tick",
        dll: "kernel32",
        name: "GetTickCount",
        stdcall: Some(0),
        decl: "unsigned __stdcall GetTickCount(void)",
        expr: "(int)GetTickCount()",
    },
    Import {
        key: "tid",
        dll: "kernel32",
        name: "GetCurrentThreadId",
        stdcall: Some(0),
        decl: "unsigned __stdcall GetCurrentThreadId(void)",
        expr: "(int)GetCurrentThreadId()",
    },
];
const WORDS: &[&str] = &["alpha", "beta", "gamma", "delta", "epsilon", "zeta", "theta", "kappa", "lambda", "omega"];
const KINDS: [(&str, &str); 3] = [("defines", "HDR"), ("inlines", "inl"), ("selectany", "sel")];

type Map<T> = BTreeMap<String, T>;
fn key<T>(items: &Map<T>, r: &mut Rng) -> String {
    items.keys().nth(r.below(items.len())).unwrap().clone()
}
fn value(r: &mut Rng) -> usize {
    r.int(1, 999)
}
fn tls_value(r: &mut Rng) -> usize {
    let v = value(r);
    r.choice(&[0, v])
}

#[derive(Clone, Default)]
struct Function {
    name: String,
    id: usize,
    constant: usize,
    calls: Vec<String>,
    globals: Vec<String>,
    header: Vec<String>,
    tls: Vec<String>,
    strings: Vec<String>,
    imports: Vec<usize>,
    comdats: Vec<String>,
    weak: Vec<String>,
}
#[derive(Clone, Default)]
struct Unit {
    cpp: bool,
    opt: &'static str,
    includes: bool,
    dllimport: bool,
    funcs: Vec<Function>,
    globals: Map<usize>,
    tls: Map<usize>,
    callbacks: Vec<usize>,
    ctors: Vec<usize>,
    table: Option<Vec<String>>,
}
#[derive(Clone)]
struct Weak {
    default_unit: usize,
    default: usize,
    strong_unit: Option<usize>,
    strong: usize,
}

#[derive(Clone, Default)]
pub struct Program {
    next_id: usize,
    header: [Map<(usize, usize)>; 3],
    units: Vec<Unit>,
    weak: Map<Weak>,
    comdats: Map<(usize, usize)>,
}
fn header_value(kind: usize, r: &mut Rng) -> (usize, usize) {
    (value(r), if kind == 1 { value(r) } else { 0 })
}
impl Program {
    pub fn new(r: &mut Rng) -> Self {
        let mut p = Self::default();
        for (kind, (_, prefix)) in KINDS.iter().enumerate() {
            for _ in 0..if kind == 0 { r.int(2, 4) } else { r.int(1, 2) } {
                let v = header_value(kind, r);
                let name = p.fresh(prefix);
                p.header[kind].insert(name, v);
            }
        }
        for _ in 0..r.int(2, 4) {
            p.units.push(Unit {
                cpp: r.choice(&[false, true]),
                opt: r.choice(&["-O0", "-O1", "-O2", "-Os"]),
                includes: r.chance(0.75),
                dllimport: r.chance(0.5),
                ..Default::default()
            });
        }
        for u in 0..p.units.len() {
            for _ in 0..r.int(1, 3) {
                p.add_func(u, r);
            }
            for _ in 0..r.int(0, 2) {
                let name = p.fresh("g");
                p.units[u].globals.insert(name, value(r));
            }
        }
        for _ in 0..r.int(1, 2) {
            p.add_weak(r);
        }
        for _ in 0..r.int(0, 2) {
            let name = p.fresh("cd");
            p.comdats.insert(name, (r.below(p.units.len()), value(r)));
        }
        for _ in 0..12 {
            p.enrich(r);
        }
        p
    }
    fn fresh(&mut self, prefix: &str) -> String {
        self.next_id += 1;
        format!("{prefix}{}", self.next_id)
    }
    fn funcs(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.units.iter().enumerate().flat_map(|(u, unit)| (0..unit.funcs.len()).map(move |i| (u, i)))
    }
    fn funcs_mut(&mut self) -> impl Iterator<Item = &mut Function> {
        self.units.iter_mut().flat_map(|u| u.funcs.iter_mut())
    }
    fn random_func(&self, r: &mut Rng) -> (usize, usize) {
        r.choice(&self.funcs().collect::<Vec<_>>())
    }
    fn callees(&self, id: usize) -> Vec<String> {
        self.units.iter().flat_map(|u| &u.funcs).filter(|f| f.id < id).map(|f| f.name.clone()).collect()
    }
    fn add_func(&mut self, u: usize, r: &mut Rng) -> String {
        let name = self.fresh(&format!("f{u}_"));
        self.units[u].funcs.push(Function {
            name: name.clone(),
            id: self.next_id,
            constant: value(r),
            ..Default::default()
        });
        name
    }
    fn add_weak(&mut self, r: &mut Rng) -> String {
        let default_unit = r.below(self.units.len());
        let mut choices = vec![None];
        choices.extend((0..self.units.len()).filter(|&u| u != default_unit).map(Some));
        let strong_unit = r.choice(&choices);
        let name = self.fresh("w");
        self.weak.insert(name.clone(), Weak { default_unit, strong_unit, default: value(r), strong: value(r) });
        name
    }
    fn enrich(&mut self, r: &mut Rng) {
        let (u, i) = self.random_func(r);
        match r.below(9) {
            0 => {
                let names = self.callees(self.units[u].funcs[i].id);
                if !names.is_empty() {
                    self.units[u].funcs[i].calls.push(r.choice(&names));
                }
            }
            1 => {
                // Enrichment samples in original declaration order (g9 precedes g10).
                let mut names: Vec<_> = self.units.iter().flat_map(|unit| unit.globals.keys().cloned()).collect();
                names.sort_by_key(|n| n[1..].parse::<usize>().unwrap());
                if !names.is_empty() {
                    self.units[u].funcs[i].globals.push(r.choice(&names));
                }
            }
            2 if self.units[u].includes => {
                let items: Vec<_> = self.header.iter().flat_map(|m| m.keys().cloned()).collect();
                self.units[u].funcs[i].header.push(r.choice(&items));
            }
            3 => self.units[u].funcs[i].strings.push(r.sample(WORDS, 2).join(" ")),
            4 => self.units[u].funcs[i].imports.push(r.below(IMPORTS.len())),
            5 if !self.comdats.is_empty() => self.units[u].funcs[i].comdats.push(key(&self.comdats, r)),
            6 if !self.weak.is_empty() => self.units[u].funcs[i].weak.push(key(&self.weak, r)),
            7 => {
                if self.units[u].tls.is_empty() || r.chance(0.3) {
                    let name = self.fresh("t");
                    self.units[u].tls.insert(name, tls_value(r));
                }
                let name = key(&self.units[u].tls, r);
                self.units[u].funcs[i].tls.push(name);
            }
            _ => self.units[u].ctors.push(value(r)),
        }
    }

    pub fn edit(&mut self, r: &mut Rng) -> Option<String> {
        Some(match r.below(14) {
            0 => {
                let (u, i) = self.random_func(r);
                let f = &mut self.units[u].funcs[i];
                f.constant = value(r);
                format!("const {} = {}", f.name, f.constant)
            }
            1 => {
                let (u, i) = self.random_func(r);
                let f = &mut self.units[u].funcs[i];
                if !f.calls.is_empty() && r.chance(0.5) {
                    let name = f.calls.remove(r.below(f.calls.len()));
                    format!("call {} drops {name}", f.name)
                } else {
                    let id = f.id;
                    let names = self.callees(id);
                    if names.is_empty() {
                        return None;
                    }
                    let name = r.choice(&names);
                    let f = &mut self.units[u].funcs[i];
                    f.calls.push(name.clone());
                    format!("call {} -> {name}", f.name)
                }
            }
            2 => self.edit_global(r),
            3 => self.edit_header(1, r),
            4 => self.edit_header(2, r),
            5 => {
                let (u, i) = self.random_func(r);
                let f = &mut self.units[u].funcs[i];
                if !f.strings.is_empty() && r.chance(0.7) {
                    let at = r.below(f.strings.len());
                    if r.chance(0.3) {
                        format!("string {} drops '{}'", f.name, f.strings.remove(at))
                    } else {
                        let n = r.int(1, 3);
                        f.strings[at] = r.sample(WORDS, n).join(" ");
                        format!("string {} = '{}'", f.name, f.strings[at])
                    }
                } else {
                    let text = r.sample(WORDS, 2).join(" ");
                    f.strings.push(text.clone());
                    format!("string {} adds '{text}'", f.name)
                }
            }
            6 => self.edit_tls(r),
            7 => {
                let u = r.below(self.units.len());
                let ctors = &mut self.units[u].ctors;
                if !ctors.is_empty() && r.chance(0.3) {
                    ctors.remove(r.below(ctors.len()));
                    format!("ctor removed from u{u}")
                } else if !ctors.is_empty() && r.chance(0.5) {
                    let at = r.below(ctors.len());
                    ctors[at] = value(r);
                    format!("ctor {at} of u{u} = {}", ctors[at])
                } else {
                    let at = r.below(ctors.len() + 1);
                    ctors.insert(at, value(r));
                    format!("ctor added to u{u} at {at}")
                }
            }
            8 => {
                let (u, i) = self.random_func(r);
                let unit = &mut self.units[u];
                let f = &mut unit.funcs[i];
                if !f.imports.is_empty() && r.chance(0.5) {
                    format!("import {} drops {}", f.name, IMPORTS[f.imports.pop().unwrap()].key)
                } else {
                    let k = r.below(IMPORTS.len());
                    f.imports.push(k);
                    if r.chance(0.2) {
                        unit.dllimport = !unit.dllimport;
                    }
                    format!("import {} uses {}", f.name, IMPORTS[k].key)
                }
            }
            9 => self.edit_weak(r),
            10 => self.edit_table(r),
            11 => self.edit_header(0, r),
            12 => self.edit_comdat(r),
            _ => self.edit_func(r),
        })
    }

    fn edit_global(&mut self, r: &mut Rng) -> String {
        let u = r.below(self.units.len());
        let map = &mut self.units[u].globals;
        let roll = r.random();
        if !map.is_empty() && roll < 0.7 {
            let name = key(map, r);
            if roll < 0.5 {
                let v = value(r);
                map.insert(name.clone(), v);
                return format!("global {name} = {v}");
            }
            map.remove(&name);
            for f in self.funcs_mut() {
                f.globals.retain(|s| s != &name);
            }
            return format!("global {name} removed");
        }
        let name = self.fresh("g");
        self.units[u].globals.insert(name.clone(), value(r));
        let (u2, i) = self.random_func(r);
        self.units[u2].funcs[i].globals.push(name.clone());
        format!("global {name} added in u{u}")
    }
    fn edit_header(&mut self, k: usize, r: &mut Rng) -> String {
        let (kind, prefix) = KINDS[k];
        let map = &mut self.header[k];
        let roll = r.random();
        if !map.is_empty() && roll < 0.75 {
            let name = key(map, r);
            if roll < 0.6 {
                let v = header_value(k, r);
                map.insert(name.clone(), v);
                if k == 1 {
                    return format!("{kind} {name} = {v:?}");
                }
                return format!("{kind} {name} = {}", v.0);
            }
            map.remove(&name);
            for f in self.funcs_mut() {
                f.header.retain(|s| s != &name);
            }
            return format!("{kind} {name} removed");
        }
        let name = self.fresh(prefix);
        self.header[k].insert(name.clone(), header_value(k, r));
        let users: Vec<_> = self.funcs().filter(|&(u, _)| self.units[u].includes).collect();
        if !users.is_empty() {
            let (u, i) = r.choice(&users);
            self.units[u].funcs[i].header.push(name.clone());
        }
        format!("{kind} {name} added")
    }
    fn edit_tls(&mut self, r: &mut Rng) -> String {
        let u = r.below(self.units.len());
        let unit = &mut self.units[u];
        let roll = r.random();
        if roll < 0.2 {
            if !unit.callbacks.is_empty() && r.chance(0.5) {
                unit.callbacks.pop();
                return format!("tls callback removed from u{u}");
            }
            unit.callbacks.push(value(r));
            return format!("tls callback added to u{u}");
        }
        if !unit.tls.is_empty() && roll < 0.75 {
            let name = key(&unit.tls, r);
            if roll < 0.6 {
                let v = tls_value(r);
                unit.tls.insert(name.clone(), v);
                return format!("tls {name} = {v}");
            }
            unit.tls.remove(&name);
            for f in self.funcs_mut() {
                f.tls.retain(|s| s != &name);
            }
            return format!("tls {name} removed");
        }
        let name = self.fresh("t");
        let unit = &mut self.units[u];
        unit.tls.insert(name.clone(), tls_value(r));
        let i = r.below(unit.funcs.len());
        unit.funcs[i].tls.push(name.clone());
        format!("tls {name} added in u{u}")
    }
    fn edit_weak(&mut self, r: &mut Rng) -> String {
        if self.weak.is_empty() || r.chance(0.15) {
            let name = self.add_weak(r);
            let (u, i) = self.random_func(r);
            self.units[u].funcs[i].weak.push(name.clone());
            return format!("weak {name} added");
        }
        let name = key(&self.weak, r);
        let w = self.weak.get_mut(&name).unwrap();
        let roll = r.random();
        if roll < 0.4 {
            let others: Vec<_> = (0..self.units.len()).filter(|&u| u != w.default_unit).collect();
            w.strong_unit = if w.strong_unit.is_some() { None } else { Some(r.choice(&others)) };
            return format!(
                "weak {name} strong override in {}",
                w.strong_unit.map_or("None".into(), |u| u.to_string())
            );
        }
        if roll < 0.7 {
            w.default = value(r);
            return format!("weak {name} default = {}", w.default);
        }
        w.strong = value(r);
        format!("weak {name} strong = {}", w.strong)
    }
    fn edit_table(&mut self, r: &mut Rng) -> String {
        let u = r.below(self.units.len());
        let names = self.callees(usize::MAX);
        let slot = &mut self.units[u].table;
        if let Some(table) = slot {
            let roll = r.random();
            if roll < 0.15 {
                *slot = None;
                return format!("table in u{u} removed");
            }
            if roll < 0.5 && !table.is_empty() {
                // Match Python assignment evaluation order: choose the value before the index.
                let name = r.choice(&names);
                let at = r.below(table.len());
                table[at] = name;
            } else if roll < 0.75 {
                table.push(r.choice(&names));
            } else if !table.is_empty() {
                table.remove(r.below(table.len()));
            }
        } else {
            let n = r.int(1, 3).min(names.len());
            *slot = Some(r.sample(&names, n));
        }
        format!("table in u{u} = {:?}", slot.as_ref().unwrap()).replace('"', "'")
    }
    fn edit_comdat(&mut self, r: &mut Rng) -> String {
        if self.comdats.is_empty() || r.chance(0.2) {
            let name = self.fresh("cd");
            let owner = r.below(self.units.len());
            self.comdats.insert(name.clone(), (owner, value(r)));
            let (u, i) = self.random_func(r);
            self.units[u].funcs[i].comdats.push(name.clone());
            return format!("comdat {name} added in u{owner}");
        }
        let name = key(&self.comdats, r);
        let roll = r.random();
        if roll < 0.35 {
            self.comdats.remove(&name);
            for f in self.funcs_mut() {
                f.comdats.retain(|s| s != &name);
            }
            return format!("comdat {name} deleted with its only provider");
        }
        let (owner, v) = self.comdats.get_mut(&name).unwrap();
        if roll < 0.7 {
            *owner = r.below(self.units.len());
            *v = value(r);
            return format!("comdat {name} provided by u{owner} = {v}");
        }
        *v = value(r);
        format!("comdat {name} = {v}")
    }
    fn edit_func(&mut self, r: &mut Rng) -> String {
        let u = r.below(self.units.len());
        let funcs = &mut self.units[u].funcs;
        if funcs.len() > 1 && r.chance(0.4) {
            let name = funcs.remove(r.below(funcs.len())).name;
            for f in self.funcs_mut() {
                f.calls.retain(|s| s != &name);
            }
            for unit in &mut self.units {
                if let Some(table) = &mut unit.table {
                    table.retain(|s| s != &name);
                }
            }
            return format!("func {name} removed");
        }
        let name = self.add_func(u, r);
        let callers = self.callees(self.next_id);
        if !callers.is_empty() {
            self.units[u].funcs.last_mut().unwrap().calls.push(r.choice(&callers));
        }
        format!("func {name} added in u{u}")
    }
}
