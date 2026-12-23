//! A generated C program: a hub that checksums every function and global,
//! and units (one object each) that define them. Edits change this model;
//! the sources are rendered from it, so an edit that is undone renders the
//! very same text again.

use bald_test_support_relink_cxx::{Host, PRELUDE, addresses};
use bald_test_support_relink_dialect::text::{attrs, op, outside};
use bald_test_support_relink_dialect::{Dialect, Vis, wasm};
use bald_test_support_relink_rng::Rng;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Data,
    Rodata,
    Bss,
    Tls,
    /// Data in [`Dialect::custom_section`]: a section of its own name,
    /// which a resize grows on its own.
    Custom,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub(crate) name: String,
    pub(crate) base: u32,
    /// (template, constant) pairs; see [`op`].
    pub(crate) ops: Vec<(u8, u32)>,
    pub(crate) weak: bool,
    pub(crate) vis: Vis,
    /// A function this one calls while its depth argument is positive.
    pub(crate) calls: Option<String>,
    /// A global whose first element this one adds in.
    pub(crate) uses: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Global {
    pub name: String,
    pub kind: Kind,
    pub values: Vec<u32>,
    pub(crate) weak: bool,
    pub(crate) vis: Vis,
}

#[derive(Clone, Debug)]
pub struct Unit {
    pub id: u32,
    pub(crate) funcs: Vec<Func>,
    pub globals: Vec<Global>,
    /// Linked as an archive member rather than a loose object.
    pub archived: bool,
    /// Named on the command line through a symlink to a versioned object.
    pub symlinked: bool,
    /// Index into [`Dialect::opt_levels`].
    pub opt: usize,
    /// `-ffunction-sections`, else `-fno-function-sections`.
    pub function_sections: bool,
    /// `-fdata-sections`, else `-fno-data-sections`: without it a unit's
    /// data is one section, which a collecting link keeps or drops whole.
    pub data_sections: bool,
}

impl Unit {
    /// The compiler flags its sections take, spelled out either way, as
    /// some targets (WebAssembly) default to sections of their own.
    pub fn section_flags(&self) -> [&'static str; 2] {
        [
            if self.function_sections { "-ffunction-sections" } else { "-fno-function-sections" },
            if self.data_sections { "-fdata-sections" } else { "-fno-data-sections" },
        ]
    }
}

#[derive(Clone, Debug)]
pub struct Program {
    pub units: Vec<Unit>,
    pub(crate) next_id: u32,
}

fn declaration(global: &Global) -> String {
    let (qualifier, length) = match global.kind {
        Kind::Rodata => ("extern const", global.values.len()),
        Kind::Tls => ("extern __thread", global.values.len()),
        Kind::Data | Kind::Bss | Kind::Custom => ("extern", global.values.len()),
    };
    format!("{qualifier} unsigned {}[{length}];\n", global.name)
}

/// What `func`'s copy in `unit` gives its C++ constructs.
fn host<'a>(unit: &Unit, func: &'a Func) -> Host<'a> {
    Host { unit: unit.id, name: &func.name, base: func.base, ops: func.ops.len() }
}

/// Whether `func` has a short companion the hub calls.
fn has_tiny(func: &Func) -> bool {
    !func.weak && func.base.is_multiple_of(4)
}

/// Whether a unit hands out `func`'s address through a local name of it,
/// which the hub compares with the address the name has: a function that
/// moves must have one address, however it is reached.
fn has_address(func: &Func) -> bool {
    func.base % 3 == 1
}

/// Whether `func` has a second global name (as a constructor has two).
fn has_twin(func: &Func) -> bool {
    !func.weak && func.base % 4 == 3
}

/// Whether `func` ends in a switch the compiler makes a jump table of.
fn has_switch(func: &Func) -> bool {
    func.base % 3 == 2
}

/// Whether `global` has a table of its address the hub reads.
fn has_table(global: &Global) -> bool {
    !global.weak && global.kind != Kind::Tls && global.values.len().is_multiple_of(2)
}

fn tentative(global: &Global) -> bool {
    global.kind == Kind::Bss && !global.weak && global.vis == Vis::Default && global.values.len().is_multiple_of(3)
}

fn definition(global: &Global, dialect: &Dialect) -> String {
    let attrs = attrs(global.weak, global.vis);
    let attrs = if dialect.shapes && dialect.wasm.is_none() && tentative(global) {
        "__attribute__((common)) ".to_string()
    } else {
        attrs
    };
    let length = global.values.len();
    let init = || {
        let values: Vec<String> = global.values.iter().map(|v| format!("{v}u")).collect();
        format!(" = {{{}}}", values.join(", "))
    };
    match global.kind {
        Kind::Data => format!("{attrs}unsigned {}[{length}]{};\n", global.name, init()),
        Kind::Rodata => format!("{attrs}{}const unsigned {}[{length}]{};\n", outside(dialect), global.name, init()),
        Kind::Bss => format!("{attrs}unsigned {}[{length}];\n", global.name),
        Kind::Tls => format!("{attrs}__thread unsigned {}[{length}]{};\n", global.name, init()),
        Kind::Custom => {
            let section = dialect.custom_section.expect("a custom-section global without a custom section");
            let name = &global.name;
            format!("{attrs}__attribute__((section(\"{section}\"))) unsigned {name}[{length}]{};\n", init())
        }
    }
}

impl Program {
    /// A fresh program of a few units.
    pub fn generate(rng: &mut Rng, dialect: &Dialect) -> Program {
        let mut program = Program { units: Vec::new(), next_id: 0 };
        for _ in 0..rng.range(2, 5) {
            program.add_unit(rng, dialect);
        }
        program
    }

    fn new_name(&mut self, prefix: &str) -> String {
        self.next_id += 1;
        format!("{prefix}{}", self.next_id)
    }

    pub(crate) fn random_kind(rng: &mut Rng, dialect: &Dialect) -> Kind {
        let mut kinds = vec![Kind::Data, Kind::Rodata, Kind::Bss];
        if dialect.tls {
            kinds.push(Kind::Tls);
        }
        if dialect.custom_section.is_some() {
            kinds.push(Kind::Custom);
        }
        *rng.pick(&kinds)
    }

    pub(crate) fn random_func(&mut self, rng: &mut Rng) -> Func {
        let name = self.new_name("fuzz_f");
        let calls = self.func_names();
        let globals = self.global_names();
        Func {
            name,
            base: rng.range(1, 100),
            ops: (0..rng.range(1, 6)).map(|_| (rng.below(5) as u8, rng.range(1, 100))).collect(),
            weak: false,
            vis: Vis::Default,
            calls: (!calls.is_empty() && rng.chance(60)).then(|| rng.pick(&calls).clone()),
            uses: (!globals.is_empty() && rng.chance(40)).then(|| rng.pick(&globals).clone()),
        }
    }

    pub(crate) fn random_global(&mut self, rng: &mut Rng, dialect: &Dialect) -> Global {
        Global {
            name: self.new_name("fuzz_g"),
            kind: Self::random_kind(rng, dialect),
            values: (0..rng.range(1, 9)).map(|_| rng.range(1, 1000)).collect(),
            weak: false,
            vis: Vis::Default,
        }
    }

    pub(crate) fn add_unit(&mut self, rng: &mut Rng, dialect: &Dialect) {
        self.next_id += 1;
        let mut unit = Unit {
            id: self.next_id,
            funcs: Vec::new(),
            globals: Vec::new(),
            archived: rng.chance(25),
            symlinked: rng.chance(15),
            opt: rng.below(dialect.opt_levels.len()),
            function_sections: false,
            data_sections: false,
        };
        // Mostly both or neither; sometimes one alone.
        (unit.function_sections, unit.data_sections) = match rng.below(10) {
            0..4 => (true, true),
            4..7 => (false, false),
            7 | 8 => (false, true),
            _ => (true, false),
        };
        for _ in 0..rng.range(0, 3) {
            let mut global = self.random_global(rng, dialect);
            global.weak = dialect.weak && rng.chance(15);
            unit.globals.push(global);
        }
        // Calls and uses may name this unit's own definitions too.
        self.units.push(unit);
        let index = self.units.len() - 1;
        for _ in 0..rng.range(1, 4) {
            let mut func = self.random_func(rng);
            func.weak = dialect.weak && rng.chance(20);
            func.vis = *rng.pick(dialect.visibilities);
            self.units[index].funcs.push(func);
        }
    }

    /// Every defined function name, once each, sorted.
    pub fn func_names(&self) -> Vec<String> {
        let mut names: Vec<String> =
            self.units.iter().flat_map(|unit| unit.funcs.iter().map(|func| func.name.clone())).collect();
        names.sort();
        names.dedup();
        names
    }

    /// Every defined global name, once each (an override has copies), sorted.
    pub(crate) fn global_names(&self) -> Vec<String> {
        let mut names: Vec<String> =
            self.units.iter().flat_map(|unit| unit.globals.iter().map(|global| global.name.clone())).collect();
        names.sort();
        names.dedup();
        names
    }

    /// Whether a strong definition of the global `name` exists anywhere.
    pub(crate) fn has_strong_global(&self, name: &str) -> bool {
        self.units.iter().flat_map(|unit| &unit.globals).any(|g| g.name == name && !g.weak)
    }

    /// Give every copy of the global `name` the kind and length of the one
    /// in unit `index`, as a header declaring it would.
    pub(crate) fn match_copies(&mut self, index: usize, name: &str) {
        let Some(model) = self.units[index].globals.iter().find(|g| g.name == name).cloned() else { return };
        for global in self.units.iter_mut().flat_map(|unit| &mut unit.globals).filter(|g| g.name == name) {
            global.kind = model.kind;
            global.values.resize(model.values.len(), 7);
        }
    }

    /// After unit `index` returns to an earlier version, give each of its
    /// globals that another unit has a copy of that copy's kind and
    /// length, and keep it weak while another copy is strong: copies that
    /// disagree let a reader index past the one the link keeps.
    pub fn reconcile_copies(&mut self, index: usize) {
        for at in 0..self.units[index].globals.len() {
            let name = self.units[index].globals[at].name.clone();
            let others = || self.units.iter().enumerate().filter(|(i, _)| *i != index).flat_map(|(_, u)| &u.globals);
            let Some(model) = others().find(|g| g.name == name).cloned() else { continue };
            let strong_elsewhere = others().any(|g| g.name == name && !g.weak);
            let global = &mut self.units[index].globals[at];
            global.kind = model.kind;
            global.values.resize(model.values.len(), 7);
            global.weak |= strong_elsewhere;
        }
    }

    fn global(&self, name: &str) -> Option<&Global> {
        self.units.iter().flat_map(|unit| unit.globals.iter()).find(|global| global.name == name)
    }

    fn func_definitions(&self) -> impl Iterator<Item = &Func> {
        self.units.iter().flat_map(|unit| unit.funcs.iter())
    }

    /// Whether a strong definition of `name` exists anywhere.
    pub(crate) fn has_strong(&self, name: &str) -> bool {
        self.func_definitions().any(|f| f.name == name && !f.weak)
    }

    /// Drop references to functions and globals that no longer exist.
    pub fn prune(&mut self) {
        let funcs = self.func_names();
        let globals = self.global_names();
        for func in self.units.iter_mut().flat_map(|unit| unit.funcs.iter_mut()) {
            if func.calls.as_ref().is_some_and(|name| !funcs.contains(name)) {
                func.calls = None;
            }
            if func.uses.as_ref().is_some_and(|name| !globals.contains(name)) {
                func.uses = None;
            }
        }
    }

    pub fn unit_source(&self, unit: &Unit, dialect: &Dialect) -> String {
        let mut text = format!("/* unit {} */\n", unit.id);
        if let Some(wasm) = dialect.wasm {
            text.push_str(&wasm::before(wasm, unit.id, unit.funcs.len()));
        }
        let own: Vec<&str> = unit.funcs.iter().map(|f| f.name.as_str()).collect();
        let mut extern_funcs: Vec<&str> =
            unit.funcs.iter().filter_map(|f| f.calls.as_deref()).filter(|name| !own.contains(name)).collect();
        extern_funcs.sort();
        extern_funcs.dedup();
        for name in extern_funcs {
            text.push_str(&format!("unsigned {name}(unsigned, int);\n"));
        }
        let mut used: Vec<&str> = unit.funcs.iter().filter_map(|f| f.uses.as_deref()).collect();
        used.sort();
        used.dedup();
        for name in used {
            if !unit.globals.iter().any(|g| g.name == name)
                && let Some(global) = self.global(name)
            {
                text.push_str(&declaration(global));
            }
        }
        if let Some(hook) = dialect.call_hook {
            text.push_str(&format!("unsigned {hook}(void);\n"));
        }
        if dialect.cxx {
            text.push_str(PRELUDE);
        }
        for global in &unit.globals {
            text.push_str(&definition(global, dialect));
            if dialect.cxx && has_table(global) {
                text.push_str(&addresses(&global.name, global.values.len()));
            }
            if dialect.shapes && has_table(global) {
                let (name, length) = (&global.name, global.values.len());
                text.push_str(&format!(
                    "{}const void *const fuzz_at_{name}[{length}] = {{ {name}, {name} }};\n",
                    outside(dialect)
                ));
            }
        }
        if dialect.shapes {
            text.push_str("extern volatile unsigned fuzz_tiny_sink;\n");
        }
        for func in unit.funcs.iter().filter(|func| dialect.shapes && has_tiny(func)) {
            let body =
                if func.ops.len() % 2 == 0 { String::new() } else { format!(" fuzz_tiny_sink += {}u; ", func.base) };
            let attributes = "__attribute__((noinline, nocf_check))";
            text.push_str(&format!("{attributes} void fuzz_tiny_{}(void) {{{body}}}\n", func.name));
        }
        let table = dialect.table.filter(|_| unit.id.is_multiple_of(3));
        for (index, func) in unit.funcs.iter().enumerate() {
            if let Some(table) = table {
                let member = format!("static volatile unsigned fuzz_member_{index}");
                text.push_str(&format!("{member} __attribute__((section(\"{table}\"))) = {}u;\n", func.base));
            }
        }
        for func in &unit.funcs {
            // Forward declarations let a unit's functions call each other.
            text.push_str(&format!("unsigned {}(unsigned, int);\n", func.name));
        }
        for name in dialect.imports {
            text.push_str(&format!("int {name}(void);\n"));
        }
        // Chosen by a function's base, which an edit changes: the call it
        // makes itself, and the one its companion makes, which the function
        // calls only while it has an odd number of operations.
        let import = |func: &Func, every: u32| {
            let pick = dialect.imports.get((func.base / every) as usize % dialect.imports.len().max(1));
            pick.filter(|_| func.base.is_multiple_of(every))
        };
        for (index, func) in unit.funcs.iter().enumerate() {
            let idle = format!("fuzz_idle_{}_{index}", unit.id);
            if let Some(callee) = import(func, 3) {
                let returns = format!("{{ return (unsigned){callee}(); }}");
                text.push_str(&format!("__attribute__((noinline)) unsigned {idle}(void) {returns}\n"));
            }
            if dialect.cxx {
                text.push_str(&host(unit, func).definitions());
            }
            text.push_str(&format!(
                "{}__attribute__((noinline)) unsigned {}(unsigned x, int d) {{\n  unsigned a = x + {}u;\n",
                attrs(func.weak, func.vis),
                func.name,
                func.base
            ));
            for &(template, k) in &func.ops {
                text.push_str(&format!("  {}\n", op(template, k)));
            }
            if let Some(callee) = &func.calls {
                text.push_str(&format!("  if (d > 0) a += {callee}(a, d - 1);\n"));
            }
            if let Some(global) = &func.uses {
                text.push_str(&format!("  a += {global}[0];\n"));
            }
            if let Some(hook) = dialect.call_hook {
                text.push_str(&format!("  a += {hook}();\n"));
            }
            if table.is_some() {
                text.push_str(&format!("  a += fuzz_member_{index};\n"));
            }
            if let Some(callee) = import(func, 7) {
                text.push_str(&format!("  a += (unsigned)({callee}() < 0);\n"));
            }
            if import(func, 3).is_some() && func.ops.len() % 2 == 1 {
                text.push_str(&format!("  a += {idle}() * 0u;\n"));
            }
            if dialect.shapes && has_switch(func) {
                // Each case another kind of statement: a table of jumps,
                // not one of values.
                let k = func.base;
                text.push_str(&format!(
                    "  switch (a & 7u) {{\n  case 0: a += {k}u; break;\n  case 1: a ^= {k}u; break;\n  \
                     case 2: a = a * {}u; break;\n  case 3: a -= x; break;\n  case 4: a = (a << 3) | (a >> 29); break;\n  \
                     case 5: a += x * 3u; break;\n  case 6: a = ~a; break;\n  default: a -= {k}u; break;\n  }}\n",
                    k | 1
                ));
            }
            if let Some(wasm) = dialect.wasm {
                text.push_str(&wasm::body(wasm, unit.id, func.base));
            }
            if dialect.cxx {
                text.push_str(&host(unit, func).statements());
            }
            if dialect.archives {
                // A copy of the unit kept in a second archive tells itself
                // from this one: the program's result says which a link took.
                text.push_str("#ifdef FUZZ_DUP\n  a += 1u;\n#endif\n");
            }
            text.push_str("  return a;\n}\n");
            let (id, name) = (unit.id, &func.name);
            if let Some(wasm) = dialect.wasm {
                text.push_str(&wasm::after(wasm, id, name, func.base));
            }
            if dialect.shapes && has_address(func) {
                let kind = "unsigned (unsigned, int)";
                text.push_str(&format!(
                    "static __typeof__({kind}) fuzz_inner_{id}_{name} __attribute__((alias(\"{name}\")));\n"
                ));
                // Through code, or through a word the loader relocates.
                let held = if func.base % 2 == 0 {
                    format!("static __typeof__({kind}) *volatile const held = fuzz_inner_{id}_{name}; return held;")
                } else {
                    format!("return fuzz_inner_{id}_{name};")
                };
                text.push_str(&format!(
                    "__attribute__((noinline)) __typeof__({kind}) *fuzz_addr_{id}_{name}(void) {{ {held} }}\n"
                ));
            }
            if dialect.shapes && has_twin(func) {
                text.push_str(&format!(
                    "__typeof__(unsigned (unsigned, int)) fuzz_twin_{id}_{name} __attribute__((alias(\"{name}\")));\n"
                ));
            }
        }
        if dialect.wasm.is_some() {
            text.push_str("}\n");
        }
        text
    }

    /// The hub: `fuzz_check` folds every function's result and every
    /// global's elements into one value.
    pub fn hub_source(&self, dialect: &Dialect) -> String {
        let mut text = String::from("/* hub */\n");
        if dialect.wasm.is_some() {
            text.push_str("extern \"C\" {\nunsigned fuzz_order;\n");
        }
        let funcs = self.func_names();
        // What only an archive's member defines, of every other one with
        // no thread-local data, the hub refers to weakly: a link takes the
        // member only while a unit calls or reads something of it, which
        // an edit gives and takes away.
        let optional = |unit: &&Unit| {
            dialect.archives && unit.archived && unit.id % 2 == 1 && unit.globals.iter().all(|g| g.kind != Kind::Tls)
        };
        let required: std::collections::HashSet<&str> = (self.units.iter().filter(|unit| !optional(unit)))
            .flat_map(|unit| {
                unit.funcs.iter().map(|f| f.name.as_str()).chain(unit.globals.iter().map(|g| g.name.as_str()))
            })
            .collect();
        let weak = |name: &str| if required.contains(name) { "" } else { " __attribute__((weak))" };
        let guard =
            |name: &str, symbol: &str| if required.contains(name) { String::new() } else { format!("if ({symbol}) ") };
        for name in &funcs {
            text.push_str(&format!("unsigned {name}(unsigned, int){};\n", weak(name)));
        }
        // One of each name: copies of an overridden global share their kind
        // and length.
        let mut seen = std::collections::HashSet::new();
        let globals: Vec<&Global> =
            self.units.iter().flat_map(|u| u.globals.iter()).filter(|g| seen.insert(g.name.as_str())).collect();
        for global in &globals {
            let declared = declaration(global);
            text.push_str(&format!("{}{};\n", declared.trim_end_matches(";\n"), weak(&global.name)));
        }
        if let Some(table) = dialect.table {
            let bound = |end: &str| format!("extern volatile unsigned __{end}_{table}[] __attribute__((weak));\n");
            text.push_str(&(bound("start") + &bound("stop")));
        }
        let tiny: Vec<&Func> =
            (self.units.iter().flat_map(|unit| &unit.funcs)).filter(|func| dialect.shapes && has_tiny(func)).collect();
        let tabled = dialect.shapes || dialect.cxx;
        let tables: Vec<&Global> = globals.iter().copied().filter(|global| tabled && has_table(global)).collect();
        let hosts: Vec<Host> = (self.units.iter().filter(|_| dialect.cxx))
            .flat_map(|unit| unit.funcs.iter().map(|func| host(unit, func)))
            .collect();
        text.push_str(if dialect.cxx { PRELUDE } else { "" });
        hosts.iter().for_each(|host| text.push_str(&host.hub_declarations()));
        for func in &tiny {
            text.push_str(&format!("void fuzz_tiny_{}(void){};\n", func.name, weak(&func.name)));
        }
        for global in &tables {
            text.push_str(&format!("extern const void *const fuzz_at_{}[]{};\n", global.name, weak(&global.name)));
        }
        if dialect.shapes {
            text.push_str("volatile unsigned fuzz_tiny_sink;\n");
        }
        if let Some(hook) = dialect.data_hook {
            text.push_str(&format!("unsigned {hook}(const volatile void *);\n"));
        }
        // Each unit's own names for its functions: told by the unit, which
        // may hold a copy another unit's overrides.
        let mut checks = String::new();
        for unit in self.units.iter().filter(|_| dialect.shapes) {
            let (weak, id) = (if optional(&unit) { " __attribute__((weak))" } else { "" }, unit.id);
            let guard = |symbol: &str| if optional(&unit) { format!("if ({symbol}) ") } else { String::new() };
            for func in &unit.funcs {
                let name = &func.name;
                if has_address(func) {
                    let get = format!("fuzz_addr_{id}_{name}");
                    text.push_str(&format!("__typeof__(unsigned (unsigned, int)) *{get}(void){weak};\n"));
                    checks.push_str(&format!("  {}h = h * 31u + ({get}() == {name});\n", guard(&get)));
                    if dialect.wasm.is_some_and(|wasm| wasm.indirect_calls) {
                        checks.push_str(&format!("  {}h = h * 31u + {get}()(h, 1);\n", guard(&get)));
                    }
                }
                if has_twin(func) {
                    let twin = format!("fuzz_twin_{id}_{name}");
                    text.push_str(&format!("unsigned {twin}(unsigned, int){weak};\n"));
                    checks.push_str(&format!("  {}h = h * 31u + {twin}(h, 1) + ({twin} == {name});\n", guard(&twin)));
                }
            }
        }
        text.push_str("unsigned fuzz_check(void) {\n  unsigned h = 1;\n");
        for name in &funcs {
            text.push_str(&format!("  {}h = h * 31u + {name}(h, 2);\n", guard(name, name)));
        }
        for func in &tiny {
            let tiny = format!("fuzz_tiny_{}", func.name);
            text.push_str(&format!("  {}{tiny}();\n  h = h * 31u + fuzz_tiny_sink;\n", guard(&func.name, &tiny)));
        }
        for global in &tables {
            let (name, last) = (&global.name, global.values.len() - 1);
            let table = format!("fuzz_at_{name}");
            text.push_str(&format!(
                "  {}h = h * 31u + *(const unsigned *){table}[0] + ({table}[{last}] != 0);\n",
                guard(name, &table)
            ));
        }
        for global in &globals {
            for index in 0..global.values.len() {
                let name = &global.name;
                text.push_str(&format!("  {}h = h * 31u + {name}[{index}];\n", guard(name, name)));
            }
        }
        text.push_str(&checks);
        hosts.iter().for_each(|host| text.push_str(&host.hub_checks()));
        if let Some(hook) = dialect.data_hook {
            for global in globals.iter().filter(|global| matches!(global.kind, Kind::Data | Kind::Bss)) {
                let name = &global.name;
                text.push_str(&format!("  {}h = h * 31u + {hook}({name});\n", guard(name, name)));
            }
        }
        if let Some(table) = dialect.table {
            let walk = format!("for (volatile unsigned *m = __start_{table}; m < __stop_{table}; m++)");
            text.push_str(&format!("  {walk} h = h * 31u + *m;\n"));
        }
        if dialect.wasm.is_some() {
            text.push_str("  h = h * 31u + fuzz_order;\n");
        }
        text.push_str(if dialect.cxx { "  return h * 31u + fuzz_sink;\n}\n" } else { "  return h;\n}\n" });
        text.push_str(dialect.hub_tail);
        if dialect.wasm.is_some() {
            text.push_str("}\n");
        }
        text
    }
}
