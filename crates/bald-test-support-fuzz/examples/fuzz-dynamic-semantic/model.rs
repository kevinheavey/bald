use bald_test_support_fuzz::Rng;
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub type Names = BTreeSet<String>;

#[derive(Serialize)]
pub struct Symbol {
    pub index: usize,
    pub name: String,
    pub kind: &'static str,
    pub visibility: &'static str,
    pub role: &'static str,
    pub address_taken: bool,
    pub dso_value: usize,
    pub exe_value: usize,
    pub exe_written: usize,
    copy_reloc: bool,
    local_binding: bool,
    exe_exported: bool,
    probe_value: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    addresses_equal: Option<bool>,
}

impl Symbol {
    pub fn probe(&self) -> String {
        format!("probe_{}", self.index)
    }
    pub fn address_probe(&self) -> String {
        format!("probe_addr_{}", self.index)
    }
    pub fn weight(&self) -> usize {
        self.index % 7 + 1
    }

    fn generate(rng: &mut Rng, index: usize, native: bool) -> Self {
        let kind = rng.choice(&["func", "data"]);
        let visibility = weighted(rng, &[("default", 5), ("protected", 3), ("hidden", 2)]);
        // A protected definition cannot take a copy relocation. A hidden
        // definition is not available for the executable to reference.
        let role = if visibility == "default" {
            weighted(rng, &[("define", 4), ("reference", 3), ("ignore", 3)])
        } else {
            rng.choice(&["define", "ignore"])
        };
        let values = rng.sample(&(1..=61).collect::<Vec<_>>(), 3);
        Self {
            index,
            name: format!("sym_{index}"),
            kind,
            visibility,
            role,
            address_taken: native && kind == "func" && role == "reference" && rng.chance(0.5),
            dso_value: values[0],
            exe_value: values[1],
            exe_written: values[2],
            copy_reloc: false,
            local_binding: false,
            exe_exported: false,
            probe_value: 0,
            addresses_equal: None,
        }
    }
}

fn weighted(rng: &mut Rng, options: &[(&'static str, usize)]) -> &'static str {
    let total = options.iter().map(|x| x.1).sum::<usize>();
    let mut ticket = (rng.random() * total as f64) as usize;
    for &(name, weight) in options {
        if ticket < weight {
            return name;
        }
        ticket -= weight;
    }
    unreachable!()
}

#[derive(Serialize)]
pub struct List {
    pub mode: &'static str,
    pub names: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpp_flag: Option<&'static str>,
}
impl List {
    fn generate(rng: &mut Rng, symbols: &[Symbol], library: bool, lld: bool) -> Self {
        let weights = if library { [8, 4, 2, 2, 3, 3] } else { [12, 3, 1, 1, 3, 2] };
        let mode = weighted(
            rng,
            &[
                ("none", weights[0]),
                ("dynamic-list", weights[1]),
                ("dynamic-list-data", if lld { 0 } else { weights[2] }),
                ("dynamic-list-cpp", if lld { 0 } else { weights[3] }),
                ("export-dynamic-symbol", weights[4]),
                ("export-dynamic-symbol-list", weights[5]),
            ],
        );
        let mut spec = Self { mode, names: Vec::new(), cpp_flag: None };
        match mode {
            "none" | "dynamic-list-data" => (),
            "dynamic-list-cpp" => {
                spec.cpp_flag = Some(rng.choice(&["--dynamic-list-cpp-new", "--dynamic-list-cpp-typeinfo"]))
            }
            _ => {
                let count = rng.int(1, symbols.len());
                let pool = symbols.iter().map(|s| s.name.clone()).collect::<Vec<_>>();
                spec.names = rng.sample(&pool, count);
                spec.names.sort();
            }
        }
        spec
    }

    fn matches(&self, s: &Symbol, names_only: bool) -> bool {
        // LTO's plugin supplies no ELF type when claiming a definition as a root.
        if self.mode == "dynamic-list-data" { s.kind == "data" && !names_only } else { self.names.contains(&s.name) }
    }

    fn symbolic(&self, bsymbolic: &str) -> bool {
        bsymbolic != "none" || self.mode.starts_with("dynamic-list")
    }

    fn binds_locally(&self, s: &Symbol, bsymbolic: &str) -> bool {
        if s.visibility != "default" {
            return true;
        }
        if self.matches(s, false) {
            return false;
        }
        // Even a list matching nothing replaces the implicit data exception.
        if bsymbolic == "functions" && s.kind == "data" && matches!(self.mode, "none" | "dynamic-list-data") {
            return false;
        }
        self.symbolic(bsymbolic)
    }
}

#[derive(Clone, Default, Debug, Serialize, PartialEq, Eq)]
pub struct Program {
    pub program_exports: Names,
    pub copy_relocations: Names,
    pub canonical_plts: Names,
    pub expected_exit: i32,
}

#[derive(Serialize)]
pub struct Plan {
    pub symbols: Vec<Symbol>,
    pub bsymbolic: &'static str,
    pub arch: &'static str,
    pub mode: &'static str,
    pub lto: bool,
    pub library_list: List,
    pub program_list: List,
    pub pie: bool,
    pub export_dynamic: bool,
    pub library_exports: Names,
    /// The canonical PLT entries pointer equality needs: the functions the
    /// executable's code takes the address of, outside a PIE. Bald gives
    /// exactly these on every target (see `program`'s RISC-V note).
    pub pointer_equality_plts: Names,
    #[serde(flatten)]
    pub program: Program,
    coverage: Value,
}
impl Plan {
    pub fn generate(rng: &mut Rng, arch: &'static str, mode: &'static str) -> Self {
        let native = arch == "x86_64";
        let symbols: Vec<_> = (0..rng.int(4, 9)).map(|index| Symbol::generate(rng, index, native)).collect();
        let bsymbolic = weighted(rng, &[("none", 4), ("all", 3), ("functions", 3)]);
        let pie = native && rng.chance(0.5);
        let export_dynamic = rng.chance(0.6);
        let library_list = List::generate(rng, &symbols, true, mode == "lld");
        let program_list = List::generate(rng, &symbols, false, mode == "lld");
        let lto = native && mode == "gnu" && rng.chance(0.35);
        let mut plan = Self {
            symbols,
            bsymbolic,
            arch,
            mode,
            lto,
            library_list,
            program_list,
            pie,
            export_dynamic,
            library_exports: Names::new(),
            pointer_equality_plts: Names::new(),
            program: Program::default(),
            coverage: Value::Null,
        };
        plan.predict();
        plan.coverage = plan.coverage();
        plan
    }

    fn predict(&mut self) {
        let mut total = 0;
        for s in &mut self.symbols {
            let referenced = s.role == "reference";
            let local = self.library_list.binds_locally(s, self.bsymbolic);
            s.local_binding = local;
            // x86-64 GCC uses direct references even under -fpie. Our
            // hand-assembled PIEs explicitly load through the GOT instead.
            s.copy_reloc = referenced && s.kind == "data" && (!self.pie || (self.lto && self.arch == "x86_64"));
            s.exe_exported = s.role == "define"
                && (self.export_dynamic || s.visibility != "hidden" || self.program_list.matches(s, self.lto));
            if referenced {
                total += s.weight() * s.dso_value;
            }
            // Writes affect the library's storage unless there's a separate
            // executable copy and the library's reference is bound locally.
            s.probe_value = if !local && s.exe_exported {
                s.exe_value
            } else if referenced && s.kind == "data" && (!s.copy_reloc || !local) {
                s.exe_written
            } else {
                s.dso_value
            };
            total += s.weight() * s.probe_value;

            self.library_exports.insert(s.probe());
            if s.visibility != "hidden" {
                self.library_exports.insert(s.name.clone());
            }
            if s.address_taken {
                self.library_exports.insert(s.address_probe());
                let equal = self.pie || !local;
                s.addresses_equal = Some(equal);
                if equal {
                    total += s.weight() * 7;
                }
            }
            if s.copy_reloc {
                self.program.copy_relocations.insert(s.name.clone());
            }
            if s.copy_reloc || s.exe_exported {
                self.program.program_exports.insert(s.name.clone());
            }

            if s.address_taken && !self.pie {
                self.pointer_equality_plts.insert(s.name.clone());
            }
            // GNU ld's RISC-V backend publishes canonical stubs for all
            // non-weak imported functions, even ones only called (Bald does
            // not: it changes no program, but breaks pointer equality for a
            // library's protected function). Other calibrated targets need
            // an absolute address.
            if self.arch == "riscv64" {
                self.program.canonical_plts.insert(s.probe());
                if referenced && s.kind == "func" {
                    self.program.canonical_plts.insert(s.name.clone());
                }
                if s.address_taken {
                    self.program.canonical_plts.insert(s.address_probe());
                }
            } else if s.address_taken && !self.pie {
                self.program.canonical_plts.insert(s.name.clone());
            }
        }
        self.program.expected_exit = (total & 255) as i32;
    }

    fn coverage(&self) -> Value {
        let symbols = &self.symbols;
        json!({
            "copy_reloc":symbols.iter().any(|s| s.copy_reloc),
            "interposed":symbols.iter().any(|s| s.probe_value==s.exe_value && s.exe_exported && !s.local_binding),
            "interposition_blocked":symbols.iter().any(|s| s.local_binding && s.exe_exported && s.visibility!="hidden"),
            "copy_seen_by_library":symbols.iter().any(|s| s.copy_reloc && !s.local_binding),
            "canonical_plt":symbols.iter().any(|s| s.address_taken && !self.pie),
            "lto":self.lto,
            (format!("arch_{}",self.arch)):true,
            (format!("mode_{}",self.mode)):true,
            "lto_unreferenced_export":self.lto && symbols.iter().any(|s| s.exe_exported),
            "library_list":self.library_list.mode!="none",
            "program_list":self.program_list.mode!="none",
            "list_exception":self.library_list.symbolic(self.bsymbolic) && symbols.iter().any(|s| s.visibility=="default" && self.library_list.matches(s,false)),
            "pointer_split":symbols.iter().any(|s| s.addresses_equal==Some(false)),
        })
    }
}
