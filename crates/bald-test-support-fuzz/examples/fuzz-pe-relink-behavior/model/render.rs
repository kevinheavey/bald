//! Render standalone CRT-free C and C++ translation units.
use super::{IMPORTS, Program};
use std::collections::BTreeSet;
pub struct Source {
    pub name: String,
    pub text: String,
    pub opt: &'static str,
    pub includes: bool,
}

impl Program {
    pub fn sources(&self) -> Vec<Source> {
        let mut result = vec![Source { name: "main.c".into(), text: self.hub(), opt: "-O1", includes: false }];
        for (u, unit) in self.units.iter().enumerate() {
            let ext = if unit.cpp { "cpp" } else { "c" };
            result.push(Source {
                name: format!("u{u}.{ext}"),
                text: self.unit(u),
                opt: unit.opt,
                includes: unit.includes,
            });
        }
        result
    }
    pub fn header(&self) -> String {
        let mut s = "#pragma once\n#ifdef __cplusplus\n#define INL inline\n#else\n#define INL static inline\n#endif\n"
            .to_owned();
        for (name, (v, _)) in &self.header[0] {
            s.push_str(&format!("#define {name} {v}\n"));
        }
        for (name, (m, a)) in &self.header[1] {
            s.push_str(&format!("INL __declspec(noinline) int {name}(int x) {{ return x * {m} + {a}; }}\n"));
        }
        for (name, (v, _)) in &self.header[2] {
            s.push_str(&format!("__declspec(selectany) int {name} = {v};\n"));
        }
        s
    }

    fn unit(&self, index: usize) -> String {
        let u = &self.units[index];
        let mut lines = vec![];
        if u.includes {
            lines.push("#include \"shared.h\"".to_string());
        }
        lines.push("#pragma section(\".CRT$XCU\", read)\n#pragma section(\".CRT$XLB\", read)".into());
        if u.cpp {
            lines.push("extern \"C\" {".into());
        }
        lines.push("extern int ctor_logs[], tls_cb_log;\n__declspec(dllimport) int printf(const char *, ...);".into());
        let mut calls = BTreeSet::new();
        let mut globals = BTreeSet::new();
        let mut imports = BTreeSet::new();
        let mut comdats = BTreeSet::new();
        let mut weak = BTreeSet::new();
        for f in &u.funcs {
            calls.extend(f.calls.iter());
            globals.extend(f.globals.iter());
            imports.extend(f.imports.iter().copied());
            comdats.extend(f.comdats.iter());
            weak.extend(f.weak.iter());
        }
        if let Some(table) = &u.table {
            calls.extend(table.iter());
        }
        for name in calls {
            if !u.funcs.iter().any(|f| &f.name == name) {
                lines.push(format!("int {name}(void);"));
            }
        }
        for name in globals {
            if !u.globals.contains_key(name) {
                lines.push(format!("extern int {name};"));
            }
        }
        for k in imports {
            let spec = if u.dllimport { "__declspec(dllimport) " } else { "" };
            lines.push(format!("{spec}{};", IMPORTS[k].decl));
        }
        for name in comdats {
            if self.comdats[name].0 != index {
                lines.push(format!("extern int {name};"));
            }
        }
        for (name, &(owner, v)) in &self.comdats {
            if owner == index {
                lines.push(format!("__declspec(selectany) int {name} = {v};"));
            }
        }
        for name in weak {
            lines.push(format!("int {name}(void);"));
        }
        for (name, w) in &self.weak {
            if w.default_unit == index {
                lines.push(format!("__attribute__((weak)) int {name}(void) {{ return {}; }}", w.default));
            }
            if w.strong_unit == Some(index) {
                lines.push(format!("int {name}(void) {{ return {}; }}", w.strong));
            }
        }
        for (name, v) in &u.globals {
            lines.push(format!("int {name} = {v};"));
        }
        for (name, &v) in &u.tls {
            let init = if v == 0 { String::new() } else { format!(" = {v}") };
            lines.push(format!("__declspec(thread) int {name}{init};"));
        }
        lines.push("static int shash(const char *s) { int h = 0; while (*s) h = h * 31 + *s++; return h; }".into());
        for f in &u.funcs {
            lines.push(format!("int {}(void);", f.name));
        }
        for f in &u.funcs {
            let mut body = vec![format!("int r = {};", f.constant)];
            for n in &f.calls {
                body.push(format!("r = r * 33 + {n}();"));
            }
            for n in &f.globals {
                body.push(format!("r ^= {n}++;"));
            }
            for n in &f.header {
                if self.header[1].contains_key(n) {
                    body.push(format!("r += {n}(r & 255);"));
                } else {
                    body.push(format!("r += {n};"));
                }
            }
            for n in &f.tls {
                body.push(format!("r += ++{n};"));
            }
            for n in &f.strings {
                body.push(format!("r = r * 7 + shash(\"{n}\");"));
            }
            for &k in &f.imports {
                body.push(format!("r += {};", IMPORTS[k].expr));
            }
            for n in &f.comdats {
                body.push(format!("r += {n};"));
            }
            for n in &f.weak {
                body.push(format!("r += {n}();"));
            }
            lines.push(format!("int {}(void) {{ {} return r; }}", f.name, body.join(" ")));
        }
        if let Some(table) = &u.table {
            let entries = if table.is_empty() { "0".into() } else { table.join(", ") };
            let tab = format!("tab_u{index}");
            lines.push(format!("int (*const {tab}[])(void) = {{ {entries} }};"));
            lines.push(format!("int {tab}_call(void) {{ int r = 0; for (unsigned i = 0; i < sizeof {tab} / sizeof *{tab}; i++) if ({tab}[i]) r = r * 7 + {tab}[i](); return r; }}"));
        }
        for (i, v) in u.callbacks.iter().enumerate() {
            let name = format!("tlscb_u{index}_{i}");
            lines.push(format!("static void __stdcall {name}(void *h, unsigned long reason, void *r) {{ tls_cb_log = tls_cb_log * 7 + {v} + (int)reason; }}"));
            lines.push(format!("__attribute__((used)) __declspec(allocate(\".CRT$XLB\")) void (__stdcall *{name}_p)(void *, unsigned long, void *) = {name};"));
        }
        for (i, v) in u.ctors.iter().enumerate() {
            let name = format!("ctor_u{index}_{i}");
            let log = format!("ctor_logs[{index}] = ctor_logs[{index}] * 131 + {v};");
            if u.cpp {
                lines.push(format!(
                    "}} struct {name}_t {{ {name}_t() {{ {log} }} }}; static {name}_t {name}; extern \"C\" {{"
                ));
            } else {
                lines.push(format!("static void {name}(void) {{ {log} }}"));
                lines.push(format!(
                    "__attribute__((used)) __declspec(allocate(\".CRT$XCU\")) void (*{name}_p)(void) = {name};"
                ));
            }
        }
        if u.cpp {
            lines.push("}".into());
        }
        lines.join("\n") + "\n"
    }

    fn hub(&self) -> String {
        let mut s = include_str!("../hub.c").to_owned();
        let mut names = self.callees(usize::MAX);
        names.extend(self.weak.keys().cloned());
        for (i, u) in self.units.iter().enumerate() {
            if u.table.is_some() {
                names.push(format!("tab_u{i}_call"));
            }
        }
        for name in &names {
            s.push_str(&format!("int {name}(void);\n"));
        }
        s.push_str("int entry(void) {\n  for (PVFV *p = &xc_a + 1; p < &xc_z; p++) if (*p) (*p)();\n  unsigned h = 0; int v;\n");
        for name in names {
            s.push_str(&format!("  v = {name}(); h = h * 31 + v; printf(\"{name} %d\\n\", v);\n"));
        }
        // A patched image can reorder constructors across translation units.
        for i in 0..self.units.len() {
            s.push_str(&format!("  printf(\"ctor_log u{i}=%d\\n\", ctor_logs[{i}]);\n"));
        }
        s + "  printf(\"tls_cb_log=%d\\n\", tls_cb_log);\n  ExitProcess(h & 0x7f);\n  return 0;\n}\n"
    }
}
