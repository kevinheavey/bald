//! Reproducers from open LLD issues (github.com/llvm/llvm-project) for the
//! WebAssembly port (`wasm-ld`), run against Bald under the `wasm-ld`
//! personality. Each test asserts the behaviour the issue says is correct;
//! tests Bald fails because it shares the LLD bug are ignored.
#![cfg(not(windows))]

mod inputs;
mod layout;
mod lto;
mod resolution;

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_wasm_reader::{leb, name, section};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The data layout and triple of wasm32 LLVM IR inputs.
const IR_HEADER: &str = "target datalayout = \"e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20\"\n\
                         target triple = \"wasm32-unknown-unknown\"\n\n";

/// A scratch directory with Bald linked in as `wasm-ld`.
struct T {
    dir: tempfile::TempDir,
    linker: PathBuf,
}

/// The result of a finished link: its exit code (None when killed by a
/// signal) and stderr.
struct Out {
    code: Option<i32>,
    stderr: String,
}

impl Out {
    fn ok(&self) -> bool {
        self.code == Some(0)
    }

    /// Did the link fail with an error exit, rather than crash?
    fn failed(&self) -> bool {
        self.code.is_some_and(|code| code > 0)
    }

    fn crashed(&self) -> bool {
        self.code.is_none()
    }
}

/// A scratch directory when `tools` (and node, to validate and run output)
/// exist; `None` (with a note) otherwise.
fn setup(tools: &[&str]) -> Option<T> {
    for tool in tools.iter().chain(&["node"]) {
        if !available(tool) {
            eprintln!("skipping: {tool} not available");
            return None;
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let linker = bald_as(dir.path(), "wasm-ld");
    Some(T { dir, linker })
}

fn run_tool(command: &mut Command) {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{command:?}: {}", String::from_utf8_lossy(&output.stderr));
}

impl T {
    fn path(&self, name: &str) -> PathBuf {
        self.dir.path().join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.path(name);
        std::fs::write(&path, text).unwrap();
        path
    }

    /// Compiles C `source` for wasm32 with `flags` into `<name>.o`.
    fn clang(&self, name: &str, source: &str, flags: &[&str]) -> String {
        let c = self.write(&format!("{name}.c"), source);
        let object = format!("{name}.o");
        run_tool(
            Command::new("clang")
                .args(["--target=wasm32-unknown-unknown", "-c"])
                .args(flags)
                .arg(&c)
                .arg("-o")
                .arg(self.path(&object)),
        );
        object
    }

    /// Assembles wasm32 `source` with `flags` into `<name>.o`.
    fn mc(&self, name: &str, source: &str, flags: &[&str]) -> String {
        let s = self.write(&format!("{name}.s"), source);
        let object = format!("{name}.o");
        run_tool(
            Command::new("llvm-mc")
                .args(["-triple=wasm32-unknown-unknown", "-filetype=obj"])
                .args(flags)
                .arg(&s)
                .arg("-o")
                .arg(self.path(&object)),
        );
        object
    }

    /// Builds `<name>.o` from wasm YAML.
    fn yaml(&self, name: &str, yaml: &str) -> String {
        let y = self.write(&format!("{name}.yaml"), yaml);
        let object = format!("{name}.o");
        run_tool(Command::new("yaml2obj").arg(&y).arg("-o").arg(self.path(&object)));
        object
    }

    /// Writes raw bytes to `name`.
    fn bytes(&self, name: &str, bytes: &[u8]) -> String {
        std::fs::write(self.path(name), bytes).unwrap();
        name.to_owned()
    }

    /// Turns LLVM IR into bitcode (`<name>.bc`), or with `object`, into a
    /// wasm object (`<name>.o`).
    fn ir(&self, name: &str, ir: &str, object: bool) -> String {
        let ll = self.write(&format!("{name}.ll"), ir);
        if object {
            let out = format!("{name}.o");
            run_tool(
                Command::new("llc")
                    .args(["-mtriple=wasm32-unknown-unknown", "-filetype=obj"])
                    .arg(&ll)
                    .arg("-o")
                    .arg(self.path(&out)),
            );
            out
        } else {
            let out = format!("{name}.bc");
            run_tool(Command::new("llvm-as").arg(&ll).arg("-o").arg(self.path(&out)));
            out
        }
    }

    /// Runs Bald as `wasm-ld` with `args` in the scratch directory.
    fn link(&self, args: &[&str]) -> Out {
        let output = Command::new(&self.linker)
            .env("BALD_CACHE", "0")
            .env("LLVM_DISABLE_SYMBOLIZATION", "1")
            .current_dir(self.dir.path())
            .args(args)
            .output()
            .unwrap();
        Out { code: output.status.code(), stderr: String::from_utf8_lossy(&output.stderr).into_owned() }
    }

    /// Runs Bald as `wasm-ld`, which must succeed.
    fn link_ok(&self, args: &[&str]) -> Out {
        let out = self.link(args);
        assert!(out.ok(), "wasm-ld {args:?} failed ({:?}): {}", out.code, out.stderr);
        out
    }

    fn read(&self, name: &str) -> Vec<u8> {
        std::fs::read(self.path(name)).unwrap()
    }

    /// Does node's WebAssembly.validate accept `name`?
    fn validates(&self, name: &str) -> bool {
        let js = "console.log(JSON.stringify(WebAssembly.validate(require('fs').readFileSync(process.argv[1]))))";
        node(js, &self.path(name)) == Value::Bool(true)
    }

    /// `module.name:kind` of each import of `name`.
    fn imports(&self, name: &str) -> Vec<String> {
        let js = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
                  console.log(JSON.stringify(WebAssembly.Module.imports(m).map(i=>i.module+'.'+i.name+':'+i.kind)))";
        serde_json::from_value(node(js, &self.path(name))).unwrap()
    }

    /// The export names of `name`.
    fn exports(&self, name: &str) -> Vec<String> {
        let js = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
                  console.log(JSON.stringify(WebAssembly.Module.exports(m).map(e=>e.name)))";
        serde_json::from_value(node(js, &self.path(name))).unwrap()
    }

    /// The JSON value of `expression` after instantiating `name`. Imports
    /// from `env` are supplied as a dynamic loader would: memory, a table,
    /// `__memory_base` at 1024, `__table_base` at 0 and a mutable
    /// `__stack_pointer`. The expression sees the exports as `e` and the
    /// memory as `mem`; `__wasm_apply_data_relocs` runs first.
    fn run(&self, name: &str, expression: &str) -> Value {
        let js = format!(
            "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
             const env={{}};\
             for(const i of WebAssembly.Module.imports(m)){{\
               if(i.module!=='env')continue;\
               if(i.kind==='memory')env[i.name]=new WebAssembly.Memory({{initial:256}});\
               else if(i.kind==='table')env[i.name]=new WebAssembly.Table({{initial:16,element:'anyfunc'}});\
               else if(i.kind==='global')env[i.name]=i.name==='__stack_pointer'\
                 ?new WebAssembly.Global({{value:'i32',mutable:true}},65536)\
                 :new WebAssembly.Global({{value:'i32'}},i.name==='__memory_base'?1024:0);\
             }}\
             const e=new WebAssembly.Instance(m,{{env}}).exports;\
             const mem=env.memory||e.memory;\
             if(e.__wasm_apply_data_relocs)e.__wasm_apply_data_relocs();\
             console.log(JSON.stringify({expression}));"
        );
        node(&js, &self.path(name))
    }
}

fn node(js: &str, arg: &Path) -> Value {
    let output = Command::new("node").arg("-e").arg(js).arg(arg).output().unwrap();
    assert!(output.status.success(), "node: {}", String::from_utf8_lossy(&output.stderr));
    serde_json::from_slice(&output.stdout).unwrap()
}

/// The payload of each function body in the code section, with its offset
/// from the start of the code section's payload.
fn function_bodies(module: &[u8]) -> Vec<(usize, Vec<u8>)> {
    let code = section(module, 10, "");
    let mut at = 0;
    let count = leb(&code, &mut at);
    (0..count)
        .map(|_| {
            let size = leb(&code, &mut at) as usize;
            let start = at;
            at += size;
            (start, code[start..at].to_vec())
        })
        .collect()
}

/// The size of each data segment, in order.
fn data_segment_sizes(module: &[u8]) -> Vec<usize> {
    let data = section(module, 11, "");
    if data.is_empty() {
        return Vec::new();
    }
    let mut at = 0;
    let count = leb(&data, &mut at);
    (0..count)
        .map(|_| {
            let flags = leb(&data, &mut at);
            if flags == 2 {
                leb(&data, &mut at);
            }
            if flags != 1 {
                // A constant expression: one instruction with a LEB operand,
                // then `end`.
                at += 1;
                leb(&data, &mut at);
                assert_eq!(data[at], 0x0b, "unexpected segment offset expression");
                at += 1;
            }
            let size = leb(&data, &mut at) as usize;
            at += size;
            size
        })
        .collect()
}

/// The `(name, [(kind, index)])` entries of the `linking` section's COMDAT
/// subsection.
fn comdats(module: &[u8]) -> Vec<(String, Vec<(u8, u64)>)> {
    let linking = section(module, 0, "linking");
    let mut at = 0;
    leb(&linking, &mut at);
    let mut out = Vec::new();
    while at < linking.len() {
        let kind = linking[at];
        at += 1;
        let size = leb(&linking, &mut at) as usize;
        let end = at + size;
        if kind == 7 {
            let count = leb(&linking, &mut at);
            for _ in 0..count {
                let comdat = name(&linking, &mut at);
                leb(&linking, &mut at);
                let entries = leb(&linking, &mut at);
                let members = (0..entries)
                    .map(|_| {
                        let kind = linking[at];
                        at += 1;
                        (kind, leb(&linking, &mut at))
                    })
                    .collect();
                out.push((comdat, members));
            }
        }
        at = end;
    }
    out
}
