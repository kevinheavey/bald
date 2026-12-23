//! LTO claims, wrapping, aliasing, and archive extraction across slim IR and assembly.
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic_native, which};
use bald_test_support_fuzz_jobs::nothing_checked;
use serde_json::json;
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

const HOMES: [&str; 5] = ["ir_a", "ir_b", "regular", "archive_ir", "archive_regular"];

fn ir(home: &str) -> bool {
    matches!(home, "ir_a" | "ir_b" | "archive_ir")
}

fn weight(index: usize) -> usize {
    index % 7 + 1
}

struct Symbol {
    home: &'static str,
    value: usize,
    caller: &'static str,
    wrap: Option<(&'static str, usize)>,
}

impl Symbol {
    // Only undefined references are wrapped. The plugin merges IR units
    // before the linker sees them and settles their internal calls itself.
    fn wrapped(&self, entry_regular: bool) -> bool {
        let ir_caller = if self.caller == "direct" { !entry_regular } else { ir(self.caller) };
        self.wrap.is_some() && self.caller != self.home && !(ir_caller && ir(self.home))
    }
}

struct Plan {
    symbols: Vec<Symbol>,
    entry_regular: bool,
    gc: bool,
    pie: bool,
    alias: Option<usize>,
    exclude: bool,
    undefined: Option<String>,
    partial: bool,
}

impl Plan {
    fn generate(rng: &mut Rng) -> Self {
        let mut symbols: Vec<_> = (0..rng.int(4, 8))
            .map(|_| {
                let home = match (rng.random() * 15.0) as usize {
                    0..=3 => "ir_a",
                    4..=6 => "ir_b",
                    7..=9 => "regular",
                    10..=12 => "archive_ir",
                    _ => "archive_regular",
                };
                Symbol { home, value: rng.int(1, 40), caller: "direct", wrap: None }
            })
            .collect();
        for symbol in &mut symbols {
            symbol.caller = match (rng.random() * 10.0) as usize {
                0..=3 => "direct",
                4..=5 => "ir_a",
                6..=7 => "ir_b",
                _ => "regular",
            };
        }
        for symbol in &mut symbols {
            if rng.chance(0.25) {
                let bias = rng.int(1, 20);
                symbol.wrap = Some((rng.choice(&HOMES[..3]), bias));
            }
        }
        let entry_regular = rng.chance(0.5);
        let gc = rng.chance(0.5);
        let pie = rng.chance(0.3);
        let candidates: Vec<_> = (0..symbols.len()).filter(|&i| symbols[i].wrap.is_none()).collect();
        let alias = (!candidates.is_empty() && rng.chance(0.4)).then(|| rng.choice(&candidates));
        let exclude = pie && rng.chance(0.6);
        let undefined = symbols
            .iter()
            .position(|s| s.wrap.is_some())
            .filter(|_| rng.chance(0.4))
            .map(|i| format!("__wrap_sym_{i}"));
        Self { symbols, entry_regular, gc, pie, alias, exclude, undefined, partial: rng.chance(0.3) }
    }

    fn expected(&self) -> i32 {
        let mut sum = 0;
        for (i, s) in self.symbols.iter().enumerate() {
            let bias = s.wrap.filter(|_| s.wrapped(self.entry_regular)).map_or(0, |(_, b)| b);
            sum += weight(i) * (s.value + bias);
            if self.alias == Some(i) {
                sum += weight(i) * s.value;
            }
        }
        (sum & 255) as i32
    }

    fn exports(&self) -> Option<BTreeSet<String>> {
        self.pie.then(|| {
            self.symbols
                .iter()
                .enumerate()
                .filter(|(_, s)| !(self.exclude && s.home.starts_with("archive_")))
                .map(|(i, _)| format!("sym_{i}"))
                .collect()
        })
    }

    fn options(&self) -> Vec<String> {
        let mut options: Vec<_> = self
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, s)| s.wrap.is_some())
            .map(|(i, _)| format!("--wrap=sym_{i}"))
            .collect();
        if self.gc {
            options.push("--gc-sections".into());
        }
        if self.pie {
            options.push("--export-dynamic".into());
        }
        if let Some(i) = self.alias {
            options.push(format!("--defsym=alias_{i}=sym_{i}"));
        }
        if self.exclude {
            options.push("--exclude-libs=libmembers.a".into());
        }
        if let Some(name) = &self.undefined {
            options.push(format!("--undefined={name}"));
        }
        options
    }

    fn manifest(&self) -> serde_json::Value {
        let mut symbols = Vec::new();
        let mut forwarders = Vec::new();
        let mut wraps = Vec::new();
        for (i, s) in self.symbols.iter().enumerate() {
            let name = format!("sym_{i}");
            symbols.push(json!({"name":name,"index":i,"value":s.value,"caller":s.caller,"home":s.home,"wrapped":s.wrapped(self.entry_regular)}));
            if s.caller != "direct" {
                forwarders.push(json!({"name":format!("call_{i}"),"home":s.caller,"target":name}));
            }
            if let Some((home, bias)) = s.wrap {
                wraps.push(json!({"target":name,"home":home,"bias":bias}));
            }
        }
        let defsym=self.alias.map(|i|json!({"alias":format!("alias_{i}"),"target":format!("sym_{i}"),"index":i,"value":self.symbols[i].value}));
        json!({"symbols":symbols,"defsym":defsym,"pie":self.pie,"exclude_libs":self.exclude,"exports":self.exports(),
        "forwarders":forwarders,"wraps":wraps,"entry_regular":self.entry_regular,"gc_sections":self.gc,
        "export_dynamic":self.pie,"undefined":self.undefined.iter().collect::<Vec<_>>(),"options":self.options(),"expected_exit":self.expected(),
        "coverage":{
            "wrapped":self.symbols.iter().any(|s|s.wrapped(self.entry_regular)),
            "wrap_suppressed_by_ir":self.symbols.iter().any(|s|s.wrap.is_some() && !s.wrapped(self.entry_regular)),
            "archive_ir":self.symbols.iter().any(|s|s.home=="archive_ir"),
            "ir_from_regular":self.symbols.iter().any(|s|s.caller=="regular" && ir(s.home)),
            "gc_sections":self.gc,"undefined_root":self.undefined.is_some(),"relocatable_stage":self.partial,
            "defsym_alias":self.alias.is_some(),"excluded_archive":self.exclude
        }})
    }

    fn unit(&self, home: &str) -> String {
        let mut lines = if ir(home) { Vec::new() } else { vec![".text".to_owned()] };
        for (i, s) in self.symbols.iter().enumerate().filter(|(_, s)| s.home == home) {
            let name = format!("sym_{i}");
            lines.push(if ir(home) {
                format!("int {name}(void) {{ return {}; }}", s.value)
            } else {
                format!(
                    ".globl {name}\n.type {name}, @function\n{name}:\n  mov ${}, %eax\n  ret\n.size {name}, .-{name}",
                    s.value
                )
            });
        }
        for (i, s) in self.symbols.iter().enumerate() {
            if let Some((_, bias)) = s.wrap.filter(|(h, _)| *h == home) {
                lines.push(call_source(home, &format!("__wrap_sym_{i}"), &format!("__real_sym_{i}"), Some(bias)));
            }
        }
        for (i, _) in self.symbols.iter().enumerate().filter(|(_, s)| s.caller == home) {
            lines.push(call_source(home, &format!("call_{i}"), &format!("sym_{i}"), None));
        }
        lines.join("\n") + "\n"
    }

    fn entry(&self) -> String {
        let mut entries: Vec<_> = self
            .symbols
            .iter()
            .enumerate()
            .map(|(i, s)| (i, if s.caller == "direct" { format!("sym_{i}") } else { format!("call_{i}") }))
            .collect();
        if let Some(i) = self.alias {
            entries.push((i, format!("alias_{i}")));
        }
        if self.entry_regular {
            let mut source = String::from(".text\n.globl _start\n.type _start, @function\n_start:\n  xor %ebx, %ebx\n");
            for (i, name) in entries {
                source += &format!("  call {name}@PLT\n  imul ${}, %eax\n  add %eax, %ebx\n", weight(i));
            }
            source + "  mov %ebx, %edi\n  and $255, %edi\n  mov $60, %eax\n  syscall\n"
        } else {
            let mut source: String = entries.iter().map(|(_, name)| format!("int {name}(void);\n")).collect();
            source += r#"
static __inline__ void exit_now(int code) {
  __asm__ __volatile__("syscall" :: "a"(60), "D"(code) : "memory");
  __builtin_unreachable();
}

void _start(void) {
  int total = 0;
"#;
            for (i, name) in entries {
                source += &format!("  total += {} * {name}();\n", weight(i));
            }
            source + "  exit_now(total & 255);\n}\n"
        }
    }

    fn compile(&self, c: &Case, stem: &str, source: &str, regular: bool) -> Result<()> {
        if regular {
            return c.assemble(stem, source);
        }
        let file = format!("{stem}.c");
        c.write(&file, source)?;
        checked(
            c.cmd("gcc").args([
                "-O2",
                "-flto",
                "-fno-fat-lto-objects",
                "-ffreestanding",
                if self.pie { "-fpie" } else { "-fno-pie" },
                "-c",
                "-o",
                &format!("{stem}.o"),
                &file,
            ]),
            90,
            false,
        )?;
        Ok(())
    }

    fn link(&self, c: &Case, candidate: bool) -> Result<()> {
        let name = if candidate { "bald" } else { "gnu" };
        let mut inputs = vec!["entry.o"];
        let partial = format!("{name}-partial.o");
        let driver = c.driver(candidate)?;
        if self.partial {
            // Keep GCC's pass-through options. A relocatable link must not materialize them.
            let mut cmd = c.cmd("gcc");
            cmd.args(&driver).args(["-O2", "-flto", "-r"]);
            if self.pie {
                cmd.arg("-fpie");
            }
            checked(cmd.args(["-o", &partial, "ir_a.o", "ir_b.o"]), 90, candidate)?;
            inputs.push(&partial);
        } else {
            inputs.extend(["ir_a.o", "ir_b.o"]);
        }
        inputs.extend(["regular.o", "libmembers.a"]);
        let output = format!("{name}.out");
        checked(
            c.cmd("gcc")
                .args(driver)
                .args([
                    "-O2",
                    "-flto",
                    if self.pie { "-pie" } else { "-no-pie" },
                    "-nostdlib",
                    "-ffreestanding",
                    "-Wl,-e,_start",
                    "-Wl,--build-id=none",
                ])
                .args(self.options().iter().map(|o| format!("-Wl,{o}")))
                .args(["-o", &output])
                .args(inputs),
            90,
            candidate,
        )?;
        let fail = |message: String| if candidate { finding(message) } else { anyhow::Error::msg(message) };
        let mut cmd = c.program(&output);
        if candidate {
            cmd.env("BALD_CACHE", "0");
        }
        let status = run(&mut cmd, 20).map_err(|e| fail(e.to_string()))?.status;
        if status.code() != Some(self.expected()) {
            return Err(fail(format!("{output}: {status}, expected {}", self.expected())));
        }
        if let Some(expected) = self.exports() {
            let listing = checked(c.cmd("readelf").args(["--dyn-syms", "-W", &output]), 90, candidate)?;
            let found: BTreeSet<String> = String::from_utf8_lossy(&listing.stdout)
                .lines()
                .filter_map(|line| {
                    let fields: Vec<_> = line.split_whitespace().collect();
                    if fields.len() < 8 || fields[6] == "UND" || !fields[7].starts_with("sym_") {
                        return None;
                    }
                    Some(fields[7].split('@').next()?.to_owned())
                })
                .collect();
            ensure!(found == expected, fail(format!("{name} exports {found:?}, expected {expected:?}")));
        }
        Ok(())
    }
}

fn call_source(home: &str, name: &str, target: &str, bias: Option<usize>) -> String {
    if ir(home) {
        let add = bias.map_or(String::new(), |b| format!(" + {b}"));
        format!("int {target}(void);\nint {name}(void) {{ return {target}(){add}; }}")
    } else {
        let add = bias.map_or(String::new(), |b| format!("  add ${b}, %eax\n"));
        format!(
            ".globl {name}\n.type {name}, @function\n{name}:\n  sub $8, %rsp\n  call {target}@PLT\n  add $8, %rsp\n{add}  ret"
        )
    }
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let plan = Plan::generate(rng);
    c.write("manifest.json", serde_json::to_vec_pretty(&plan.manifest())?)?;
    for (home, stem) in HOMES.into_iter().zip(["ir_a", "ir_b", "regular", "member_ir", "member_regular"]) {
        plan.compile(c, stem, &plan.unit(home), !ir(home))?;
    }
    checked(c.cmd("ar").args(["rcs", "libmembers.a", "member_ir.o", "member_regular.o"]), 90, false)?;
    plan.compile(c, "entry", &plan.entry(), plan.entry_regular)?;
    plan.link(c, false)?;
    plan.link(c, true)
}

fn main() {
    if which("gcc").is_none()
        || !Command::new("gcc")
            .arg("-print-file-name=liblto_plugin.so")
            .output()
            .is_ok_and(|o| o.status.success() && Path::new(String::from_utf8_lossy(&o.stdout).trim()).is_file())
    {
        nothing_checked("no GCC LTO plugin");
    }
    semantic_native("LTO resolution", &["gcc", "cc", "ar", "ld", "readelf"], case);
}

#[test]
fn seeded_resolution_matches_original_model() {
    for (seed, want) in [80, 16, 44, 197].into_iter().enumerate() {
        assert_eq!(Plan::generate(&mut Rng::new(seed as u64)).expected(), want);
    }
    let plan = Plan::generate(&mut Rng::new(1));
    assert_eq!(plan.exports().unwrap().into_iter().collect::<Vec<_>>(), ["sym_0", "sym_1", "sym_3", "sym_4"]);
    assert!(plan.options().contains(&"--undefined=__wrap_sym_3".into()));
}
