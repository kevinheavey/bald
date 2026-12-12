//! Check ELF thread-local models, pairing the reference and candidate with
//! the same library and program, and comparing each with the checksum model.
use anyhow::Result;
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic_random};
use serde_json::json;
use std::fmt::Write;
use std::fs;

struct Variable {
    index: usize,
    library: bool,
    model: &'static str,
    init: usize,
    step: usize,
    align: usize,
}

impl Variable {
    fn name(&self) -> String {
        format!("tls_{}", self.index)
    }
    fn weight(&self) -> usize {
        self.index % 5 + 1
    }
    fn definition(&self) -> String {
        let align = if self.align > 4 { format!(" __attribute__((aligned({})))", self.align) } else { String::new() };
        format!("__attribute__((tls_model(\"{}\"))){align} __thread int {} = {};", self.model, self.name(), self.init)
    }
}

fn generate(rng: &mut Rng, count: usize) -> Vec<Variable> {
    let mut vars = vec![];
    let mut first = None;
    let models = ["global-dynamic", "local-dynamic", "initial-exec", "local-exec"];
    for index in 0..count {
        let library = rng.below(2) == 0;
        let var = Variable {
            index,
            library,
            model: rng.choice(&models[..if library { 3 } else { 4 }]),
            init: rng.int(1, 30),
            step: rng.int(1, 9),
            align: rng.choice(&[4, 4, 8, 16, 32]),
        };
        // An executable cannot reference a hidden library variable.
        if library && rng.chance(0.3) {
            if first.is_none() {
                first = Some(var);
            }
        } else {
            vars.push(var);
        }
    }
    if vars.is_empty() {
        vars.push(first.unwrap());
    }
    vars
}

fn sources(vars: &[Variable], threads: usize) -> Result<(String, String)> {
    let mut lib = String::from("#include <stddef.h>\n");
    let mut main = String::from("#include <pthread.h>\n#include <stdlib.h>\n");
    for v in vars {
        let name = v.name();
        if v.library {
            writeln!(lib, "{}", v.definition())?;
            writeln!(main, "extern __thread int {name};\nint lib_get_{name}(void);\nvoid lib_set_{name}(int v);")?;
        } else {
            writeln!(main, "{}", v.definition())?;
        }
    }
    for v in vars.iter().filter(|v| v.library) {
        let name = v.name();
        writeln!(lib, "int lib_get_{name}(void) {{ return {name}; }}\nvoid lib_set_{name}(int v) {{ {name} = v; }}")?;
    }
    main.push_str(
        "static int totals[64];\nstatic void *worker(void *arg) {\n  long id = (long)arg;\n  int total = 0;\n",
    );
    for v in vars {
        writeln!(main, "  total += {} * {};", v.weight(), v.name())?;
    }
    for v in vars {
        writeln!(main, "  {} = (int)(id + 1) * {};", v.name(), v.step)?;
    }
    for v in vars {
        let expr = if v.library { format!("lib_get_{}()", v.name()) } else { v.name() };
        writeln!(main, "  total += {} * {expr};", v.weight())?;
    }
    writeln!(
        main,
        "  totals[id] = total;
  return NULL;
}}
int main(void) {{
  pthread_t t[{threads}];
  for (long i = 0; i < {threads}; i++)
    pthread_create(&t[i], NULL, worker, (void *)i);
  for (int i = 0; i < {threads}; i++) pthread_join(t[i], NULL);
  int sum = 0;
  for (int i = 0; i < {threads}; i++) sum += totals[i];
  return sum & 255;
}}"
    )?;
    Ok((lib, main))
}

fn checksum(vars: &[Variable], threads: usize) -> i32 {
    let sum: usize =
        (1..=threads).map(|thread| vars.iter().map(|v| v.weight() * (v.init + thread * v.step)).sum::<usize>()).sum();
    (sum & 255) as i32
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let count = rng.int(2, 6);
    let threads = rng.int(2, 4);
    let pie = rng.chance(0.5);
    let gnu2 = rng.chance(0.35);
    let arch = c.target.name;
    let mode = c.mode;
    let dialect = match (gnu2, arch) {
        (true, "x86_64") => Some("-mtls-dialect=gnu2"),
        (true, "aarch64") => Some("-mtls-dialect=desc"),
        _ => None,
    };
    let vars = generate(rng, count);
    let expected = checksum(&vars, threads);
    let (lib, main) = sources(&vars, threads)?;
    c.write("lib.c", lib)?;
    c.write("main.c", main)?;
    let records: Vec<_> = vars
        .iter()
        .map(|v| {
            json!({"index":v.index,"name":v.name(),
        "home":if v.library {"library"}else{"program"},"model":v.model,"init":v.init,
        "step":v.step,"weight":v.weight(),"align":v.align,"hidden":false})
        })
        .collect();
    let has = |model: &str| vars.iter().any(|v| v.model == model);
    let manifest = json!({"variables":records,"plan":{"pie":pie,"gnu2":gnu2,"threads":threads,"arch":arch,"mode":mode},
        "expected_exit":expected,"coverage":{format!("arch_{arch}"):true,format!("mode_{mode}"):true,
        "pie":pie,"tlsdesc":dialect.is_some(),"library_defined":vars.iter().any(|v|v.library),
        "program_defined":vars.iter().any(|v|!v.library),"initial_exec":has("initial-exec"),
        "local_exec":has("local-exec"),"local_dynamic":has("local-dynamic")}});
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;
    for (candidate, name) in [(false, "reference"), (true, "bald")] {
        let driver = c.driver(candidate)?;
        fs::create_dir_all(c.dir.join(name))?;
        let library = format!("{name}/libtls.so");
        let program = format!("{name}.out");
        let mode = if pie { ["-pie", "-fpie"] } else { ["-no-pie", "-fno-pie"] };
        for (flags, args) in [
            (["-fpic", "-shared"], vec!["-o", library.as_str(), "-Wl,-soname,libtls.so", "lib.c"]),
            (mode, vec!["-o", program.as_str(), "main.c", &library, "-lpthread", "-Wl,-rpath,$ORIGIN"]),
        ] {
            let result = checked(
                c.cmd(c.target.cc()).args(&driver).arg("-O1").args(flags).args(dialect).args(args),
                60,
                candidate,
            );
            if let Err(err) = result {
                if err.to_string().contains("is not yet supported") {
                    eprintln!("skipping: {err}");
                    c.skip();
                    return Ok(());
                }
                return Err(err);
            }
        }
        let out = run(c.program(&program).env("LD_LIBRARY_PATH", c.dir.join(name)), 60)
            .map_err(|e| if candidate { finding(e) } else { e })?;
        if out.status.code() != Some(expected) {
            let detail = format!("{program} returned {}, expected {expected}", out.status);
            return Err(if candidate { finding(detail) } else { anyhow::anyhow!(detail) });
        }
    }
    Ok(())
}

fn main() {
    semantic_random("semantic TLS", &["gcc"], false, case);
}

#[test]
fn library_variables_use_cross_module_reads_and_checksum_wraps() {
    let vars = [Variable { index: 1, library: true, model: "initial-exec", init: 30, step: 9, align: 16 }];
    assert_eq!(checksum(&vars, 4), 164);
    let (lib, main) = sources(&vars, 4).unwrap();
    assert!(lib.contains("tls_model(\"initial-exec\")"));
    assert!(main.contains("total += 2 * lib_get_tls_1();"));
}
