//! Check a native-only dependency at the Rust import site. Keep the
//! original Cargo graph for test resolution and remove exactly one
//! --extern argument from the completed rustc invocation.
use super::*;
use crate::reports::digest_bytes;
use serde_json::{Value, json};

fn without(cmd: &Command, name: &str) -> Result<Command> {
    let mut other = Command::new(cmd.get_program());
    if let Some(cwd) = cmd.get_current_dir() {
        other.current_dir(cwd);
    }
    for (k, v) in cmd.get_envs() {
        if let Some(value) = v {
            other.env(k, value);
        } else {
            other.env_remove(k);
        }
    }
    let mut args = cmd.get_args();
    let mut count = 0;
    while let Some(arg) = args.next() {
        if arg == "--extern" {
            let value = args.next().context("missing rustc dependency")?;
            if value.to_str().is_some_and(|s| s.starts_with(&format!("{name}="))) {
                count += 1;
            } else {
                other.arg(arg).arg(value);
            }
        } else {
            other.arg(arg);
        }
    }
    ensure!(count == 1, "expected exactly one --extern argument for {name}");
    Ok(other)
}

impl Resolver<'_> {
    pub(crate) fn native_edge(&self, id: &str, p: &Package, src: &Path, key: &str) -> Result<Value> {
        let external = p.extern_name(key);
        let mut configurations = vec![];
        for test in [false, true] {
            let compare = |mut cmd: Command| -> Result<String> {
                self.configure_mode(&mut cmd, id, p, src, test)?;
                let mut short = without(&cmd, &external)?;
                let original = checked(&mut cmd)?;
                let actual = checked(&mut short)
                    .with_context(|| format!("{key} also used outside native module, test={test}"))?;
                ensure!(
                    !original.is_empty() && original == actual,
                    "native dependency changes Rust resolution, test={test}"
                );
                Ok(original)
            };
            let mut expanded = Command::new("rustc");
            expanded.env("RUSTC_BOOTSTRAP", "1").arg("-Zunpretty=expanded");
            compare(expanded)?;
            let namespaces = compare(self.mir_command(src, "diagnostics", 0, "--bald-aliases")?)?;
            ensure!(namespaces.ends_with("bindings-complete\n"), "incomplete namespace check");
            let mut probe = self.driver()?;
            probe.arg("--bald-inputs").arg("--sysroot").arg(&self.sysroot);
            compare(probe)?;
            let mir = compare(self.qualified_command(src, "diagnostics")?)?;
            configurations.push(json!({"test":test,"mir_sha256":self.mir_digest(id,p,src,test,&mir)?,
                "namespaces_sha256":digest_bytes(namespaces.as_bytes())}));
        }
        Ok(json!({"checks":configurations,
            "verification":"The Rust import control compiles without this direct dependency. Expansion, inputs, module namespaces and qualified MIR agree in both modes."}))
    }
}
