use super::Plan;
use crate::{checked_edits::Edits, reports::digest_bytes};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

const MODULE: &str = "rattle_byte_machine";

fn write(path: &Path, text: &str) -> Result<()> {
    ensure!(!path.try_exists()?, "byte decoder would overwrite {}", path.display());
    fs::write(path, text)?;
    Ok(())
}

impl Plan {
    fn fill(&self, template: &str, id: &str) -> Result<String> {
        let prefix = if self.module.is_empty() { String::new() } else { self.module.replace("::", "-") + "-" };
        let windows = self
            .windows
            .iter()
            .map(|(state, lo, hi)| format!("  ({state}, {lo}, {hi})"))
            .collect::<Vec<_>>()
            .join(",\n");
        let mut text = template.replace("@prefix@", &prefix).replace("@crate@", id).replace("@windows@", &windows);
        for (key, value) in
            [("@generic_type@", "(generics : _) → "), ("@generic_name@", " generics"), ("@generic_arg@", " _")]
        {
            text = text.replace(key, if self.generic { value } else { "" });
        }
        for (key, value) in &self.names {
            text = text.replace(&format!("@{key}@"), value);
        }
        ensure!(!text.contains('@'), "unresolved decoder proof parameter");
        Ok(text)
    }

    fn module(&self, id: &str) -> Result<String> {
        let mut text = self.fill(
            "#![dialect(Rust)]\nghost { from Rattle.@crate@.specs.ByteMachine use Step };\nuse super::{@classes@, @table@, @lead@};\n",id)?;
        text.push_str(&self.transition[..self.body]);
        text.push_str(&self.fill("ensures { Step @state@.old @point@.old @state@.new @point@.new } ", id)?);
        text.push_str(&self.transition[self.body..]);
        text.push('\n');
        Ok(text)
    }

    pub fn publish(self, src: &Path, id: &str, env: &BTreeMap<String, String>) -> Result<Value> {
        let stage = src.parent().context("missing decoder stage")?;
        let code = fs::read_to_string(&self.file)?;
        for item in self.functions.iter().chain(&self.original) {
            ensure!(code.matches(item).count() == 1, "decoder changed or ambiguous after type checking");
        }
        ensure!(!code.contains(MODULE), "decoder namespace collision");
        let root = if self.module.is_empty() { src.to_owned() } else { src.join(self.module.replace("::", "/")) };
        ensure!(
            root.join("mod.rs") == self.file
                || root.with_extension("rs") == self.file
                || root == src && self.file == src.join("lib.rs"),
            "decoder has a nonstandard module path"
        );
        fs::create_dir_all(&root)?;
        ensure!(
            root.canonicalize()?.starts_with(src.canonicalize()?)
                && !root.join(format!("{MODULE}.rs")).try_exists()?
                && !root.join(MODULE).try_exists()?,
            "conflicting byte decoder module"
        );
        let generated = root.join(format!("{MODULE}.rt"));
        let module = self.module(id)?;
        write(&generated, &module)?;
        let name = &self.names["step"];
        let start = code.find(&self.transition).context("missing byte transition")?;
        let mut replacement = format!("pub use self::{MODULE}::{name};\nmod {MODULE};");
        // Retain the line locations of unrelated functions in this file.
        replacement.push_str(&"\n".repeat(self.transition.matches('\n').count().saturating_sub(1)));
        let mut edits = Edits::default();
        edits.push(src, &self.file, start..start + self.transition.len(), replacement, name, "transition contract")?;
        if let Some(v) = &self.validator {
            ensure!(code.matches(&v.original).count() == 1, "validator changed or ambiguous after type checking");
            let pos = code.find(&v.original).context("missing table validator")?;
            edits.push(
                src,
                &self.file,
                pos..pos + v.original.len(),
                v.edited.clone(),
                &self.names["validator"],
                "inline closed table lookup",
            )?;
        }
        let trace = edits.write(src)?;
        let specs = stage.join("specs");
        let proofs = stage.join("proofs");
        fs::create_dir_all(&specs)?;
        fs::create_dir_all(&proofs)?;
        write(&specs.join("ByteMachine.antt"), &self.fill(include_str!("Spec.antt"), id)?)?;
        let index = specs.join("Lib.antt");
        let current = if index.try_exists()? { fs::read_to_string(&index)? } else { String::new() };
        ensure!(!current.contains("ByteMachine"), "conflicting byte decoder specification");
        fs::write(index, format!("pub mod ByteMachine\n{current}"))?;
        let mut invariants = include_str!("Invariants.antt").to_owned();
        if self.validator.is_some() {
            let (imports, loops) = include_str!("Loops.antt").split_once("\n\n").context("missing loop bindings")?;
            let at = invariants.find("abbrev").context("missing decoder invariant")?;
            invariants.insert_str(at, &format!("{imports}\n"));
            invariants.push_str(loops);
            write(&proofs.join("ByteBounds.antt"), &self.fill(include_str!("Bounds.antt"), id)?)?;
        }
        write(&proofs.join("Invariants.antt"), &self.fill(&invariants, id)?)?;
        write(&proofs.join("ByteMachine.antt"), &self.fill(include_str!("Proof.antt"), id)?)?;
        crate::save_json(&stage.join("contract-env.json"), &json!(env))?;
        Ok(json!({
            "rule":"byte_machine",
            "module":self.module,"checked_lookups":if self.validator.is_some(){2}else{0},"bindings":self.names,"windows":self.windows,
            "source":self.file.strip_prefix(src)?,"transition":digest_bytes(self.transition.as_bytes()),
            "generated":generated.strip_prefix(src)?,"sha256":digest_bytes(module.as_bytes()),"edits":trace,
            "evidence":"Both rustc modes resolve the local step, constants, From<u8> for u32 and core scalar constructor. The certificate checks all 256 byte values against the compiled tables.",
            "limit":"The scalar invariant is conditional on a live input state. The step remains safe to call on arbitrary states with Rust indexing behavior. Check the proof verdict separately."
        }))
    }
}
