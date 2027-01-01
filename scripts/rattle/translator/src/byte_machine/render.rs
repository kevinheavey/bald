use super::Plan;
use crate::{checked_edits::Edits, reports::digest_bytes};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

pub(super) const MODULE: &str = "rattle_byte_machine";

fn write(path: &Path, text: &str) -> Result<()> {
    ensure!(!path.try_exists()?, "byte decoder would overwrite {}", path.display());
    fs::write(path, text)?;
    Ok(())
}

// Keep the ordinary scalar DFA independent of Unicode spelling. The
// stronger proof shares its load, mask and bitwise arithmetic lemmas.
fn extend(text: &mut String, source: &str, before: Option<&str>) -> Result<()> {
    let (imports, body) = source.split_once("\n\n").context("missing proof bindings")?;
    let at = text.find("abbrev").context("missing proof definitions")?;
    text.insert_str(at, &format!("{imports}\n\n"));
    match before {
        Some(anchor) => {
            let at = text.find(anchor).context("missing proof insertion point")?;
            text.insert_str(at, &format!("{body}\n"));
        }
        None => text.push_str(&format!("\n{body}")),
    }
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

    pub(super) fn module(&self, id: &str, contracts: bool) -> Result<String> {
        let mut text = String::new();
        if contracts {
            let relation = if self.spelling { "Edge" } else { "Step" };
            text.push_str(&format!(
                "#![dialect(Rust)]\nghost {{ from Rattle.{id}.specs.ByteMachine use {relation} }};\n"
            ));
        }
        text.push_str(&self.fill("use super::{@classes@, @table@, @lead@};\n", id)?);
        text.push_str(&self.transition[..self.body]);
        if contracts {
            let claim = if self.spelling {
                "ensures { Edge @state@.old @point@.old @byte@ @state@.new @point@.new } "
            } else {
                "ensures { Step @state@.old @point@.old @state@.new @point@.new } "
            };
            text.push_str(&self.fill(claim, id)?);
        }
        text.push_str(&self.transition[self.body..]);
        text.push('\n');
        if let Some(reader) = &self.reader {
            reader.emit(&mut text, id, &self.names, contracts, self.spelling);
        }
        if let Some(validation) = &self.language {
            validation.emit(&mut text, id, &self.names, contracts)?;
        }
        if let Some(casts) = &self.casts {
            casts.emit(&mut text, &self.names, contracts);
        }
        Ok(text)
    }

    pub(super) fn edits(&self, src: &Path) -> Result<Edits> {
        let code = fs::read_to_string(&self.file)?;
        for item in self.functions.iter().chain(&self.original) {
            ensure!(code.matches(item).count() == 1, "decoder changed or ambiguous after type checking");
        }
        ensure!(!code.contains(MODULE), "decoder namespace collision");
        let name = &self.names["step"];
        let start = code.find(&self.transition).context("missing byte transition")?;
        let mut replacement = format!("pub use self::{MODULE}::{name};\nmod {MODULE};");
        // Retain the line locations of unrelated functions in this file.
        replacement.push_str(&"\n".repeat(self.transition.matches('\n').count().saturating_sub(1)));
        let mut edits = Edits::default();
        edits.push(src, &self.file, start..start + self.transition.len(), replacement, name, "transition contract")?;
        if let Some(validation) = &self.language {
            validation.export(self, &mut edits, src, &code)?;
            if let Some(prefix) = &self.prefix {
                prefix.edits(src, &mut edits)?;
            }
        } else if let Some(v) = &self.validator {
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
        if let Some(reader) = &self.reader {
            reader.exports(&mut edits, src, &self.file, &code)?;
        }
        if let Some(casts) = &self.casts {
            casts.edits(src, self, &mut edits)?;
        }
        Ok(edits)
    }

    pub fn publish(
        self,
        workspace: &Path,
        src: &Path,
        id: &str,
        env: &BTreeMap<String, String>,
    ) -> Result<(Value, Option<String>)> {
        let stage = src.parent().context("missing decoder stage")?;
        let edits = self.edits(src)?;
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
        let module = self.module(id, true)?;
        write(&generated, &module)?;
        let trace = edits.write(src)?;
        let prefix_scan = self.prefix.as_ref().map(|s| s.project(src, id, true)).transpose()?;
        let text_contracts = self.valid_text.as_ref().map(|s| s.project(src, true)).transpose()?;
        let specs = stage.join("specs");
        let proofs = stage.join("proofs");
        fs::create_dir_all(&specs)?;
        fs::create_dir_all(&proofs)?;
        let mut spec = include_str!("Spec.antt").to_owned();
        let mut proof = include_str!("Proof.antt").to_owned();
        if self.spelling {
            extend(&mut spec, include_str!("Spelling.antt"), None)?;
            extend(&mut proof, include_str!("Language.antt"), Some("pub @prefix@"))?;
            proof.push_str(include_str!("Exact.antt"));
        } else {
            proof.push_str(include_str!("Bounded.antt"));
        }
        if self.language.is_some() {
            extend(&mut spec, include_str!("validation/Seen.antt"), None)?;
            extend(&mut proof, include_str!("validation/Scan.antt"), None)?;
            let fault = concat!(include_str!("validation/Fault.antt"), "\n", include_str!("validation/Stability.antt"));
            write(&proofs.join("ByteFault.antt"), &self.fill(fault, id)?)?;
            if self.prefix.is_some() {
                write(&proofs.join("ByteSkip.antt"), &self.fill(include_str!("validation/Skip.antt"), id)?)?;
            }
        }
        if let Some(casts) = &self.casts {
            write(&proofs.join("ByteCasts.antt"), &self.fill(&casts.proof()?, id)?)?;
        }
        if let Some(contracts) = &self.valid_text {
            write(&proofs.join("ByteText.antt"), &self.fill(&contracts.proof()?, id)?)?;
            contracts.publish_insertion(&proofs, id)?;
        }
        write(&specs.join("ByteMachine.antt"), &self.fill(&spec, id)?)?;
        let index = specs.join("Lib.antt");
        let current = if index.try_exists()? { fs::read_to_string(&index)? } else { String::new() };
        ensure!(!current.contains("ByteMachine"), "conflicting byte decoder specification");
        fs::write(index, format!("pub mod ByteMachine\n{current}"))?;
        let mut invariants = if self.spelling {
            write(&proofs.join("ByteWidth.antt"), &self.fill(include_str!("Decoded.antt"), id)?)?;
            include_str!("Prefix.antt")
        } else if self.reader.is_some() {
            write(&proofs.join("ByteWidth.antt"), &self.fill(include_str!("Width.antt"), id)?)?;
            include_str!("Cursor.antt")
        } else {
            extend(&mut proof, include_str!("Scalar.antt"), None)?;
            include_str!("Invariants.antt")
        }
        .to_owned();
        let lossy = self.reader.as_ref().is_some_and(|r| r.replacement.is_some());
        let stream = self.reader.as_ref().is_some_and(|r| r.stream.is_some());
        if lossy {
            write(&proofs.join("ByteLossy.antt"), &self.fill(include_str!("Lossy.antt"), id)?)?;
        }
        for (matched, extra, name, body) in [
            (
                self.validator.is_some() && self.language.is_none(),
                include_str!("Loops.antt"),
                "ByteBounds.antt",
                include_str!("Bounds.antt"),
            ),
            (
                self.language.is_some(),
                include_str!("validation/Loops.antt"),
                "ByteBounds.antt",
                include_str!("validation/Validate.antt"),
            ),
            (stream, include_str!("Run.antt"), "ByteStream.antt", include_str!("Stream.antt")),
        ] {
            if !matched {
                continue;
            }
            extend(&mut invariants, extra, None)?;
            write(&proofs.join(name), &self.fill(body, id)?)?;
        }
        write(&proofs.join("Invariants.antt"), &self.fill(&invariants, id)?)?;
        write(&proofs.join("ByteMachine.antt"), &self.fill(&proof, id)?)?;
        crate::save_json(&stage.join("contract-env.json"), &json!(env))?;
        let operations = if self.valid_text.as_ref().is_some_and(|text| text.uses_operations()) {
            Some(super::operations::publish(workspace, stage)?)
        } else {
            None
        };
        let report = json!({
            "rule":"byte_machine","checked_width":self.reader.is_some(),
            "utf8_spelling":self.spelling,
            "validation_contracts":self.language.is_some(),
            "prefix_scan":prefix_scan,
            "text_contracts":text_contracts,
            "validated_views":self.casts.as_ref().map(|c| c.summary()).unwrap_or_default(),
            "lossy_width":lossy,"iterator_progress":stream,
            "module":self.module,"checked_lookups":if self.validator.is_some(){2}else{0},"bindings":self.names,"windows":self.windows,
            "source":self.file.strip_prefix(src)?,"transition":digest_bytes(self.transition.as_bytes()),
            "generated":generated.strip_prefix(src)?,"sha256":digest_bytes(module.as_bytes()),"edits":trace,
            "evidence":"Both rustc modes resolve the local step, constants, From<u8> for u32 and core scalar constructor. The certificate checks all 256 byte values against the compiled tables.",
            "limit":"The scalar invariant is conditional on a live input state. The step remains safe to call on arbitrary states with Rust indexing behavior. Check the proof verdict separately."
        });
        Ok((report, operations))
    }
}
