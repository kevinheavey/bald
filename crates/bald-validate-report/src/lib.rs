//! Presentation only. Never feed measurements from the image back into validation.
#![forbid(unsafe_code)]
pub mod args;
mod inventory;
mod malformed;
mod retirement;

use bald_validate_evidence::Coverage;
use bald_validate_invocation::{Invocation, select_with_origins};
use serde_json::{Value, json};

pub enum Failure {
    Contradiction(String),
    Unsupported(String),
    Evidence(String),
    Usage(String),
}

impl From<String> for Failure {
    fn from(reason: String) -> Self {
        Self::Evidence(reason)
    }
}

pub struct Report {
    pub json: bool,
    pub stage: usize,
    pub planned: Option<usize>,
    pub mode: &'static str,
    pub pins: Vec<String>,
    profile: Value,
    observed: Value,
    previous: inventory::Previous,
    required: Vec<&'static str>,
    malformed: Option<usize>,
    stages: Vec<Value>,
    totals: Value,
    extensions: retirement::Extensions,
}

impl Report {
    pub fn new(json: bool) -> Self {
        Self {
            json,
            stage: 1,
            planned: None,
            mode: "objects",
            pins: Vec::new(),
            profile: Value::Null,
            observed: Value::Null,
            previous: inventory::Previous::default(),
            required: Vec::new(),
            malformed: None,
            stages: Vec::new(),
            totals: json!({}),
            extensions: retirement::Extensions::default(),
        }
    }

    pub fn stripped_copy(&mut self, digest: String) {
        if self.json {
            self.profile["stripped_copy_sha256"] = digest.into();
            self.required.push("stripped_copy");
        }
    }

    pub fn invocation(&mut self, cmd: &Invocation, image: &[u8]) {
        if !self.json {
            return;
        }
        self.profile = json!({
            "driver":format!("{:?}",cmd.driver), "argv":cmd.expanded,
            "inputs":cmd.inputs.len(), "scripts":cmd.scripts.len(), "responses":cmd.responses.len(),
            "pie":cmd.pie, "shared":cmd.shared, "incremental":cmd.incremental,
            "gc_sections":cmd.gc_sections, "stripped":cmd.stripped, "emit_relocs":cmd.emit_relocs,
            "icf":cmd.icf.map(|m|format!("{m:?}")), "relr":cmd.relr, "conditional_options":cmd.unchecked,
            "options_eligible":cmd.checkable_options(),"entry":cmd.entry,"execstack":cmd.execstack,
            "eh_frame_hdr":cmd.eh_frame_hdr,"keep_unique":cmd.keep_unique,
            "interpreter":cmd.interpreter,"soname":cmd.soname,
            "symbolic":cmd.symbolic.map(|s|format!("{s:?}")), "version_script":cmd.version_script.is_some(),
            "separate_code":cmd.placement.separate_code, "discard_all":cmd.placement.discard_all,
            "scripted_layout":cmd.placement.scripted(), "defines_symbols":cmd.placement.defines_symbols(),
            "no_undefined":cmd.symbols.no_undefined, "retpoline":cmd.symbols.retpoline,
            "local_weak":cmd.symbols.dynamic_weak==Some(false),"dynamic_weak":cmd.symbols.dynamic_weak, "forced":cmd.symbols.roots.len(), "wraps":cmd.symbols.wrappers().count(),
            "hash_style":cmd.hash_style.map(|s|format!("{s:?}")),"rpath":cmd.rpath,"legacy_rpath":cmd.legacy_rpath
        });
        self.required.push("invocation");
        self.profile["relocatable"] = cmd.relocatable.into();
        if cmd.relocatable {
            self.required.extend(["contributions", "retained_relocations", "symbols"]);
        } else {
            let versions = cmd.uses_dsos() || cmd.shared;
            self.obligations(
                cmd.gc_sections,
                cmd.icf.is_some(),
                cmd.emit_relocs,
                versions || cmd.pie,
                versions,
                cmd.build_id,
            );
        }
        let objects = select_with_origins(cmd).map(|v| {
            self.profile["origins"] = Value::Array(
                v.owners
                    .iter()
                    .map(|o| {
                        json!({
                            "operand":o.position, "path":o.path.to_str(),
                            "archive_member":o.member.as_ref().map(|(index,name,thin)|json!({
                                "index":index,"name":String::from_utf8_lossy(name),"thin":thin
                            }))
                        })
                    })
                    .collect(),
            );
            v.objects
        });
        if objects.is_err() {
            self.malformed = cmd.inputs.iter().position(|i| malformed::operand(&i.bytes, &i.thin));
        }
        self.inventory(objects.ok().as_deref(), image);
    }

    pub fn direct(&mut self, raw: &args::Raw, objects: &[&[u8]], image: &[u8]) {
        if !self.json {
            return;
        }
        self.profile = json!({
            "inputs":objects.len(), "driver":raw.driver.map(|d|format!("{d:?}")), "pie":raw.pie.map(|m|format!("{m:?}")), "text":raw.text,"data":raw.data,
            "gc_sections":raw.gc_sections,"stripped":raw.stripped,"emit_relocs":raw.emit_relocs,
            "icf":raw.icf.map(|m|format!("{m:?}")), "keep_unique":raw.unique,
            "reserved":raw.reserved, "replaced":raw.replaced,
        });
        if raw.stripped_from.is_some() && self.planned == Some(self.stage) {
            self.profile["stripped"] = true.into();
            self.required.push("stripped_copy");
        }
        if raw.relocatable {
            self.required.extend(["contributions", "retained_relocations", "symbols"]);
        } else {
            self.obligations(
                raw.gc_sections,
                raw.icf.is_some(),
                raw.emit_relocs,
                raw.pie.is_some(),
                false,
                raw.build_id,
            );
        }
        if objects.iter().any(|b| b.starts_with(b"!<arch>\n") || b.starts_with(b"!<thin>\n")) {
            let selection = if raw.relocatable {
                bald_validate_archive::select_partial(objects)
            } else {
                bald_validate_archive::select(objects)
            };
            if selection.is_err() {
                self.malformed = objects.iter().position(|b| malformed::operand(b, &[]));
            }
            self.inventory(selection.ok().as_deref(), image);
        } else {
            self.inventory(Some(objects), image);
        }
    }

    fn obligations(
        &mut self,
        gc: bool,
        fold: bool,
        retained: bool,
        dynamic: bool,
        versions: bool,
        id: bald_validate_build_id::BuildId,
    ) {
        self.required.extend(["mapping", "contributions", "relocations", "protections", "tls", "unwind"]);
        self.required.push(if id.is_uuid() { "build_id_structure" } else { "build_id_policy" });
        self.profile["build_id"] = format!("{id:?}").into();
        for (applies, property) in [
            (gc, "collection"),
            (fold, "folding"),
            (retained, "retained_relocations"),
            (dynamic, "dynamic_linking"),
            (versions, "symbol_versions"),
            (self.stage > 1, "predecessors"),
        ] {
            if applies {
                self.required.push(property);
            }
        }
    }

    fn inventory(&mut self, objects: Option<&[&[u8]]>, image: &[u8]) {
        let loads = inventory::loads(image, &self.previous);
        if self.planned.is_some_and(|n| self.stage < n) {
            self.previous = inventory::previous(image);
        }
        self.observed = json!({"file_bytes":image.len(), "loads":loads.as_ref().ok(),
            "load_accounting_error":loads.err(),
            "selected_inputs":objects.map(|v|inventory::objects(v,&mut self.malformed))});
    }

    pub fn advance(&mut self, c: Coverage) -> Result<(), Failure> {
        if self.json {
            self.record(&c)?;
            self.required.clear();
            self.malformed = None;
            self.profile = Value::Null;
            self.observed = Value::Null;
        }
        self.stage += 1;
        Ok(())
    }

    // A successful semantic verdict can only be published with a complete
    // accounting. Never replace an existing rejection with a reporting error.
    fn record(&mut self, c: &Coverage) -> Result<(), Failure> {
        let missing = |why: &str| Failure::Evidence(format!("incomplete validation report: {why}"));
        if let Some(error) = self.observed["load_accounting_error"].as_str() {
            return Err(missing(error));
        }
        let loads = self.observed["loads"].as_array().ok_or_else(|| missing("load inventory"))?;
        if loads.is_empty() != c.partial_symbols.is_some() {
            return Err(missing("load inventory"));
        }
        let mut established = Vec::new();
        for property in &self.required {
            let checked = match *property {
                "protections" => c.checks.protections,
                "tls" => c.checks.tls,
                "unwind" => c.checks.unwind,
                "build_id_policy" | "build_id_structure" => c.checks.build_id,
                "symbol_versions" => c.checks.versions,
                "symbols" => c.partial_symbols.is_some(),
                "predecessors" => self.stages.len() == self.stage - 1,
                "invocation" => self.profile["options_eligible"] == true && self.profile["origins"].is_array(),
                "stripped_copy" => c.checks.stripped_copy,
                "mapping" => c.checks.protections,
                "contributions" => c.checks.contributions,
                "relocations" => {
                    c.checks.contributions
                        && c.checked
                            .values()
                            .flat_map(|v| v.values())
                            .try_fold(0usize, |n, &count| n.checked_add(count))
                            == Some(c.fields)
                }
                "dynamic_linking" => c.checks.dynamic,
                "retained_relocations" => c.checks.retained,
                "folding" => c.checks.folding,
                "collection" => c.checks.collection,
                _ => false,
            };
            if !checked {
                return Err(missing(property));
            }
            established.push(*property);
        }
        let selected = &self.observed["selected_inputs"];
        let objects = selected["objects"].as_u64().ok_or_else(|| missing("selected inputs"))?;
        let mut item = json!({
            "input_operands":self.profile["inputs"],"selected_inputs":objects,
            "file_bytes":self.observed["file_bytes"],
            "sections":c.sections,"relocation_fields":c.fields,"contributed_bytes":c.bytes,
            "unwind_records":c.frames,"dynamic_fields":c.dynamic_fields,"retained_relocations":c.retained_fields,
            "folded":c.folded,"excluded_debug_sections":c.excluded_debug.sections,
            "excluded_debug_fields":c.excluded_debug.fields,"excluded_debug_bytes":c.excluded_debug.bytes
        });
        let mut totals = self.totals.clone();
        for (name, n) in item.as_object().unwrap() {
            let total = self.totals[name].as_u64().unwrap_or(0);
            totals[name] = total
                .checked_add(n.as_u64().ok_or_else(|| missing(name))?)
                .ok_or_else(|| missing("overflow in stage totals"))?
                .into();
        }
        self.totals = totals;
        if self.planned.is_some_and(|n| n > 1) {
            item["extensions"] = self.extensions.record(loads, &c.extensions);
        }
        let mut options = self.profile.as_object().unwrap().clone();
        // Retain option combinations but avoid storing all command and member paths per stage.
        options.remove("argv");
        options.remove("origins");
        item["options"] = Value::Object(options);
        item["stage"] = self.stage.into();
        item["established"] = json!(established);
        item["checked_relocations"] = json!(c.checked);
        self.stages.push(item);
        Ok(())
    }

    pub fn finish(mut self, result: Result<Coverage, Failure>) -> u8 {
        let result = result.and_then(|counts| {
            if self.json {
                self.record(&counts)?;
            }
            Ok(counts)
        });
        let result = result.map_err(|failure| {
            if self.mode == "history" && self.planned.is_some_and(|n| self.stage < n) {
                let label = |e| format!("history stage {}: {e}", self.stage - 1);
                match failure {
                    Failure::Contradiction(e) => Failure::Contradiction(label(e)),
                    Failure::Unsupported(e) => Failure::Unsupported(label(e)),
                    Failure::Evidence(e) => Failure::Evidence(label(e)),
                    e @ Failure::Usage(_) => e,
                }
            } else {
                failure
            }
        });
        let (code, status, reason) = match &result {
            Ok(c) => {
                if !self.json {
                    println!("{}", c.summary());
                }
                (0, "verified", None)
            }
            Err(Failure::Contradiction(e)) => (1, "contradiction", Some(format!("contradiction: {e}"))),
            Err(Failure::Unsupported(e)) => (
                2,
                if self.malformed.is_some() { "invalid_input" } else { "unsupported" },
                Some(format!("unsupported: {e}")),
            ),
            Err(Failure::Evidence(e)) => (3, "missing_or_invalid_evidence", Some(e.clone())),
            Err(Failure::Usage(e)) => (3, "usage", Some(e.clone())),
        };
        if !self.json {
            if let Some(e) = reason {
                if !self.pins.is_empty() && self.stage < self.pins.len() && code < 3 {
                    eprintln!("prior capture {} failed", self.stage);
                }
                eprintln!("{e}");
            }
            return code;
        }
        let counts = result.as_ref().ok().map(|c| {
            json!({
                "sections":c.sections,"relocation_fields":c.fields,"contributed_bytes":c.bytes,
                "unwind_records":c.frames,"dynamic_fields":c.dynamic_fields,"retained_relocations":c.retained_fields,
                "folded":c.folded,"symbols":c.partial_symbols,"checked_relocations":c.checked
            })
        });
        let excluded = result.as_ref().ok().map(|c| {
            json!({
                "non_allocated_dwarf":{"sections":c.excluded_debug.sections,"fields":c.excluded_debug.fields,"bytes":c.excluded_debug.bytes}
            })
        });
        let complete = result.is_ok();
        let replay: Option<Vec<String>> =
            (!complete).then(|| std::env::args_os().map(|s| s.into_string().ok()).collect()).flatten();
        // Linux path names are byte strings. Preserve the exact command
        // when the ordinary JSON string array cannot represent it.
        let raw = (!complete && replay.is_none())
            .then(|| std::env::args_os().map(std::ffi::OsString::into_encoded_bytes).collect::<Vec<_>>());
        let record = json!({
            "replay_argv_bytes":raw,
            "schema":"bald.validate.v1","target":"x86_64-linux","mode":self.mode,"status":status,
            "exit_code":code,"replay_argv":replay,"first_failure":reason,"summary":result.as_ref().ok().map(Coverage::summary),"profile":self.profile,"required":self.required,
            "established":if complete {self.stages.last().unwrap()["established"].clone()} else {json!([])},
            "planned_links":self.planned,"verified_links": self.planned.map(|_|self.stages.len()),
            "stages":self.stages, "verified_totals":self.totals,
            "failed_stage": (!complete && self.planned.is_some()).then_some(self.stage),
            "capture_sha256":self.pins,"failed_capture":(!complete&&!self.pins.is_empty()).then_some(self.stage),
            "counts":counts,"excluded":excluded,"observed":self.observed,"malformed_input":self.malformed,
        });
        println!("{record}");
        code
    }
}

#[cfg(test)]
mod tests {
    use super::{Coverage, Failure, Report};
    use serde_json::json;

    #[test]
    fn incomplete_evidence_cannot_advance_the_prefix() {
        let mut r = Report::new(true);
        r.required.extend(["tls", "unwind"]);
        r.profile = json!({"inputs":1});
        r.observed = json!({"loads":[{}],"selected_inputs":{"objects":1},"file_bytes":1});
        let mut c = Coverage::default();
        c.checks.tls = true;
        assert!(matches!(r.record(&c),Err(Failure::Evidence(why)) if why.contains("unwind")));
        c.checks.unwind = true;
        r.observed["load_accounting_error"] = json!("missing region");
        assert!(matches!(r.record(&c),Err(Failure::Evidence(why)) if why.contains("missing region")));
        assert!(r.stages.is_empty());
        assert_eq!(r.totals, json!({}));
        r.observed["load_accounting_error"] = json!(null);
        assert!(r.record(&c).is_ok());
        assert_eq!(r.stages.len(), 1);
    }
}
