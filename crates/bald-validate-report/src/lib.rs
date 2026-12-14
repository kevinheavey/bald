//! Presentation only. Never feed measurements from the image back into validation.
#![forbid(unsafe_code)]
pub mod args;
mod inventory;

use bald_validate_invocation::{Invocation, select_with_origins};
use serde_json::{Value, json};

#[derive(Default)]
pub struct Counts {
    pub sections: usize,
    pub fields: usize,
    pub checked: std::collections::BTreeMap<u32, std::collections::BTreeMap<&'static str, usize>>,
    pub bytes: u64,
    pub frames: usize,
    pub dynamic: usize,
    pub retained: usize,
    pub folded: usize,
    pub debug: (usize, usize, u64),
    pub symbols: Option<usize>,
}

impl Counts {
    fn summary(&self) -> String {
        if let Some(symbols) = self.symbols {
            return format!(
                "verified {} contributions, {} retained relocations, {} bytes, {} symbols",
                self.sections, self.retained, self.bytes, symbols
            );
        }
        let mut message = format!(
            "verified {} contributions, {} relocation fields, {} bytes, {} unwind records, {} dynamic fields, {} retained relocations",
            self.sections, self.fields, self.bytes, self.frames, self.dynamic, self.retained
        );
        if self.folded != 0 {
            message.push_str(&format!("\nverified {} folded contributions", self.folded));
        }
        let (sections, fields, bytes) = self.debug;
        if sections != 0 {
            message.push_str(&format!(
                "\nexcluded {sections} non-allocated input DWARF sections, {fields} relocation fields, {bytes} bytes"
            ));
        }
        message
    }
}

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
            "hash_style":cmd.hash_style.map(|s|format!("{s:?}")),"rpath":cmd.rpath,"legacy_rpath":cmd.legacy_rpath
        });
        self.required.push("invocation");
        self.obligations(cmd.gc_sections, cmd.icf.is_some(), cmd.emit_relocs, cmd.uses_dsos() || cmd.shared || cmd.pie);
        let objects = if !cmd.shared || cmd.uses_dsos() {
            select_with_origins(cmd).map(|v| {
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
            })
        } else {
            Ok(cmd.inputs.iter().map(|i| i.bytes.as_ref()).collect())
        };
        self.inventory(objects.ok().as_deref(), image);
    }

    pub fn direct(&mut self, raw: &args::Raw, objects: &[&[u8]], image: &[u8]) {
        if !self.json {
            return;
        }
        self.profile = json!({
            "inputs":objects.len(), "pie":raw.pie.map(|m|format!("{m:?}")), "text":raw.text,"data":raw.data,
            "gc_sections":raw.gc_sections,"stripped":raw.stripped,"emit_relocs":raw.emit_relocs,
            "icf":raw.icf.map(|m|format!("{m:?}")), "keep_unique":raw.unique,
            "reserved":raw.reserved, "replaced":raw.replaced,
        });
        if raw.relocatable {
            self.required.extend(["contributions", "retained_relocations", "symbols"]);
        } else {
            self.obligations(raw.gc_sections, raw.icf.is_some(), raw.emit_relocs, raw.pie.is_some());
        }
        if !raw.relocatable && objects.iter().any(|b| b.starts_with(b"!<arch>\n")) {
            self.inventory(bald_validate_archive::select(objects).ok().as_deref(), image);
        } else {
            self.inventory(Some(objects), image);
        }
    }

    fn obligations(&mut self, gc: bool, fold: bool, retained: bool, dynamic: bool) {
        self.required.extend(["mapping", "contributions", "relocations"]);
        for (applies, property) in [
            (gc, "collection"),
            (fold, "folding"),
            (retained, "retained_relocations"),
            (dynamic, "dynamic_linking"),
            (self.planned.is_some_and(|n| n > 1), "predecessors"),
        ] {
            if applies {
                self.required.push(property);
            }
        }
    }

    pub fn previous(&mut self, image: Option<&[u8]>) {
        if self.json
            && let Some(image) = image
        {
            self.previous = inventory::previous(image);
        }
    }

    fn inventory(&mut self, objects: Option<&[&[u8]]>, image: &[u8]) {
        let loads = inventory::loads(image, &self.previous);
        self.observed = json!({"file_bytes":image.len(), "loads":loads.as_ref().ok(),
            "load_accounting_error":loads.err(),
            "selected_inputs":objects.map(|v|inventory::objects(v,&mut self.malformed))});
    }

    pub fn finish(&self, result: Result<Counts, Failure>) -> u8 {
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
                if self.malformed.is_some() && self.stage == self.planned.unwrap_or(1) {
                    "invalid_input"
                } else {
                    "unsupported"
                },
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
                "unwind_records":c.frames,"dynamic_fields":c.dynamic,"retained_relocations":c.retained,
                "folded":c.folded,"symbols":c.symbols,"checked_relocations":c.checked
            })
        });
        let excluded = result.as_ref().ok().map(|c| {
            json!({
                "non_allocated_dwarf":{"sections":c.debug.0,"fields":c.debug.1,"bytes":c.debug.2}
            })
        });
        let complete = result.is_ok();
        let replay: Option<Vec<String>> =
            (!complete).then(|| std::env::args_os().map(|s| s.into_string().ok()).collect()).flatten();
        let record = json!({
            "schema":"bald.validate.v1","target":"x86_64-linux","mode":self.mode,"status":status,
            "exit_code":code,"replay_argv":replay,"first_failure":reason,"summary":result.as_ref().ok().map(Counts::summary),"profile":self.profile,"required":self.required,
            "established":if complete {self.required.as_slice()} else {&[]},
            "planned_links":self.planned,"verified_links":if complete {self.planned} else if self.pins.is_empty(){None}else{Some(self.stage-1)},
            "capture_sha256":self.pins,"failed_capture":(!complete&&!self.pins.is_empty()).then_some(self.stage),
            "counts":counts,"excluded":excluded,"observed":self.observed,"malformed_input":self.malformed,
        });
        println!("{record}");
        code
    }
}
