//! Supply the validation theorem at a conversion's actual input.
//! Only repeated, compiler-certified identity views may be shared. Never
//! merge arbitrary AsRef calls, project a mutable borrow, or modify an
//! unguarded unsafe conversion.
mod method;
mod observe;
mod proof;

use super::{Names, Plan, same, sites};
use crate::checked_edits::Edits;
use anyhow::{Context, Result, ensure};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

const VIEW: &str = "__view";

struct Accessor {
    name: String,
    rust: String,
    insertion: usize,
}

enum Branch {
    Map,
    View,
    Loop(String),
    Cursor,
}

struct Form {
    branch: Branch,
    xs: String,
    prefix: Option<String>,
}

struct Client {
    relative: PathBuf,
    start: usize,
    original: String,
    edited: String,
    prior: observe::Calls,
    validator: usize,
    checked: usize,
    expected: observe::Calls,
    tag: String,
    generic: bool,
    hidden: String,
    form: Form,
}

pub struct Casts {
    getter: Accessor,
    clients: Vec<Client>,
}

fn start(text: &str, body: &str) -> Result<usize> {
    let mut it = text.match_indices(body);
    let (at, _) = it.next().context("byte conversion changed after analysis")?;
    ensure!(it.next().is_none(), "ambiguous byte conversion body");
    Ok(at)
}

impl Casts {
    pub fn select(plan: &Plan, src: &Path, selected: &str, test: &str) -> Result<Option<Self>> {
        let code = fs::read_to_string(&plan.file)?;
        let ast = syn::parse_file(&code)?;
        let Some(access) = observe::getter(&plan.file, &ast, &plan.names) else { return Ok(None) };
        let Some(getter) = access.source(&code, &plan.names)? else { return Ok(None) };
        let routine = sites::find(&ast, &plan.names["validator"]).context("missing checked validator")?;
        let validator = sites::at(&plan.file, &routine.sig.ident);
        let mut clients = vec![];
        let sources = observe::observations(src, selected, &validator, &access)?;
        for (file, source) in sources {
            method::discover(file.strip_prefix(src)?, &fs::read_to_string(&file)?, &source, &plan.names, &mut clients)?;
        }
        if clients.is_empty() {
            return Ok(None);
        }
        let second = observe::observations(src, test, &validator, &access)?;
        let mut tags = BTreeSet::new();
        for c in &clients {
            let other = second.get(&src.join(&c.relative)).context("missing conversion in alternate build")?;
            ensure!(
                other.methods.get(&c.start) == Some(&c.prior) && other.validators.contains(&c.validator),
                "selected conversions differ by configuration for {}",
                c.tag
            );
            ensure!(tags.insert(&c.tag), "ambiguous conversion obligation");
        }
        Ok(Some(Self { getter, clients }))
    }

    pub fn verify(&self, plan: &Plan, copy: &Path, file: &Path, rows: &str) -> Result<()> {
        let ast = syn::parse_file(&fs::read_to_string(file)?)?;
        let access = observe::getter(file, &ast, &plan.names).context("missing projected error accessor")?;
        let routine = sites::find(&ast, &plan.names["validator"]).context("missing projected validation")?;
        let validator = sites::at(file, &routine.sig.ident);
        let sources = observe::observations(copy, rows, &validator, &access)?;
        for c in &self.clients {
            let path = copy.join(&c.relative);
            let text = fs::read_to_string(&path)?;
            let base = start(&text, &c.edited)?;
            let file = sources.get(&path).context("missing projected conversions")?;
            let expected = c.expected.at_offsets(|p| base + p);
            ensure!(
                file.methods.get(&base) == Some(&expected)
                    && file.validators.range(base..base + c.edited.len()).copied().eq([base + c.checked]),
                "changed validator, view, getter or conversion for {}",
                c.tag
            );
        }
        Ok(())
    }

    pub fn edits(&self, src: &Path, plan: &Plan, edits: &mut Edits) -> Result<()> {
        let orig = &self.getter.rust;
        let at = start(&fs::read_to_string(&plan.file)?, orig)?;
        edits.push(
            src,
            &plan.file,
            at..at + orig.len(),
            "\n".repeat(orig.matches('\n').count()),
            &self.getter.name,
            "valid prefix accessor",
        )?;
        for c in &self.clients {
            let path = src.join(&c.relative);
            let at = start(&fs::read_to_string(&path)?, &c.original)?;
            if c.edited != c.original {
                edits.push(
                    src,
                    &path,
                    at..at + c.original.len(),
                    c.edited.clone(),
                    &c.tag,
                    "reuse sealed byte view",
                )?;
            }
        }
        Ok(())
    }

    pub fn emit(&self, out: &mut String, names: &Names, contracts: bool) {
        let mut method = self.getter.rust.clone();
        if contracts {
            method.insert_str(self.getter.insertion, &format!("ensures {{ result ≡ self.now.{} }} ", names["valid"]));
        }
        out.push_str(&format!("impl {} {{\n{method}\n}}\n", names["error"]));
    }

    pub fn has_view(&self, file: &Path, tag: &str, text: &str) -> bool {
        self.clients.iter().any(|c| {
            c.relative == file
                && !c.generic
                && c.tag == tag
                && c.edited == text
                && matches!(c.form.branch, Branch::View)
        })
    }

    pub fn summary(&self) -> Vec<&str> {
        self.clients.iter().map(|c| c.tag.as_str()).collect()
    }
}
