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
    length: Option<Accessor>,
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
        let routine = sites::find(&ast, &plan.names["validator"]).context("missing checked validator")?;
        let validator = sites::at(&plan.file, &routine.sig.ident);
        let certified = |role: &str, kind: &str| {
            observe::getter(&plan.file, &ast, &plan.names, role)
                .filter(|m| [selected, test].iter().all(|rows| m.matches(rows, &validator, kind)))
        };
        let Some(access) = certified("valid", "position") else { return Ok(None) };
        let Some(getter) = access.source(&code, &plan.names["valid"], "usize")? else { return Ok(None) };
        let length = match certified("invalid", "length") {
            Some(m) => m.source(&code, &plan.names["invalid"], "Option<usize>")?,
            None => None,
        };
        let mut clients = vec![];
        let sources = observe::observations(src, selected, &validator, &access)?;
        for (file, source) in sources {
            method::discover(file.strip_prefix(src)?, &fs::read_to_string(&file)?, &source, &plan.names, &mut clients)?;
        }
        // The pair of error projections is useful on its own. A caller
        // need not convert the validated prefix to a string.
        if clients.is_empty() && length.is_none() {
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
        Ok(Some(Self { getter, length, clients }))
    }

    pub fn verify(&self, plan: &Plan, copy: &Path, file: &Path, rows: &str) -> Result<()> {
        let ast = syn::parse_file(&fs::read_to_string(file)?)?;
        let routine = sites::find(&ast, &plan.names["validator"]).context("missing projected validation")?;
        let validator = sites::at(file, &routine.sig.ident);
        let checked = |role, kind, name: &str| {
            observe::getter(file, &ast, &plan.names, role)
                .filter(|m| m.method.sig.ident == name && m.matches(rows, &validator, kind))
                .context("changed projected error accessor")
        };
        let access = checked("valid", "position", &self.getter.name)?;
        if let Some(m) = &self.length {
            checked("invalid", "length", &m.name)?;
        }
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
        for accessor in self.accessors() {
            let orig = &accessor.rust;
            let at = start(&fs::read_to_string(&plan.file)?, orig)?;
            edits.push(
                src,
                &plan.file,
                at..at + orig.len(),
                "\n".repeat(orig.matches('\n').count()),
                &accessor.name,
                "validation error accessor",
            )?;
        }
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

    fn accessors(&self) -> impl Iterator<Item = &Accessor> {
        std::iter::once(&self.getter).chain(&self.length)
    }

    pub fn emit(&self, out: &mut String, names: &Names, contracts: bool) {
        out.push_str(&format!("impl {} {{\n", names["error"]));
        for (m, role) in self.accessors().zip(["valid", "invalid"]) {
            let mut method = m.rust.clone();
            if contracts {
                method.insert_str(m.insertion, &format!("ensures {{ result ≡ self.now.{} }} ", names[role]));
            }
            out.push_str(&method);
            out.push('\n');
        }
        out.push_str("}\n");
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

    pub fn has_map(&self, file: &Path, tag: &str, text: &str, projection: &str) -> bool {
        self.clients.iter().any(|c| {
            c.relative == file
                && !c.generic
                && c.tag == tag
                && c.edited == text
                && c.form.xs == format!("k.{projection}-{VIEW}.result")
                && matches!(c.form.branch, Branch::Map)
        })
    }

    pub fn summary(&self) -> Vec<&str> {
        self.clients.iter().map(|c| c.tag.as_str()).collect()
    }
}
