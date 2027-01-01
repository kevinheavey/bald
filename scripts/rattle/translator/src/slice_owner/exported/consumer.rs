//! Recover the nominal view at use sites. All decisions to treat a type,
//! receiver, or index as a byte view come from the original rustc session.
use super::{Changes, coords, macros, part, vector::Queries};
use crate::{reports::digest_bytes, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{Expr, Type, visit::Visit};

mod byte_calls;
mod layout;
mod text;

type Span = (usize, usize);

#[derive(Default)]
pub(super) struct Plan {
    configurations: usize,
    layouts: BTreeMap<PathBuf, layout::Sites>,
    files: BTreeMap<PathBuf, File>,
    macros: BTreeMap<PathBuf, macros::Sites>,
    shared_inputs: BTreeMap<String, usize>,
    observing: BTreeMap<(String, String), bool>,
    input_receivers: BTreeMap<(String, String), Option<String>>,
    empty_slices: BTreeMap<(String, String), String>,
    debug_results: BTreeMap<(String, String), String>,
}

#[derive(Default)]
struct File {
    text_receivers: BTreeMap<Span, text::Receiver>,
    types: BTreeSet<Span>,
    input_types: BTreeSet<Span>,
    wrappers: BTreeMap<Span, String>,
    bindings: BTreeSet<Span>,
    dereferences: BTreeSet<Span>,
    method_receivers: BTreeSet<Span>,
    queries: BTreeMap<Span, bool>,
    borrows: BTreeMap<Span, (String, bool)>,
    borrow_traits: BTreeMap<Span, String>,
    borrow_items: BTreeMap<Span, String>,
    accesses: BTreeMap<Span, (String, String)>,
    arguments: BTreeMap<Span, String>,
    indexing: BTreeMap<Span, String>,
    explicit: BTreeMap<Span, (String, bool)>,
    projections: BTreeMap<Span, String>,
    observations: BTreeMap<Span, String>,
    cow: BTreeMap<Span, String>,
}

fn record<K: Ord, T: Eq>(sites: &mut BTreeMap<K, T>, pos: K, v: T) -> Result<()> {
    if let Some(old) = sites.get(&pos) {
        ensure!(*old == v, "byte view resolution differs across configurations");
    } else {
        sites.insert(pos, v);
    }
    Ok(())
}

impl Plan {
    pub(super) fn with_inputs(shared_inputs: BTreeMap<String, usize>) -> Self {
        Self { shared_inputs, ..Self::default() }
    }
    pub(super) fn add(&mut self, src: &Path, rows: &str, provider: &str, keys: &Queries) -> Result<()> {
        self.configurations += 1;
        let mut complete = false;
        for row in rows.lines() {
            ensure!(!complete, "ambiguous byte consumer records");
            if row == "complete" {
                complete = true;
                continue;
            }
            let fields = row.split('\t').collect::<Vec<_>>();
            let [kind, path, lo, hi, extra @ ..] = fields.as_slice() else { bail!("invalid byte consumer record") };
            // Index providers can occur without a nominal byte string.
            // Only type arguments and reborrows of their resolved keys
            // are relevant there. Keep macro expansion checks in force.
            if provider.is_empty() && !matches!(*kind, "input_type" | "input_loan" | "macro_kind" | "macro_text") {
                continue;
            }
            if *kind == "text_receiver" {
                if let Some((method, extension)) = &keys.text_receiver
                    && method == path
                {
                    ensure!(provider.split("::").next() == path.split("::").next(), "wrong byte conversion provider");
                    self.text_call(src, method, extension, [lo, hi], extra)?;
                }
                continue;
            }
            if *kind == "byte_layout" {
                if keys.owner_comparisons.iter().any(|e| e.split('|').next() == Some(*path)) {
                    let (file, a) = at(src, lo)?;
                    let (other, b) = at(src, hi)?;
                    ensure!(file == other && a < b, "bad byte record locations");
                    let (site, facts) = extra.split_last().context("missing byte record size query")?;
                    let (guard_file, guard) = at(src, site)?;
                    if file == guard_file {
                        self.layouts.entry(file).or_default().add((a, b), path, guard, facts)?;
                    }
                }
                continue;
            }
            if *kind == "debug_result" {
                let [unicode] = extra else { bail!("missing debug result version") };
                record(&mut self.debug_results, ((*lo).into(), (*hi).into()), path.to_string())?;
                // Only the selected provider's byte-slice trait may
                // authorize a formatter at this argument.
                if *path == "-" || path.split("::").next() != provider.split("::").next() {
                    continue;
                }
                ensure!(*unicode == super::escapes::version(), "different debug result Unicode version");
            }
            if *kind == "empty_slice" {
                ensure!(
                    extra.is_empty()
                        && matches!(
                            *path,
                            "-" | "array_literal" | "array_literal_slice" | "byte_literal" | "byte_literal_slice"
                        ),
                    "invalid empty byte slice"
                );
                record(&mut self.empty_slices, ((*lo).into(), (*hi).into()), path.to_string())?;
                continue;
            }
            if *kind == "text_cmp" {
                let selected = *path == provider || keys.owner_comparisons.contains(*path);
                record(&mut self.observing, ((*lo).into(), (*hi).into()), selected)?;
                if !selected {
                    continue;
                }
            }
            // A different import in a test build can change the callee
            // without changing the span or the argument adjustments.
            // Ordinary calls supply vetoes only. Never use their paths
            // to read files or authorize changes.
            if matches!(*kind, "observe" | "ordinary_call" | "cow_item" | "byte_call") {
                ensure!(*kind != "ordinary_call" || (*path == "-" && extra.is_empty()), "invalid byte call guard");
                if *kind == "cow_item" {
                    ensure!((*path == "-") == (extra == ["ordinary"]), "invalid byte Cow guard");
                }
                let selected = *kind == "byte_call" || (*kind != "ordinary_call" && *path == provider);
                record(&mut self.observing, ((*lo).into(), (*hi).into()), selected)?;
                if !selected {
                    continue;
                }
            }
            if matches!(*kind, "macro_kind" | "macro_text") {
                macros::observe(&mut self.macros, kind, path, lo, hi, extra)?;
                continue;
            } else if *kind == "vector_cmp" {
                if !keys.owner_comparisons.contains(*path) {
                    continue;
                }
            } else if *kind == "input_self" {
                // Stock Rattle cannot infer a bare slice as a type
                // parameter. rustc proved Self = [u8] for this trait
                // path, independently of any ?Sized method inputs.
                let selected = path
                    .split_once("::")
                    .is_some_and(|(krate, _)| provider.split_once("::").is_some_and(|(owner, _)| owner == krate));
                record(&mut self.input_receivers, ((*lo).into(), (*hi).into()), selected.then(|| (*path).to_owned()))?;
                if !selected {
                    continue;
                }
            } else if matches!(*kind, "input_type" | "input_loan") {
                let Some(&index) = self.shared_inputs.get(*path) else { continue };
                if *kind == "input_loan" {
                    let [position] = extra else { bail!("missing byte input position") };
                    if position.parse::<usize>()? != index {
                        continue;
                    }
                }
            } else if !matches!(*kind, "text_cmp" | "byte_call" | "debug_result") && *path != provider {
                continue;
            }
            let (file, start) = at(src, lo)?;
            let (other, end) = at(src, hi)?;
            ensure!(file == other && start < end, "invalid byte consumer extent");
            let f = self.files.entry(file).or_default();
            let span = (start, end);
            match (*kind, extra) {
                ("debug_result", [_]) => record(&mut f.projections, span, "debug_result".into())?,
                ("text_cmp", []) => record(&mut f.projections, span, "text_loan".into())?,
                ("byte_call", []) => {
                    ensure!(
                        matches!(*path, "byte_input" | "os_bytes" | "byte_subslice" | "byte_subslice_mut"),
                        "unknown byte call"
                    );
                    record(&mut f.projections, span, path.to_string())?;
                }
                ("input_self", []) => record(&mut f.projections, span, "input_self".into())?,
                ("input_type", []) => {
                    f.input_types.insert(span);
                }
                ("input_loan", [_]) => record(&mut f.projections, span, "input_loan".to_owned())?,
                ("nominal", []) => {
                    f.types.insert(span);
                }
                ("mutable", []) => {
                    f.bindings.insert(span);
                }
                ("deref", []) => {
                    f.dereferences.insert(span);
                }
                ("method_receiver", []) => {
                    f.method_receivers.insert(span);
                }
                ("lookup", [target, key]) => {
                    let (container, method) = target.rsplit_once("::").context("invalid byte query")?;
                    let (ordered, map) = match container {
                        "std::collections::hash::map::HashMap" => (false, true),
                        "std::collections::hash::set::HashSet" => (false, false),
                        "alloc::collections::btree::map::BTreeMap" => (true, true),
                        "alloc::collections::btree::set::BTreeSet" => (true, false),
                        _ => bail!("unsupported byte query collection"),
                    };
                    let owner = if ordered { &keys.ordered_key } else { &keys.query_key };
                    let operation = match method {
                        "get" | "remove" => true,
                        "contains_key" | "get_mut" | "get_key_value" | "remove_entry" | "index" => map,
                        "contains" | "take" => !map,
                        "split_off" => ordered,
                        _ => false,
                    };
                    // A shared key can be borrowed directly. Other keys
                    // need proof that a byte slice gives the same query.
                    let shared = *key == "shared";
                    let boxed = keys.boxed_bytes && *key == "alloc::boxed::Box";
                    ensure!(
                        operation && (shared || owner.as_ref().is_some_and(|k| *key == k || boxed)),
                        "unverified byte collection lookup"
                    );
                    record(&mut f.queries, span, shared)?;
                    if !shared {
                        f.dereferences.insert(span);
                    }
                }
                ("cow_item", [role @ ("borrowed" | "owned" | "default" | "from")]) => {
                    record(&mut f.cow, span, role.to_string())?
                }
                ("index", [callee]) => record(&mut f.indexing, span, callee.to_string())?,
                ("index_call", [mode, scalar]) => record(&mut f.explicit, span, (mode.to_string(), scalar.parse()?))?,
                ("project", [kind]) => record(&mut f.projections, span, kind.to_string())?,
                ("observe", [target]) => record(&mut f.observations, span, target.to_string())?,
                ("vector_cmp", [role @ ("compared_borrow" | "compared_receiver" | "compared_place")]) => {
                    record(&mut f.projections, span, role.to_string())?
                }
                ("wrapper", ["owned" | "cow"]) => record(&mut f.wrappers, span, extra[0].to_string())?,
                ("wrapper", _) => bail!("unsupported byte wrapper"),
                ("access", [mode, op]) => record(&mut f.accesses, span, (mode.to_string(), op.to_string()))?,
                ("borrow", [callee, reference]) => {
                    record(&mut f.borrows, span, (callee.to_string(), reference.parse()?))?
                }
                ("borrow_fn", [callee]) => record(&mut f.borrow_items, span, callee.to_string())?,
                ("borrow_trait", [tr]) => {
                    let role = match *tr {
                        "core::convert::AsRef" => "AsRef",
                        "core::convert::AsMut" => "AsMut",
                        "core::borrow::Borrow" => "Borrow",
                        "core::borrow::BorrowMut" => "BorrowMut",
                        _ => bail!("unverified byte borrow trait"),
                    };
                    record(&mut f.borrow_traits, span, role.into())?;
                }
                ("argument", [callee, _]) => record(&mut f.arguments, span, callee.to_string())?,
                _ => bail!("unknown byte consumer operation"),
            }
        }
        ensure!(complete, "incomplete byte consumer");
        Ok(())
    }

    pub(super) fn imports(
        &self,
        provider: &str,
        alias: Option<&str>,
        tests: bool,
        lint: impl Fn(bool) -> Result<Vec<Value>>,
    ) -> Result<super::imports::Inventory> {
        let sources = self.files.iter().filter(|(_, f)| !f.types.is_empty()).map(|(p, _)| p);
        super::imports::Inventory::capture(sources, provider, alias, tests, lint)
    }

    pub(super) fn rewrite(mut self, src: &Path, provider: &str, alias: Option<&str>) -> Result<Vec<Value>> {
        let name = provider.rsplit("::").next().context("missing slice name")?;
        let mut edits = Vec::new();
        // An empty literal by itself must never select a new client file.
        for ((lo, hi), kind) in self.empty_slices {
            if kind == "-" {
                continue;
            }
            let (path, _) = lo.rsplit_once(':').context("missing empty byte slice location")?;
            let Some(sites) = self.files.get_mut(Path::new(path)) else { continue };
            let (file, start) = at(src, &lo)?;
            let (other, end) = at(src, &hi)?;
            ensure!(file == other && start < end, "invalid empty byte slice span");
            record(&mut sites.projections, (start, end), kind)?;
        }
        for path in self.layouts.keys() {
            self.files.entry(path.clone()).or_default();
        }
        for (file, sites) in self.files {
            let calls = sites.text_receivers.len();
            ensure!(
                sites.text_receivers.values().all(|v| v.configurations == self.configurations),
                "borrowed text receiver changed across configurations"
            );
            let text = fs::read_to_string(&file)?;
            let suffix = alias.map(|dep| format!("::{dep}::"));
            let mut visitor = Consumer {
                file: sites,
                macros: self.macros.get(&file),
                text: &text,
                prefix: suffix.as_deref().unwrap_or(""),
                named: Cell::new(false),
                name,
                changes: Changes::default(),
            };
            let tree = syn::parse_file(&text)?;
            visitor.visit_file(&tree);
            let layouts = self.layouts.remove(&file).unwrap_or_default().apply(&tree, &text, &mut visitor.changes)?;
            let new = visitor.finish(&tree)?;
            if text == new {
                continue;
            }
            syn::parse_file(&new)?;
            fs::write(&file, &new)?;
            let mut edit = json!({"file":file.strip_prefix(src)?,"before":digest_bytes(text.as_bytes()),"after":digest_bytes(new.as_bytes())});
            if !layouts.is_empty() {
                edit["byte_records"] = Value::Array(layouts);
            }
            if calls > 0 {
                edit["borrowed_text_calls"] = json!(calls);
            }
            edits.push(edit);
        }
        Ok(edits)
    }
}

struct Consumer<'a> {
    file: File,
    macros: Option<&'a macros::Sites>,
    text: &'a str,
    prefix: &'a str,
    named: Cell<bool>,
    name: &'a str,
    changes: Changes,
}

enum RangeCall {
    Shared,
    Bytes,
    Cow,
    CowBytes,
    Freeze,
    Transfer,
    Reborrow,
    ReborrowMut,
}

impl Consumer<'_> {
    fn carrier(&self, mode: &str) -> String {
        self.named.set(true);
        super::carrier(self.prefix, mode, self.name)
    }

    fn trait_target(&mut self, segment: &syn::PathSegment) -> bool {
        let syn::PathArguments::AngleBracketed(args) = &segment.arguments else { return false };
        let Some(syn::GenericArgument::Type(t)) = args.args.first() else { return false };
        args.args.len() == 1 && self.file.types.remove(&coords(t))
    }

    fn borrow_method(&self, callee: &str) -> Result<String> {
        let (role, method) = match callee {
            "core::convert::AsRef::as_ref" => ("AsRef", "as_ref"),
            "core::convert::AsMut::as_mut" => ("AsMut", "as_mut"),
            "core::borrow::Borrow::borrow" => ("Borrow", "borrow"),
            "core::borrow::BorrowMut::borrow_mut" => ("BorrowMut", "borrow_mut"),
            _ => bail!("unverified byte borrow method"),
        };
        Ok(format!("{}::{method}", self.carrier(role)))
    }

    fn borrow_trait(&mut self, path: &syn::Path) {
        let pos = coords(path);
        if self.file.borrow_traits.contains_key(&pos)
            && path.segments.last().is_some_and(|last| self.trait_target(last))
        {
            let role = self.file.borrow_traits.remove(&pos).unwrap();
            self.changes.set(path, self.carrier(&role));
        }
    }

    // Delete the resolved trait call, retaining its input and any edits
    // inside it. For a transfer, the projection must take the carrier
    // by value to inherit its lifetime. A local loan must not move it.
    fn access(&mut self, e: &Expr, mode: &str, op: &str) -> Option<()> {
        let pos = coords(e);
        let loan = match mode {
            "shared" | "transfer" => "",
            "freeze" => ".__bald_freeze()",
            "unique_loan" => ".__bald_unique()",
            "shared_loan" => ".__bald_shared()",
            _ => return None,
        };
        let target = match op {
            "identity" => String::new(),
            "as_ref" | "borrow" | "deref" | "as_mut" | "borrow_mut" | "into_bytes" => format!(".__bald_{op}()"),
            _ => return None,
        };
        let arg = match e {
            Expr::Call(c) if c.args.len() == 1 => {
                let Expr::Path(p) = &*c.func else { return None };
                if let Some(q) = &p.qself {
                    self.file.types.remove(&coords(&*q.ty));
                }
                if let Some(segment) = p.path.segments.iter().rev().nth(1) {
                    self.trait_target(segment);
                }
                &c.args[0]
            }
            Expr::MethodCall(m) if m.args.is_empty() && m.turbofish.is_none() => &*m.receiver,
            _ => return None,
        };
        let plain = matches!(arg, Expr::Path(_));
        let (left, right) = if plain { ("", "") } else { ("(", ")") };
        let (start, end) = coords(arg);
        self.changes.0.push((pos.0..start, left.into()));
        self.changes.0.push((end..pos.1, format!("{right}{loan}{target}")));
        self.file.accesses.remove(&pos);
        self.visit_expr(arg);
        Some(())
    }

    // Deref on each carrier projects the exact field. It was checked
    // against the original transparent wrapper in the provider pass.
    fn observe(&mut self, e: &Expr, target: &str) -> Option<()> {
        let Expr::Call(c) = e else { return None };
        let Expr::Path(p) = &*c.func else { return None };
        if p.qself.is_some() || !p.attrs.is_empty() || !c.attrs.is_empty() {
            return None;
        }
        let (open, between, close) = match target {
            "core::mem::size_of_val" => ("(&*(", None, ")).len()"),
            // A one-byte alignment is independent of the length. Keep
            // evaluating the argument, including all its side effects.
            "core::mem::align_of_val" => ("(&*(", None, "), ::core::mem::align_of::<u8>()).1"),
            "core::ptr::addr_eq" => ("::core::ptr::addr_eq((&*(", Some(")).as_ptr(), (&*("), ")).as_ptr())"),
            // A wide pointer compares its length too. Evaluate each
            // operand once and retain only its pointer and metadata
            // while evaluating the next one. The match scrutinees keep
            // the temporaries of the enclosing statement alive.
            "core::ptr::eq" if !self.text.contains("__bald_bytes") => (
                "::core::cmp::PartialEq::eq(&match &*(",
                Some(") { __bald_bytes => (__bald_bytes.as_ptr(), __bald_bytes.len()) }, &match &*("),
                ") { __bald_bytes => (__bald_bytes.as_ptr(), __bald_bytes.len()) })",
            ),
            _ => return None,
        };
        if c.args.len() != 1 + usize::from(between.is_some()) {
            return None;
        }
        if let syn::PathArguments::AngleBracketed(args) = &p.path.segments.last()?.arguments {
            for arg in &args.args {
                let syn::GenericArgument::Type(t) = arg else { return None };
                if !matches!(t, Type::Infer(_)) && !self.file.types.remove(&coords(t)) {
                    return None;
                }
            }
        }
        let pos = coords(e);
        self.changes.0.push((pos.0..coords(&c.args[0]).0, open.into()));
        if let Some(separator) = between {
            self.changes.0.push((coords(&c.args[0]).1..coords(&c.args[1]).0, separator.into()));
        }
        self.changes.0.push((coords(c.args.last()?).1..pos.1, close.into()));
        self.file.observations.remove(&pos);
        for arg in &c.args {
            self.visit_expr(arg);
        }
        Some(())
    }

    // Only replace the callee and delimiters. Evaluate the receiver and
    // index expressions once, in their original order, including nested
    // edits. UFCS and method syntax have the same resolved standard trait.
    fn explicit_index(&mut self, e: &Expr, mode: &str, scalar: bool) -> Option<()> {
        let pos = coords(e);
        let (unique, open, close) = match mode {
            "shared" => (false, "", ""),
            "transfer" => (true, "", ""),
            "freeze" => (false, "(", ").__bald_freeze()"),
            "shared_loan" => (false, "(", ").__bald_shared()"),
            "unique_loan" => (true, "(", ").__bald_unique()"),
            _ => return None,
        };
        let (kind, method) = match (unique, scalar) {
            (false, false) => ("Slice", "index"),
            (true, false) => ("SliceMut", "index_mut"),
            (false, true) => ("Shared", "__bald_element"),
            (true, true) => ("Unique", "__bald_element_mut"),
        };
        let target = format!("{}::{method}", self.carrier(kind));
        let (receiver, index) = match e {
            Expr::Call(c) if c.args.len() == 2 => {
                let Expr::Path(p) = &*c.func else { return None };
                if let Some(q) = &p.qself {
                    self.file.types.remove(&coords(&*q.ty));
                }
                self.changes.set(&*c.func, target);
                let (lo, hi) = coords(&c.args[0]);
                self.changes.0.push((lo..lo, open.into()));
                self.changes.0.push((hi..hi, close.into()));
                (&c.args[0], &c.args[1])
            }
            Expr::MethodCall(m) if m.args.len() == 1 && m.turbofish.is_none() => {
                let (lo, hi) = coords(&*m.receiver);
                self.changes.0.push((pos.0..lo, format!("{target}({open}")));
                self.changes.0.push((hi..m.paren_token.span.open().byte_range().end, format!("{close}, ")));
                (&*m.receiver, &m.args[0])
            }
            Expr::Reference(r) if scalar && r.mutability.is_some() == unique => {
                let Expr::Index(i) = &*r.expr else { return None };
                self.changes.0.push((pos.0..coords(&*i.expr).0, format!("{target}({open}")));
                self.changes.0.push((i.bracket_token.span.open().byte_range(), format!("{close}, ")));
                self.changes.0.push((i.bracket_token.span.close().byte_range(), ")".into()));
                (&*i.expr, &*i.index)
            }
            _ => return None,
        };
        let method = self.file.method_receivers.remove(&pos);
        if self.file.dereferences.remove(&pos) || method {
            self.changes.0.push((pos.1..pos.1, ".__bald_as_ref()".into()));
        }
        self.file.explicit.remove(&pos);
        self.visit_expr(receiver);
        self.visit_expr(index);
        Some(())
    }

    // Keep the two operand subtrees in place. An index expression can
    // itself contain a translated length query or another projection.
    fn range(&mut self, start: usize, i: &syn::ExprIndex, call: RangeCall) {
        self.file.indexing.remove(&coords(i));
        let (mode, loan, middle, after) = match call {
            RangeCall::Shared => ("Slice", "", ", ", ")"),
            RangeCall::Bytes => ("Slice", "", ", ", ").__bald_as_ref()"),
            RangeCall::Cow => ("Slice", "(", ").__bald_shared(), ", ")"),
            RangeCall::CowBytes => ("Slice", "(", ").__bald_shared(), ", ").__bald_as_ref()"),
            RangeCall::Freeze => ("Slice", "(", ").__bald_freeze(), ", ")"),
            RangeCall::Transfer => ("SliceMut", "", ", ", ")"),
            RangeCall::Reborrow => ("Index", "&(", "), ", ")"),
            RangeCall::ReborrowMut => ("IndexMut", "&mut (", "), ", ")"),
        };
        let method = if mode.ends_with("Mut") { "index_mut" } else { "index" };
        let before = format!("{}::{method}({loan}", self.carrier(mode));
        self.changes.0.push((start..coords(&*i.expr).0, before));
        self.changes.0.push((i.bracket_token.span.open().byte_range(), middle.into()));
        self.changes.0.push((i.bracket_token.span.close().byte_range(), after.into()));
        self.visit_expr(&i.expr);
        self.visit_expr(&i.index);
    }

    // A constructor path can occur inside a macro argument as well as
    // ordinary syntax. Keep any explicit Cow lifetime and check both the
    // nominal argument and the receiver before consuming their edits.
    fn cow_item(&mut self, (lo, hi): Span, role: &str) -> Result<()> {
        let original = self.text.get(lo..hi).context("invalid byte Cow constructor")?;
        let expr = syn::parse_str::<syn::ExprPath>(original)?;
        if expr.qself.is_some() {
            // The ordinary type visitor handles <Cow<'a, T> as From<U>>.
            ensure!(matches!(role, "from" | "default"), "qualified byte Cow variant");
            return Ok(());
        }
        let mut lifetime = "'_";
        for (i, segment) in expr.path.segments.iter().rev().enumerate() {
            let arguments = match &segment.arguments {
                syn::PathArguments::None => continue,
                syn::PathArguments::AngleBracketed(a) if i == 1 => &a.args,
                _ => bail!("indirect byte Cow constructor"),
            };
            if let Some(syn::GenericArgument::Lifetime(l)) = arguments.first() {
                lifetime = part(original, l);
                ensure!(arguments.len() == 2, "unsupported byte Cow arguments");
            } else {
                ensure!(arguments.len() == 1, "unsupported byte Cow arguments");
            }
            let Some(syn::GenericArgument::Type(t)) = arguments.last() else { bail!("expected byte Cow target") };
            let (start, end) = coords(t);
            ensure!(self.file.types.remove(&(lo + start, lo + end)), "unresolved byte Cow argument");
            // For a variant the enum is a segment of the resolved path.
            // Only type-relative associated functions have a separate
            // HIR type node for this receiver.
            if matches!(role, "from" | "default") {
                let span = (lo, lo + coords(segment).1);
                ensure!(self.file.wrappers.remove(&span).as_deref() == Some("cow"), "unresolved byte Cow receiver");
            }
        }
        let ty = format!("{}<{lifetime}>", self.carrier("Cow"));
        let target = match role {
            "default" => format!("<{ty} as ::core::default::Default>::default"),
            "from" => format!("<{ty} as ::core::convert::From<_>>::from"),
            "owned" | "borrowed" => format!("<{ty}>::__bald_{role}"),
            _ => bail!("unverified byte Cow operation"),
        };
        self.changes.0.push((lo..hi, target));
        Ok(())
    }

    fn finish(mut self, tree: &syn::File) -> Result<String> {
        for (span, role) in std::mem::take(&mut self.file.cow) {
            self.cow_item(span, &role)?;
        }
        ensure!(self.file.accesses.is_empty(), "unsupported byte reference projection");
        ensure!(self.file.observations.is_empty(), "unsupported byte view observation");
        ensure!(self.file.borrow_traits.is_empty(), "unsupported byte borrow trait use");
        ensure!(self.file.borrow_items.is_empty(), "unsupported byte borrow function item");
        ensure!(self.file.explicit.is_empty(), "unsupported explicit byte subscript");
        ensure!(self.file.text_receivers.is_empty(), "unhandled borrowed conversion");
        ensure!(self.file.input_types.is_empty(), "unhandled byte input type");
        ensure!(self.file.types.is_empty(), "unsupported explicit unsized byte type");
        ensure!(self.file.wrappers.is_empty(), "unhandled byte wrapper");
        ensure!(self.file.bindings.is_empty(), "unsupported mutable byte binding");
        ensure!(self.file.indexing.is_empty(), "unsupported borrowed byte range");
        for (&(lo, hi), kind) in &self.file.projections {
            let value = match kind.as_str() {
                "debug_result" => {
                    ensure!(
                        self.macros.is_some_and(|sites| sites.contains_argument((lo, hi))),
                        "unverified byte result formatter"
                    );
                    super::result_text::project(self.text, lo, hi, &mut self.changes)?;
                    continue;
                }
                "byte_literal" | "array_literal" | "byte_literal_slice" | "array_literal_slice" => {
                    byte_calls::empty(self.text.get(lo..hi).context("invalid literal span")?, kind)?
                }
                "byte_input" | "os_bytes" | "byte_subslice" | "byte_subslice_mut" | "input_self" => {
                    byte_calls::project(self.text, lo, hi, kind, &mut self.changes)?;
                    continue;
                }
                "array_comparison" => {
                    let parsed = syn::parse_str::<Expr>(&self.text[lo..hi])?;
                    let mut expr = &parsed;
                    while let Expr::Paren(p) = expr {
                        expr = &p.expr;
                    }
                    let Expr::Binary(b) = expr else { bail!("indirect byte array comparison") };
                    let call = match b.op {
                        syn::BinOp::Eq(_) => "PartialEq::eq",
                        syn::BinOp::Ne(_) => "PartialEq::ne",
                        syn::BinOp::Lt(_) => "PartialOrd::lt",
                        syn::BinOp::Le(_) => "PartialOrd::le",
                        syn::BinOp::Gt(_) => "PartialOrd::gt",
                        syn::BinOp::Ge(_) => "PartialOrd::ge",
                        _ => bail!("non-comparison byte operator"),
                    };
                    // Insert around both expressions so nested edits keep
                    // their spans. Evaluation order and call count stay fixed.
                    let start = lo + coords(&*b.left).0;
                    let end = lo + coords(&*b.right).1;
                    let (a, z) = coords(&b.op);
                    self.changes.0.push((start..start, format!("::core::cmp::{call}(&(")));
                    self.changes.0.push((lo + a..lo + z, "), &(".into()));
                    self.changes.0.push((end..end, "))".into()));
                    continue;
                }
                "text_loan" => {
                    let input = &self.text[lo..hi];
                    let Expr::MethodCall(call) = syn::parse_str::<Expr>(input)? else {
                        bail!("indirect mutable text comparison")
                    };
                    ensure!(
                        call.method == "as_mut_str" && call.args.is_empty() && call.turbofish.is_none(),
                        "unrecognized mutable text comparison"
                    );
                    let value = part(input, &*call.receiver);
                    format!("{}::__bald_str(&mut ({value}))", self.carrier("Text"))
                }
                "input_loan" => {
                    self.changes.0.push((lo..lo, "&*(".into()));
                    self.changes.0.push((hi..hi, ")".into()));
                    continue;
                }
                "into_shared" | "into_shared_bytes" | "into_unique_bytes" => {
                    let suffix = match kind.as_str() {
                        "into_shared" => ").__bald_freeze()",
                        "into_shared_bytes" => ").__bald_freeze().__bald_as_ref()",
                        _ => ").__bald_into_bytes()",
                    };
                    self.changes.0.push((lo..lo, "(".into()));
                    self.changes.0.push((hi..hi, suffix.into()));
                    continue;
                }
                "copy_inner" | "copy_arm" | "copy_bytes" => {
                    let (open, close) = match kind.as_str() {
                        "copy_arm" => ("*(", ")"),
                        "copy_bytes" => ("(*(", ")).__bald_as_ref()"),
                        _ => ("(*(", "))"),
                    };
                    self.changes.0.push((lo..lo, open.into()));
                    self.changes.0.push((hi..hi, close.into()));
                    continue;
                }
                "compared_borrow" | "compared_receiver" | "compared_place" => {
                    let (open, close) = match kind.as_str() {
                        "compared_receiver" => ("(&(", "))"),
                        "compared_place" => ("(&&(", "))"),
                        _ => ("&(", ")"),
                    };
                    self.changes.0.push((lo..lo, open.into()));
                    self.changes.0.push((hi..hi, close.into()));
                    continue;
                }
                "view_place" | "loan_place" => {
                    let parsed = syn::parse_str::<Expr>(&self.text[lo..hi])?;
                    let mut expr = &parsed;
                    while let Expr::Paren(p) = expr {
                        expr = &p.expr;
                    }
                    let Expr::Unary(d) = expr else { bail!("indirect byte view place") };
                    ensure!(matches!(d.op, syn::UnOp::Deref(_)), "invalid byte view place");
                    // Only replace the dereference. Nested projections
                    // must still operate on the original operand once.
                    let (start, end) = coords(&d.op);
                    let suffix = if kind == "loan_place" { ").__bald_shared()" } else { ")" };
                    let at = lo + coords(&*d.expr).1;
                    self.changes.0.push((lo + start..lo + end, "(".into()));
                    self.changes.0.push((at..at, suffix.into()));
                    continue;
                }
                "unique" | "shared" | "cow_test" => {
                    let kind = if kind == "cow_test" { "cow_ref" } else { kind };
                    self.changes.0.push((lo..lo, "(".into()));
                    self.changes.0.push((hi..hi, format!(").__bald_{kind}()")));
                    continue;
                }
                "freeze" | "reborrow_shared" | "reborrow_unique" | "identity" => {
                    let Expr::Reference(r) = syn::parse_str::<Expr>(&self.text[lo..hi])? else {
                        bail!("indirect byte freeze")
                    };
                    let Expr::Unary(d) = *r.expr else { bail!("indirect byte dereference") };
                    ensure!(matches!(d.op, syn::UnOp::Deref(_)), "invalid byte dereference");
                    let operand = part(&self.text[lo..hi], &d.expr);
                    let method = kind.strip_prefix("reborrow_").unwrap_or(kind);
                    if method == "identity" {
                        format!("({operand})")
                    } else {
                        ensure!((method == "unique") == r.mutability.is_some(), "invalid byte reborrow");
                        format!("({operand}).__bald_{method}()")
                    }
                }
                "to_owned" | "clone_into" => format!("{}::{kind}", self.carrier("Shared")),
                _ => bail!("unsupported byte projection {kind}"),
            };
            self.changes.0.push((lo..hi, value));
        }
        self.file.dereferences.append(&mut self.file.method_receivers);
        for &(lo, hi) in &self.file.dereferences {
            self.changes.0.push((lo..lo, "(".into()));
            self.changes.0.push((hi..hi, ").__bald_as_ref()".into()));
        }
        for (&(lo, hi), (callee, reference)) in &self.file.borrows {
            let target = self.borrow_method(callee)?;
            let method = callee.rsplit("::").next().unwrap();
            let source = self.text.get(lo..hi).context("invalid borrow extents")?;
            let argument = match syn::parse_str::<Expr>(source)? {
                Expr::MethodCall(m) if m.method == method && m.turbofish.is_none() && m.args.is_empty() => {
                    let receiver = part(source, &*m.receiver);
                    if *reference {
                        receiver.to_owned()
                    } else if method.ends_with("_mut") {
                        format!("&mut ({receiver})")
                    } else {
                        format!("&({receiver})")
                    }
                }
                _ => bail!("unsupported byte borrow call"),
            };
            self.changes.0.push((lo..hi, format!("{target}({argument})")));
        }
        ensure!(!self.named.get() || !self.prefix.is_empty(), "byte view provider must be a direct dependency");
        for (&(lo, hi), target) in &self.file.arguments {
            if self.file.dereferences.contains(&(lo, hi)) {
                continue;
            }
            if self.file.queries.get(&(lo, hi)) == Some(&true)
                || matches!(target.as_str(), "core::fmt::Display::fmt" | "core::fmt::Debug::fmt")
            {
                self.changes.0.push((lo..lo, "&(".to_owned()));
                self.changes.0.push((hi..hi, ")".to_owned()));
            }
        }
        macros::check(tree, &mut self.changes, self.macros)?;
        self.changes.render(self.text, 0..self.text.len())
    }
}

impl<'ast> Visit<'ast> for Consumer<'_> {
    fn visit_trait_bound(&mut self, bound: &'ast syn::TraitBound) {
        self.borrow_trait(&bound.path);
        syn::visit::visit_trait_bound(self, bound);
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if let Some((None, path, _)) = &item.trait_ {
            self.borrow_trait(path);
        }
        syn::visit::visit_item_impl(self, item);
    }

    fn visit_expr(&mut self, e: &'ast Expr) {
        if self.text_conversion(e).is_some() {
            return;
        }
        if let Some(target) = self.file.observations.get(&coords(e)).cloned()
            && self.observe(e, &target).is_some()
        {
            return;
        }
        if let Some((mode, op)) = self.file.accesses.get(&coords(e)).cloned()
            && self.access(e, &mode, &op).is_some()
        {
            return;
        }
        if let Some((mode, scalar)) = self.file.explicit.get(&coords(e)).cloned()
            && self.explicit_index(e, &mode, scalar).is_some()
        {
            return;
        }
        syn::visit::visit_expr(self, e)
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        // Retain opaque argument tokens verbatim when the only change
        // would spell out the receiver's implicit Deref to [u8]. Both
        // types implement that exact checked projection. Any required
        // coercion or other edit still has to pass the macro guard.
        if !self.macros.is_some_and(|sites| sites.editable(m)) {
            let (start, end) = coords(m);
            self.file.method_receivers.retain(|&(lo, hi)| lo <= start || end <= hi);
        }
        if let Ok(args) = macros::arguments(m) {
            for arg in &args {
                self.visit_expr(arg);
            }
        }
    }

    fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
        // Preserve the explicit Self and replace only the resolved
        // borrow path. The same rule works for a call or a callback.
        if let Some(callee) = self.file.borrow_items.get(&coords(path)).cloned()
            && let Ok(target) = self.borrow_method(&callee)
        {
            if let Some(segment) = path.path.segments.iter().rev().nth(1) {
                self.trait_target(segment);
            }
            if let Some(q) = &path.qself {
                let (tr, method) = target.rsplit_once("::").unwrap();
                self.changes.0.push((coords(&*q.ty).1..coords(path).1, format!(" as {tr}>::{method}")));
                self.visit_type(&q.ty);
            } else {
                self.changes.set(path, target);
            }
            self.file.borrow_items.remove(&coords(path));
            return;
        }
        if self.file.projections.get(&coords(path)).is_some_and(|op| matches!(op.as_str(), "to_owned" | "clone_into"))
            && let Some(q) = &path.qself
        {
            self.file.types.remove(&coords(&*q.ty));
        }
        syn::visit::visit_expr_path(self, path);
    }

    fn visit_arm(&mut self, arm: &'ast syn::Arm) {
        // An entire match arm needs no outer precedence parentheses.
        if let Some(kind) = self.file.projections.get_mut(&coords(&*arm.body))
            && kind == "copy_inner"
        {
            *kind = "copy_arm".into();
        }
        syn::visit::visit_arm(self, arm)
    }

    fn visit_expr_match(&mut self, expr: &'ast syn::ExprMatch) {
        let pos = coords(expr);
        if let Some(op) = self.file.projections.get(&pos)
            && matches!(op.as_str(), "cow_match" | "cow_ref_match" | "cow_mut_match")
        {
            // Never force a move through a match on a place that originally
            // borrowed the payload or did not bind one of the variants.
            let method = match op.as_str() {
                "cow_ref_match" => "__bald_ref_parts",
                "cow_mut_match" => "__bald_mut_parts",
                _ => "__bald_parts",
            };
            let moving = op == "cow_match";
            let mut variants = BTreeMap::new();
            let mut copy = None;
            for arm in &expr.arms {
                let syn::Pat::TupleStruct(pat) = &arm.pat else { return };
                if arm.guard.is_some()
                    || pat.qself.is_some()
                    || pat.elems.len() != 1
                    || pat.path.segments.len() != 2
                    || pat.path.segments[0].ident != "Cow"
                    || !pat.path.segments.iter().all(|s| s.arguments.is_none())
                {
                    return;
                }
                let variant = pat.path.segments[1].ident.to_string();
                match &pat.elems[0] {
                    syn::Pat::Wild(_) if !moving => {}
                    syn::Pat::Ident(p) if p.by_ref.is_none() && p.subpat.is_none() => {
                        if !moving && variant == "Borrowed" {
                            // The reference in the Borrowed slot is Copy. A
                            // reference to that slot itself must never escape
                            // or be used to overwrite the original field.
                            if p.mutability.is_some()
                                || !matches!(&*arm.body, Expr::Unary(d) if matches!(d.op,syn::UnOp::Deref(_))
                                    && matches!(&*d.expr,Expr::Path(x) if x.qself.is_none() && x.path.is_ident(&p.ident)))
                            {
                                return;
                            }
                            copy = Some(p);
                        }
                    }
                    _ => return,
                }
                variants.insert(variant, &pat.path);
            }
            if expr.arms.len() != 2 || !variants.contains_key("Owned") || !variants.contains_key("Borrowed") {
                return;
            }
            let parts = self.carrier("CowParts");
            if let Some(binding) = copy {
                let start = coords(&binding.ident).0;
                self.changes.0.push((start..start, "ref ".into()));
            }
            for (variant, path) in variants {
                self.changes.set(path, format!("{parts}::{variant}"));
            }
            let (lo, hi) = coords(&expr.expr);
            self.changes.0.push((lo..lo, "(".into()));
            self.changes.0.push((hi..hi, format!(").{method}()")));
            self.file.projections.remove(&pos);
        }
        syn::visit::visit_expr_match(self, expr);
    }

    fn visit_type(&mut self, t: &'ast Type) {
        if self.file.input_types.remove(&coords(t)) {
            if self.file.types.remove(&coords(t)) {
                self.changes.set(t, format!("{}<'_>", self.carrier("Shared")));
                return;
            }
            // Only the selected parameter becomes the reference. The
            // pointed-to type can itself contain an explicit byte view.
            if !matches!(t, Type::Infer(_)) {
                let start = coords(t).0;
                self.changes.0.push((start..start, "&".into()));
            }
        }
        match t {
            Type::Reference(r) if self.file.types.remove(&coords(&*r.elem)) => {
                let lifetime = r.lifetime.as_ref().map_or("'_", |l| part(self.text, l));
                let mode = if r.mutability.is_some() { "Unique" } else { "Shared" };
                self.changes.set(t, format!("{}<{lifetime}>", self.carrier(mode)));
            }
            Type::Path(p)
                if let Some(seg) = p.path.segments.last()
                    && let syn::PathArguments::AngleBracketed(a) = &seg.arguments
                    && let Some(syn::GenericArgument::Type(target)) = a.args.last()
                    && self.file.types.contains(&coords(target)) =>
            {
                let wrapper = self.file.wrappers.remove(&coords(t));
                if wrapper.as_deref() == Some("owned") && a.args.len() == 1 {
                    self.file.types.remove(&coords(target));
                    self.changes.set(t, self.carrier("Owned"));
                } else if wrapper.as_deref() == Some("cow") {
                    let lifetime = match (a.args.len(), a.args.first()) {
                        (1, _) => "'_",
                        (2, Some(syn::GenericArgument::Lifetime(l))) => part(self.text, l),
                        _ => return,
                    };
                    self.file.types.remove(&coords(target));
                    self.changes.set(t, format!("{}<{lifetime}>", self.carrier("Cow")));
                }
            }
            _ => syn::visit::visit_type(self, t),
        }
    }

    fn visit_pat_ident(&mut self, p: &'ast syn::PatIdent) {
        if self.file.bindings.remove(&coords(&p.ident)) && p.mutability.is_none() && p.by_ref.is_none() {
            self.changes.set(&p.ident, format!("mut {}", p.ident));
        }
        syn::visit::visit_pat_ident(self, p)
    }

    fn visit_expr_reference(&mut self, expr: &'ast syn::ExprReference) {
        if let Expr::Index(i) = &*expr.expr
            && let Some(tr) = self.file.indexing.get(&coords(i))
        {
            let start = coords(expr).0;
            let call = match (expr.mutability.is_some(), tr.as_str()) {
                (false, "core::ops::index::Index::index/shared") => RangeCall::Shared,
                (false, "core::ops::index::Index::index/cow") => RangeCall::Cow,
                (false, "core::ops::index::Index::index/returned") => RangeCall::Freeze,
                (true, "core::ops::index::IndexMut::index_mut/returned") => RangeCall::Transfer,
                (false, "core::ops::index::Index::index") => RangeCall::Reborrow,
                (true, "core::ops::index::IndexMut::index_mut") => RangeCall::ReborrowMut,
                _ => return,
            };
            self.range(start, i, call);
            return;
        }
        syn::visit::visit_expr_reference(self, expr)
    }

    fn visit_expr_index(&mut self, expr: &'ast syn::ExprIndex) {
        let pos = coords(expr);
        if self.file.projections.get(&pos).is_some_and(|v| v == "indexed_place") {
            // Comparisons and ToOwned borrow the subscript's result
            // even when the receiver is exclusive.
            let mode = match self.file.indexing.get(&pos).map(String::as_str) {
                Some("core::ops::index::Index::index/shared") => RangeCall::Shared,
                Some("core::ops::index::Index::index/cow") => RangeCall::Cow,
                Some("core::ops::index::Index::index") => RangeCall::Reborrow,
                _ => return,
            };
            self.file.projections.remove(&pos);
            self.range(pos.0, expr, mode);
            return;
        }
        if let Some(call) = match self.file.indexing.get(&pos).map(String::as_str) {
            Some("core::ops::index::Index::index/slice") => Some(RangeCall::Bytes),
            Some("core::ops::index::Index::index/cow_slice") => Some(RangeCall::CowBytes),
            _ => None,
        } {
            self.range(pos.0, expr, call);
            return;
        }
        syn::visit::visit_expr_index(self, expr)
    }
}
