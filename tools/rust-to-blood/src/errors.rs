//! `anyhow::Error`, which is `rs.Error<Cause>` in Blood.
//!
//! Blood has failure types, but nothing that holds any error with a chain of
//! contexts. A chain is a list of links here, the outermost first. Each has its
//! text, and its value in `Cause`, an enum of the types that this package puts
//! in errors. A `&dyn Error` is the rest of a chain from one link on.
use crate::exprs::{Cx, atom};
use crate::iters::{Pipe, Src};
use crate::tr::{FnOut, R, Tr, no};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

impl<'tcx> Tr<'tcx> {
    pub fn is_anyhow(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "anyhow::Error")
    }

    /// `dyn Error`, with or without `Send` and `Sync`.
    pub fn is_dyn_error(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Dynamic(list, _)
            if list.principal_def_id().is_some_and(|id| self.path(id) == "std::error::Error"))
    }

    /// Whether it holds a reference that Blood would tie the error to.
    fn holds_other_view(&self, t: Ty<'tcx>) -> bool {
        self.holds_view(t) && !self.only_owns_text(t)
    }

    /// The enum of the types that errors in this package hold.
    pub fn cause(&mut self) -> String {
        if self.cause_name.is_empty() {
            self.cause_name = self.unique("Cause".into());
        }
        self.cause_name.clone()
    }

    /// The variant for a type, by its name. It is made when it is first asked for. For a value that
    /// holds a reference it has no value: Blood would tie the error to that, and only `downcast_ref` reads it.
    fn cause_variant(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.ty(t, span)?;
        if t.is_ref() {
            return no(span, format!("an error that holds a reference: `{t}`"));
        }
        let name: String = shown.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
        let name = format!("Of{}{}", name[..1].to_uppercase(), &name[1..]);
        match self.causes.get(&name) {
            Some((known, _)) if *known != shown => {
                return no(span, format!("telling `{t}` from another type in an error"));
            }
            _ => self.causes.insert(name.clone(), (shown, !self.holds_other_view(t))),
        };
        Ok(name)
    }

    /// The definition of `Cause`, if anything uses it.
    pub fn cause_text(&self) -> Option<String> {
        let name = Some(&self.cause_name).filter(|n| !n.is_empty())?;
        let list: String = self
            .causes
            .iter()
            .map(|(variant, of)| match of {
                (of, true) => format!("{variant}({of})\n"),
                _ => format!("{variant}\n"),
            })
            .collect();
        Some(format!("/// What the links of an error hold.\npub enum {name} {{\nText\nString\n{list}}}\n"))
    }
}

/// How a value gets into an error.
#[derive(Clone, Copy, PartialEq)]
enum Link {
    /// `Error::new`: it is an error itself.
    Error,
    /// `Error::msg` and `context`: it only has a text.
    Message,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The text of a value in an error, and what `Cause` holds for it.
    pub fn cause_of(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<(String, String)> {
        let cause = self.tr.cause();
        if t.is_ref() && t.peel_refs().is_str() {
            let text = if x.starts_with('"') {
                x.to_owned()
            } else {
                let x = self.hold(x, t, "words", span)?;
                format!("{x}.to_owned()")
            };
            return Ok((text, format!("{cause}.Text")));
        }
        if self.tr.adt_is(t, "String") {
            return Ok((self.passed(x, t), format!("{cause}.String")));
        }
        let variant = self.tr.cause_variant(t, span)?;
        let x = self.hold(x.trim_start_matches("move "), t, "cause", span)?;
        let text = self.temp("text", "str", "\"\"");
        self.show_plain("display", &x, t, &text, span)?;
        if self.tr.holds_other_view(t) {
            return Ok((format!("move {text}"), format!("{cause}.{variant}")));
        }
        Ok((format!("move {text}"), format!("{cause}.{variant}({})", self.passed(&x, t))))
    }

    /// `Error::msg` as a value.
    pub fn message_error(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        self.error_from(x, t, Link::Message, span)
    }

    /// An `anyhow::Error` made from a value.
    fn error_from(&mut self, x: &str, t: Ty<'tcx>, how: Link, span: Span) -> R<String> {
        if self.tr.is_anyhow(t) {
            return Ok(x.to_owned());
        }
        if how == Link::Message {
            let (text, cause) = self.cause_of(x, t, span)?;
            return Ok(format!("rs.Error.msg({text}, {cause})"));
        }
        let (text, cause, tail) = self.error_parts(x, t, span)?;
        Ok(format!("rs.Error.new({text}, {cause}, {tail})"))
    }

    /// A reference to an error as a `&dyn Error`: a chain that has a copy of it. Nothing can change it
    /// in the meantime.
    pub fn error_ref(&mut self, source: ExprId, span: Span) -> R<String> {
        let t = self.et(source).builtin_deref(true).unwrap();
        if t.is_ref() || self.tr.holds_view(t) || !t.is_freeze(self.tr.tcx, self.tr.env()) {
            return no(span, format!("a `{t}` as a `&dyn Error`"));
        }
        if self.output().is_some_and(|t| self.tr.refers(t)) {
            return no(span, "a `&dyn Error` of an error that this function could give a part of back");
        }
        let x = self.val(source)?;
        let x = self.hold(&x, t, "cause", span)?;
        let copy = if self.tr.is_copy(t) { x } else { self.copy_of(&x) };
        let error = self.error_from(&copy, t, Link::Error, span)?;
        let shown = format!("rs.Error<{}>", self.tr.cause());
        Ok(format!("{}.links[..]", self.temp("error", &shown, &error)))
    }

    /// The text of an error, what `Cause` holds for it, and its sources.
    pub fn error_parts(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<(String, String, String)> {
        let x = self.hold(x.trim_start_matches("move "), t, "cause", span)?;
        // What `source` gives is copied, as the value moves into the error.
        let source = self.source_of(&x, t, span)?;
        let tail = match source {
            Some(source) => {
                let shown = format!("Vec<rs.Link<{}>>", self.tr.cause());
                format!("move {}", self.temp("sources", &shown, &format!("rs.sources({source})")))
            }
            None => "[]".into(),
        };
        let (text, cause) = self.cause_of(&x, t, span)?;
        Ok((text, cause, tail))
    }

    /// `Error::source` of a value, unless its type leaves out that method.
    fn source_of(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if t.is_ref() || self.tr.adt_is(t, "String") {
            return Ok(None);
        }
        if self.tr.is_io_error(t) {
            self.tr.cause();
            return Ok(Some(format!("rs.IoError.source({x})")));
        }
        let tcx = self.tr.tcx;
        let Some(trait_id) = tcx.get_diagnostic_item(rustc_span::Symbol::intern("Error")) else {
            return no(span, "`Error`");
        };
        let method = tcx
            .associated_items(trait_id)
            .in_definition_order()
            .find(|i| i.is_fn() && i.name().as_str() == "source")
            .unwrap()
            .def_id;
        let (def, args) = self.resolve(method, tcx.mk_args(&[t.into()]), span)?;
        if tcx.def_kind(tcx.parent(def)) == DefKind::Trait {
            return Ok(None);
        }
        if !def.is_local() {
            return no(span, format!("the source of `{t}`"));
        }
        let name = self.tr.lone_instance(def, args, span)?;
        self.calls.insert(name.clone());
        Ok(Some(format!("{name}({x})")))
    }

    /// `From` for `anyhow::Error`.
    pub fn error_converted(&mut self, x: &str, from: Ty<'tcx>, span: Span) -> R<String> {
        self.error_from(x, from, Link::Error, span)
    }

    /// Append an error as `{}`, `{:#}` or `{:?}` does.
    pub fn show_error(&mut self, kind: &str, x: &str, alternate: bool, out: &str, span: Span) -> R<()> {
        let call = match (kind, alternate) {
            ("display", _) => format!("rs.Error.display(mut {out}, {x}, {alternate})"),
            ("debug", false) => format!("rs.Error.debug(mut {out}, {x}, false)"),
            _ => return no(span, "a pretty error"),
        };
        self.push(call);
        Ok(())
    }

    /// A call to `anyhow`, or to `dyn Error`.
    pub fn error_call(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let path = self.tr.path(def);
        let method = self.tr.tcx.item_name(def).to_string();
        let first = args.first().map(|&a| self.et(a));
        let of = first.map(|t| t.peel_refs());
        let ours = path.starts_with("anyhow::") || self.tr.tcx.crate_name(def.krate).as_str() == "anyhow";
        if !ours {
            let Some(of) = of else { return Ok(None) };
            let anyhow = self.tr.is_anyhow(of);
            return Ok(match method.as_str() {
                "source" if self.tr.is_dyn_error(of) => Some(format!("rs.source({})", self.val(args[0])?)),
                "source" if path == "std::error::Error::source" => {
                    let x = self.val(args[0])?;
                    let shown = self.tr.ty(output, span)?;
                    Some(self.source_of(&x, of, span)?.unwrap_or_else(|| format!("{shown}.None")))
                }
                "downcast_ref" | "is" if self.tr.is_dyn_error(of) => {
                    let links = self.val(args[0])?;
                    Some(self.downcast(
                        &format!("{}[0..1]", atom(&links)),
                        generic.type_at(0),
                        &method,
                        "error",
                        span,
                    )?)
                }
                "deref" | "as_ref" if anyhow => Some(format!("{}.links[..]", atom(&self.place(args[0])?))),
                "from" | "into" if anyhow || self.tr.is_anyhow(output) => {
                    let x = self.val(args[0])?;
                    Some(self.error_converted(&x, first.unwrap(), span)?)
                }
                _ => None,
            });
        }
        Ok(Some(match method.as_str() {
            "must_use" => self.val(args[0])?,
            "not" if of.is_some_and(|t| t.is_bool()) => {
                let x = self.val(args[0])?;
                crate::iters::negated(&x)
            }
            "Ok" => format!(".Ok({})", self.val(args[0])?),
            "format_err" => {
                let kind = if self.is_format_str(args[0]) { "Text" } else { "String" };
                let text = self.format_text(args[0])?;
                let text = if self.is_path(&text) { format!("move {text}") } else { text };
                format!("rs.Error.msg({text}, {}.{kind})", self.tr.cause())
            }
            "msg" => {
                let x = self.val(args[0])?;
                self.error_from(&x, first.unwrap(), Link::Message, span)?
            }
            // `anyhow!(x)`: the first argument only chooses between the two.
            "new" if args.len() == 2 => {
                let how = match self.std_name(def).as_str() {
                    "Adhoc::new" => Link::Message,
                    "Trait::new" => Link::Error,
                    other => return no(span, format!("`anyhow!` of a value by `{other}`")),
                };
                let x = self.val(args[1])?;
                self.error_from(&x, self.et(args[1]), how, span)?
            }
            "new" => {
                let x = self.val(args[0])?;
                self.error_from(&x, first.unwrap(), Link::Error, span)?
            }
            "from" if self.tr.is_anyhow(output) => {
                let x = self.val(args[0])?;
                self.error_converted(&x, first.unwrap(), span)?
            }
            "deref" | "as_ref" => format!("{}.links[..]", atom(&self.place(args[0])?)),
            "root_cause" => format!("rs.Error.root({})", self.place(args[0])?),
            "downcast_ref" | "is" => {
                let links = format!("{}.links", atom(&self.place(args[0])?));
                let wanted = generic.types().last().unwrap();
                self.downcast(&links, wanted, &method, "whole", span)?
            }
            "context" if self.tr.is_anyhow(first.unwrap()) => {
                let texts = self.operands(args, |cx, _, e| cx.val(e))?;
                let (text, cause) = self.cause_of(&texts[1], self.et(args[1]), span)?;
                format!("rs.Error.context({}, {text}, {cause})", texts[0])
            }
            "context" | "with_context" => return self.context(&method, generic, args, output, span).map(Some),
            _ => return no(span, format!("`{path}`")),
        }))
    }

    /// `context` and `with_context` of a `Result` or an `Option`.
    fn context(
        &mut self,
        method: &str,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        let whole = self.et(args[0]);
        let result = self.tr.adt_is(whole, "Result");
        let ty::Adt(_, parts) = whole.kind() else { return no(span, format!("`{method}` of `{whole}`")) };
        let item = parts.type_at(0);
        let (mut subject, given, clo) = if method == "context" {
            let texts = self.operands(args, |cx, _, e| cx.val(e))?;
            (texts[0].clone(), texts[1].clone(), None)
        } else {
            (self.val(args[0])?, String::new(), Some(self.closure_of(args[1])?))
        };
        if subject.starts_with('.') {
            subject = format!("{}{subject}", self.tr.ty(whole, span)?);
        }
        let of = generic.type_at(3);
        let shown = self.tr.ty(output, span)?;
        let bad = if result { ("Err", "e") } else { ("None", "") };
        let text = self.fork(
            &subject,
            if result { ("Ok", "v") } else { ("Some", "v") },
            |cx, v| Ok(format!(".Ok({})", cx.passed(v, item))),
            bad,
            |cx, e| {
                // The error exists before the context does.
                let inner = match result {
                    true => {
                        Some(cx.error_from(&cx.passed(e, parts.type_at(1)), parts.type_at(1), Link::Error, span)?)
                    }
                    false => None,
                };
                let given = match &clo {
                    Some(clo) => cx.apply(clo, Vec::new(), span)?,
                    None => given,
                };
                let (text, cause) = cx.cause_of(&given, of, span)?;
                Ok(match inner {
                    Some(inner) => format!(".Err(rs.Error.context({inner}, {text}, {cause}))"),
                    None => format!(".Err(rs.Error.msg({text}, {cause}))"),
                })
            },
        )?;
        Ok(format!("move {}", self.temp("checked", &shown, &text)))
    }

    /// The first link that holds a `t`. `anyhow` looks at the contexts and the
    /// error itself (`whole`), and `dyn Error` only sees errors (`error`).
    fn downcast(&mut self, links: &str, t: Ty<'tcx>, method: &str, seen: &str, span: Span) -> R<String> {
        let cause = self.tr.cause();
        let text = self.tr.adt_is(t, "String") || t.is_ref() && t.peel_refs().is_str();
        let (pattern, give, hint) = if text {
            let kind = if t.is_ref() { "Text" } else { "String" };
            (kind.to_owned(), "x.text", kind.to_lowercase())
        } else {
            let variant = self.tr.cause_variant(t, span)?;
            if self.tr.holds_other_view(t) {
                if method != "is" {
                    return no(span, format!("reading an error that holds a reference: `{t}`"));
                }
                let found = self.temp("found", "bool", "false");
                self.push(format!(
                    "for x in {links} {{\nif x.{seen} {{\nif x.cause is .{variant} {{ {found} = true }}\n}}\n}}"
                ));
                return Ok(found);
            }
            (format!("{variant}(v)"), "v", self.tr.short(t))
        };
        let given =
            Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, if t.is_ref() { t.peel_refs() } else { t });
        let given = if text { "view str".to_owned() } else { self.tr.ty(given, span)? };
        let name = self.tr.helper(format!("cause {seen} {pattern}"), format!("find_{hint}"), |_, name| {
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("fn {name}(links: [rs.Link<{cause}>])"),
                result: format!(" -> Option<{given}>"),
                body: format!("{{\nfor x in links {{\nif x.{seen} {{\nif x.cause is .{pattern} {{ return .Some({give}) }}\n}}\n}}\n.None\n}}"),
                calls: BTreeSet::new(),
                needs: BTreeSet::new(),
            })
        })?;
        self.calls.insert(name.clone());
        let found = format!("{name}({links})");
        Ok(if method == "is" { format!("{found} is .Some(_)") } else { found })
    }

    /// `Error::chain`.
    pub fn error_chain(&mut self, e: ExprId, item: Ty<'tcx>) -> R<Pipe<'tcx>> {
        let place = self.steady(e)?;
        let at = self.temp("at", "u64", "0");
        let call = format!("rs.next_link(mut {at}, {}.links)", atom(&place));
        Ok(Pipe { src: Src::Local { call }, stages: Vec::new(), item, from: item, live: true })
    }
}
