//! The unchecked operation has a documented safety obligation. Lift
//! precisely the selected callee's UTF-8 requirement over an identity
//! projection. Its safe callers still owe that obligation in full.
use super::super::reader::Names;
use super::{Casts, calls::Route};
use anyhow::{Context, Result, ensure};
use std::collections::BTreeSet;
use syn::{ImplItem, Item, TraitItem, spanned::Spanned};

const PRELUDE: &str = "#![dialect(Rust)]\nghost { from Rattle.core.specs.Text.Utf8 use IsUtf8 };\n\
    ghost { from Rattle.core.specs.Text.Utf8Error use IsError };\n";

fn insert(text: &str, imports: &str, mut edits: Vec<(usize, String)>, expected: usize) -> Result<String> {
    ensure!(edits.len() == expected, "wrong number of text contracts");
    let mut code = text.to_owned();
    edits.sort_by_key(|(pos, _)| *pos);
    let mut next = code.len();
    for (pos, clause) in edits.into_iter().rev() {
        ensure!(pos < next, "overlapping text contract");
        next = pos;
        code.insert_str(pos, &clause);
    }
    Ok(format!("{PRELUDE}{imports}{code}"))
}

impl Route {
    // A slice impl cannot have associated ghosts in stock Rattle. Its
    // own concrete methods can use the slice value directly. Do not
    // give a contract to an abstract trait method by assuming the
    // receiver is a slice.
    pub fn view_clauses(&self, text: &str, expected: usize, names: &Names, id: &str) -> Result<String> {
        let mut edits = vec![];
        let mapped = self.mapped.as_ref().map(|m| {
            (
                m,
                format!(
                    "ensures {{ elim result [ Ok t ↦ IsUtf8 self.now × (t.now ≡ self.now) \
                | Err e ↦ IsError self.now e.{} e.{} ] }}",
                    names["valid"], names["invalid"]
                ),
            )
        });
        for item in syn::parse_file(text)?.items {
            let Item::Impl(i) = item else { continue };
            if !i.trait_.as_ref().is_some_and(|(_, t, _)| t.is_ident(&self.slice_trait))
                || !matches!(&*i.self_ty,syn::Type::Slice(s) if matches!(&*s.elem,syn::Type::Path(p) if p.path.is_ident("u8")))
            {
                continue;
            }
            for method in i.items {
                let ImplItem::Fn(f) = method else { continue };
                let name = &f.sig.ident;
                let claim = if name == &self.project {
                    "ensures { result.now ≡ self.now }"
                } else if self.edits.as_ref().is_some_and(|e| name == &e.slice) {
                    "ensures { result.old ≡ self.old × result.new ≡ self.new }"
                } else if name == &self.unchecked && f.sig.unsafety.is_some() {
                    "requires { IsUtf8 self.now } ensures { result.now ≡ self.now }"
                } else if name == &self.text {
                    "ensures { elim result [ Borrowed _ ↦ IsUtf8 self.now | Owned _ ↦ ⊤ ] }"
                } else if let Some((method, clause)) = &mapped
                    && name == *method
                {
                    clause
                } else if let Some(clause) = self.queries.as_ref().and_then(|q| q.clause(name)) {
                    clause
                } else {
                    continue;
                };
                edits.push((f.block.brace_token.span.open().byte_range().start, format!(" {claim} ")));
            }
        }
        let mut imports = "ghost { from Rattle.std.types use Borrowed, Owned };\n".to_owned();
        let mut count = expected + usize::from(mapped.is_some()) + usize::from(self.edits.is_some());
        if self.queries.is_some() {
            imports.push_str(&format!("ghost {{ from Rattle.{id}.specs.ByteMachine use AsciiRun }};\n"));
            imports.push_str("ghost { from Rattle.core.specs.Text.Str use IsAscii };\nghost { from native.List use length };\nghost { from Prim.Native.Nat use ◌<◌ };\n");
            count += 3;
        }
        insert(text, &imports, edits, count)
    }

    pub fn owner_clauses(&self, text: &str, names: &Names) -> Result<String> {
        let mut edits = vec![];
        let insertion = self.insertion.as_ref().map(|g| g.clause());
        ensure!(!text.contains("rattle_bytes"), "collision with byte model");
        let push = self
            .edits
            .as_ref()
            .map(|e| format!("ensures {{ rattle_bytes self.new ≡ rattle_bytes self.old ++ [ {} ] }}", e.argument));
        let retained = self.retained.as_ref().map(|e| {
            format!(
                "ensures {{ elim result [ Ok text ↦ text ≡ rattle_bytes self | Err e ↦ e.{} ≡ rattle_bytes self ] }} \
                 ensures accurate {{ elim result [ Ok _ ↦ IsUtf8 (rattle_bytes self) \
                 | Err e ↦ IsError (rattle_bytes self) e.{detail}.{} e.{detail}.{} ] }}",
                e.bytes,
                names["valid"],
                names["invalid"],
                detail = e.detail
            )
        });
        for item in syn::parse_file(text)?.items {
            match item {
                Item::Trait(t) if t.ident == self.vec_trait => {
                    edits.push((
                        t.brace_token.span.open().byte_range().end,
                        " ghost rattle_bytes: { Self → List ℕ };".to_owned(),
                    ));
                    for method in t.items {
                        let TraitItem::Fn(m) = method else { continue };
                        let name = &m.sig.ident;
                        let claim = if name == &self.borrow {
                            "ensures { result.now ≡ rattle_bytes self.now }"
                        } else if self.edits.as_ref().is_some_and(|e| name == &e.vector) {
                            "ensures { result.old ≡ rattle_bytes self.old × result.new ≡ rattle_bytes self.new }"
                        } else if self.edits.as_ref().is_some_and(|e| name == &e.push) {
                            push.as_deref().context("missing append clause")?
                        } else if self.insertion.as_ref().is_some_and(|e| name == &e.method) {
                            insertion.as_deref().context("missing insertion clause")?
                        } else if self.edits.as_ref().is_some_and(|e| name == &e.pop) {
                            "ensures last { result ≡ get_elem? (rattle_bytes self.old) (length (rattle_bytes self.old) - 1) } \
                             ensures rest { rattle_bytes self.new ≡ take (length (rattle_bytes self.old) - 1) (rattle_bytes self.old) }"
                        } else if name == &self.take {
                            "ensures { result ≡ rattle_bytes self }"
                        } else if name == &self.cast && m.sig.unsafety.is_some() {
                            "requires { IsUtf8 (rattle_bytes self) } ensures { result ≡ rattle_bytes self }"
                        } else if name == &self.checked
                            && let Some(clause) = &retained
                        {
                            clause
                        } else {
                            continue;
                        };
                        let comma = m
                            .sig
                            .generics
                            .where_clause
                            .as_ref()
                            .is_some_and(|where_| !where_.predicates.trailing_punct());
                        edits.push((
                            m.sig.span().byte_range().end,
                            format!("{} {claim} ", if comma { "," } else { "" }),
                        ));
                    }
                }
                Item::Impl(i) if i.trait_.as_ref().is_some_and(|(_, t, _)| t.is_ident(&self.vec_trait)) => {
                    edits.push((
                        i.brace_token.span.open().byte_range().end,
                        " ghost rattle_bytes = { λ xs. xs };".to_owned(),
                    ));
                }
                Item::Impl(i) if i.trait_.is_none() => {
                    let Some(e) = &self.retained else { continue };
                    if !matches!(&*i.self_ty,syn::Type::Path(p) if p.path.is_ident(&e.error)) {
                        continue;
                    }
                    for m in i.items {
                        let ImplItem::Fn(f) = m else { continue };
                        let name = &f.sig.ident;
                        let relation = if name == &e.getter {
                            format!("result.now ≡ self.now.{}", e.bytes)
                        } else if name == &e.take {
                            format!("result ≡ self.{}", e.bytes)
                        } else if name == &e.reason {
                            format!("result.now ≡ self.now.{}", e.detail)
                        } else {
                            continue;
                        };
                        edits.push((
                            f.block.brace_token.span.open().byte_range().start,
                            format!(" ensures {{ {relation} }} "),
                        ));
                    }
                }
                _ => {}
            }
        }
        let mut count = if retained.is_some() { 9 } else { 5 };
        let mut imports = "ghost { from Prim.Native.Nat use ℕ };\nghost { from std.List use List };\n".to_owned();
        if self.insertion.is_some() {
            count += 1;
            imports.push_str("ghost { from native.List use drop };\n");
        }
        if self.edits.is_some() {
            count += 3;
            imports.push_str(
                "ghost { from Prim.Native.Nat use ◌-◌ };\n\
                              ghost { from native.List use take, length, get_elem? };\n\
                              ghost { from std.List use [], ◌++◌, ◌∷◌ };\n",
            );
        }
        insert(text, &imports, edits, count)
    }

    pub fn proof(&self, borrowed: Option<&super::borrowed::Shape>) -> Result<String> {
        let mut imports = BTreeSet::new();
        let extra = Casts::hidden(&self.hidden, &mut imports)?;
        let retained = self
            .retained
            .as_ref()
            .map(|e| {
                let (first, second) = if e.first { (&self.take, &self.cast) } else { (&self.cast, &self.take) };
                include_str!("Retained.antt")
                    .replace("@err_impl@", &e.scope)
                    .replace("@err_read@", &e.getter)
                    .replace("@err_recover@", &e.take)
                    .replace("@err_reason@", &e.reason)
                    .replace("@first_return@", first)
                    .replace("@second_return@", second)
                    .replace("@failure@", if e.first { "inl" } else { "inr" })
                    .replace("@success@", if e.first { "inr" } else { "inl" })
            })
            .unwrap_or_default();
        let mut mapped = String::new();
        if let Some(method) = &self.mapped {
            let goal = format!("{}-{method}-returns", self.slices);
            imports.insert(format!("from Rattle.@crate@.crate.needs use {goal}-goal\n"));
            mapped = format!(
                "\npub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n{goal} k =\n    \
                 grind_qf only (k.@validator@.ensures.value, k.@validator@.ensures.accurate, \
                 k.map.ensures.value, k.{}-__view.ensures.value)\n",
                self.project
            );
        }
        if let Some(q) = &self.queries {
            let proof = q.proof();
            let (requires, body) = proof.split_once("\n\n").context("missing query imports")?;
            imports.insert(format!("{requires}\n"));
            mapped.push_str(&format!("\n{body}"));
        }
        if let Some(e) = &self.edits {
            let proof = include_str!("Unique.antt")
                .replace("@slice_mut@", &e.slice)
                .replace("@vec_mut@", &e.vector)
                .replace("@push_byte@", &e.push)
                .replace("@pop_byte@", &e.pop)
                .replace("@extra@", &extra);
            let (requires, body) = proof.split_once("\n\n").context("missing edit imports")?;
            imports.insert(format!("{requires}\n"));
            mapped.push_str(&format!("\n{body}"));
        }
        let (borrowed_imports, borrowed_proof) = if let Some(lift) = borrowed {
            let (extra, body) = lift.proof(&self.unchecked)?;
            imports.insert(extra);
            (String::new(), body)
        } else {
            let (names, body) =
                include_str!("SliceText.antt").split_once("\n\n").context("missing slice text imports")?;
            (format!("{names}\n"), body.trim_end().to_owned())
        };
        let mut text = include_str!("ByteText.antt")
            .replace("@borrowed_imports@", &borrowed_imports)
            .replace("@borrowed_proof@", &borrowed_proof)
            .replace("@retained@", &retained)
            .replace("@extra_imports@", &imports.into_iter().collect::<String>())
            .replace("@extra@", &extra);
        text.push_str(&mapped);
        for (name, value) in [
            ("slices", &self.slices),
            ("vectors", &self.vectors),
            ("concrete", &self.concrete),
            ("shared", &self.project),
            ("raw_str", &self.unchecked),
            ("lossy_str", &self.text),
            ("raw_string", &self.cast),
            ("vec_ref", &self.borrow),
            ("vec_move", &self.take),
            ("checked_string", &self.checked),
            ("lossy_string", &self.lossy),
        ] {
            text = text.replace(&format!("@{name}@"), value);
        }
        Ok(text)
    }
}
