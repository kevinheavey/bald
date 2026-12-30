//! Files that are mapped to be read.
//!
//! A map is a list with the bytes that the file has then. An `Arc` of one is a number, so that
//! its clones, one in each name of a script, don't copy the file. Blood lends nothing from what a
//! number stands for: a function that reads such a map copies the part it asks for into a variable
//! of its own. One that returns a reference into it is written out where it is called.
use crate::exprs::{Cx, Var, atom};
use crate::once::words;
use crate::tr::{R, Tr, no, unsuffixed};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// A read of a whole shared map that nothing has used yet.
#[derive(Clone)]
pub struct Unread {
    part: String,
    map: String,
    /// Where the bytes that are asked for begin.
    from: Option<String>,
}

/// What changes a file.
const WRITES: [&str; 6] = [
    "Write::write",
    "Write::write_all",
    "File::set_len",
    "FileExt::write_at",
    "FileExt::write_all_at",
    "Write::write_fmt",
];

/// A map that writes to its file. All functions that make one are refused, so no program has a value of it.
const CHANGING: &str = "memmap2::MmapMut";

fn unbound(pat: &mut Pat<'_>) {
    match &mut pat.kind {
        PatKind::Binding { subpattern: None, .. } => pat.kind = PatKind::Wild,
        PatKind::Deref { subpattern, .. } => unbound(subpattern),
        PatKind::Variant { subpatterns, .. } | PatKind::Leaf { subpatterns } => {
            subpatterns.iter_mut().for_each(|sub| unbound(&mut sub.pattern));
        }
        _ => {}
    }
}

impl<'tcx> Tr<'tcx> {
    /// Ends each arm of a `match` that has such a map, as it can't run.
    pub fn without_unmade(&self, thir: &mut Thir<'tcx>) {
        let tcx = self.tcx;
        for arm in thir.arms.indices() {
            let mut found = false;
            thir.arms[arm].pattern.walk_always(|p| {
                let of = p.ty.peel_refs();
                found |= matches!(p.kind, PatKind::Binding { .. })
                    && matches!(of.kind(), ty::Adt(def, _) if self.path(def.did()) == CHANGING);
            });
            let Some(panic) = tcx.lang_items().panic_fn().filter(|_| found) else { continue };
            let old = &thir.exprs[thir.arms[arm].body];
            let (t, span, temp_scope_id) = (old.ty, old.span, old.temp_scope_id);
            let mut add = |kind, ty| thir.exprs.push(rustc_middle::thir::Expr { kind, ty, temp_scope_id, span });
            let none: ty::GenericArgsRef<'tcx> = ty::List::empty();
            let panic = Ty::new_fn_def(tcx, panic, ty::Binder::dummy(none));
            let fun = add(ExprKind::ZstLiteral { user_ty: None }, panic);
            let text = rustc_span::Symbol::intern("a map that nothing makes");
            let lit = rustc_span::respan(span, rustc_ast::LitKind::Str(text, rustc_ast::StrStyle::Cooked));
            let text = add(ExprKind::Literal { lit, neg: false }, Ty::new_static_str(tcx));
            let call = ExprKind::Call { ty: panic, fun, args: Box::new([text]), from_hir_call: true, fn_span: span };
            let source = add(call, tcx.types.never);
            let body = add(ExprKind::NeverToAny { source }, t);
            thir.arms[arm].body = body;
            unbound(&mut thir.arms[arm].pattern);
        }
    }

    pub fn is_map(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "memmap2::Mmap")
    }

    /// An `Arc<Mmap>`.
    pub fn is_shared_map(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, args)
            if self.path(def.did()) == "std::sync::Arc" && self.is_map(args.type_at(0)))
    }

    pub fn map_type(&self, t: Ty<'tcx>, path: &str) -> Option<&'static str> {
        Some(match path {
            "memmap2::Mmap" => "Vec<u8>",
            "memmap2::MmapOptions" => "rs.MapOptions",
            CHANGING => "rs.ChangingMap",
            _ if self.is_shared_map(t) => "rs.SharedMap",
            _ => return None,
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The bytes of a shared map.
    pub fn read_map(&mut self, map: &str) -> String {
        let part = self.fresh("part");
        self.parts.push(part.clone());
        self.holders.push(format!("let {part}: rs.Part = rs.Part.none()"));
        self.push(format!("rs.Part.whole(mut {part}, {map})"));
        self.shown_part(Unread { part, map: map.to_owned(), from: None })
    }

    fn shown_part(&mut self, read: Unread) -> String {
        let found = self.temp("found", "[u8]", &format!("{}.bytes[..]", read.part));
        self.fixed.insert(found.clone());
        self.unread.insert(found.clone(), read);
        found
    }

    /// Take back a read of the whole map that nothing else uses.
    fn unread(&mut self, found: &str) -> Option<Unread> {
        let read = self.unread.get(found)?.clone();
        let shown = format!("let {found}: [u8] = {}.bytes[..]", read.part);
        let at = self.out.iter().rposition(|l| *l == shown)?;
        let named = self.vars.values().any(|v| matches!(v, Var::Text(text) if text.contains(found)));
        if named
            || at == 0
            || self.out[at + 1..].iter().any(|l| l.contains(found))
            || !self.out[at - 1].contains(&format!("(mut {}, ", read.part))
        {
            return None;
        }
        self.out.drain(at - 1..=at);
        self.unread.remove(found);
        Some(read)
    }

    /// A read in a loop whose bytes something made before the loop still has in the next turn. The
    /// variable of the read is filled again then.
    pub fn kept_part(&self, body: &str) -> bool {
        if self.parts.is_empty() {
            return false;
        }
        let lines: Vec<&str> = body.lines().collect();
        // How many brackets are open where a line starts, or are left by it.
        let mut depths = Vec::new();
        let mut open = 0i32;
        for line in &lines {
            let closes = line.trim_start().chars().take_while(|c| matches!(c, '}' | ')' | ']')).count();
            depths.push(open - closes as i32);
            let (mut quoted, mut chars) = (false, line.chars());
            while let Some(c) = chars.next() {
                match c {
                    '\\' if quoted => {
                        chars.next();
                    }
                    '"' => quoted = !quoted,
                    '(' | '[' | '{' if !quoted => open += 1,
                    ')' | ']' | '}' if !quoted => open -= 1,
                    _ => {}
                }
            }
        }
        let has = |l: &str, name: &str| words(l).any(|w| w == name || w.starts_with(&format!("{name}.")));
        for part in &self.parts {
            let filled = format!("(mut {part}, ");
            let Some(at) = lines.iter().position(|l| l.contains(&filled)) else { continue };
            let mut within = depths[at];
            let mut start = None;
            for i in (0..at).rev() {
                let text = lines[i].trim_start();
                if !text.is_empty() && depths[i] < within {
                    within = depths[i];
                    if ["for ", "while ", "loop "].iter().any(|k| text.starts_with(k)) {
                        start = Some(i);
                    }
                }
            }
            let Some(start) = start else { continue };
            let end = (start + 1..lines.len()).find(|&i| depths[i] <= depths[start]).unwrap_or(lines.len());
            let mut from = vec![part.as_str()];
            let mut own = Vec::new();
            for line in lines[start..end].iter().map(|l| l.trim_start()) {
                let made = line.strip_prefix("let ").and_then(|l| l.split_once(": "));
                let read = from.iter().any(|name| has(line, name));
                if let Some((name, rest)) = made {
                    own.push(name);
                    let shown = rest.split(" = ").next().unwrap();
                    // One of an arm or a block is on lines of its own.
                    if (read || rest.ends_with('{')) && (shown.contains("view ") || shown.contains("[u8]")) {
                        from.push(name);
                    }
                    continue;
                }
                let to = line.split_once(" = ").map(|l| l.0).or_else(|| {
                    let (to, _) = [".push(", ".insert(", ".push_back("].iter().find_map(|m| line.split_once(m))?;
                    Some(to)
                });
                let to = to.map(|to| to.split(['.', '[']).next().unwrap());
                if read && !line.contains(&filled) && to.is_some_and(|to| self.is_path(to) && !own.contains(&to)) {
                    // A number or a copy may stay.
                    let kind = lines[..start]
                        .iter()
                        .rev()
                        .find_map(|l| l.trim_start().strip_prefix(&format!("let {}: ", to.unwrap())));
                    if kind.is_none_or(|k| {
                        let k = k.split(" = ").next().unwrap();
                        k.contains("view ") || k.contains("[u8]")
                    }) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// `bytes[low..high]` of what `read_map` gave: only that part is copied.
    pub fn map_range(&mut self, found: &str, low: &str, high: &str) -> Option<String> {
        if low.is_empty() && high.is_empty() || self.unread.get(found)?.from.is_some() && !low.is_empty() {
            return None;
        }
        let mut read = self.unread(found)?;
        let (part, map) = (read.part.clone(), read.map.clone());
        let low = if low.is_empty() { "0".to_owned() } else { unsuffixed(low) };
        let high = unsuffixed(high);
        let open = high.is_empty();
        self.push(match &read.from {
            Some(from) => format!("rs.Part.after(mut {part}, {map}, {from}, {high})"),
            None if open => format!("rs.Part.tail(mut {part}, {map}, {low})"),
            None => format!("rs.Part.range(mut {part}, {map}, {low}, {high})"),
        });
        if open {
            read.from = Some(low);
            return Some(self.shown_part(read));
        }
        let found = self.temp("found", "[u8]", &format!("{part}.bytes[..]"));
        self.fixed.insert(found.clone());
        Some(found)
    }

    /// `bytes.len()` of what `read_map` gave.
    pub fn map_len(&mut self, found: &str) -> Option<String> {
        if self.unread.get(found)?.from.is_some() {
            return None;
        }
        self.unread(found).map(|read| format!("rs.SharedMap.len({})", read.map))
    }

    /// `bytes[index]` of what `read_map` gave.
    pub fn map_item(&mut self, found: &str, index: &str) -> Option<String> {
        if self.unread.get(found)?.from.is_some() {
            return None;
        }
        self.unread(found).map(|read| format!("rs.SharedMap.at({}, {})", read.map, unsuffixed(index)))
    }

    /// The place of a `MmapOptions`, whose methods hand it on.
    fn map_options(&mut self, e: ExprId, span: Span) -> R<String> {
        let mut e = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[e].kind {
            e = self.peel(*arg);
        }
        let Some((name, args)) = self.lookup_call(e) else { return self.mut_place(e) };
        match name.as_str() {
            "MmapOptions::new" => Ok(self.temp("options", "rs.MapOptions", "rs.MapOptions.new()")),
            "MmapOptions::len" | "MmapOptions::offset" => self.map_option(&name, &args, span),
            _ => no(span, format!("`{name}`")),
        }
    }

    fn map_option(&mut self, name: &str, args: &[ExprId], span: Span) -> R<String> {
        let place = self.map_options(args[0], span)?;
        let value = unsuffixed(&self.val(args[1])?);
        self.push(match name {
            "MmapOptions::len" => format!("{place}.len = .Some({value})"),
            _ => format!("{place}.offset = {value}"),
        });
        Ok(place)
    }

    pub fn map_call(&mut self, def: DefId, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let name = self.std_name(def);
        let of = args.first().map(|&a| self.et(a).peel_refs());
        Ok(Some(match name.as_str() {
            "Mmap::map" => {
                let file = self.mapped_file(args[0], span)?;
                self.needs.insert("std.os.Libc");
                format!("rs.map_file({file}, rs.MapOptions.new())")
            }
            "MmapOptions::new" => "rs.MapOptions.new()".into(),
            "MmapOptions::len" | "MmapOptions::offset" => {
                self.map_option(&name, args, span)?;
                "()".into()
            }
            "MmapOptions::map" => {
                let options = self.map_options(args[0], span)?;
                let file = self.mapped_file(args[1], span)?;
                self.needs.insert("std.os.Libc");
                format!("rs.map_file({file}, {options})")
            }
            "Arc::new" if self.tr.is_shared_map(output) => format!("rs.SharedMap.new({})", self.val(args[0])?),
            "Arc::ptr_eq" if self.tr.is_shared_map(of.unwrap()) => {
                let texts = self.operands(args, |cx, _, e| cx.place(e))?;
                format!("{}.raw == {}.raw", atom(&texts[0]), atom(&texts[1]))
            }
            _ if name.starts_with("Arc::") && of.is_some_and(|t| self.tr.is_shared_map(t)) => {
                return no(span, format!("`{name}` of a map"));
            }
            _ => return Ok(None),
        }))
    }

    /// Whether an `unsafe` block is that only for mapping a file.
    pub fn only_maps(&self, block: Span) -> bool {
        let mut maps = false;
        for expr in self.thir.exprs.iter().filter(|e| block.contains(e.span)) {
            match &expr.kind {
                ExprKind::Call { fun, .. } => {
                    let t = self.et(*fun);
                    if t.fn_sig(self.tr.tcx).safety().is_safe() {
                        continue;
                    }
                    let ty::FnDef(def, _) = *t.kind() else { return false };
                    if !matches!(self.std_name(def).as_str(), "Mmap::map" | "MmapOptions::map") {
                        return false;
                    }
                    maps = true;
                }
                ExprKind::Deref { arg } if self.et(*arg).is_raw_ptr() => return false,
                ExprKind::StaticRef { .. } | ExprKind::InlineAsm(_) | ExprKind::Closure(_) => return false,
                ExprKind::Field { lhs, .. } if self.et(*lhs).is_union() => return false,
                _ => {}
            }
        }
        maps
    }

    fn mapped_file(&mut self, e: ExprId, span: Span) -> R<String> {
        let t = self.et(e).peel_refs();
        if !matches!(t.kind(), ty::Adt(def, _) if self.tr.path(def.did()) == "std::fs::File") {
            return no(span, format!("a map of a `{t}`"));
        }
        // The map would show what is written later, and a list doesn't.
        let file = crate::order::root(&self.thir, e);
        let mut calls = Vec::new();
        for expr in self.thir.exprs.iter() {
            if let ExprKind::Call { fun, args, .. } = &expr.kind
                && let ty::FnDef(def, _) = *self.et(*fun).kind()
                && let Some(root) = args.first().and_then(|&a| crate::order::root(&self.thir, a))
            {
                calls.push((self.std_name(def), root, expr.span));
            }
        }
        let opened = |path| calls.iter().any(|(name, root, _)| name == "File::open" && *root == path);
        for (name, root, at) in &calls {
            let writes = WRITES.contains(&name.as_str()) && Some(*root) == file
                || matches!(name.as_str(), "fs::write" | "File::create") && opened(*root);
            if at.lo() > span.lo() && writes {
                return no(*at, "writing to a file that is mapped");
            }
        }
        self.owner(e)
    }
}
