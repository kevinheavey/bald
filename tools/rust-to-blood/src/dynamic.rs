//! Values whose type is known only when the program runs.
//!
//! A `&dyn Fn` is a function parameter of Blood, as a closure of a known type is.
use crate::exprs::{Clo, Cx, braces, is_name};
use crate::tr::{FnOut, R, Tr, field_name, no};
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::{BTreeMap, BTreeSet};

/// The name of what stands where there is no function.
const MISSING: &str = "no_function";

/// A place without what is written around it where it is moved or copied.
fn bare(text: &str) -> String {
    let text = text.trim_start_matches("move ").trim_start_matches("mut ").trim_start_matches('(');
    let text = text.trim_end_matches(".clone()").trim_end_matches(".to_owned()");
    if text.contains('(') { text.to_owned() } else { text.trim_end_matches(')').to_owned() }
}

/// The parameters and result of a function.
pub type Signature<'tcx> = (Vec<Ty<'tcx>>, Ty<'tcx>);

fn is_missing(clo: &Clo<'_>) -> bool {
    matches!(clo, Clo::Param { name, .. } if name.starts_with(MISSING))
}

impl<'tcx> Tr<'tcx> {
    /// The parameters and result of a `dyn Fn`, `dyn FnMut` or `dyn FnOnce`.
    pub fn dyn_signature(&self, t: Ty<'tcx>) -> Option<(Vec<Ty<'tcx>>, Ty<'tcx>)> {
        let ty::Dynamic(list, _) = t.kind() else { return None };
        let of = list.principal()?;
        if !self.tcx.is_fn_trait(of.def_id()) {
            return None;
        }
        let given = self.tcx.instantiate_bound_regions_with_erased(of).args.type_at(0);
        let ty::Tuple(inputs) = given.kind() else { return None };
        let output = list.projection_bounds().next()?;
        let output = self.tcx.instantiate_bound_regions_with_erased(output).term.as_type()?;
        Some((self.messages(inputs.to_vec()), self.messages(output)))
    }

    /// The type of the items of a `dyn Iterator`. What takes one is written out where the iterator is known.
    pub fn dyn_item(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Dynamic(list, _) = t.kind() else { return None };
        let of = list.principal_def_id()?;
        if self.tcx.get_diagnostic_item(rustc_span::sym::Iterator) != Some(of) {
            return None;
        }
        let item = list.projection_bounds().next()?;
        self.tcx.instantiate_bound_regions_with_erased(item).term.as_type()
    }

    /// The parameters and result of the function in an `Option<&dyn Fn>`. It is passed beside an
    /// `Option<()>`, which says whether there is one.
    pub fn maybe_signature(&self, t: Ty<'tcx>) -> Option<(Vec<Ty<'tcx>>, Ty<'tcx>)> {
        let ty::Adt(_, args) = t.kind() else { return None };
        if !self.adt_is(t, "Option") {
            return None;
        }
        self.function_ref(args.type_at(0))
    }

    /// The parameters and result of the function that this is a reference to, or a `Box` of.
    pub fn function_ref(&self, t: Ty<'tcx>) -> Option<Signature<'tcx>> {
        if !t.is_ref() && t.boxed_ty().is_none() {
            return None;
        }
        self.dyn_signature(self.called_type(t))
    }

    /// Whether this is a reference to a `dyn Fn` or a `Box` of one.
    pub fn is_function_ref(&self, t: Ty<'tcx>) -> bool {
        self.function_ref(t).is_some()
    }

    /// The part of a value with a function in it that its `deref` gives, as `.part`. Blood loses
    /// track of the functions that would be passed beside the value.
    pub fn deref_part(&self, t: Ty<'tcx>) -> Option<String> {
        if !self.names_local(t) || self.function_places(t).is_empty() {
            return None;
        }
        let found = self.trait_impl(t, self.tcx.lang_items().deref_trait(), None)?;
        let method = self.tcx.associated_items(found).in_definition_order().find(|i| i.is_fn())?.def_id.as_local()?;
        let (thir, body) = self.tcx.thir_body(method).ok()?;
        let thir = thir.borrow();
        let target = thir[body].ty.peel_refs();
        let mut e = crate::collections::bare(&thir, body);
        let ExprKind::Field { lhs, name, .. } = thir[e].kind else { return None };
        // One field of `self` itself, not what a pointer there leads to.
        let of = thir[e].ty;
        e = crate::collections::bare(&thir, lhs);
        let whole = matches!(thir[e].kind, ExprKind::VarRef { .. }) && of == target;
        let ty::Adt(def, _) = t.kind() else { return None };
        whole.then(|| format!(".{}", field_name(&def.non_enum_variant().fields[name])))
    }

    /// Where a value has a `&dyn Fn`, which is passed beside it: the part, and the type of the function.
    pub fn function_places(&self, t: Ty<'tcx>) -> Vec<(String, Signature<'tcx>)> {
        let mut found = Vec::new();
        if !self.is_function_ref(t) {
            self.function_places_(t, "", &mut Vec::new(), &mut found);
        }
        found
    }

    fn function_places_(
        &self,
        t: Ty<'tcx>,
        part: &str,
        around: &mut Vec<Ty<'tcx>>,
        found: &mut Vec<(String, Signature<'tcx>)>,
    ) {
        if let Some(sig) = self.maybe_signature(t) {
            found.push((part.to_owned(), sig));
            return;
        }
        if let Some(sig) = self.function_ref(t) {
            found.push((part.to_owned(), sig));
            return;
        }
        match t.kind() {
            ty::Ref(_, of, _) => self.function_places_(*of, part, around, found),
            ty::Dynamic(..) => {
                for beside in self.object_functions(t) {
                    let sig = self.function_ref(beside.of).unwrap();
                    found.push((format!("{part}{}", beside.part), sig));
                }
            }
            ty::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    self.function_places_(t, &format!("{part}.{i}"), around, found);
                }
            }
            ty::Adt(_, args) if self.adt_is(t, "Option") => {
                self.function_places_(args.type_at(0), part, around, found);
            }
            ty::Adt(def, args) if def.did().is_local() && def.is_struct() && !around.contains(&t) => {
                around.push(t);
                for f in &def.non_enum_variant().fields {
                    let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    if let Some(sig) = self.field_function(of) {
                        found.push((format!("{part}.{}", crate::tr::field_name(f)), sig));
                        continue;
                    }
                    self.function_places_(of, &format!("{part}.{}", crate::tr::field_name(f)), around, found);
                }
                around.pop();
            }
            _ => {}
        }
    }

    /// Whether all functions and `&mut` in a value can be passed beside it.
    pub fn all_beside(&self, t: Ty<'tcx>) -> bool {
        self.lent_fields(t).is_empty() && self.all_beside_(t, &mut Vec::new())
    }

    fn all_beside_(&self, t: Ty<'tcx>, around: &mut Vec<Ty<'tcx>>) -> bool {
        if !self.carries(t) || self.maybe_signature(t).is_some() || self.is_function_ref(t) {
            return true;
        }
        match t.kind() {
            ty::Ref(_, of, _) => self.all_beside_(*of, around),
            ty::Dynamic(..) => true,
            ty::Tuple(ts) => ts.iter().all(|t| self.all_beside_(t, around)),
            ty::Adt(_, args) if self.adt_is(t, "Option") => self.all_beside_(args.type_at(0), around),
            ty::Adt(def, args) if def.did().is_local() && def.is_struct() && !around.contains(&t) => {
                around.push(t);
                let all = self.lent_fields(t).is_empty()
                    && def.all_fields().all(|f| {
                        let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                        self.field_function(of).is_some() || self.all_beside_(of, around)
                    });
                around.pop();
                all
            }
            _ => false,
        }
    }

    /// The type of the function without the references and boxes around it.
    pub fn called_type(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        let t = t.peel_refs();
        if self.is_stored_function(t) {
            return t;
        }
        t.boxed_ty().filter(|t| self.is_callable(*t)).map_or(t, |t| self.called_type(t))
    }

    /// Whether this is a closure, a function by its name, or a `dyn Fn`, or a reference to one.
    pub fn is_callable(&self, t: Ty<'tcx>) -> bool {
        let t = self.called_type(t);
        matches!(t.kind(), ty::Closure(..) | ty::FnDef(..)) || self.dyn_signature(t).is_some()
    }

    /// Whether this is a function that is given functions or iterators, or a struct with one. Blood lets no
    /// closure call what it is given, so whatever takes one is written out where it is called.
    pub fn takes_function(&self, t: Ty<'tcx>) -> bool {
        let of = self.called_type(t);
        let inputs = match of.kind() {
            ty::Closure(_, args) => {
                let sig = self.tcx.instantiate_bound_regions_with_erased(args.as_closure().sig());
                sig.inputs()[0].tuple_fields().to_vec()
            }
            ty::FnDef(def, args) => match args.no_bound_vars() {
                Some(args) => self.signature(*def, args).inputs().to_vec(),
                None => return false,
            },
            ty::Dynamic(..) => self.dyn_signature(of).map_or(Vec::new(), |sig| sig.0),
            _ => {
                let given = |t: &Ty<'tcx>| self.is_callable(*t) || self.is_iterator(*t);
                return self.function_places(of).iter().any(|(_, sig)| sig.0.iter().any(given));
            }
        };
        inputs.iter().any(|&t| self.is_callable(t) || self.is_iterator(t))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The signature with the type of the closure that is given for each `dyn Fn`, where that is known.
    pub fn known_callables(&self, sig: ty::FnSig<'tcx>, args: &[ExprId]) -> ty::FnSig<'tcx> {
        let mut types = sig.inputs_and_output.to_vec();
        for (t, &arg) in types.iter_mut().zip(args) {
            if self.tr.dyn_signature(self.tr.called_type(*t)).is_some() {
                let known = self.et(self.uncoerced(arg));
                if self.tr.is_callable(known) {
                    *t = known;
                }
            }
        }
        ty::FnSig { inputs_and_output: self.tr.tcx.mk_type_list(&types), ..sig }
    }
}

/// A `dyn Trait` of the crate: an enum with a view of each type that becomes one.
#[derive(Clone, Default)]
pub struct Object<'tcx> {
    /// By variant: the type and its Blood name.
    variants: BTreeMap<String, (Ty<'tcx>, String)>,
    /// The methods that are called on it, by their Blood names.
    methods: BTreeMap<String, (DefId, GenericArgsRef<'tcx>)>,
    /// The function of each variant for each method.
    arms: BTreeMap<(String, String), String>,
}

pub type Objects<'tcx> = BTreeMap<String, Object<'tcx>>;

impl<'tcx> Tr<'tcx> {
    /// Whether this is a `dyn Trait` with a trait of Bald's.
    pub fn is_object(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Dynamic(list, _)
            if list.principal_def_id().is_some_and(|id| id.is_local()) && list.projection_bounds().next().is_none())
    }

    /// The name of the enum for a `dyn Trait`. `Send` and `Sync` make no difference.
    pub fn object_name(&mut self, t: Ty<'tcx>) -> String {
        let ty::Dynamic(list, _) = t.kind() else { unreachable!() };
        let of = self.tcx.instantiate_bound_regions_with_erased(list.principal().unwrap());
        let of = self.tcx.erase_and_anonymize_regions(of);
        let key = format!("dyn {of:?}");
        if let Some(name) = self.known_helper(&key) {
            return name;
        }
        let mut name = format!("Dyn{}", self.tcx.item_name(of.def_id));
        for arg in of.args.types() {
            name.push_str(&format!("_{}", self.short(arg)));
        }
        let name = self.reserve_helper(key, name);
        self.objects.insert(name.clone(), Object::default());
        name
    }

    /// Find the functions that the methods called on a `dyn Trait` stand for. Whether there are new ones.
    pub fn fill_objects(&mut self) -> bool {
        let mut found = false;
        for (name, object) in self.objects.clone() {
            for (method, &(def, args)) in &object.methods {
                for (variant, &(t, _)) in &object.variants {
                    let key = (method.clone(), variant.clone());
                    if object.arms.contains_key(&key) {
                        continue;
                    }
                    let made = self.arm(def, args, t);
                    let function = made.unwrap_or_else(|error| {
                        // Whatever calls it is refused too.
                        let function = format!("{method}.{variant}");
                        self.errors.push(error);
                        self.failed.insert(function.clone());
                        function
                    });
                    self.objects.get_mut(&name).unwrap().arms.insert(key, function);
                    found = true;
                }
            }
        }
        found
    }

    /// The function that a method is for one type.
    fn arm(&mut self, def: DefId, args: GenericArgsRef<'tcx>, t: Ty<'tcx>) -> R<String> {
        let tcx = self.tcx;
        let span = tcx.def_span(def);
        let args = tcx.mk_args_from_iter(std::iter::once(t.into()).chain(args.iter().skip(1)));
        let found = ty::Instance::try_resolve(tcx, self.env(), def, args).ok().flatten();
        let Some(ty::Instance { def: ty::InstanceKind::Item(def), args }) = found else {
            return no(span, "a method of a `dyn` that is not known");
        };
        let sig = self.signature(def, args);
        if !def.is_local() || self.expands(&sig) || self.lends(sig.output()) || self.carries(sig.output()) {
            return no(span, "calling a function without a Blood form through a `dyn`");
        }
        if sig.inputs().first().is_some_and(|&t| !self.function_places(t).is_empty()) {
            return self.beside_receiver(def, args, span);
        }
        self.lone_instance(def, args, span)
    }

    /// Write the enums and their methods, when all is known that they need.
    pub fn write_objects(&mut self) {
        for (name, object) in self.objects.clone() {
            if object.variants.is_empty() {
                self.drop_unmade(&name);
                continue;
            }
            let list: String =
                object.variants.iter().map(|(variant, (_, of))| format!("{variant}(view {of})\n")).collect();
            self.type_text.insert(
                name.clone(),
                format!("/// What a reference to a `{name}` refers to.\n@derive(Copy)\npub enum {name} {{\n{list}}}\n"),
            );
            for (method, &(def, args)) in &object.methods {
                let arms = object
                    .variants
                    .iter()
                    .map(|(v, (t, _))| (v.as_str(), *t, &object.arms[&(method.clone(), v.clone())]));
                match self.dispatch(method, def, args, arms.collect()) {
                    Ok(made) => self.fns.push(made),
                    Err(error) => {
                        self.errors.push(error);
                        self.failed.insert(method.clone());
                    }
                }
            }
        }
    }

    /// Nothing here becomes a `name`, so what mentions it depends on its caller.
    fn drop_unmade(&mut self, name: &str) {
        let mentions = |text: &str| {
            let word = |c: char| c.is_alphanumeric() || c == '_';
            text.match_indices(name)
                .any(|(at, _)| !text[..at].ends_with(word) && !text[at + name.len()..].starts_with(word))
        };
        // A type that holds one can't be made either.
        let gone: Vec<String> = self.type_text.iter().filter(|(_, text)| mentions(text)).map(|t| t.0.clone()).collect();
        for of in &gone {
            self.type_text.remove(of);
        }
        let used: Vec<String> = (self.fns.iter())
            .filter(|f| [&f.head, &f.result, &f.body].iter().any(|text| mentions(text)))
            .map(|f| f.name.clone())
            .collect();
        self.uncall(&used);
        gone.iter().for_each(|of| self.drop_unmade(of));
    }

    fn dispatch(
        &mut self,
        name: &str,
        def: DefId,
        args: GenericArgsRef<'tcx>,
        arms: Vec<(&str, Ty<'tcx>, &String)>,
    ) -> R<FnOut> {
        let span = self.tcx.def_span(def);
        let sig = self.signature(def, args);
        let mut params = Vec::new();
        let mut given = Vec::new();
        // The functions beside the object, each for one type.
        let mut functions = Vec::new();
        for (i, &t) in sig.inputs().iter().enumerate() {
            let shown = if i == 0 { "x".to_owned() } else { format!("a{i}") };
            if let Some((inputs, output)) = self.dyn_signature(self.called_type(t)) {
                params.push(self.callable_param(&shown, &inputs, output, span)?);
                given.push(shown);
                continue;
            }
            let (mode, text) = self.param_type(t, span)?;
            params.push(format!("{mode}{shown}: {text}"));
            given.push(format!("{mode}{shown}"));
            if i == 0 {
                for beside in self.object_functions(t.peel_refs()) {
                    let (inputs, output) = self.dyn_signature(self.called_type(beside.of)).unwrap();
                    let shown = format!("f{}", functions.len());
                    params.push(self.callable_param(&shown, &inputs, output, span)?);
                    functions.push((beside.holder, shown));
                }
            } else if self.carries(t) {
                return no(span, "a method of a `dyn` that takes a function in another value");
            }
        }
        let result =
            if sig.output().is_unit() { String::new() } else { format!(" -> {}", self.ty(sig.output(), span)?) };
        let mut lines = vec!["match x {".to_owned()];
        for (variant, of, function) in &arms {
            let own = functions.iter().filter(|(holder, _)| holder == of).map(|(_, shown)| shown.clone());
            let given: Vec<_> = std::iter::once("v".to_owned()).chain(own).chain(given[1..].iter().cloned()).collect();
            lines.push(format!(".{variant}(v) => {function}({})", given.join(", ")));
        }
        lines.push("}".into());
        Ok(FnOut {
            name: name.to_owned(),
            head: format!("pub fn {name}({})", params.join(", ")),
            result,
            body: braces(&lines),
            calls: arms.into_iter().map(|(.., f)| f.clone()).collect(),
            needs: BTreeSet::new(),
        })
    }

    /// A parameter of a Blood function that is a function itself.
    pub fn callable_param(&mut self, name: &str, inputs: &[Ty<'tcx>], output: Ty<'tcx>, span: Span) -> R<String> {
        if inputs.iter().any(|&t| self.carries(t)) {
            return no(span, "a closure that takes a struct with a `&mut` field");
        }
        // Else Blood would take the result for a view of the arguments.
        let apart = self.refers(output) && !inputs.iter().any(|&t| self.refers(t));
        let inputs = inputs
            .iter()
            .map(|&t| match self.dyn_signature(self.called_type(t)) {
                Some((inputs, output)) => {
                    let shown = self.callable_param("", &inputs, output, span)?;
                    Ok(shown.trim_start_matches(": ").to_owned())
                }
                None => self.param_type(t, span).map(|(m, t)| format!("{m}{t}")),
            })
            .collect::<R<Vec<_>>>()?;
        let from = if apart && !name.is_empty() { format!(" from {{ {name} }}") } else { String::new() };
        Ok(format!("{name}: ({}) -> {}{from}", inputs.join(", "), self.ty(output, span)?))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// A method that gives the same `Option` of a function, but for the references and boxes.
    pub fn same_option(&mut self, method: &str, of: ExprId, t: Ty<'tcx>) -> R<Option<String>> {
        let same = matches!(method, "as_ref" | "as_mut" | "as_deref" | "as_deref_mut" | "copied" | "cloned");
        if !same || self.tr.function_places(t).is_empty() {
            return Ok(None);
        }
        self.place(self.borrowed_arg(of)).map(Some)
    }

    /// `option.map(|x| &x.function)`, where the struct in the `Option` has its function beside it, and
    /// `option.map(|f| f.as_ref())` for a box.
    pub fn function_within(
        &mut self,
        args: &[ExprId],
        whole: Ty<'tcx>,
        output: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        if self.tr.maybe_signature(output).is_none() || self.tr.function_places(whole).is_empty() {
            return Ok(None);
        }
        let place = self.val(args[0])?;
        if !self.is_path(&place) {
            return no(span, "a function of a struct that is no variable");
        }
        let clo = self.closure_of(args[1])?;
        let item = crate::models::generic_first(whole);
        // It only says where the function is, so nothing of it stays.
        let (_, token) = self.buffer(|cx| {
            cx.apply_with(&clo, vec![(place.clone(), item)], span, |cx, body| match cx.leads_to_function(body) {
                true => cx.function_token(body),
                false => no(span, "a function that a closure works out"),
            })
        })?;
        let found = self.function_of(&token, output, span)?;
        let name =
            self.temp("given", "Option<()>", &format!("if {place} is .Some(_) {{ .Some(()) }} else {{ .None }}"));
        self.functions.insert(name.clone(), found);
        Ok(Some(name))
    }

    /// The function in `option?`.
    pub fn function_or_return(&mut self, scrutinee: ExprId, span: Span) -> R<Clo<'tcx>> {
        let ExprKind::Call { args, .. } = &self.thir.clone()[self.peel(scrutinee)].kind else {
            return no(span, "`?`");
        };
        if self.tr.maybe_signature(self.et(args[0])).is_none() {
            return no(span, "a computed function value");
        }
        let text = self.val(args[0])?;
        let Some(clo) = self.function_at(&text) else { return no(span, "a function that is not known here") };
        let (lines, _) = self.buffer(|cx| cx.return_(Some(".None".into()), span))?;
        self.push(format!("if {text} is .None {}", braces(&lines)));
        Ok(clo)
    }

    /// Whether this only names a part of a variable.
    fn leads_to_function(&self, e: ExprId) -> bool {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => true,
            ExprKind::Field { lhs: of, .. }
            | ExprKind::Borrow { arg: of, .. }
            | ExprKind::Deref { arg: of }
            | ExprKind::PointerCoercion { source: of, .. } => self.leads_to_function(*of),
            ExprKind::Block { block } => {
                let block = &self.thir[*block];
                block.stmts.is_empty() && block.expr.is_some_and(|e| self.leads_to_function(e))
            }
            ExprKind::Call { fun, args, .. } => self.lends_box(*fun, args) && self.leads_to_function(args[0]),
            _ => false,
        }
    }

    /// Whether this is `as_ref` or `as_mut` of the box of a function.
    pub fn lends_box(&self, fun: ExprId, args: &[ExprId]) -> bool {
        let &[of] = args else { return false };
        let of = self.et(of).peel_refs();
        of.boxed_ty().is_some_and(|t| self.tr.is_callable(t))
            && matches!(*self.et(fun).kind(), ty::FnDef(def, _)
                if ["std::convert::AsRef::as_ref", "std::convert::AsMut::as_mut"].contains(&self.tr.path(def).as_str()))
    }

    /// Whether this is `Box::new`.
    pub fn is_box_new(&self, fun: ExprId) -> bool {
        matches!(*self.et(fun).kind(), ty::FnDef(def, _) if self.tr.path(def) == "std::boxed::Box::<T>::new")
    }

    /// A text that stands for a function until it is called or passed on.
    pub fn function_token(&mut self, e: ExprId) -> R<String> {
        let clo = self.closure_of(e)?;
        if let Clo::Param { name, .. } = &clo {
            let name = name.clone();
            self.functions.insert(name.clone(), clo);
            return Ok(name);
        }
        let token = format!("function#{}", self.functions.len());
        self.functions.insert(token.clone(), clo);
        Ok(token)
    }

    /// A text that stands for the iterator that a closure is given.
    pub fn iterator_token(&mut self, e: ExprId) -> R<String> {
        let mut pipe = self.pipeline(e)?;
        self.keep_pipe(&mut pipe, true)?;
        let token = format!("iterator#{}", self.iterators.len());
        self.iterators.insert(token.clone(), pipe);
        Ok(token)
    }

    /// The function that such a text, or a parameter's name, stands for.
    pub fn function_of(&mut self, token: &str, t: Ty<'tcx>, span: Span) -> R<Clo<'tcx>> {
        match self.function_at(token) {
            Some(clo) => Ok(clo),
            None if is_name(token) => self.closure_type(t.peel_refs(), token.to_owned(), span),
            None => no(span, "a function value that is not known here"),
        }
    }

    /// The function that is known to belong to the text of an `Option<&dyn Fn>`.
    pub fn function_at(&self, text: &str) -> Option<Clo<'tcx>> {
        self.functions.get(&bare(text)).cloned()
    }

    /// Note that `new` takes the value of `old`.
    pub fn same_function(&mut self, old: &str, new: &str) {
        let old = bare(old);
        let within = |key: &str| {
            let part = key.strip_prefix(&old)?;
            (part.is_empty() || part.starts_with('.')).then(|| format!("{new}{part}"))
        };
        let more: Vec<_> = self.functions.iter().filter_map(|(k, clo)| Some((within(k)?, clo.clone()))).collect();
        self.functions.extend(more);
    }

    /// `Some(f)` or `None` for an `Option<&dyn Fn>`, in a variable that has the function.
    pub fn maybe_function(&mut self, f: Option<ExprId>, t: Ty<'tcx>, span: Span) -> R<String> {
        let Some(f) = f else {
            let shown = self.tr.ty(t, span)?;
            let name = self.temp("given", &shown, ".None");
            for (part, sig) in self.tr.function_places(t) {
                let clo = self.missing_function(sig, span)?;
                self.functions.insert(format!("{name}{part}"), clo);
            }
            return Ok(name);
        };
        if self.tr.maybe_signature(t).is_none() {
            let shown = self.tr.ty(t, span)?;
            let value = self.val(f)?;
            let name = self.temp("given", &shown, &format!(".Some({value})"));
            self.same_function(&value, &name);
            return Ok(name);
        }
        let clo = self.closure_of(f)?;
        let name = self.temp("given", "Option<()>", ".Some(())");
        self.functions.insert(name.clone(), clo);
        Ok(name)
    }

    /// `place = Some(f)` where there was no function yet. So whatever the place has later is this
    /// function or none, on all ways through the code.
    pub fn assign_function(&mut self, lhs: ExprId, rhs: ExprId, span: Span) -> R<()> {
        let value = self.val(rhs)?;
        let place = self.place(lhs)?;
        let (Some(old), Some(new)) = (self.function_at(&place), self.function_at(&value)) else {
            return no(span, "assigning a function here");
        };
        let of = place.split('.').next().unwrap_or("").to_owned();
        let given = self.params.iter().any(|(name, t)| *name == of && t.is_ref());
        let fixed = !self.loops.is_empty() || self.is_in_closure() || given || !self.is_path(&place);
        if fixed || !is_missing(&old) && !is_missing(&new) || self.tr.maybe_signature(self.et(lhs)).is_none() {
            return no(span, "assigning a function here");
        }
        self.push(format!("{place} = {value}"));
        if !is_missing(&new) {
            self.functions.insert(place, new);
        }
        Ok(())
    }

    /// The type whose functions go with a value: what an `Ok` has.
    fn payload(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        match t.kind() {
            ty::Adt(_, args) if self.tr.adt_is(t, "Result") => args.type_at(0),
            _ => t,
        }
    }

    /// Note the functions of a value that leaves the function `id`, which is written out.
    pub fn leaves_with(&mut self, id: u32, text: &str) {
        let Some(t) = self.output().map(|t| self.payload(t)) else { return };
        if self.tr.function_places(t).is_empty() || text == ".None" || text.starts_with(".Err(") {
            return;
        }
        let inner = [".Ok(", ".Some("].iter().find_map(|v| text.strip_prefix(v)?.strip_suffix(')'));
        let of = bare(inner.unwrap_or(text));
        let parts = self.tr.function_places(t).into_iter();
        let found = parts.map(|(part, _)| Some((part.clone(), self.function_at(&format!("{of}{part}"))?))).collect();
        self.ways_out.entry(id).or_default().push(found);
    }

    /// The variable for what the function `id` gives, if each way out has the same functions or none.
    pub fn left_with(&mut self, id: u32, text: &str, output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some(ways) = self.ways_out.remove(&id) else { return Ok(None) };
        let Some(ways) = ways.into_iter().collect::<Option<Vec<_>>>() else { return Ok(None) };
        let mut known: BTreeMap<String, Clo<'tcx>> = BTreeMap::new();
        for (part, clo) in ways.into_iter().flatten() {
            let Clo::Param { name, .. } = &clo else {
                // It may use what is gone by now.
                return Ok(None);
            };
            match known.get(&part) {
                Some(Clo::Param { name: old, .. }) if old == name || is_missing(&clo) => {}
                Some(old) if !is_missing(old) => return Ok(None),
                _ => _ = known.insert(part, clo),
            }
        }
        let shown = self.tr.ty(output, span)?;
        let name = self.temp("left", &shown, text);
        for (part, clo) in known {
            self.functions.insert(format!("{name}{part}"), clo);
        }
        Ok(Some(self.passed(&name, output)))
    }

    /// What `unwrap` or `?` gives, in a variable that has the functions of `subject`.
    pub fn with_functions(&mut self, subject: &str, text: String, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.function_places(t).is_empty() || self.tr.is_function_ref(t) {
            return Ok(text);
        }
        let shown = self.tr.ty(t, span)?;
        let name = self.temp("asked", &shown, &text);
        self.same_function(subject, &name);
        Ok(if self.tr.is_copy(t) { name } else { self.passed(&name, t) })
    }

    /// `cond.then_some(f)` for a `&dyn Fn`.
    pub fn function_if(&mut self, cond: ExprId, f: ExprId) -> R<String> {
        let cond = self.val(cond)?;
        let name = self.temp("given", "Option<()>", &format!("if {cond} {{ .Some(()) }} else {{ .None }}"));
        let clo = self.closure_of(f)?;
        self.functions.insert(name.clone(), clo);
        Ok(name)
    }

    /// What is passed as the function where there is none.
    pub fn missing_function(&mut self, (inputs, output): Signature<'tcx>, span: Span) -> R<Clo<'tcx>> {
        let mut names = Vec::new();
        for (i, &t) in inputs.iter().enumerate() {
            if self.tr.is_callable(t) || self.tr.carries(t) {
                return no(span, "an `Option` of a function that takes this");
            }
            let (mode, shown) = self.tr.param_type(t, span)?;
            names.push(format!("{mode}_a{i}: {shown}"));
        }
        let shown = self.tr.ty(output, span)?;
        let key = format!("no function ({}) -> {shown}", names.join(", "));
        let name = self.tr.helper(key, MISSING.into(), |_, name| {
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("/// Stands for the function where there is none.\nfn {name}({})", names.join(", ")),
                result: format!(" -> {shown} from {{}}"),
                body: braces(&[format!("rs.panic<{shown}>(\"no function\")")]),
                calls: BTreeSet::new(),
                needs: BTreeSet::new(),
            })
        })?;
        self.calls.insert(name.clone());
        Ok(Clo::Param { name, inputs, output })
    }

    /// A tuple with a `&dyn Fn` in it, in a variable that has the function.
    pub fn function_tuple(&mut self, fields: &[ExprId], t: Ty<'tcx>, span: Span) -> R<String> {
        let texts = self.operands(fields, |cx, _, e| match cx.et(e) {
            t if cx.tr.is_callable(t) => cx.function_token(e),
            _ => cx.val(e),
        })?;
        let shown: Vec<_> = (texts.iter().zip(fields))
            .map(|(text, &e)| if self.tr.is_callable(self.et(e)) { "()" } else { text })
            .collect();
        let of = self.tr.ty(t, span)?;
        let name = self.temp("given", &of, &format!("({})", shown.join(", ")));
        for (i, text) in texts.iter().enumerate() {
            self.same_function(text, &format!("{name}.{i}"));
        }
        Ok(name)
    }

    /// The parameters beside the parameter `name` for the functions in it.
    pub fn function_params(&mut self, name: &str, t: Ty<'tcx>, span: Span) -> R<Vec<String>> {
        let mut out = Vec::new();
        for (part, (inputs, output)) in self.tr.function_places(t) {
            let call = self.fresh(&format!("{name}{}_call", part.replace('.', "_")));
            out.push(self.tr.callable_param(&call, &inputs, output, span)?);
            self.functions.insert(format!("{name}{part}"), Clo::Param { name: call, inputs, output });
        }
        Ok(out)
    }

    /// The functions to pass beside the value in `text`.
    pub fn function_args(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> R<Vec<String>> {
        let mut out = Vec::new();
        for (part, _) in self.tr.function_places(t) {
            // A tuple may be passed as its parts.
            let place = match (crate::exprs::split_tuple(text), part.get(1..2).and_then(|i| i.parse::<usize>().ok())) {
                (Some(parts), Some(i)) if i < parts.len() => format!("{}{}", parts[i], &part[2..]),
                _ => format!("{}{part}", bare(text)),
            };
            let Some(clo) = self.function_at(&place) else {
                return no(span, format!("a `{t}` whose function is not known here"));
            };
            out.push(self.closure_text(&clo, span)?);
        }
        Ok(out)
    }

    /// Such a text as Blood's closure; any other text as it is.
    pub fn function_text(&mut self, text: &str, span: Span) -> R<String> {
        match self.functions.get(text).cloned() {
            Some(clo) => self.closure_text(&clo, span),
            None => Ok(text.to_owned()),
        }
    }

    /// A `&T` as a `&dyn Trait`.
    pub fn object(&mut self, source: ExprId, t: Ty<'tcx>, span: Span) -> R<String> {
        let ty::Ref(_, of, ty::Mutability::Not) = t.kind() else {
            return no(span, format!("`{t}`, which changes a value of a type that is not known"));
        };
        let name = self.tr.object_name(*of);
        let ty::Ref(_, from, _) = *self.et(source).kind() else { return no(span, format!("a `{t}` from this")) };
        if self.tr.is_object(from) {
            if self.tr.object_name(from) != name {
                return no(span, "a `dyn` of a trait as one of another");
            }
            return self.val(source);
        }
        let list = from.is_ref() && (from.peel_refs().is_slice() || from.peel_refs().is_str());
        if from.is_ref() && !list
            || matches!(from.kind(), ty::Dynamic(..))
            || self.tr.carries(from) && !self.goes_beside(from, *of)
        {
            return no(span, format!("a `{from}` as a `{t}`"));
        }
        let shown = self.tr.ty(from, span)?.trim_start_matches("view ").to_owned();
        let variant: String = shown.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
        let variant = format!("Of{}{}", variant[..1].to_uppercase(), &variant[1..]);
        let known = &mut self.tr.objects.get_mut(&name).unwrap().variants;
        match known.get(&variant) {
            Some((_, other)) if *other != shown => {
                return no(span, format!("telling `{from}` from another type in a `{t}`"));
            }
            _ => known.insert(variant.clone(), (self.tr.tcx.erase_and_anonymize_regions(from), shown.clone())),
        };
        let mut text = self.val(source)?;
        if !self.is_path(&text) {
            text = self.temp("object", &shown, &text);
        }
        self.object_beside(format!("{name}.{variant}({text})"), &text, from, *of, span)
    }

    /// A method called on a `&dyn Trait`.
    pub fn object_call(&mut self, def: DefId, generic: GenericArgsRef<'tcx>, args: &[ExprId], span: Span) -> R<String> {
        let sig = self.tr.signature(def, generic);
        let receiver = sig.inputs()[0];
        if receiver.ref_mutability() != Some(ty::Mutability::Not) || !self.tr.is_object(receiver.peel_refs()) {
            return no(span, format!("a method that takes a `{receiver}`"));
        }
        let output = sig.output();
        if self.tr.stores_views(sig.inputs()) || sig.inputs().iter().any(|&t| self.tr.gives_back(t, output)) {
            return no(span, "a method of a `dyn` that can keep or give back a view that it is given");
        }
        let object = self.tr.object_name(receiver.peel_refs());
        let name = format!("{object}.{}", crate::tr::safe(self.tr.tcx.item_name(def).as_str()));
        let generic = self.tr.tcx.erase_and_anonymize_regions(generic);
        self.tr.objects.get_mut(&object).unwrap().methods.insert(name.clone(), (def, generic));
        self.calls.insert(name.clone());
        let inputs = sig.inputs().to_vec();
        let mut texts = self.operands(args, |cx, i, e| cx.arg(e, inputs[i]))?;
        self.copied_beside(args, &mut texts, &inputs);
        let beside = self.function_args(&texts[0], receiver, span)?;
        texts.splice(1..1, beside);
        Ok(format!("{name}({})", texts.join(", ")))
    }
}
