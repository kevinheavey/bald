//! Brackets and inherent method calls have different temporary scopes.
//! Identify only dead storage for an address-unobserved, single-use
//! operand. No other lifetime, access, drop or unwind edge may disappear.
use super::{DefKind, TyCtxt, slice_output, ty};
use rustc_middle::mir::{
    Body, Local, LocalKind, Location, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
    pretty::MirWriter,
    visit::{
        MutatingUseContext as Mut, NonMutatingUseContext as Read, NonUseContext as Marker, PlaceContext as Use, Visitor,
    },
};
use std::collections::HashMap;

#[derive(Default)]
struct Occurrences(HashMap<Local, Vec<(Use, Location)>>);
impl<'tcx> Visitor<'tcx> for Occurrences {
    fn visit_local(&mut self, local: Local, context: Use, location: Location) {
        self.0.entry(local).or_default().push((context, location));
    }
}

impl Occurrences {
    fn single(&self, local: Local, at: Location, moved: bool) -> Option<Location> {
        let (mut live, mut dead, mut write, mut read) = (0, 0, None, 0);
        for &(context, pos) in self.0.get(&local)? {
            match context {
                Use::NonUse(Marker::StorageLive) => live += 1,
                Use::NonUse(Marker::StorageDead) => dead += 1,
                Use::MutatingUse(Mut::Store | Mut::Call) if write.is_none() => write = Some(pos),
                Use::NonMutatingUse(Read::Move) if pos == at && moved => read += 1,
                Use::NonMutatingUse(Read::Projection) | Use::MutatingUse(Mut::Projection) if pos == at && !moved => {
                    read += 1
                }
                // Includes addressing the local, debug bindings and
                // projections other than the known receiver dereference.
                _ => return None,
            }
        }
        if (live, dead, read) == (1, 1, 1) { write } else { None }
    }
}

fn target<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, func: &Operand<'tcx>) -> Option<(String, String)> {
    let ty::FnDef(def, args) = func.ty(&body.local_decls, tcx).kind() else { return None };
    if tcx.def_kind(*def) != DefKind::AssocFn {
        return None;
    }
    let name = tcx.item_name(*def);
    let args = args.skip_binder();
    let (owner, op) = if let Some(tr) = tcx.trait_of_assoc(*def) {
        let op = if Some(tr) == tcx.lang_items().index_trait() || Some(tr) == tcx.lang_items().index_mut_trait() {
            name.as_str()
        } else {
            let op = name.as_str().strip_prefix("__bald_row_")?;
            if !super::element_index::generated(tcx, tr, args, op) {
                return None;
            }
            let receiver = ty::Ty::new_slice(tcx, args.type_at(1));
            return Some((super::element_index::key(tcx, receiver, args.type_at(0))?, op.into()));
        };
        return Some((super::element_index::key(tcx, args.type_at(0), args.type_at(1))?, op.into()));
    } else {
        let op = name.as_str().strip_prefix("__bald_row_")?;
        let imp = tcx.inherent_impl_of_assoc(*def)?;
        (tcx.type_of(imp).instantiate(tcx, args).skip_norm_wip(), op)
    };
    Some((slice_output::key(tcx, owner)?, op.to_owned()))
}

fn selector<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    if ty == tcx.types.usize {
        return true;
    }
    let ty::Adt(adt, args) = ty.kind() else { return false };
    let lang = tcx.lang_items();
    let id = Some(adt.did());
    if id == lang.range_full_struct() {
        return args.is_empty();
    }
    [
        lang.range_struct(),
        lang.range_from_struct(),
        lang.range_to_struct(),
        lang.range_inclusive_struct(),
        lang.range_to_inclusive_struct(),
    ]
    .contains(&id)
        && args.len() == 1
        && args.type_at(0) == tcx.types.usize
}

fn candidates<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Vec<(String, String, usize, Local)> {
    let mut proofs = Vec::new();
    let mut occurrences = None;
    let temporary = |local| {
        body.local_kind(local) == LocalKind::Temp
            && !body
                .var_debug_info
                .iter()
                .any(|v| matches!(v.value, rustc_middle::mir::VarDebugInfoContents::Place(p) if p.local == local))
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let TerminatorKind::Call { func, args, .. } = &data.terminator().kind else { continue };
        let Some((key, op)) = target(tcx, body, func) else { continue };
        if args.len() != 2 {
            continue;
        }
        let uses = occurrences.get_or_insert_with(|| {
            let mut uses = Occurrences::default();
            uses.visit_body(body);
            uses
        });
        let call = Location { block, statement_index: data.statements.len() };
        for (position, arg) in args.iter().enumerate() {
            let Operand::Move(place) = arg.node else { continue };
            let Some(local) = place.as_local() else { continue };
            let Some(def) = uses.single(local, call, true) else { continue };
            let ty = body.local_decls[local].ty;
            let simple_id = position == 1
                && key.starts_with("element:")
                && matches!(ty.kind(), ty::Adt(adt, args) if args.is_empty() && adt.is_struct())
                && tcx.type_is_copy_modulo_regions(ty::TypingEnv::fully_monomorphized(), ty);
            if !temporary(local) || !(if position == 0 { ty.is_ref() } else { simple_id || selector(tcx, ty) }) {
                continue;
            }
            proofs.push((key.clone(), op.clone(), position, local));
            // A call returning &mut V can also produce a temporary that
            // is used exactly once, to reborrow its referent for index.
            if position == 0
                && let Some(s) = body.basic_blocks[def.block].statements.get(def.statement_index)
                && let StatementKind::Assign(pair) = &s.kind
                && pair.0.as_local() == Some(local)
                && let Rvalue::Ref(_, _, source) = &pair.1
                && matches!(&source.projection[..], [ProjectionElem::Deref])
                && temporary(source.local)
                && body.local_decls[source.local].ty.is_ref()
                && uses.single(source.local, def, false).is_some()
            {
                proofs.push((key.clone(), op.clone(), 2, source.local));
            }
        }
    }
    proofs
}

pub(super) fn inspect(tcx: TyCtxt<'_>, listing: &str) {
    let writer = MirWriter::new(tcx);
    let mut headers = HashMap::new();
    let mut offset = 0;
    for (line, s) in listing.split_inclusive('\n').enumerate() {
        if s.starts_with("fn ") {
            headers.entry(s).and_modify(|v| *v = None).or_insert(Some((line, offset)));
        }
        offset += s.len();
    }
    for &id in tcx.mir_keys(()) {
        if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) || tcx.is_const_fn(id) {
            continue;
        }
        let body = tcx.instance_mir(ty::InstanceKind::Item(id.to_def_id()));
        let proofs = candidates(tcx, body);
        if proofs.is_empty() {
            continue;
        }
        // Bind each typed fact to the exact function and line we print.
        // Ambiguous functions and unrecognized rustc formats fail closed.
        let mut buf = Vec::new();
        writer.write_mir_fn(body, &mut buf).expect("printing slice MIR");
        let rendered = std::str::from_utf8(&buf).unwrap();
        let Some(first) = rendered.split_inclusive('\n').next() else { continue };
        let Some(&Some((start, offset))) = headers.get(first) else { continue };
        if !listing[offset..].starts_with(rendered) {
            continue;
        }
        for (key, op, role, local) in proofs {
            let marker = format!("        StorageDead({local:?});");
            let mut lines = rendered.lines().enumerate().filter(|(_, l)| *l == marker);
            if let Some((i, _)) = lines.next()
                && lines.next().is_none()
            {
                println!("dead-operand\t{key}\t{op}\t{role}\t{start}\t{local:?}\t{}", start + i);
            }
        }
    }
}
