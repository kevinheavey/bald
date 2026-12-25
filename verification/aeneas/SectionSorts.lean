import LayoutScriptInputOrder
import PartialLoop

/-! How SORT and its relatives in a linker script order two input sections. -/
open Aeneas Aeneas.Std Result
namespace SectionSorts
open PartialLoop (bound)
open bald_layout_script_input_order bald_layout_script_input_order.bald_script_sort_kind
set_option linter.unusedSimpArgs false

/-- The order of two names as texts: the first different byte decides, then the length. -/
def text (a b : List Std.U8) : Ordering :=
  (List.zip a b).foldr (fun p rest => (compare p.1.val p.2.val).then rest) (compare a.length b.length)

/-- By name, or backwards. -/
def names (reverse : Bool) (a b : List Std.U8) : Ordering := if reverse then text b a else text a b
/-- The strictest alignment first. -/
def aligned (a b : Std.U64) : Ordering := compare b.val a.val
/-- By the numbers of the constructors, and by name if a section has none or both have the same. -/
def numbered (reverse : Bool) (a b : List Std.U8) (p q : Option Std.U32) : Ordering :=
  match p,q with
  | some p,some q => (if reverse then compare q.val p.val else compare p.val q.val).then (names reverse a b)
  | _,_ => names reverse a b

/-- One order of LLD. Two sections that REVERSE or no word orders are equal. -/
def lld (word : SectionOrder) (a b : List Std.U8) (x y : Std.U64) (p q : Std.I64) : Ordering :=
  match word with
  | .Name => names false a b
  | .Alignment => aligned x y
  | .Priority => compare p.val q.val
  | .None | .Reverse => .eq

/-- `p` and `q` are the numbers of the two names, as GNU ld reads them and as LLD does. -/
def order (kind : SortKind) (a b : List Std.U8) (x y : Std.U64) (p q : Option Std.U32) (p' q' : Std.I64) : Ordering :=
  match kind with
  | .None => .eq
  | .ByName => names false a b
  | .ByNameReverse => names true a b
  | .ByAlignment | .ByAlignmentWithReverse => aligned x y
  | .ByInitPriority => numbered false a b p q
  | .ByInitPriorityReverse => numbered true a b p q
  | .ByNameThenAlignment => (names false a b).then (aligned x y)
  | .ByAlignmentThenName => (aligned x y).then (names false a b)
  | .ByNameReverseThenAlignment => (names true a b).then (aligned x y)
  | .ByAlignmentThenNameReverse => (aligned x y).then (names true a b)
  | .Lld .None _ => .eq
  | .Lld .Reverse inner => (match inner with | some word => lld word a b x y p' q' | none => .eq).swap
  | .Lld outer inner => (lld outer a b x y p' q').then (match inner with | some word => lld word a b x y p' q' | none => .eq)

private theorem texts (a b : Slice Std.U8) : Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b = ok (text a.val b.val) := by
  unfold Slice.Insts.CoreCmpOrd.cmp text
  generalize compare a.val.length b.val.length = last
  induction List.zip a.val b.val with
  | nil => rfl
  | cons p more ih =>
    rw [List.foldr_cons,ih,List.foldr_cons]
    simp only [core.cmp.OrdU8,core.cmp.impls.OrdU8.cmp,bind_ok,bind_tc_ok]
    cases h : compare p.1.val p.2.val <;> simp_all

private theorem by_name (a b : Slice Std.U8) (r : Bool) :
    compare_sections.closure.Insts.CoreOpsFunctionFnTupleBoolOrdering.call (b,a) r = ok (names r a.val b.val) := by
  cases r
  · exact texts a b
  · exact texts b a

private theorem by_alignment (x y : Std.U64) : compare_sections.closure_1.Insts.CoreOpsFunctionFnTupleOrdering.call (y,x) () = ok (aligned x y) := rfl

private theorem by_number {a b : Slice Std.U8} {p q : Option Std.U32} (first : init_priority_of a = ok p) (second : init_priority_of b = ok q) (r : Bool) :
    compare_sections.closure_2.Insts.CoreOpsFunctionFnTupleBoolOrdering.call (a,b,(b,a)) r = ok (numbered r a.val b.val p q) := by
  change (init_priority_of a >>= fun o => init_priority_of b >>= fun o1 => _) = _
  rw [first]; simp only [bind_ok,bind_tc_ok]
  rw [second]; simp only [bind_ok,bind_tc_ok]
  cases p with
  | none => exact by_name a b r
  | some p => cases q with
    | none => exact by_name a b r
    | some q =>
      have next : ∀ o, core.cmp.Ordering.then_with compare_sections.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering o ((b,a),r) =
          ok (o.then (names r a.val b.val)) := fun o => by
        cases o with
        | eq => exact by_name a b r
        | lt => rfl
        | gt => rfl
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok,bind_tc_ok] <;> exact next _

/-- **The order of two sections that one pattern matched.** Equal ones keep the order of the input. -/
theorem order_exact {kind : SortKind} {a b : Slice Std.U8} {x y : Std.U64}
    {p q : Option Std.U32} {p' q' : Std.I64} (first : init_priority_of a = ok p) (second : init_priority_of b = ok q)
    (first' : lld_priority a = ok p') (second' : lld_priority b = ok q') :
    compare_sections kind (a,x) (b,y) = ok (order kind a.val b.val x y p q p' q') := by
  have word (w : SectionOrder) : compare_sections.closure_5.Insts.CoreOpsFunctionFnTupleSectionOrderOrdering.call ((b,a),(y,x),a,b) w =
      ok (lld w a.val b.val x y p' q') := by
    cases w with
    | Name => exact by_name a b false
    | Priority =>
      change (lld_priority a >>= fun i => lld_priority b >>= fun j => _) = _
      rw [first']; simp only [bind_ok,bind_tc_ok]
      rw [second']; simp only [bind_ok,bind_tc_ok]; rfl
    | _ => rfl
  have maybe (inner : Option SectionOrder) : core.option.Option.map_or compare_sections.closure_5.Insts.CoreOpsFunctionFnOnceTupleSectionOrderOrdering
      inner Ordering.eq ((b,a),(y,x),a,b) = ok (match inner with | some word => lld word a.val b.val x y p' q' | none => .eq) := by
    cases inner with
    | none => rfl
    | some w =>
      change (compare_sections.closure_5.Insts.CoreOpsFunctionFnTupleSectionOrderOrdering.call ((b,a),(y,x),a,b) w >>= _ >>= _) = _
      rw [word w]; simp only [bind_ok,bind_tc_ok]; rfl
  have stage (o : Ordering) : core.cmp.Ordering.then_with compare_sections.closure_3.Insts.CoreOpsFunctionFnOnceTupleOrdering o (b,a) =
      ok (o.then (names false a.val b.val)) := by
    cases o with
    | eq => exact by_name a b false
    | _ => rfl
  have back (o : Ordering) : core.cmp.Ordering.then_with compare_sections.closure_4.Insts.CoreOpsFunctionFnOnceTupleOrdering o (b,a) =
      ok (o.then (names true a.val b.val)) := by
    cases o with
    | eq => exact by_name a b true
    | _ => rfl
  have align_ (o : Ordering) : core.cmp.Ordering.then_with compare_sections.closure_1.Insts.CoreOpsFunctionFnOnceTupleOrdering o (y,x) =
      ok (o.then (aligned x y)) := by
    cases o with
    | eq =>
      change (compare_sections.closure_1.Insts.CoreOpsFunctionFnTupleOrdering.call (y,x) () >>= _ >>= _) = _
      rw [by_alignment]; simp only [bind_ok,bind_tc_ok]; rfl
    | _ => rfl
  have last (o : Ordering) (inner : Option SectionOrder) : core.cmp.Ordering.then_with compare_sections.closure_6.Insts.CoreOpsFunctionFnOnceTupleOrdering o
      (inner,((b,a),(y,x),a,b)) = ok (o.then (match inner with | some word => lld word a.val b.val x y p' q' | none => .eq)) := by
    cases o with
    | eq => exact maybe inner
    | _ => rfl
  unfold compare_sections
  cases kind with
  | None => rfl
  | ByName => exact by_name a b false
  | ByNameReverse => exact by_name a b true
  | ByAlignment | ByAlignmentWithReverse => rfl
  | ByInitPriority => exact by_number first second false
  | ByInitPriorityReverse => exact by_number first second true
  | ByNameThenAlignment =>
    change (compare_sections.closure.Insts.CoreOpsFunctionFnTupleBoolOrdering.call (b,a) false >>= _) = _
    rw [by_name]; simp only [bind_ok,bind_tc_ok]; exact align_ _
  | ByNameReverseThenAlignment =>
    change (compare_sections.closure.Insts.CoreOpsFunctionFnTupleBoolOrdering.call (b,a) true >>= _) = _
    rw [by_name]; simp only [bind_ok,bind_tc_ok]; exact align_ _
  | ByAlignmentThenName =>
    change (compare_sections.closure_1.Insts.CoreOpsFunctionFnTupleOrdering.call (y,x) () >>= _) = _
    rw [by_alignment]; simp only [bind_ok,bind_tc_ok]; exact stage _
  | ByAlignmentThenNameReverse =>
    change (compare_sections.closure_1.Insts.CoreOpsFunctionFnTupleOrdering.call (y,x) () >>= _) = _
    rw [by_alignment]; simp only [bind_ok,bind_tc_ok]; exact back _
  | Lld outer inner =>
    have none_ : SectionOrder.Insts.CoreCmpPartialEqSectionOrder.eq outer .None = ok (match outer with | .None => true | _ => false) := by
      cases outer <;> simp [SectionOrder.Insts.CoreCmpPartialEqSectionOrder.eq,Discriminant.read_discriminant,SectionOrder.read_discriminant]
    have reverse_ : SectionOrder.Insts.CoreCmpPartialEqSectionOrder.eq outer .Reverse = ok (match outer with | .Reverse => true | _ => false) := by
      cases outer <;> simp [SectionOrder.Insts.CoreCmpPartialEqSectionOrder.eq,Discriminant.read_discriminant,SectionOrder.read_discriminant]
    simp only [none_,reverse_,bind_ok,bind_tc_ok]
    cases outer with
    | None => rfl
    | Reverse =>
      simp only [Bool.false_eq_true,ite_false,ite_true]
      refine Eq.trans (congrArg (fun r => r >>= core.cmp.Ordering.reverse) (maybe inner)) ?_
      simp only [bind_ok,bind_tc_ok]; rfl
    | _ =>
      simp only [Bool.false_eq_true,ite_false]
      change (compare_sections.closure_5.Insts.CoreOpsFunctionFnTupleSectionOrderOrdering.call ((b,a),(y,x),a,b) _ >>= _) = _
      rw [word]; simp only [bind_ok,bind_tc_ok]; exact last _ inner

#print axioms order_exact
end SectionSorts
