import ExportSlots
import ParLaws
import MapRun

/-! How Bald's export planner orders the names and places the strings. The loader finds a name by binary search. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export
open core.iter.traits.iterator (IteratorWindows Iterator.any.default)
open PartialLoop (bound returns next_element got pushed)
open ParseRun (same branched)
open PeParts (spelled)
open ExportLayout ExportSlots
namespace ExportNames
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev bytes (e : Entry) : List Std.U8 := e.name.bytes.val

/-! ## Names in order -/

private theorem byte_code (b : Std.U8) : (Char.ofNat b.val).toNat = b.val := by
  have : b.val < 256 := b.hmax
  rw [Char.toNat_ofNat,ite_eq_left (by simp only [Nat.isValidChar]; omega)]

private theorem byte_less (a b : Std.U8) : Char.ofNat a.val < Char.ofNat b.val ↔ a.val < b.val := by
  rw [Char.lt_def,UInt32.lt_iff_toNat_lt]
  change (Char.ofNat a.val).toNat < (Char.ofNat b.val).toNat ↔ _
  rw [byte_code,byte_code]

private theorem byte_same {a b : Std.U8} (h : Char.ofNat a.val = Char.ofNat b.val) : a = b := by
  have := congrArg Char.toNat h
  rw [byte_code,byte_code] at this
  scalar_tac

theorem spelled_inj {x y : List Std.U8} (h : spelled x = spelled y) : x = y := by
  have := congrArg String.toList h
  simp only [spelled,String.toList_ofList] at this
  exact List.map_injective_iff.mpr (fun _ _ => byte_same) this

/-- Bytes are compared as the names that they spell. -/
private theorem compared : ∀ x y : List Std.U8, ∃ o, Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp.go core.cmp.PartialOrdU8 x y = ok (some o) ∧
    (o = .lt ↔ x.map (fun b => Char.ofNat b.val) < y.map (fun b => Char.ofNat b.val))
  | [],[] => ⟨.eq,rfl,by simp⟩
  | [],_ :: _ => ⟨.lt,rfl,by simp⟩
  | _ :: _,[] => ⟨.gt,rfl,by simp⟩
  | a :: x,b :: y => by
    obtain ⟨o,run,is⟩ := compared x y
    have one : core.cmp.impls.PartialOrdU8.partial_cmp a b = some (compare a.val b.val) := rfl
    simp only [Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp.go,one,bind_ok]
    by_cases eq : a = b
    · subst eq
      refine ⟨o,by simp only [Nat.compare_eq_eq.mpr rfl,ite_true]; exact run,is.trans ?_⟩
      simp [List.cons_lt_cons_iff]
    · have ne : a.val ≠ b.val := fun h => eq (by scalar_tac)
      refine ⟨compare a.val b.val,by simp [Nat.compare_eq_eq,ne],?_⟩
      have : Char.ofNat a.val ≠ Char.ofNat b.val := fun h => eq (byte_same h)
      simp only [List.map_cons,List.cons_lt_cons_iff,byte_less,this,false_and,or_false]
      exact Nat.compare_eq_lt

theorem name_cmp (a b : bstr.bstring.BString) : ∃ o, bstr.bstring.BString.Insts.CoreCmpOrd.cmp a b = ok o ∧
    (o = .lt ↔ spelled a.bytes.val < spelled b.bytes.val) := by
  obtain ⟨o,run,is⟩ := compared a.bytes.deref.val b.bytes.deref.val
  rw [PeBytes.viewed,PeBytes.viewed] at run is
  refine ⟨o,?_,is.trans ?_⟩
  · unfold bstr.bstring.BString.Insts.CoreCmpOrd.cmp bstr.bstring.BString.Insts.CoreCmpPartialOrdBString.partial_cmp
      Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
    simp only [bstr.bstring.BString.as_bytes,bind_ok,PeBytes.viewed,run,core.option.Option.unwrap]
    rfl
  · rw [← String.toList_lt_toList_iff]
    simp only [spelled,String.toList_ofList]

theorem name_eq (a b : bstr.bstring.BString) : bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = ok (decide (a.bytes.val = b.bytes.val)) := by
  unfold bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq
  have whole (v : alloc.vec.Vec Std.U8) : ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v () = ok w ∧ w.val = v.val :=
    ⟨v.slice,by simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index,bind_ok],rfl⟩
  obtain ⟨x,one,xv⟩ := whole a.bytes
  obtain ⟨y,two,yv⟩ := whole b.bytes
  simp only [bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bind_ok,one,two]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,xv,yv]
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  rw [ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff])

/-! ## No repeats -/

/-- Neighbours of a list. -/
def pairs {T : Type} : List T → List (List T)
  | a :: b :: l => [a,b] :: pairs (b :: l)
  | _ => []

private theorem windows {T : Type} (l : List T) : ∀ s : Slice T, s.val = l → ∀ h : 0 < (2#usize : Std.Usize).val,
    ∃ ws, (IteratorWindows T).Yields ⟨s,2#usize,h⟩ ws ∧ ws.map (·.val) = pairs l := by
  induction l with
  | nil =>
    intro s is h
    refine ⟨[],.nil (t := ⟨s,2#usize,h⟩) ?_,rfl⟩
    simp [core.slice.iter.IteratorWindows.next,is]
  | cons a l ih =>
    intro s is h
    cases l with
    | nil =>
      refine ⟨[],.nil (t := ⟨s,2#usize,h⟩) ?_,rfl⟩
      simp [core.slice.iter.IteratorWindows.next,is]
    | cons b l =>
      have cap := s.property
      rw [is] at cap
      simp only [List.length_cons] at cap
      obtain ⟨ws,walk,vals⟩ := ih (.from (b :: l) (by simp only [List.length_cons]; omega)) (by simp) h
      refine ⟨.from [a,b] (by simp only [List.length_cons,List.length_nil]; omega) :: ws,
        .cons (t := ⟨.from (b :: l) (by simp only [List.length_cons]; omega),2#usize,h⟩) ?_ walk,by simp [vals,pairs]⟩
      simp [core.slice.iter.IteratorWindows.next,is]

theorem pairs_mem {T : Type} : ∀ {l : List T} {p}, p ∈ pairs l → ∃ a b, p = [a,b]
  | _ :: _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,_,rfl⟩
    · exact pairs_mem h

/-- If neighbours in order differ, all are different. -/
theorem strictly {l : List Entry} (order : l.Pairwise fun a b => ¬ spelled (bytes b) < spelled (bytes a))
    (differ : ∀ a b, [a,b] ∈ pairs l → bytes a ≠ bytes b) : l.Pairwise fun a b => spelled (bytes a) < spelled (bytes b) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have ⟨first,rest⟩ := List.pairwise_cons.mp order
      have tail := ih rest fun x y mem => differ x y (List.mem_cons_of_mem _ mem)
      have less : spelled (bytes a) < spelled (bytes b) := by
        have le := Std.not_lt.mp (first b (by simp))
        exact Std.lt_of_le_of_ne le fun h => differ a b (by simp [pairs]) (spelled_inj h)
      refine List.pairwise_cons.mpr ⟨fun x mem => ?_,tail⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact less
      · exact Std.lt_trans less ((List.pairwise_cons.mp tail).1 x mem)

theorem repeats_ok {named : Slice Entry} {allowed : Bool} (ran : refuse_repeats named allowed = ok (.Ok ()))
    (not_ : allowed = false) : ∀ a b, [a,b] ∈ pairs named.val → bytes a ≠ bytes b := by
  subst not_
  unfold refuse_repeats at ran
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨w,start,ran⟩ := bound ran
  obtain ⟨⟨b,j⟩,test,ran⟩ := bound ran
  have two : 0 < (2#usize : Std.Usize).val := by decide
  obtain ⟨ws,walk,vals⟩ := windows named.val named rfl two
  have is : w = ⟨named,2#usize,two⟩ := by
    unfold core.slice.Slice.windows at start
    simpa [eq_comm] using start
  subst is
  obtain ⟨_,run,_⟩ := walk.any refuse_repeats.closure.Insts.CoreOpsFunctionFnMutTupleShared2SliceShared3EntryBool ()
    (fun s => match s.val with | [a,b] => decide (bytes a = bytes b) | _ => false) fun s mem => by
      obtain ⟨a,b,is⟩ := pairs_mem (vals ▸ List.mem_map_of_mem mem)
      have one : Slice.index_usize s 0#usize = ok a := by simp [Slice.index_usize,is]
      have two : Slice.index_usize s 1#usize = ok b := by simp [Slice.index_usize,is]
      simp only [refuse_repeats.closure.Insts.CoreOpsFunctionFnMutTupleShared2SliceShared3EntryBool,
        refuse_repeats.closure.Insts.CoreOpsFunctionFnMutTupleShared2SliceShared3EntryBool.call_mut,one,two,bind_ok,name_eq,is]
  rw [run] at test
  cases same test
  rcases ParseRun.tested ran with ⟨_,ran⟩ | ⟨none_,_⟩
  · obtain ⟨_,_,ran⟩ := bound ran
    cases same ran
  intro a b mem eq
  rw [← vals] at mem
  obtain ⟨s,mem,is⟩ := List.mem_map.mp mem
  refine none_ (List.any_eq_true.mpr ⟨s,mem,?_⟩)
  simp only [is,decide_eq_true_eq]; exact eq

/-! ## The sorted names -/

theorem named_ok {first : Bool} {exports : Slice Entry} {i f v s1}
    (start : core.slice.Slice.iter exports = ok i)
    (kept : core.iter.traits.iterator.Iterator.filter.default (core.iter.traits.iterator.IteratorSliceIter Entry)
      (plan_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared2EntryBool first) i () = ok f)
    (made : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorFilter
      (core.iter.traits.iterator.IteratorSliceIter Entry) (plan_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared2EntryBool first))
      (core.iter.traits.collect.FromIteratorVec Entry) f = ok v)
    (sorted : alloc.slice.Slice.sort_by
      (plan_inner.closure_1.Insts.CoreOpsFunctionFnMutPairShared4Shared2EntryShared5Shared3EntryOrdering first) (alloc.vec.Vec.deref_mut v).1 () = ok s1) :
    s1.val.Perm (exports.val.filter fun e => !e.noname) ∧ s1.val.Pairwise fun a b => ¬ spelled (bytes b) < spelled (bytes a) := by
  cases same start
  cases same kept
  have all := core.iter.traits.iterator.Iterator.Yields.ofSlice exports 0
  rw [List.drop_zero] at all
  have all := all.filter (plan_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared2EntryBool first) () (fun e => !e.noname) fun e _ => by
    simp [plan_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared2EntryBool.call_mut]
  obtain ⟨w,run,is⟩ := all.collect (Nat.le_trans (List.length_filter_le _ _) exports.property)
  rw [run] at made; cases same made
  have view : (alloc.vec.Vec.deref_mut v).1.val = v.val := by simp only [alloc.vec.Vec.deref_mut]; rfl
  have order : bald_par.sort.Order (fun a b => do
      let (o,_) ← (plan_inner.closure_1.Insts.CoreOpsFunctionFnMutPairShared4Shared2EntryShared5Shared3EntryOrdering first).call_mut () (a,b); ok o)
      (alloc.vec.Vec.deref_mut v).1.val fun a b => decide (spelled (bytes a) < spelled (bytes b)) := by
    refine ⟨fun a _ b _ => ?_,fun a _ b _ h => ?_,fun a _ b _ c _ h k => ?_⟩
    · obtain ⟨o,run,is⟩ := name_cmp a.name b.name
      refine ⟨o,?_,by simpa using is⟩
      simp only [plan_inner.closure_1.Insts.CoreOpsFunctionFnMutPairShared4Shared2EntryShared5Shared3EntryOrdering,
        plan_inner.closure_1.Insts.CoreOpsFunctionFnMutPairShared4Shared2EntryShared5Shared3EntryOrdering.call_mut]
      simp [run]
    · simp only [decide_eq_true_eq,decide_eq_false_iff_not] at h ⊢
      exact Std.not_lt.mpr (Std.le_of_lt h)
    · simp only [decide_eq_false_iff_not,Std.not_lt] at h k ⊢
      exact Std.le_trans h k
  obtain ⟨out,run,val⟩ := ParLaws.stable_ok order
  unfold alloc.slice.Slice.sort_by at sorted
  rw [show s1 = out from same (sorted.symm.trans run)]
  rw [val,view]
  constructor
  · rw [← is]; exact List.mergeSort_perm _ _
  · have := ParLaws.mergeSort_ordered (xs := v.val) (fun a ha b hb => order.2.1 a (view ▸ ha) b (view ▸ hb))
      fun a ha b hb c hc => order.2.2 a (view ▸ ha) b (view ▸ hb) c (view ▸ hc)
    exact this.imp fun h => by simpa using h

/-! ## The strings -/

/-- The name rows, and their strings one after another. -/
theorem names_ok {named : Slice Entry} {slots : Slice (Option (FunctionPlan (Slice Std.U8)))} {base : Std.U16} {start : Std.U64} {names last}
    (rows : ∀ e ∈ named.val, base.val ≤ e.ordinal.val ∧ ∃ g, slots.val[e.ordinal.val-base.val]? = some (some g) ∧ g.name.val = bytes e)
    (ran : place_names named slots base start = ok (.Ok (names,last))) :
    names.val.map (fun n => (n.name.val,n.ordinal_index.val)) = named.val.map (fun e => (bytes e,e.ordinal.val-base.val)) ∧
      Strung (·.name_off.val) (fun n : NamePlan (Slice Std.U8) => n.name.val.length) start.val names.val last.val := by
  unfold place_names at ran
  obtain ⟨it,begin_,ran⟩ := bound ran
  cases same begin_
  unfold place_names_loop at ran
  refine returns (inv := fun (s : core.slice.iter.Iter Entry × Std.U64 × alloc.vec.Vec (NamePlan (Slice Std.U8))) => s.1.slice = named ∧
      s.2.2.val.map (fun n => (n.name.val,n.ordinal_index.val)) = (named.val.take s.1.i).map (fun e => (bytes e,e.ordinal.val-base.val)) ∧
      Strung (·.name_off.val) (fun n : NamePlan (Slice Std.U8) => n.name.val.length) start.val s.2.2.val s.2.1.val)
    (post := fun r => ∀ names last, r = .Ok (names,last) →
      names.val.map (fun n => (n.name.val,n.ordinal_index.val)) = named.val.map (fun e => (bytes e,e.ordinal.val-base.val)) ∧
      Strung (·.name_off.val) (fun n : NamePlan (Slice Std.U8) => n.name.val.length) start.val names.val last.val)
    ?_ ⟨rfl,by simp,by simp [Strung]⟩ ran names last rfl
  rintro ⟨it,cur,names⟩ r ⟨is,done_,strung⟩ step
  dsimp only at is done_ strung
  simp only [place_names_loop.body] at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
  obtain ⟨kept,last,more⟩ := next_element _ next
  cases o with
  | none =>
    cases same step
    have := (last rfl).1
    rw [is] at this
    rw [List.take_of_length_le this] at done_
    intro _ _ eq; cases eq
    exact ⟨done_,strung⟩
  | some e =>
    obtain ⟨at_,i_⟩ := more e rfl
    rw [is] at at_
    obtain ⟨low,g,there,named_⟩ := rows e (List.mem_of_getElem? at_)
    obtain ⟨i,less,step⟩ := bound step
    have less : i.val = e.ordinal.val-base.val := less16 (by first | exact .inl less | exact .inr less) low
    simp only [lift,bind_ok] at step
    have wide : (core.convert.num.FromUsizeU16.from i).val = i.val := by simp
    obtain ⟨o,look,step⟩ := bound step
    have look := MapRun.index_got look
    rw [wide,less,there] at look
    cases look
    obtain ⟨_,go,step⟩ := bound step
    cases same go
    obtain ⟨_,go,step⟩ := bound step
    cases same go
    obtain ⟨_,go,step⟩ := bound step
    cases same go
    obtain ⟨names',push,step⟩ := bound step
    have push := pushed _ push
    obtain ⟨_,go,step⟩ := bound step
    cases same go
    obtain ⟨r1,after,step⟩ := bound step
    obtain ⟨cf,branch,step⟩ := bound step
    rcases branched.mp branch with ⟨v,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
    · cases same step
      have after := after_ok after
      rw [PeBytes.viewed] at after
      refine ⟨kept.trans is,?_,?_⟩
      · dsimp only at i_ ⊢
        rw [push,i_,List.map_append,done_,List.take_add_one,at_]
        simp [named_,less]
      · dsimp only
        rw [push,after,show e.name.bytes.val.length = g.name.val.length by rw [named_]]
        exact strung.more (x := (⟨g.name,cur,i⟩ : NamePlan (Slice Std.U8))) rfl
    · obtain ⟨_,go,step⟩ := bound step
      cases same step
      intro _ _ eq
      subst eq
      exact (ParseRun.residual go).elim

#print axioms named_ok
#print axioms names_ok
#print axioms repeats_ok
end ExportNames
