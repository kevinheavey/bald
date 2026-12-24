import GcStartStop
import PartialLoop

/-! Which globals are markers such as `__start_x`, and the name of the section that each selects. -/
open Aeneas Aeneas.Std Result bald_gc_start_stop
namespace DefinedMarker
variable {σ : Type} [Foreign σ] [Calls σ]

def startPrefix : List Nat := "__start_".toList.map Char.toNat
def stopPrefix : List Nat := "__stop_".toList.map Char.toNat

/-- The bytes of a string. -/
def bytes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- The name of the section, from the name of the marker. -/
def Selects (marker name_ : List Nat) : Prop :=
  name_ ≠ [] ∧ (marker = startPrefix ++ name_ ∨ marker = stopPrefix ++ name_)

private theorem strip {n : Std.Usize} (s : Slice Std.U8) (a : Array Std.U8 n) :
    ∃ o, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 s a = ok o ∧
      ∀ t, o.map bytes = some t ↔ bytes s = a.val.map (·.val) ++ t := by
  refine ⟨_,core.slice.Slice.strip_prefix_u8 _ s a a.to_slice rfl,fun t => ?_⟩
  have len : a.to_slice.length = a.val.length := by simp [Array.to_slice]
  have inj : Function.Injective (List.map (fun x : Std.U8 => x.val)) := List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h
  have val : a.to_slice.val = a.val := by simp [Array.to_slice]
  rw [len,val]
  split
  · rename_i h
    have rest : (s.cutAt a.val.length).2.val = s.val.drop a.val.length := by simp [Slice.cutAt]
    have whole : bytes s = a.val.map (·.val) ++ bytes (s.cutAt a.val.length).2 := by
      unfold bytes
      rw [rest,← List.map_append]
      exact congrArg _ ((List.take_append_drop _ _).symm.trans (congrArg (· ++ _) h))
    rw [Option.map_some,Option.some.injEq,whole,List.append_cancel_left_eq]
  · rename_i h
    refine ⟨fun x => (nomatch x),fun e => absurd ?_ h⟩
    have := congrArg (List.take a.val.length) e
    unfold bytes at this
    rw [List.take_left' (by simp),← List.map_take] at this
    exact inj this

private theorem suffix_exact (s : Slice Std.U8) :
    ∃ o, bald_resolve_types.start_stop_suffix s = ok o ∧ ∀ t, o.map bytes = some t ↔ Selects (bytes s) t := by
  unfold bald_resolve_types.start_stop_suffix
  obtain ⟨a,ran,first⟩ := strip s (Array.make 8#usize [95#u8, 95#u8, 115#u8, 116#u8, 97#u8, 114#u8, 116#u8, 95#u8])
  obtain ⟨b,ran',second⟩ := strip s (Array.make 7#usize [95#u8, 95#u8, 115#u8, 116#u8, 111#u8, 112#u8, 95#u8])
  change ∀ t, _ ↔ bytes s = startPrefix ++ t at first
  change ∀ t, _ ↔ bytes s = stopPrefix ++ t at second
  -- A name cannot start with both.
  have apart (t u : List Nat) : startPrefix ++ t ≠ stopPrefix ++ u := fun h => by simp [startPrefix,stopPrefix] at h
  have filtered (o : Option (Slice Std.U8)) : ∃ o', core.option.Option.filter
      bald_resolve_types.start_stop_suffix.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1SliceU8Bool o () = ok o' ∧
      ∀ t, o'.map bytes = some t ↔ t ≠ [] ∧ o.map bytes = some t := by
    cases o with
    | none => exact ⟨none,rfl,by simp⟩
    | some x =>
      by_cases empty : x.val = []
      · refine ⟨none,?_,fun t => ⟨fun h => (nomatch h),fun h => absurd (Option.some.inj h.2).symm (by simpa [bytes,empty] using h.1)⟩⟩
        simp [core.option.Option.filter,bald_resolve_types.start_stop_suffix.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1SliceU8Bool.call_once,
          core.slice.Slice.is_empty,empty]
      · refine ⟨some x,?_,fun t => ⟨fun h => ⟨fun e => empty ?_,h⟩,fun h => h.2⟩⟩
        · simp [core.option.Option.filter,bald_resolve_types.start_stop_suffix.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1SliceU8Bool.call_once,
            core.slice.Slice.is_empty,empty]
        · have := Option.some.inj h
          rw [e] at this
          exact List.map_eq_nil_iff.mp this
  rw [ran,bind_ok]
  cases a with
  | some x =>
    obtain ⟨o,made,is⟩ := filtered (some x)
    refine ⟨o,by simpa [core.option.Option.or_else] using made,fun t => (is t).trans (and_congr_right fun _ => (first t).trans ⟨.inl,fun h => h.resolve_right fun h => ?_⟩)⟩
    exact apart _ _ (((first _).mp rfl).symm.trans h)
  | none =>
    obtain ⟨o,made,is⟩ := filtered b
    refine ⟨o,?_,fun t => (is t).trans (and_congr_right fun _ => (second t).trans ⟨.inr,fun h => h.resolve_left fun h => ?_⟩)⟩
    · simp only [core.option.Option.or_else,bald_resolve_types.start_stop_suffix.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once]
      rw [ran',bind_ok]
      exact made
    · exact nomatch (first _).mpr h

/-- The global is a marker that the link itself defined, and no --defsym gives its value. It selects the sections with this name. With
--start-stop a marker can select sections with another name, but those are no roots. -/
structure Marks (resolution : bald_resolve_types.Resolution (σ := σ)) (gi : bald_input_types.GlobalId) (sec : List Nat) : Prop where
  intro : ∃ g name_ suffix, resolution.globals.val[UScalar.val (ty := .U32) gi]? = some g ∧ g.def = .LinkerDefined ∧
    bald_resolve_types.Resolution.is_defsym_alias resolution gi = ok false ∧
    bald_resolve_types.Global.impl.name g = ok name_ ∧ Selects (bytes name_) sec ∧ bytes suffix = sec ∧
    ∃ same, bald_resolve_types.Resolution.start_stop_section resolution suffix = ok same ∧ bytes same = sec

private theorem differs (x y : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y = ok (decide (bytes x ≠ bytes y)) := by
  simp only [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.slice.cmp.PartialEqSlice.eq_u8,bytes]
  by_cases h : x.val.map (·.val) = y.val.map (·.val) <;> simp [h]

theorem marker_exact (resolution : bald_resolve_types.Resolution (σ := σ)) (gi : bald_input_types.GlobalId) (o : Option (Slice Std.U8))
    (ran : marker_section false resolution gi = ok o) (sec : List Nat) : o.map bytes = some sec ↔ Marks resolution gi sec := by
  unfold marker_section at ran
  simp only [bald_input_types.GlobalId.index,bind_ok] at ran
  obtain ⟨g,load,ran⟩ := PartialLoop.bound ran
  have at_ := PartialLoop.got g load
  have wide : (UScalar.cast .Usize (show Std.U32 from gi) : Std.Usize).val = UScalar.val (ty := .U32) gi := by simp
  replace at_ : resolution.globals.val[UScalar.val (ty := .U32) gi]? = some g := by rw [← wide]; exact at_
  have same {g'} (h : resolution.globals.val[UScalar.val (ty := .U32) gi]? = some g') : g' = g := Option.some.inj (h.symm.trans at_)
  have no (h : o = none) (bad : ¬Marks resolution gi sec) : o.map bytes = some sec ↔ Marks resolution gi sec := by
    subst h; exact ⟨fun h => (nomatch h),fun h => absurd h bad⟩
  by_cases made : g.def = .LinkerDefined
  case neg =>
    refine no ?_ fun ⟨g',_,_,h,def_,_⟩ => made (same h ▸ def_)
    cases shape : g.def <;> first | exact absurd shape made | (rw [shape] at ran; simp only [bind_ok,Bool.false_eq_true,ite_false] at ran; exact (ok_injective ran).symm)
  rw [made] at ran
  simp only [bind_ok,ite_true] at ran
  obtain ⟨alias_,known,ran⟩ := PartialLoop.bound ran
  cases alias_ with
  | true => exact no (ok_injective ran).symm fun ⟨_,_,_,_,_,h,_⟩ => by rw [known] at h; cases ok_injective h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨name_,named,ran⟩ := PartialLoop.bound ran
    obtain ⟨u,cut,is⟩ := suffix_exact name_
    rw [cut,bind_ok] at ran
    cases u with
    | none =>
      simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual] at ran
      refine no (ok_injective ran).symm fun ⟨g',n',_,h,_,_,h',selects,_⟩ => ?_
      rw [same h,named] at h'
      exact nomatch (is sec).mpr (ok_injective h' ▸ selects)
    | some suffix =>
      simp only [core.option.Try.branch,bind_ok] at ran
      obtain ⟨found,looked,ran⟩ := PartialLoop.bound ran
      have only_ {n' t} (h : bald_resolve_types.Global.impl.name g = ok n') (s : Selects (bytes n') t) : bytes suffix = t := by
        rw [named] at h
        exact Option.some.inj ((is t).mpr (ok_injective h ▸ s))
      rw [differs,bind_ok] at ran
      by_cases eq : bytes found = bytes suffix
      · simp only [eq,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false] at ran
        obtain rfl := ok_injective ran
        constructor
        · intro h
          have h : bytes found = sec := Option.some.inj h
          exact ⟨g,name_,suffix,at_,made,known,named,(is sec).mp (congrArg some (eq.symm.trans h)),eq.symm.trans h,found,looked,h⟩
        · rintro ⟨g',n',_,h,_,_,h',selects,_⟩
          rw [same h] at h'
          exact congrArg some (eq.trans (only_ h' selects))
      · simp only [eq,ne_eq,not_false_eq_true,decide_true,ite_true] at ran
        refine no (ok_injective ran).symm fun ⟨g',n',s,h,_,_,h',selects,e,x,looked',e'⟩ => eq ?_
        rw [same h] at h'
        have here := only_ h' selects
        obtain rfl : s = suffix := Slice.eq_iff _ _ |>.mpr (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) (e.trans here.symm))
        rw [looked] at looked'
        rw [ok_injective looked',e',here]

#print axioms marker_exact

omit [Calls σ] in
/-- Without --start-stop every section name stands for itself. -/
theorem plain (resolution : bald_resolve_types.Resolution (σ := σ)) (none_ : resolution.start_stop_renamed.val = []) (suffix : Slice Std.U8) :
    bald_resolve_types.Resolution.start_stop_section resolution suffix = ok suffix := by
  unfold bald_resolve_types.Resolution.start_stop_section bald_resolve_types.start_stop_section_name
  simp only [core.slice.Slice.iter,core.slice.iter.IteratorSliceIter.find,core.iter.traits.iterator.Iterator.find.default,bind_ok]
  rw [loop.eq_1]
  have empty : (alloc.vec.Vec.deref resolution.start_stop_renamed).val.length = 0 := by simp [alloc.vec.Vec.deref,none_]
  simp [core.slice.iter.IteratorSliceIter.next,empty,core.option.Option.map_or]

#print axioms plain
end DefinedMarker
