import PartialLoop
import PlanStep

/-! **What a plan does for relocation tables that changed** (`relocation_parts`, a loop of `build_patch_file`). Such a table is not in the output. Its
section was written anew, or only the symbols of its relocations changed. -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id Fresh got)
namespace PlanTables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Section `t` has its size, its relocation windows and its place in the output, and what its relocations say changed only as far as
`scalar_changes` allows. -/
structure Rerouted (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (incremental : Bool) (t : Std.Usize) : Prop where
  slack : pb.incremental = true ∧ incremental = true
  parts : ∃ (s : Id) (sec : Fresh) (size : Std.U32), bald_input_types.SectionId.from_usize_unchecked t = ok s ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs t = ok sec ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pb.sizes t = ok size ∧ (UScalar.cast .U64 sec.body.len).val = size.val ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash t = ok sec.winhash ∧
    PlanParts.deleted pb s = ok none ∧ (∃ place, PlanStep.job pb s = ok (some (place,UScalar.cast .U64 sec.body.len))) ∧
    ∃ old rela new changes, bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s = ok (some old) ∧ sec.rela = some rela ∧
      bald_input_fingerprint.RelaRecords.bytes rela data = ok (some new) ∧ bald_elf_incr_route.scalar_changes fp.arch old.bytes new = ok (some changes)

open PlanStep in
theorem rerouted_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data : Slice Std.U8} {t blob : Std.Usize} {incremental : Bool} {p a b}
    (run : rerouted pb fp data t blob incremental p = ok (some (),a,b)) : Rerouted pb fp data incremental t := by
  have no {α : Type} {x y : α} (h : ok (none,x) = ok (some (),y)) : False := absurd (Prod.mk.inj (ok_injective h)).1 (by simp)
  unfold rerouted at run
  step_ run as s es
  step_ run as sec e_
  step_ run as gone eg
  split at run
  case isFalse => exact (no run).elim
  rename_i slack
  split at run
  case isFalse => exact (no run).elim
  rename_i slack'
  step_ run as len el
  obtain rfl := ok_injective el
  step_ run as size ez
  step_ run as size' el
  obtain rfl := ok_injective el
  split at run
  · exact (no run).elim
  rename_i same
  step_ run as windows ew
  split at run
  · exact (no run).elim
  rename_i same'
  obtain rfl : gone = none := by
    cases gone with
    | none => rfl
    | some _ => exact (no run).elim
  rw [ite_eq_right (by simp [core.option.Option.is_some])] at run
  step_ run as place ep
  step_ run as other eo
  split at run
  · exact (no run).elim
  rename_i here
  simp only [bne_iff_ne,ne_eq,Decidable.not_not] at same same'
  obtain ⟨at_,rfl⟩ : ∃ at_, place = some (at_,UScalar.cast .U64 sec.body.len) := by
    cases place with
    | none => obtain rfl := ok_injective eo; exact absurd rfl here
    | some place =>
      refine ⟨place.1,?_⟩
      unfold core.option.Option.is_none_or at eo
      dsimp only at eo
      unfold rerouted.closure.Insts.CoreOpsFunctionFnOnceTupleShared6PairU64U64Bool.call_once at eo
      step_ eo as w ew'
      obtain rfl := ok_injective ew'
      have e : (place.2 != UScalar.cast .U64 sec.body.len) = other := ok_injective eo
      rw [← e] at here
      simp only [bne_iff_ne,ne_eq,Decidable.not_not] at here
      rw [← here]
  wanted run as old e1
  step_ run as rela' er
  have rela_ : sec.rela = rela' := by simpa [core.option.Option.as_ref] using er
  rcases rela' with _ | rela <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
  · step_ run as c ec
    obtain rfl := ok_injective ec
    exact (no run).elim
  wanted run as new e2
  wanted run as changes e3
  exact ⟨⟨slack,slack'⟩,s,sec,size,es,e_,ez,by rw [same]; exact core.convert.num.FromU64U32.from_val_eq size,by rw [same']; exact ew,eg,⟨at_,ep⟩,old,rela,new,changes,e1,rela_,e2,e3⟩

/-- Table `i` is that of a section that changed in its slot, or of one whose relocations only name other symbols. -/
def Settled (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (resized : Slice Bool) (incremental : Bool) (i : Std.Usize) : Prop :=
  ∃ (s : Id) (t : Std.Usize), alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target i = ok (some s) ∧
    bald_input_types.SectionId.index s = ok t ∧ (Slice.index_usize resized t = ok true ∨ Rerouted pb fp data incremental t)

/-- **The relocation tables that changed.** Each is `Settled`, and the parts write nothing to the output. -/
theorem relocation_parts_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data : Slice Std.U8} {tables : alloc.vec.Vec Std.Usize}
    {resized : Slice Bool} {blob : Std.Usize} {incremental : Bool} {p drifted parts a b drifted'} {all : alloc.vec.Vec PatchSec}
    (run : relocation_parts (pb,fp,data) tables resized blob incremental p (drifted,parts) = ok (some (),a,b,drifted',all)) :
    (∃ made, all.val = parts.val ++ made ∧ made.length = tables.val.length ∧ ∀ m ∈ made, m.output = none) ∧
    ∀ i ∈ tables.val, Settled pb fp data resized incremental i := by
  unfold relocation_parts at run
  step_ run as it ei
  obtain rfl := ok_injective ei
  unfold relocation_parts_loop at run
  have ends := PartialLoop.returns
    (fun x : alloc.vec.Vec Std.Usize × alloc.vec.Vec (Std.Usize × Std.U32) × alloc.vec.Vec bald_elf_incr_route.Change × alloc.vec.Vec Id × alloc.vec.Vec PatchSec =>
      ∃ before made, tables.val = before ++ x.1.val ∧ x.2.2.2.2.val = parts.val ++ made ∧ made.length = before.length ∧ (∀ m ∈ made, m.output = none) ∧
        ∀ i ∈ before, Settled pb fp data resized incremental i)
    (fun r => ∀ a b d all, r = (some (),a,b,d,all) → (∃ made, all.val = parts.val ++ made ∧ made.length = tables.val.length ∧ ∀ m ∈ made, m.output = none) ∧
      ∀ i ∈ tables.val, Settled pb fp data resized incremental i)
    ?_ ⟨[],[],by simp,by simp,rfl,by simp,by simp⟩ run
  · exact ends _ _ _ _ rfl
  rintro ⟨it,c1,c2,d,all⟩ r ⟨before,made,rest,sum,len,none_,each⟩ body
  dsimp only at rest sum
  unfold relocation_parts_loop.body at body
  step_ body as ⟨found,it'⟩ ef
  unfold alloc.vec.into_iter.IteratorIntoIter.next at ef
  split at ef
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
    obtain rfl := ok_injective body
    rintro _ _ _ _ ⟨⟩
    have : tables.val = before := by rw [rest,eq,List.append_nil]
    rw [this]
    exact ⟨⟨made,sum,len,none_⟩,each⟩
  rename_i i tl eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
  step_ body as s1 _a
  step_ body as t0 et
  rcases t0 with _ | s <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
  · step_ body as c ec
    obtain rfl := ok_injective ec
    obtain rfl := ok_injective body
    rintro _ _ _ _ ⟨⟩
  step_ body as t ei'
  step_ body as big eb
  -- The part that follows, once the section is settled.
  have more {c1 c2 d all' ps} {it' : alloc.vec.Vec Std.Usize} (tl_ : it'.val = tl) (ok_ : Slice.index_usize resized t = ok true ∨ Rerouted pb fp data incremental t)
      {a x b y} (er : refreshed a x b y = ok ps) (ep : alloc.vec.Vec.push all ps = ok all') (h : r = cont (it',c1,c2,d,all')) :
      ∃ before made it' c1 c2 d all', r = cont (it',c1,c2,d,all') ∧ tables.val = before ++ it'.val ∧ all'.val = parts.val ++ made ∧ made.length = before.length ∧
        (∀ m ∈ made, m.output = none) ∧ ∀ i ∈ before, Settled pb fp data resized incremental i := by
    have out : ps.output = none := by
      unfold refreshed at er
      obtain ⟨_,_,er⟩ := got er
      obtain ⟨_,_,er⟩ := got er
      obtain rfl := ok_injective er
      rfl
    refine ⟨before ++ [i],made ++ [ps],it',c1,c2,d,all',h,by rw [rest,eq,tl_]; simp,by rw [PartialLoop.pushed _ ep,sum]; simp,by simp [len],fun m h => ?_,fun j h => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact none_ m h
      · exact List.mem_singleton.mp h ▸ out
    · rcases List.mem_append.mp h with h | h
      · exact each j h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨s,t,et,ei',ok_⟩
  cases big with
  | true =>
    rw [ite_eq_left rfl] at body
    step_ body as f0 _a
    rcases f0 with _ | fields <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ _ _ _ ⟨⟩
    step_ body as _ _a
    step_ body as _ _a
    step_ body as _ _a
    step_ body as ps er
    step_ body as all' ep
    obtain ⟨before,made,it',_,_,_,_,rfl,done⟩ := more (alloc.vec.Vec.from_val _ _) (.inl eb) er ep (ok_injective body).symm
    exact ⟨before,made,done⟩
  | false =>
    rw [ite_eq_right (by simp)] at body
    step_ body as ⟨u,c1',c2'⟩ e
    rcases u with _ | u <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ _ _ _ ⟨⟩
    step_ body as _ _a
    step_ body as d' _a
    step_ body as f0 _a
    rcases f0 with _ | fields <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ _ _ _ ⟨⟩
    step_ body as _ _a
    step_ body as _ _a
    step_ body as _ _a
    step_ body as ps er
    step_ body as all' ep
    obtain ⟨before,made,it',_,_,_,_,rfl,done⟩ := more (alloc.vec.Vec.from_val _ _) (.inr (rerouted_sound e)) er ep (ok_injective body).symm
    exact ⟨before,made,done⟩

#print axioms rerouted_sound
#print axioms relocation_parts_sound

end PlanTables
