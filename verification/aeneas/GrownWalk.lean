import GrownNames
import ParLaws

/-! The loop over all names with tentative storage. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_resolve_dso_commons
open bald_dso_definitions (DsoSym)
open bald_dynamic (SharedObject)
open bald_resolve_types (Global Definition PositionalHistory)
open bald_input_types (GlobalId)
open bald_version_script (VersionScript)
open GrownEvents
open ForLoops (over left reads reads_vec)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the loop has done after the names `seen`. The globals were `v0` and the events `m0`. -/
structure Walked (defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym) (aligns : SharedObject (σ := σ) → DsoSym → Nat) (us : List (SharedObject (σ := σ)))
    (ranks : Slice Std.Usize) (script : Option (VersionScript (σ := σ))) (v0 : List (Global (σ := σ))) (m0 : Events) (seen : List Nat)
    (v : List (Global (σ := σ))) (m : Events) (gave : List GlobalId) : Prop where
  long : v.length = v0.length
  once : Once m
  inside : ∀ i ∈ seen, i < v0.length
  /-- The names that it saw. -/
  done_ : ∀ id_ : GlobalId, id_.val ∈ seen → ∃ g n g', v0[id_.val]? = some g ∧ bald_resolve_types.Global.impl.name g = ok n ∧ v[id_.val]? = some g' ∧
    Settled defs aligns us script (heard m0 id_ = none) n g g' ∧
    (∀ l, heard m0 id_ = some l → ∀ s a, g.def = .Common s a → ∃ l', heard m id_ = some (l++l') ∧ l'.map view = us.zipIdx.filterMap (libraryEvent (defs n) ranks)) ∧
    (id_ ∈ gave ↔ Gave g g')
  /-- The others. -/
  waits : ∀ i ∉ seen, v[i]? = v0[i]?
  silent : ∀ id_ : GlobalId, id_.val ∉ seen → heard m id_ = heard m0 id_
  none_ : ∀ id_, heard m0 id_ = none → heard m id_ = none
  given : ∀ id_ ∈ gave, id_.val ∈ seen

theorem cast_val {i : Std.Usize} (lt : i.val < 2^32) : (UScalar.cast .U32 i : Std.U32).val = i.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using lt)

omit [Foreign σ] [Calls σ] in
private theorem id_ext {a b : GlobalId} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem walk_exact {defs : Slice Std.U8 → SharedObject (σ := σ) → Option DsoSym} {aligns} (told : Told defs aligns) {us : Slice (SharedObject (σ := σ))}
    (few : us.val.length < 2^32) {ranks : Slice Std.Usize} {script} {commons : alloc.vec.Vec Std.Usize} {v0 v : alloc.vec.Vec (Global (σ := σ))} (small : v0.val.length ≤ 2^32) {m0 m : Events}
    {gave : alloc.vec.Vec GlobalId} (once : Once m0) (distinct : (commons.val.map (·.val)).Nodup)
    (ran : lld.grow_loop1 commons v0 us ranks script m0 (alloc.vec.Vec.new GlobalId) = ok (v,m,gave)) :
    Walked defs aligns us.val ranks script v0.val m0 (commons.val.map (·.val)) v.val m gave.val := by
  unfold lld.grow_loop1 at ran
  refine over (rem := fun v => alloc.vec.Vec.val v) (inv := fun seen (s : alloc.vec.Vec (Global (σ := σ)) × Events × alloc.vec.Vec GlobalId) =>
      Walked defs aligns us.val ranks script v0.val m0 (seen.map (·.val)) s.1.val s.2.1 s.2.2.val)
    (post := fun s => Walked defs aligns us.val ranks script v0.val m0 (commons.val.map (·.val)) s.1.val s.2.1 s.2.2.val) ran ?_ ?_
  · refine ⟨rfl,once,by simp,by simp,fun _ _ => rfl,fun _ _ => rfl,fun _ h => h,by simp⟩
  rintro seen it ⟨v1,m1,gave1⟩ r cut here run
  dsimp only at here run
  have run0 := run
  unfold lld.grow_loop1.body at run0
  obtain ⟨⟨o,it'⟩,took,run0⟩ := bound run0
  have step := reads_vec _ _ _ took
  cases o with
  | none => cases same run0; exact ⟨step,id⟩
  | some i =>
    clear run0
    obtain ⟨v2,m2,gave2,rfl,g,n,g',at_,called,put,settled,once2,others,none2,events,given2⟩ := round_exact told few here.once took run
    refine ⟨i,step,?_⟩
    -- This name comes once.
    have fresh : i.val ∉ seen.map (·.val) := by
      have cut : commons.val = seen ++ i :: it'.val := cut.trans (congrArg (seen ++ ·) step)
      rw [cut,List.map_append,List.map_cons] at distinct
      intro mem
      exact (List.nodup_append.mp distinct).2.2 _ mem _ List.mem_cons_self rfl
    have at0 : v0.val[i.val]? = some g := (here.waits _ fresh).symm.trans at_
    have lt : i.val < v0.val.length := (List.getElem?_eq_some_iff.mp at0).1
    have num := cast_val (i := i) (by omega)
    have old : heard m1 (UScalar.cast .U32 i) = heard m0 (UScalar.cast .U32 i) := here.silent _ (by rw [num]; exact fresh)
    simp only [List.map_append,List.map_cons,List.map_nil]
    refine ⟨by rw [put,List.length_set]; exact here.long,once2,fun j mem => ?_,fun id_ mem => ?_,fun j no => ?_,fun id_ no => ?_,fun id_ no => ?_,fun id_ mem => ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact here.inside j mem
      · cases List.mem_singleton.mp mem; exact lt
    · by_cases is : id_.val = i.val
      · have is : id_ = UScalar.cast .U32 i := id_ext (is.trans num.symm)
        subst is
        rw [num]
        refine ⟨g,n,g',at0,called,by rw [put,List.getElem?_set_self (by rw [here.long]; exact lt)],by rw [← old]; exact settled,fun l h => (events l (old.trans h)).2,?_⟩
        rcases given2 with ⟨yes,eq⟩ | ⟨no,eq⟩
        · rw [eq]; simp [yes]
        · rw [eq]
          exact ⟨fun mem => absurd (by have := here.given _ mem; rwa [num] at this) fresh,fun yes => absurd yes no⟩
      · have mem : id_.val ∈ seen.map (·.val) := (List.mem_append.mp mem).resolve_right fun h => is (List.mem_singleton.mp h)
        have ne : id_ ≠ UScalar.cast .U32 i := fun h => is (by rw [h,num])
        obtain ⟨h,k,h',a,b,c,d,e,f⟩ := here.done_ id_ mem
        refine ⟨h,k,h',a,b,by rw [put,List.getElem?_set_ne (fun x => is x.symm)]; exact c,d,fun l hl => by rw [others _ ne]; exact e l hl,?_⟩
        rcases given2 with ⟨_,eq⟩ | ⟨_,eq⟩
        · rw [eq,← f]; simp [ne]
        · rw [eq]; exact f
    · simp only [List.mem_append,List.mem_singleton,not_or] at no
      rw [put,List.getElem?_set_ne (fun x => no.2 x.symm)]
      exact here.waits j no.1
    · simp only [List.mem_append,List.mem_singleton,not_or] at no
      rw [others _ fun h => no.2 (by rw [h,num])]
      exact here.silent _ no.1
    · by_cases is : id_ = UScalar.cast .U32 i
      · subst is; exact none2 (old.trans no)
      · rw [others _ is]; exact here.none_ _ no
    · rcases given2 with ⟨_,eq⟩ | ⟨_,eq⟩
      · rw [eq] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ (here.given _ mem)
        · cases List.mem_singleton.mp mem; rw [num]; simp
      · rw [eq] at mem; exact List.mem_append_left _ (here.given _ mem)

#print axioms walk_exact
end bald_resolve_dso_commons
