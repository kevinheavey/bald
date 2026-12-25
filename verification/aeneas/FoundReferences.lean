import UndefinedDiagnose
import LoopRounds
import Straight

/-! Bald searches the relocations of a file for the undefined names that it looks at. In GNU mode it finds every use
in a section that the output keeps. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_diagnose.bald_undefined_collect
open bald_input_types (GlobalId ObjectFile)
open bald_elf_abi (Rela)
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  by_cases room : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
  · rw [dite_eq_left room] at h
    rw [← same h]; simp
  · rw [dite_eq_right room] at h
    simp at h

/-- A name that is used, with the section and the offset of the use. -/
abbrev Use := GlobalId × Std.Usize × Std.U64
/-- What one file uses: candidates with a section and an offset, and names that discarded sections use. -/
abbrev Uses := alloc.vec.Vec Use × alloc.vec.Vec GlobalId

/-- The iterator over the relocations of a section gives these, and then ends. -/
inductive Yields : bald_reloc_records.iter.Iter (σ := σ) → List Rela → Prop
  | nil {it it'} : bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next it = ok (none,it') → Yields it []
  | cons {it it' r rs} : bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next it = ok (some r,it') →
      Yields it' rs → Yields it (r :: rs)

/-- What every step keeps: the uses that were found before. -/
private def Grown (a b : Uses) : Prop := a.1.val <+: b.1.val

private theorem loop_exact {inputs : Inputs (σ := σ)} {of : ObjectFile (σ := σ)} {relocations} {file sec : Std.Usize} {dead : Bool}
    {it rs} (reads : Yields it rs) : ∀ {live dead_ live' dead'}, relocated_references_loop inputs of it inputs.script inputs.ld_lld inputs.need_dead
      inputs.debug relocations file sec live dead_ dead false false none = ok (live',dead') →
    live.val <+: live'.val ∧ (dead = false → ∀ r ∈ rs, ∀ g, candidate_of inputs file of r = ok (some g) → (g,sec,r.r_offset) ∈ live'.val) := by
  induction reads with
  | nil done_ =>
    intro live dead_ live' dead' ran
    rw [relocated_references_loop,LoopRounds.last (y := (live,dead_)) (by simp [relocated_references_loop.body,done_])] at ran
    cases same ran; exact ⟨List.prefix_refl _,by simp⟩
  | @cons it it' r rs next _ hyp =>
    intro live dead_ live' dead' ran
    rw [relocated_references_loop,loop.eq_1] at ran
    simp only [relocated_references_loop.body,next,bind_ok] at ran
    obtain ⟨round,body,ran⟩ := bound ran
    simp only [Bool.false_eq_true,ite_false] at body
    obtain ⟨o,names,body⟩ := bound body
    have named : candidate_of inputs file of r = ok o := names
    cases o with
    | none =>
      rw [← same body] at ran
      obtain ⟨grown,found⟩ := hyp ran
      refine ⟨grown,fun alive x mem g is => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [named] at is; cases same is
      · exact found alive x mem g is
    | some g =>
      simp only [bind_ok] at body
      cases dead with
      | true =>
        simp only [ite_true] at body
        obtain ⟨d,_,body⟩ := bound body
        rw [← same body] at ran
        exact ⟨(hyp ran).1,by simp⟩
      | false =>
        simp only [in_dead_record,Bool.false_eq_true,ite_false] at body
        obtain ⟨d,no,body⟩ := bound body
        cases same no
        simp only [Bool.false_eq_true,ite_false] at body
        obtain ⟨live1,push,body⟩ := bound body
        rw [← same body] at ran
        obtain ⟨grown,found⟩ := hyp ran
        have one := pushed push
        rw [one] at grown
        refine ⟨(List.prefix_append _ _).trans grown,fun alive x mem g' is => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [named] at is; cases same is
          exact grown.subset (by simp)
        · exact found alive x mem g' is

/-- The relocations that Bald reads for a section. A section whose relocations it cannot read has none here. -/
def Reads (of : ObjectFile (σ := σ)) (sec : Std.Usize) (rs : List Rela) : Prop :=
  ∃ table it, bald_input_types.ObjectFile.relas_for of sec = ok (.Ok table) ∧
    Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter table = ok it ∧ Yields it rs

/-- The output keeps this section of the file, with its relocations. -/
structure Placed (inputs : Inputs (σ := σ)) (noload) (file : Std.Usize) (of : ObjectFile (σ := σ)) (sec : Std.Usize) : Prop where
  allocated : is_unallocated inputs noload of sec = ok false
  kept : is_discarded inputs.discarded file sec = ok false
  /-- It is not an unwind table whose records all belong to discarded code. -/
  records : ∀ table b, all_records_dead inputs file of sec table = ok b → b = false

private theorem step {inputs : Inputs (σ := σ)} {has noload} {file sec : Std.Usize} {of : ObjectFile (σ := σ)} (gnu : inputs.ld_lld = false)
    (readable : ∀ table, bald_input_types.ObjectFile.relas_for of sec = ok (.Ok table) → ∃ rs, Reads of sec rs) {a b : Uses}
    (ran : section_references inputs (has,noload) (file,of) sec a = ok b) :
    Grown a b ∧ (Placed inputs noload file of sec → ∀ rs, Reads of sec rs → ∀ r ∈ rs, ∀ g,
      candidate_of inputs file of r = ok (some g) → (g,sec,r.r_offset) ∈ b.1.val) := by
  have table_ : ∀ {table discarded}, bald_input_types.ObjectFile.relas_for of sec = ok (.Ok table) →
      relocated_references inputs (file,of) (sec,discarded,has) table a = ok b →
      Grown a b ∧ (discarded = false → Placed inputs noload file of sec → ∀ rs, Reads of sec rs → ∀ r ∈ rs, ∀ g,
        candidate_of inputs file of r = ok (some g) → (g,sec,r.r_offset) ∈ b.1.val) := by
    intro table discarded table_ ran
    obtain ⟨live,dead_⟩ := a
    obtain ⟨live',dead'⟩ := b
    simp only [relocated_references,gnu,Bool.false_eq_true,ite_false,bind_ok] at ran
    obtain ⟨dead,decides,ran⟩ := bound ran
    obtain ⟨it,starts,ran⟩ := bound ran
    have ran : relocated_references_loop inputs of it inputs.script inputs.ld_lld inputs.need_dead inputs.debug table file sec live dead_ dead
        false false none = ok (live',dead') := by rw [gnu]; exact ran
    have single : ∀ rs, Reads of sec rs → Yields it rs := by
      rintro rs ⟨table',it',t,i,yields⟩
      cases same (table_.symm.trans t)
      cases same (starts.symm.trans i)
      exact yields
    obtain ⟨rs,reads⟩ := readable table table_
    refine ⟨(loop_exact (single rs reads) ran).1,fun kept placed rs reads => (loop_exact (single rs reads) ran).2 ?_⟩
    subst kept
    simp only [Bool.false_eq_true,ite_false] at decides
    cases has with
    | false => exact (same decides).symm
    | true => exact placed.records _ _ decides
  have rest : ∀ {discarded}, (do
      let r ← bald_input_types.ObjectFile.relas_for of sec
      match r with
      | .Ok table => relocated_references inputs (file,of) (sec,discarded,has) table a
      | .Err _ => ok a) = ok b → Grown a b ∧ (discarded = false → Placed inputs noload file of sec → ∀ rs, Reads of sec rs → ∀ r ∈ rs, ∀ g,
        candidate_of inputs file of r = ok (some g) → (g,sec,r.r_offset) ∈ b.1.val) := by
    intro discarded ran
    obtain ⟨r,read,ran⟩ := bound ran
    cases r with
    | Ok table => exact table_ read ran
    | Err e =>
      cases same ran
      refine ⟨List.prefix_refl _,fun _ _ rs reads => ?_⟩
      obtain ⟨t,_,ok_,_⟩ := reads
      rw [read] at ok_; simp at ok_
  simp only [section_references] at ran
  obtain ⟨u,unallocated,ran⟩ := bound ran
  cases u with
  | true =>
    have no : ¬ Placed inputs noload file of sec := fun p => by have := p.allocated; rw [unallocated] at this; simp at this
    simp only [ite_true] at ran
    split at ran
    · obtain ⟨d,_,ran⟩ := bound ran
      exact ⟨(rest ran).1,fun p => absurd p no⟩
    · cases same ran; exact ⟨List.prefix_refl _,fun p => absurd p no⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨d,discarded,ran⟩ := bound ran
    obtain ⟨grown,found⟩ := rest ran
    refine ⟨grown,fun p => found ?_ p⟩
    rw [p.kept] at discarded; exact (same discarded).symm

private theorem all_steps {inputs : Inputs (σ := σ)} {has noload} {file : Std.Usize} {of : ObjectFile (σ := σ)} (gnu : inputs.ld_lld = false)
    (readable : ∀ sec table, bald_input_types.ObjectFile.relas_for of sec = ok (.Ok table) → ∃ rs, Reads of sec rs) (n : Nat) :
    ∀ {a b : Std.Usize} {v w : Uses}, b.val - a.val = n →
    file_references_loop inputs of ⟨a,b⟩ inputs.script inputs.ld_lld inputs.need_dead inputs.debug has noload file v = ok w →
    Grown v w ∧ ∀ sec : Std.Usize, a.val ≤ sec.val → sec.val < b.val → Placed inputs noload file of sec → ∀ rs, Reads of sec rs → ∀ r ∈ rs, ∀ g,
      candidate_of inputs file of r = ok (some g) → (g,sec,r.r_offset) ∈ w.1.val := by
  induction n with
  | zero =>
    intro a b v w left ran
    have done_ := LoopRounds.noNumber a b (by omega)
    obtain ⟨v1,v2⟩ := v
    rw [file_references_loop,LoopRounds.last (y := (v1,v2)) (by simp [file_references_loop.body,done_])] at ran
    cases same ran; exact ⟨List.prefix_refl _,fun sec low high => by omega⟩
  | succ n hyp =>
    intro a b v w left ran
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [file_references_loop,loop.eq_1] at ran
    simp only [file_references_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := bound ran
    obtain ⟨u,one,body⟩ := bound body
    rw [← same body] at ran
    obtain ⟨grown,found⟩ := step gnu (readable a) one
    obtain ⟨more,others⟩ := hyp (by omega) ran
    refine ⟨grown.trans more,fun sec low high placed rs reads r mem g is => ?_⟩
    by_cases here : sec.val = a.val
    · cases UScalar.eq_of_val_eq here
      exact more.subset (found placed rs reads r mem g is)
    · exact others sec (by omega) high placed rs reads r mem g is

/-- In GNU mode, Bald finds every use of a candidate by a relocation of a section that the output keeps. If it looks at
no section, no name of the file is a candidate (`names_candidate`). -/
theorem uses_found {inputs : Inputs (σ := σ)} {has noload} {file : Std.Usize} {of : ObjectFile (σ := σ)} {out : Uses} (gnu : inputs.ld_lld = false)
    (readable : ∀ sec table, bald_input_types.ObjectFile.relas_for of sec = ok (.Ok table) → ∃ rs, Reads of sec rs)
    (ran : file_references inputs (has,noload) file of = ok out) (names : names_candidate inputs.file_globals inputs.candidate file = ok true)
    {sec : Std.Usize} (inside : sec.val < of.sections.val.length) (placed : Placed inputs noload file of sec) {rs} (reads : Reads of sec rs)
    {r g} (mem : r ∈ rs) (is : candidate_of inputs file of r = ok (some g)) : (g,sec,r.r_offset) ∈ out.1.val := by
  simp only [file_references,names,bind_ok,ite_true] at ran
  exact (all_steps gnu readable _ rfl ran).2 sec (by simp) (by simpa using inside) placed rs reads r mem g is

#print axioms uses_found

end bald_undefined_diagnose.bald_undefined_collect
