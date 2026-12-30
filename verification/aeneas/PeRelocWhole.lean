import PeRelocGnu
import PeRelocForced

/-! The writers of a relocated field, if they succeed: what each leaves in the file and in the list of base relocations. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field
open PeLink.Reloc PeField PeRelocRule PeRelocApply
namespace PeRelocWhole

/-- `after` is `file` with the field that the entry `e` asks for, and `moved` has the base relocation that it needs. -/
def Fills (e : Entry) (i : RelocInput) (file after : Slice Std.U8) (moves moved : alloc.vec.Vec (Std.U64 × Std.U16)) : Prop :=
  match e with
  | .none => after = file ∧ moved = moves
  | .refused _ => False
  | .rule u => i.field.val+u.field.width ≤ file.val.length ∧
      (∃ v, u.apply (place i) (target i) 0 (word file.val i.field.val u.field.width) = .ok v ∧ Stored file after i.field.val u.field.width v) ∧
      moved.val = moves.val ++ movement u i

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem edited_ok {a b : Slice Std.U8} {p n : Nat} {f : Nat → Option Nat} (h : Edited a b p n (.Ok ()) f) :
    p+n ≤ a.val.length ∧ ∃ v, f (word a.val p n) = some v ∧ Stored a b p n v := by
  unfold Edited at h
  by_cases room : p+n ≤ a.val.length
  · rw [ite_eq_left room] at h
    cases e : f (word a.val p n) with
    | none => rw [e] at h; obtain ⟨⟨_,h⟩,_⟩ := h; cases h
    | some v => rw [e] at h; exact ⟨room,v,rfl,h.2⟩
  · rw [ite_eq_right room] at h; obtain ⟨⟨_,h⟩,_⟩ := h; cases h

theorem new_ok {u : Rule} {p : Place} {t : Target} {w v : Nat} (h : new u p t w = some v) : u.apply p t 0 w = .ok v := by
  unfold new at h
  cases e : u.apply p t 0 w with
  | error => rw [e] at h; cases h
  | ok x => rw [e] at h; cases h; rfl

/-- The shared writer does what the relocation type says. -/
theorem apply_fills {file after : Slice Std.U8} {i : RelocInput} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} (h : Laid i)
    (space : moves.val.length < Std.Usize.max) (run : bald_pe_reloc_field.apply file i moves = ok (.Ok (),after,moved)) :
    Fills (entry .microsoft (machine i) i.rtype.val) i file after moves moved := by
  obtain ⟨r,a,m,did,follows⟩ := apply_follows file i moves h space
  cases ok_inj (did.symm.trans run)
  unfold Fills
  unfold Follows at follows
  cases e : entry .microsoft (machine i) i.rtype.val with
  | none => rw [e] at follows; exact follows.2
  | refused => rw [e] at follows; obtain ⟨⟨_,h⟩,_⟩ := follows; cases h
  | rule u =>
    rw [e] at follows
    obtain ⟨room,v,is,put⟩ := edited_ok follows.1
    exact ⟨room,⟨v,new_ok is,put⟩,follows.2⟩

/-- A writer that refuses changes nothing. -/
theorem apply_keeps {file after : Slice Std.U8} {i : RelocInput} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} {e} (h : Laid i)
    (space : moves.val.length < Std.Usize.max) (run : bald_pe_reloc_field.apply file i moves = ok (.Err e,after,moved)) : after = file ∧ moved = moves := by
  obtain ⟨r,a,m,did,follows⟩ := apply_follows file i moves h space
  cases ok_inj (did.symm.trans run)
  unfold Follows at follows
  cases k : entry .microsoft (machine i) i.rtype.val with
  | none => rw [k] at follows; cases follows.1
  | refused => rw [k] at follows; exact follows.2
  | rule u =>
    rw [k] at follows
    refine ⟨?_,(alloc.vec.Vec.eq_iff _ _).mpr follows.2⟩
    have edit := follows.1
    unfold Edited at edit
    split at edit
    · cases edit.1
    · exact edit.2

/-- A call that never runs gets the low 32 bits of its distance. -/
theorem null_fills {file after : Slice Std.U8} {i : RelocInput} (fixed : i.target_absolute = true) (zero : i.target_rva.val = 0)
    (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (run : forced.write_null_call file i = ok (.Ok (),after)) :
    Fills (.rule ⟨.relative 4,.bytes 4 .wrap⟩) i file after moves moves := by
  obtain ⟨r,a,did,edit⟩ := PeRelocForced.write_null_call file i fixed zero
  cases ok_inj (did.symm.trans run)
  obtain ⟨room,v,is,put⟩ := edited_ok edit
  exact ⟨room,⟨v,new_ok is,put⟩,by simp [movement,Rule.rebase]⟩

/-- GNU ld's narrow fields. -/
theorem gnu_fills {file after : Slice Std.U8} {i : RelocInput} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} {fixed : Bool}
    (space : moves.val.length < Std.Usize.max) (m : i.machine.val = 0x8664 ∨ i.machine.val = 0x14c)
    (run : gnu.apply file i moves fixed = ok (.Ok true,after,moved)) :
    Fills (entry .gnu (machine i) i.rtype.val) i file after moves moved := by
  obtain ⟨o,out,a,m',form,did,narrow⟩ := PeRelocGnu.gnu_follows file i moves fixed space m
  cases ok_inj (did.symm.trans run)
  obtain ⟨o',form',is⟩ := PeRelocGnu.form_entry i.rtype (decide (i.machine.val = 0x14c))
  cases ok_inj (form.symm.trans form')
  cases o with
  | none => cases narrow.1
  | some q =>
    obtain ⟨n,relative⟩ := q
    obtain ⟨width,entry_,_⟩ := is
    obtain ⟨r,out,moved_,edit⟩ := narrow
    cases r with
    | Err => cases out
    | Ok u =>
      cases u
      obtain ⟨room,v,is,put⟩ := edited_ok edit
      have which : machine i = if decide (i.machine.val = 0x14c) = true then .i386 else .x64 := by
        rcases m with m | m <;> simp [machine,m]
      have wide : ∀ w, (PeRelocGnu.rule n.val relative w).field.width = n.val := by
        intro w; rcases width with rfl | rfl | rfl <;> cases relative <;> cases w <;> rfl
      rw [which,entry_]
      refine ⟨by rw [wide]; exact room,?_,moved_⟩
      rw [wide]
      split at is
      · exact ⟨v,new_ok is,put⟩
      · cases is

private theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- A type that isn't one of GNU ld's changes nothing. -/
theorem gnu_false {file after : Slice Std.U8} {i : RelocInput} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} {fixed : Bool}
    (run : gnu.apply file i moves fixed = ok (.Ok false,after,moved)) : after = file ∧ moved = moves := by
  by_cases m : i.machine.val = 0x8664 ∨ i.machine.val = 0x14c
  · obtain ⟨o,form,_⟩ := PeRelocGnu.form_entry i.rtype (decide (i.machine.val = 0x14c))
    rw [PeRelocGnu.steps_are file i moves fixed m o form] at run
    cases o with
    | none => cases ok_inj run; exact ⟨rfl,rfl⟩
    | some q =>
      exfalso
      obtain ⟨n,relative⟩ := q
      unfold PeRelocGnu.steps at run
      obtain ⟨r,_,run⟩ := bound run
      cases r with
      | Err => cases ok_inj run
      | Ok a =>
        obtain ⟨r,_,run⟩ := bound run
        cases r with
        | Err => cases ok_inj run
        | Ok v =>
          obtain ⟨⟨r,g⟩,_,run⟩ := bound run
          cases r with
          | Err => cases ok_inj run
          | Ok =>
            split at run
            · cases ok_inj run
            · split at run
              · cases ok_inj run
              · obtain ⟨_,_,run⟩ := bound run
                cases ok_inj run
  · unfold gnu.apply at run
    simp only [bald_coff_types.IMAGE_FILE_MACHINE_I386,bald_coff_types.IMAGE_FILE_MACHINE_AMD64] at run
    rw [ite_eq_right (fun e => m (.inr (congrArg UScalar.val e)))] at run
    rw [ite_eq_left (by simp only [bne_iff_ne,ne_eq]; exact fun e => m (.inl (congrArg UScalar.val e)))] at run
    cases ok_inj run
    exact ⟨rfl,rfl⟩

/-- Only x64 and i386 have GNU ld's types. -/
theorem gnu_machine {file after : Slice Std.U8} {i : RelocInput} {moves moved : alloc.vec.Vec (Std.U64 × Std.U16)} {fixed : Bool}
    (run : gnu.apply file i moves fixed = ok (.Ok true,after,moved)) : i.machine.val = 0x8664 ∨ i.machine.val = 0x14c := by
  by_contra m
  unfold gnu.apply at run
  simp only [bald_coff_types.IMAGE_FILE_MACHINE_I386,bald_coff_types.IMAGE_FILE_MACHINE_AMD64] at run
  rw [ite_eq_right (fun e => m (.inr (congrArg UScalar.val e)))] at run
  rw [ite_eq_left (by simp only [bne_iff_ne,ne_eq]; exact fun e => m (.inl (congrArg UScalar.val e)))] at run
  cases ok_inj run

/-- What `null_call` finds. -/
theorem null_is {file : Slice Std.U8} {i : RelocInput} (h : forced.null_call file i = ok true) : i.target_absolute = true ∧ i.target_rva.val = 0 ∧
    i.machine.val = 0x8664 ∧ i.rtype.val = 4 ∧ 0 < i.field.val ∧ ∃ b, file.val[i.field.val-1]? = some b ∧ (b.val = 0xe8 ∨ b.val = 0xe9) := by
  rw [PeRelocForced.null_call] at h
  exact of_decide_eq_true (ok_inj h)

#print axioms apply_fills
#print axioms apply_keeps
#print axioms null_fills
#print axioms gnu_fills
#print axioms gnu_false
#print axioms null_is
end PeRelocWhole
