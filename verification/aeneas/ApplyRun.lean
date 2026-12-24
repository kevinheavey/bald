import ApplyPlain
import LinkFields

/-! The loop over a section's relocations writes one piece after the other,
like the reference. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkBytes
set_option linter.unusedSimpArgs false

namespace Apply
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- Bytes to store, with the offset of the first. -/
abbrev Pieces := List (Nat × List Std.U8)

/-- These pieces are in the section, and storing them in order gives `u`. -/
def Stores (s : Slice Std.U8) (ps : Pieces) (u : Slice Std.U8) : Prop :=
  (∀ p ∈ ps, p.1 + p.2.length ≤ s.val.length) ∧ u.val = ps.foldl (fun l p => l.setSlice! p.1 p.2) s.val

theorem Stores.size {s u : Slice Std.U8} {ps : Pieces} (h : Stores s ps u) : u.val.length = s.val.length := by
  rw [h.2]
  have all (ps : Pieces) (l : List Std.U8) : (ps.foldl (fun l p => l.setSlice! p.1 p.2) l).length = l.length := by
    induction ps generalizing l with
    | nil => rfl
    | cons p ps ih => rw [List.foldl_cons, ih, List.length_setSlice!]
  exact all ps _

theorem Stores.none (s : Slice Std.U8) : Stores s [] s := ⟨by simp, rfl⟩

theorem Stores.one {s u : Slice Std.U8} {k : Nat} {b : List Std.U8} (room : k + b.length ≤ s.val.length) (is : u.val = s.val.setSlice! k b) :
    Stores s [(k, b)] u := ⟨by simpa using room, is⟩

theorem Stores.append {s u w : Slice Std.U8} {ps qs : Pieces} (h : Stores s ps u) (g : Stores u qs w) : Stores s (ps ++ qs) w := by
  refine ⟨fun p in_ => ?_, by rw [List.foldl_append, ← h.2, g.2]⟩
  rcases List.mem_append.mp in_ with i | i
  · exact h.1 p i
  · rw [← h.size]; exact g.1 p i

/-- Storing the pieces is the reference's `Patch.puts`. -/
theorem Stores.puts {s u : Slice Std.U8} {ps : Pieces} (h : Stores s ps u) :
    CoreLink.Patch.puts (bytes s.val) (ps.map fun p => (p.1, bytes p.2)) = .ok (bytes u.val) := by
  rw [h.2]
  have all (ps : Pieces) (l : List Std.U8) (fit : ∀ p ∈ ps, p.1 + p.2.length ≤ l.length) :
      CoreLink.Patch.puts (bytes l) (ps.map fun p => (p.1, bytes p.2)) = .ok (bytes (ps.foldl (fun l p => l.setSlice! p.1 p.2) l)) := by
    induction ps generalizing l with
    | nil => rfl
    | cons p ps ih =>
      have one := LinkFields.patched l p.2 p.1 (fit p (by simp))
      have rest := ih (l.setSlice! p.1 p.2) (fun q in_ => by rw [List.length_setSlice!]; exact fit q (by simp [in_]))
      simp only [CoreLink.Patch.puts, List.map_cons, List.foldlM_cons, one, List.foldl_cons] at rest ⊢
      exact rest
  exact all ps _ h.1

variable (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (stop : Std.Usize)

/-- One turn of the loop: record `i` stores these pieces, and record `j` is next. -/
def Turn (i j : Std.Usize) (l l' : L) (d d' : Bool) (s u : Slice Std.U8) (ps : Pieces) : Prop :=
  ∃ r, bald_reloc_records.Relocations.at relas i = ok r ∧ Stores s ps u ∧
    (row.Section.direct S s r = ok (true, u) ∧ j.val = i.val + 1 ∧ l' = l ∧ d' = d ∨
      ∃ pair, row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l d s r = ok (.Ok pair, l', d', u) ∧
        j.val = i.val + 1 + pair.toNat)

/-- The turns from record `i` on. -/
inductive Turns (l' : L) (d' : Bool) (u : Slice Std.U8) : Std.Usize → L → Bool → Slice Std.U8 → Pieces → Prop
  | done {i} (h : stop.val ≤ i.val) : Turns l' d' u i l' d' u []
  | turn {i j l d s l1 d1 s1 ps qs} (h : i.val < stop.val) (one : Turn M D I look S relas i j l l1 d d1 s s1 ps)
      (rest : Turns l' d' u j l1 d1 s1 qs) : Turns l' d' u i l d s (ps ++ qs)

variable {M D I look S relas stop}

theorem Turns.stores {l' l : L} {d' d : Bool} {u s : Slice Std.U8} {i : Std.Usize} {ps : Pieces}
    (h : Turns M D I look S relas stop l' d' u i l d s ps) : Stores s ps u := by
  induction h with
  | done _ => exact Stores.none u
  | turn _ one _ ih => obtain ⟨_, _, st, _⟩ := one; exact st.append ih

/-- One turn is one pass through the loop's body. -/
theorem Turn.body {i j : Std.Usize} {l l1 : L} {d d1 : Bool} {s s1 : Slice Std.U8} {ps : Pieces} (h : i.val < stop.val)
    (one : Turn M D I look S relas i j l l1 d d1 s s1 ps) :
    run_loop.body M D I look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets
      S.debug S.dtp S.deletions S.jump_flip S.first_edit S.direct_words relas stop l s d i = ok (.cont (l1, s1, d1, j)) := by
  have x : i < stop := by simp [UScalar.lt_equiv]; omega
  have top : stop.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨m, add, wrap, is⟩ := Straight.plusSize i 1#usize (by simp; omega)
  obtain ⟨r, at_, _, way⟩ := one
  rcases way with ⟨go, next, rfl, rfl⟩ | ⟨pair, no, go, next⟩
  · have e : m = j := by apply (UScalar.eq_equiv _ _).mpr; rw [is, next]; rfl
    subst e
    simp only [run_loop.body, x, at_, add, wrap, go, uncurry, lift, ite_true, bind_ok, bind_tc_ok]
  · cases pair with
    | false =>
      have e : m = j := by apply (UScalar.eq_equiv _ _).mpr; rw [is, next]; rfl
      subst e
      simp only [run_loop.body, x, at_, add, wrap, no, go, uncurry, lift, ite_true, ite_false, Bool.false_eq_true,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok]
    | true =>
      have small : j.val ≤ Std.Usize.max := by scalar_tac
      obtain ⟨m', add', wrap', is'⟩ := Straight.plusSize m 1#usize (by rw [is]; simpa [next] using small)
      have e : m' = j := by apply (UScalar.eq_equiv _ _).mpr; rw [is', is, next]; rfl
      subst e
      simp only [run_loop.body, x, at_, add, wrap, no, go, uncurry, lift, ite_true, ite_false, Bool.false_eq_true,
        core.result.Result.Insts.CoreOpsTry.branch, add', wrap', bind_ok, bind_tc_ok]

theorem Turns.loop {l' l : L} {d' d : Bool} {u s : Slice Std.U8} {i : Std.Usize} {ps : Pieces}
    (h : Turns M D I look S relas stop l' d' u i l d s ps) :
    run_loop M D I look S S.base S.shared_dyn S.branch_routes S.weak_calls S.unallocated S.tombstone S.tls_offsets S.debug S.dtp
      S.deletions S.jump_flip S.first_edit S.direct_words l s relas stop d i = ok (.Ok d', l', u) := by
  induction h with
  | @done i h =>
    have x : ¬ i < stop := by simp [UScalar.lt_equiv]; omega
    rw [run_loop, loop.eq_def]
    simp only [run_loop.body, x, ite_false, bind_ok, bind_tc_ok]
  | turn h one _ ih =>
    rw [run_loop, loop.eq_def]
    simp only [one.body h, bind_ok, bind_tc_ok]
    exact ih

/-- The whole loop, whatever its relocations are. -/
theorem Turns.run {l' l : L} {d' : Bool} {u s : Slice Std.U8} {first : Std.Usize} {ps : Pieces}
    (h : Turns M D I look S relas stop l' d' u first l false s ps) :
    bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok d', l', u) := h.loop

#print axioms Turns.run

end Apply
