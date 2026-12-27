import DriverProductionDeferredContents

/-! Controls for the two failure layers, the end of a share and a
consumed call. These hold for arbitrary lookups and byte slices. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
namespace DriverProductionDeferred

variable {L α β ε : Type}

theorem outer (next : α → L → Slice Std.U8 → Result (Option β)) (e : Error) :
    propagate (ε := ε) (.fail e) next = .fail e ∧
    propagate (ε := ε) .div next = .div := by
  simp [propagate]

theorem inner (next : α → L → Slice Std.U8 → Result (Option β))
    (x : α) (e : ε) (l : L) (u : Slice Std.U8) :
    propagate (ok (.Err e,l,u)) next = ok none ∧
    propagate (ε := ε) (ok (.Ok x,l,u)) next = next x l u := by
  simp [propagate]

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {p : Part σ L} {s : Section (σ := σ)}

/-- At the exclusive end even a deferred row has no effect. -/
theorem empty (made : p.make = ok s) (past : p.stop.val ≤ p.first.val) :
    p.execute = ok (.Ok false,p.state,p.dst) := by
  have turns : Apply.Turns false false false p.look s p.relas p.stop p.state false
      p.dst p.first p.state false p.dst [] := .done past
  simp only [Part.execute,made,bind_tc_ok]
  exact turns.run

theorem ordered {pos i : Std.Usize} {st b u l d v} (h : Before p s pos st b u i l d v) :
    i.val ≤ pos.val := by
  induction h with
  | done => exact Nat.le_refl _
  | step _ turn _ ih =>
    obtain ⟨_,_,_,⟨_,inc,_,_⟩ | ⟨_,_,_,inc⟩⟩ := turn <;> omega

/-- The second record of a TLS pair is skipped even if its index lies
inside the share. No suffix starting after the pair reaches it. -/
theorem consumed {pos i j : Std.Usize} {st b u l d v}
    (call : pos.val = i.val + 1) (pair : j.val = i.val + 1 + true.toNat) :
    ¬ Before p s pos st b u j l d v := by
  intro h
  have bound := ordered h
  change j.val = i.val + 1 + 1 at pair
  omega

#print axioms outer
#print axioms inner
#print axioms empty
#print axioms ordered
#print axioms consumed
end DriverProductionDeferred
