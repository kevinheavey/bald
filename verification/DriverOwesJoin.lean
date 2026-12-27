import ClaimStages

/-! Join the final conditions without moving between selections, placements or files. -/
namespace LinkReference.Equivalence.DriverOwesJoin
open SystemLink.Meaning

set_option maxHeartbeats 1000000 in
theorem late {c : Case} {x : String × Bool} (mem : x ∈ c.conditions) :
    owner x.1 ≠ .selection ∧ owner x.1 ≠ .slots := by
  have names := List.mem_map_of_mem (f := Prod.fst) mem
  rw [every_condition] at names
  exact (show ∀ n ∈ owners.map Prod.fst, owner n ≠ .selection ∧ owner n ≠ .slots by
    decide +kernel) _ names

theorem assemble {c : Case} (layout : Delivers .layout c) (tables : Delivers .tables c)
    (contents : Delivers .contents c) (unwinding : Delivers .unwinding c)
    (traces : Delivers .traces c) : ∀ stage, Delivers stage c
  | .selection => fun _ mem h => ((late mem).1 h).elim
  | .slots => fun _ mem h => ((late mem).2 h).elim
  | .layout => layout
  | .tables => tables
  | .contents => contents
  | .unwinding => unwinding
  | .traces => traces

variable {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}

theorem selection : Owes s m .selection := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem h
  exact ((late mem).1 h).elim

theorem slots : Owes s m .slots := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem h
  exact ((late mem).2 h).elim

def Five (c : Case) : Prop :=
  Delivers .layout c ∧ Delivers .tables c ∧ Delivers .contents c ∧
  Delivers .unwinding c ∧ Delivers .traces c

/-- The five streams can prove their claims on the reader result they obtain
from the write. Determinism identifies that result with the file in Owes. -/
theorem ofWrite (prove : ∀ files args p extra kept x t l b,
    Ready s m files args p extra kept x t l → s.write x t l = some b →
    ∃ f, File.open b (m.places t l).startup = .ok f ∧
      Five ⟨p.grown extra,m.places t l,f⟩) :
    ∀ stage, Owes s m stage := by
  intro stage files args p extra kept x t l b f ready written _ opened
  obtain ⟨g,read,layout,tables,contents,unwinding,traces⟩ :=
    prove files args p extra kept x t l b ready written
  have same := Except.ok.inj (read.symm.trans opened)
  subst g
  exact assemble layout tables contents unwinding traces stage

/-- Direct interface for independently proved pipeline claims. -/
theorem owes (layout : Owes s m .layout) (tables : Owes s m .tables)
    (contents : Owes s m .contents) (unwinding : Owes s m .unwinding)
    (traces : Owes s m .traces) : ∀ stage, Owes s m stage
  | .selection => selection
  | .slots => slots
  | .layout => layout
  | .tables => tables
  | .contents => contents
  | .unwinding => unwinding
  | .traces => traces

#print axioms selection
#print axioms slots
#print axioms ofWrite
#print axioms owes

end LinkReference.Equivalence.DriverOwesJoin
