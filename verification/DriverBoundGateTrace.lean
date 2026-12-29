import DynRust

/-! Normal-edge projection of resolution::run from the diagnostic call.
Check a remaining word at every edge, including back edges in the hint
and hash-table loops. The certificate proves a property of *every* finite
return. A separate witness checks that the graph admits a return. -/
namespace LinkReference.Equivalence.DriverBoundGate

inductive Op where
  | diagnose | take | wrap | numeric | warn | pack
  deriving DecidableEq, Repr

structure Edge where
  src : Nat
  ops : List Op
  dst : Option Nat
  deriving DecidableEq, Repr

abbrev Graph := List Edge
abbrev Labels := Nat → List Op

inductive Returns (g : Graph) : Nat → List Op → Prop where
  | done {pc ops} : ⟨pc,ops,none⟩ ∈ g → Returns g pc ops
  | step {pc ops next rest} : ⟨pc,ops,some next⟩ ∈ g →
      Returns g next rest → Returns g pc (ops ++ rest)

def valid (g : Graph) (labels : Labels) : Bool :=
  g.all fun e => decide (labels e.src = e.ops ++ (e.dst.map labels).getD [])

theorem exactWord {g : Graph} {labels : Labels} {pc : Nat} {w : List Op}
    (ok : valid g labels = true) (run : Returns g pc w) : w = labels pc := by
  have law := List.all_eq_true.mp ok
  induction run with
  | done h => simpa using (of_decide_eq_true (law _ h)).symm
  | step h _ ih => rw [ih]; exact (of_decide_eq_true (law _ h)).symm

/-- A path of program counters, stopping at a real return. -/
def admits (g : Graph) (pc : Nat) : List Nat → Bool
  | [] => g.any fun e => e.src == pc && e.dst == none
  | n :: ns => (g.any fun e => e.src == pc && e.dst == some n) && admits g n ns

theorem possible {g : Graph} {pc : Nat} {ns : List Nat}
    (h : admits g pc ns = true) : ∃ w, Returns g pc w := by
  induction ns generalizing pc with
  | nil =>
    simp only [admits,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨_,ops,_⟩,mem,rfl,rfl⟩ := h
    exact ⟨ops,.done mem⟩
  | cons n ns ih =>
    simp only [admits,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨_,ops,_⟩,mem,rfl,rfl⟩,rest⟩ := h
    obtain ⟨w,path⟩ := ih rest
    exact ⟨_,.step mem path⟩

end LinkReference.Equivalence.DriverBoundGate
