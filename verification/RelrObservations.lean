import RelrDualRust
import RelrComparison

/-!
At a fixed slot, read the actual word verbatim if the loader made no
visit. Otherwise remove the run-time anchor, as in Elf.observe. This
also covers a slot whose last relocation was deleted many edits ago.
-/
namespace Relr.Pipeline

open Mixed History Store MappedHistory FileHistory

def sample (d : Dual.Layouts) (f : File) (anchor bias : Nat) (ops : List Action)
    (site : Nat) : Elf.Observation :=
  let count := visits ops site
  let v := Elf.peek 8 (Dual.applied d f bias ops) site
  (count, if count = 0 then v else (v + modulus 8 - (anchor + bias) % modulus 8) % modulus 8)

def expected (p : Dual.Plan) (anchor site : Nat) : Elf.Observation :=
  match p.actions.find? (fun a => a.site == site) with
  | none => (0, p.relr.words site)
  | some a =>
    let v := a.explicitValue.getD (p.relr.words a.site)
    (1, (v + modulus 8 - anchor % modulus 8) % modulus 8)

variable {d : Dual.Layouts} {p q : Dual.Plan} {f : File} {ops : List Action} {bias : Nat}

/-- Predict every observation from the logical history alone. A physical
plan may have permuted the RELA rows and the loader may shuffle them again. -/
theorem sample_exact (static : Dual.Static d) (r : Dual.Ready d q f)
    (rel : Dual.Strategy.Related q p) (loaded : Dual.Loaded d f p bias ops)
    (anchor site : Nat) (field : site ∈ d.relr.fields) :
    sample d f anchor bias ops site = expected p anchor site := by
  unfold sample expected
  rw [loaded.visits]
  cases h : p.actions.find? (fun a => a.site == site) with
  | some a =>
    have mem := List.mem_of_find?_eq_some h
    have eq : a.site = site := by simpa using List.find?_some h
    subst site
    have live : a.site ∈ p.sites := by
      rw [← Dual.action_sites]
      exact List.mem_map.mpr ⟨a, mem, rfl⟩
    simp only [ite_eq_left live, loaded.words a mem, Dual.intended]
    simp [Elf.displacement 8 (.inr rfl)]
  | none =>
    have absent : site ∉ p.sites := by
      rw [← Dual.action_sites]
      intro mem
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
      exact List.find?_eq_none.mp h a ha (beq_iff_eq.mpr eq)
    have same : read (Dual.applied d f bias ops) site 8 = read (virtual d.relr f) site 8 := by
      apply List.map_congr_left
      intro i hi
      have hi := List.mem_range.mp hi
      apply loaded.frame
      intro x hx
      have present : x ∈ q.sites := by
        rw [← Dual.action_sites] at hx ⊢
        exact (rel.actions.map Action.site).mem_iff.mpr hx
      have apart := static.separate site field x (r.valid.covered x present)
        (fun eq => absent (eq.symm ▸ hx))
      unfold Apart at apart
      omega
    have eq : memory 8 false d.left f = q.relr.words :=
      congrArg (fun s : Refinement.State => s.image.words) r.packed
    have word := congrFun ((memory_virtual static.left false f).trans eq) site
    rw [rel.packed] at word
    simp only [ite_eq_right absent, ite_true, Elf.peek, same, Prod.mk.injEq, true_and]
    simpa [memory, direct, field, fetch, order] using word

end Relr.Pipeline
