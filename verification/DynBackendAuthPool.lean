import DynBackendAuth
import DynOrder

namespace Relr.Dynamic.Backend.Auth
open Order Wire

def phase (active latePass : Bool) (xs : List Candidate) :=
  xs.filterMap fun r => if (r.kind == .ifunc) == latePass then remaining active r else none

theorem contribution (active pass : Bool) (xs : List Candidate) (row : Record) :
    row ∈ phase active pass xs ↔
      ∃ r ∈ xs, (r.kind == .ifunc) = pass ∧ remaining active r = some row := by
  simp [phase,List.mem_filterMap]
  apply exists_congr
  intro c
  split <;> simp_all

theorem accounting (active : Bool) (xs : List Candidate) :
    (phase active false xs).length + (phase active true xs).length +
      (xs.filter (compress active)).length = (xs.filter (·.kind != .null)).length := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    unfold phase at *
    have null := (exclusive active r).2
    cases k : r.kind <;> cases h : compress active r <;>
      simp [k,h] at null <;>
      simp [List.filterMap_cons,List.filter_cons,k,h,remaining] at * <;> omega

def install (p : Pool) (active : Bool) (data got : List Candidate) : Pool :=
  {p with authGot := phase active false got, authResolvers := phase active true got,
          authData := phase active false data, authDataResolvers := phase active true data}

theorem complete (a : Arch) (p : Pool) (m : Mode) (syms : Symbols) (active : Bool)
    (data got : List Candidate) :
    let xs := data ++ if p.inputOnly then [] else got
    (reorder a m syms (install p active data got).records).length +
      (xs.filter (compress active)).length =
      (install p active [] []).records.length + (xs.filter (·.kind != .null)).length := by
  have d := accounting active data
  have g := accounting active got
  rw [(preserved ..).length_eq]
  cases h : p.inputOnly <;>
    simp [install,Pool.records,Pool.relatives,Pool.symbolic,h,List.filter_append,phase] at * <;> omega

theorem reaches (a : Arch) (p : Pool) (m : Mode) (syms : Symbols) (active : Bool)
    (data got : List Candidate) (c : Candidate) (row : Record)
    (member : c ∈ data ∨ (!p.inputOnly ∧ c ∈ got))
    (written : remaining active c = some row) :
    row ∈ reorder a m syms (install p active data got).records := by
  rw [(exact_pool ..).mem_iff]
  rcases member with hd|⟨off,hg⟩
  · have src := (contribution active (c.kind == .ifunc) data row).mpr ⟨c,hd,rfl,written⟩
    cases h : (c.kind == .ifunc) <;> simp [h,install,Pool.additional] at src ⊢ <;> simp [src]
  · simp at off
    have src := (contribution active (c.kind == .ifunc) got row).mpr ⟨c,hg,rfl,written⟩
    cases h : (c.kind == .ifunc) <;> simp [h,install,Pool.additional,off] at src ⊢ <;> simp [src]

end Relr.Dynamic.Backend.Auth
