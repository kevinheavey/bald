import Std

/-! Finite pre-settlement checks for the GNU renamed pair. The shard join
can choose any numbering. A probe may collide or miss on arbitrary keys.
The name check models the comparison before accepting a probe. -/
namespace LinkReference.Equivalence.DriverMissingWalk

abbrev Key := List Nat
def entry : Key := [95,115,116,97,114,116]
def missing : Key := [103]
def provider : Key := [102]

variable {α : Type} (name : α → Key) (zero : α → Bool) (gs : List α)

def checked (probe : Key → Option Nat) (n : Key) : Option Nat := do
  let i ← probe n
  let g ← gs[i]?
  guard (name g = n)
  return i

/-- Point observations at the three physical nonlocal rows. No condition
on the probe at other keys, including GNU's three synthetic names. -/
def Hit (probe : Key → Option Nat) (n : Key) (undef : Bool) : Prop :=
  ∃ i g, probe n = some i ∧ gs[i]? = some g ∧ name g = n ∧ zero g = undef

/-- Same rank filter and numbering as ShardLists.candidates 0. -/
def ids := (gs.zipIdx.filter fun p => zero p.1).map Prod.snd

variable {name zero gs} {probe : Key → Option Nat}

theorem member {i : Nat} :
    i ∈ ids zero gs ↔ ∃ g, gs[i]? = some g ∧ zero g = true := by
  constructor
  · intro h
    obtain ⟨⟨g,j⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨row,z⟩ := List.mem_filter.mp mem
    exact ⟨g,List.mem_zipIdx_iff_getElem?.mp row,z⟩
  · rintro ⟨g,row,z⟩
    exact List.mem_map.mpr ⟨(g,i),List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr row,z⟩,rfl⟩

private theorem once : (ids zero gs).Nodup := by
  have h : (gs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  exact h.sublist (List.Sublist.map _ List.filter_sublist)

/-- The first conclusion about lookup has the shape of
bald_resolve_assign.Tabled. The singleton concerns the gathered prefix,
before the saved cursor skips newly appended GNU bounds. -/
theorem table (capacity : gs.length ≤ 3)
    (a : Hit name zero gs probe entry false)
    (u : Hit name zero gs probe missing true)
    (b : Hit name zero gs probe provider false) :
    gs.length = 3 ∧
    (∀ n i, checked name gs probe n = some i ↔ ∃ g, gs[i]? = some g ∧ name g = n) ∧
    ∃ k, checked name gs probe missing = some k ∧ k < gs.length ∧ ids zero gs = [k] := by
  obtain ⟨i,x,pi,hx,nx,zx⟩ := a
  obtain ⟨k,y,pk,hy,ny,zy⟩ := u
  obtain ⟨j,z,pj,hz,nz,zz⟩ := b
  have ik : i ≠ k := by
    rintro rfl
    cases Option.some.inj (hx.symm.trans hy)
    exact absurd (nx.symm.trans ny) (by decide)
  have ij : i ≠ j := by
    rintro rfl
    cases Option.some.inj (hx.symm.trans hz)
    exact absurd (nx.symm.trans nz) (by decide)
  have kj : k ≠ j := by
    rintro rfl
    cases Option.some.inj (hy.symm.trans hz)
    exact absurd (ny.symm.trans nz) (by decide)
  have li := (List.getElem?_eq_some_iff.mp hx).1
  have lk := (List.getElem?_eq_some_iff.mp hy).1
  have lj := (List.getElem?_eq_some_iff.mp hz).1
  have cover (m : Nat) (lt : m < gs.length) : m = i ∨ m = k ∨ m = j := by omega
  have lookup (n m) : checked name gs probe n = some m ↔
      ∃ g, gs[m]? = some g ∧ name g = n := by
    constructor
    · intro h
      simp only [checked,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨l,_,g,hg,rest⟩ := h
      by_cases eq : name g = n
      · simp [guard,eq] at rest
        subst m
        exact ⟨g,hg,eq⟩
      · simp [guard,eq] at rest
    · rintro ⟨g,hg,rfl⟩
      rcases cover m (List.getElem?_eq_some_iff.mp hg).1 with rfl | rfl | rfl
      · cases Option.some.inj (hg.symm.trans hx)
        simp [checked,nx,pi,hg,guard]
      · cases Option.some.inj (hg.symm.trans hy)
        simp [checked,ny,pk,hg,guard]
      · cases Option.some.inj (hg.symm.trans hz)
        simp [checked,nz,pj,hg,guard]
  refine ⟨by omega,lookup,k,(lookup _ _).mpr ⟨y,hy,ny⟩,lk,?_⟩
  have only (m : Nat) (mem : m ∈ ids zero gs) : m = k := by
    obtain ⟨g,hg,t⟩ := member.mp mem
    rcases cover m (List.getElem?_eq_some_iff.mp hg).1 with rfl | rfl | rfl
    · cases Option.some.inj (hg.symm.trans hx); simp [zx] at t
    · rfl
    · cases Option.some.inj (hg.symm.trans hz); simp [zz] at t
  have mem : k ∈ ids zero gs := member.mpr ⟨y,hy,zy⟩
  have unique : (ids zero gs).Nodup := once
  cases h : ids zero gs with
  | nil => rw [h] at mem; cases mem
  | cons m ms =>
    have eq := only m (by rw [h]; exact .head _)
    subst m
    rw [h,List.nodup_cons] at unique
    cases ms with
    | nil => rfl
    | cons v vs =>
      have eq := only v (by rw [h]; exact .tail _ (.head _))
      subst v
      exact absurd (.head _) unique.1

#print axioms table
end LinkReference.Equivalence.DriverMissingWalk
