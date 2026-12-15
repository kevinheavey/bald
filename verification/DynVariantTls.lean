import DynTlsUse
import DynPltExtra

/-! GNU x86-64 shared objects. The relocation table is selected by the
effective TLS model. The slot section additionally depends on lazy binding. -/
namespace Relr.Dynamic.Variant
open Flow Flow.Input Flow.Input.Repeated Elf Store

structure Mode where
  lazy : Bool
  jumps : Nat

def pass (us : List Use) := arrange true true us

def resolved (us : List Use) := key true true us

def lane (us : List Use) (desc : Bool) :=
  (pass us).rows.filter fun k => k.2 == desc

def cells (m : Mode) (us : List Use) (desc : Bool) :=
  if m.lazy then (pass us).slots.filter (fun k => k.2 == desc) else (pass us).slots

def reserve (m : Mode) (desc : Bool) :=
  if m.lazy && desc then 24+8*m.jumps else 0

def assign (m : Mode) (us : List Use) (k : Key) : Binding :=
  {row (pass us) k with slot := reserve m k.2 + offset (cells m us k.2) k}

theorem merge (us : List Use) (u : Use) (h : u ∈ us) :
    (resolved us u).2 = true ↔ ∀ v ∈ us, v.name = u.name → v.desc = true := by
  have cond : (us.any fun v => v.name == u.name && !v.desc) = false ↔
      ∀ v ∈ us, v.name = u.name → v.desc = true := by
    rw [← Bool.not_eq_true]
    simp [List.any_eq_true]
  simp [resolved,key,cond]
  exact fun e => e u h rfl

theorem routes (us : List Use) (k : Key) (desc : Bool) :
    k ∈ lane us desc ↔ (∃ u ∈ us, resolved us u = k) ∧ k.2 = desc := by
  obtain ⟨_,_,_,_,ks,rs⟩ := inventory true true us
  simp [lane,pass,rs,ks,resolved]

theorem uniqueRows (us : List Use) (desc : Bool) : (lane us desc).Nodup :=
  List.Pairwise.filter _ (inventory true true us).2.2.1

theorem uniqueSlots (m : Mode) (us : List Use) (desc : Bool) :
    (cells m us desc).Nodup := by
  unfold cells
  split
  · exact List.Pairwise.filter _ (inventory true true us).2.1
  · exact (inventory true true us).2.1

private theorem position (ks : List Key) (k : Key) (mem : k ∈ ks) :
    ks[ks.indexOf k]? = some k ∧ offset ks k + bytesFor k ≤ total ks := by
  induction ks with
  | nil => contradiction
  | cons a as ih =>
    by_cases e : a = k
    · simp [offset,List.indexOf_cons,e,total]
    · obtain ⟨idx,b⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      simp [offset,List.indexOf_cons,(beq_eq_false_iff_ne _ _).mpr e,total,Nat.add_assoc,idx] at b ⊢
      exact b

theorem allocated (m : Mode) (us : List Use) (u : Use) (h : u ∈ us) :
    let k := resolved us u
    let ks := cells m us k.2
    let rs := lane us k.2
    rs[rs.indexOf k]? = some k ∧ k ∈ ks ∧
    (assign m us k).slot + bytesFor k ≤ reserve m k.2 + total ks := by
  intro k ks rs
  have mem : k ∈ (pass us).slots := (inventory true true us).2.2.2.2.1 k |>.mpr ⟨u,h,rfl⟩
  have yes : k ∈ ks := by dsimp only [ks,cells]; split <;> simp [mem]
  have inside := (position ks k yes).2
  refine ⟨(position rs k ((routes ..).mpr ⟨⟨u,h,rfl⟩,rfl⟩)).1,yes,?_⟩
  change reserve m k.2 + offset ks k + bytesFor k ≤ _
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left inside _

def region (m : Mode) (k : Key) := m.lazy && k.2

theorem disjoint (m : Mode) (us : List Use) (u v : Use) (hu : u ∈ us) (hv : v ∈ us)
    (ne : resolved us u ≠ resolved us v)
    (same : region m (resolved us u) = region m (resolved us v)) :
    let k := resolved us u
    let j := resolved us v
    let a := (assign m us k).slot
    let b := (assign m us j).slot
    a + bytesFor k ≤ b ∨ b + bytesFor j ≤ a := by
  intro k j a b
  have ka := (allocated m us u hu).2.1
  have jb := (allocated m us v hv).2.1
  change k ∈ cells m us k.2 at ka
  change j ∈ cells m us j.2 at jb
  change (m.lazy && k.2) = (m.lazy && j.2) at same
  have eq : cells m us k.2 = cells m us j.2 := by
    cases e : m.lazy <;> simp [cells,e] at same ⊢
    rw [same]
  rw [eq] at ka
  have sep := separate _ _ _ ka jb ne
  dsimp only [a,b,assign,reserve]
  rw [same,eq]
  omega

def policy (got : Nat) (desc : Bool) : Cfg := ⟨got,0,desc,true,true,false,true⟩

theorem split (got : Nat) (desc : Bool) (xs : List Binding) :
    plan (policy got desc) (xs.map Binding.entry) =
      ⟨(xs.filter (fun x => x.desc == desc)).map (fun x => x.request got),false⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : spec (policy got desc) x.entry =
        (if x.desc == desc then one (x.request got) else done) := by
      cases desc <;> cases e : x.desc <;>
        simp [spec,Binding.entry,Binding.request,policy,external,e]
    rw [List.map_cons,plan,h,ih,List.filter_cons]
    cases x.desc == desc <;> rfl

def entries (m : Mode) (us : List Use) :=
  ((pass us).rows.map (assign m us)).map Binding.entry

theorem selected (m : Mode) (us : List Use) (got : Nat) (desc : Bool) :
    (plan (policy got desc) (entries m us)).rows =
      (lane us desc).map (fun k => (assign m us k).request got) := by
  unfold entries
  rw [split,List.filter_map,List.map_map]
  rfl

end Relr.Dynamic.Variant
