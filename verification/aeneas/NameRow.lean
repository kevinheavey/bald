import NameProviders

/-! What the table has for one name after its definitions, and how one more definition changes it. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers bald_resolve_lazy_shard.bald_resolve_scan_order
open bald_resolve_lazy_shard.bald_resolve_lazy_buffers
open NameHeads (Row push rows heads strong Rowed Twin)
open NameOrdinals (label several twice)
open NameProviders (number start view)
namespace NameRow
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Key := Std.U64 × Std.U32
def key (e : LazyEntry) : Key := (e.confirm, e.name_len)

/-- The definitions `ms` of a name, as the table has them: the first one and the first real one, two flags, and a row if
several archives have the name. -/
structure Named (o : ScanOrder) (ms : List (Nat × Bool)) (ord : NameOrdinal) (md : Metadata) (row : Option (alloc.vec.Vec Provider)) : Prop where
  first : (ms.map (·.1)).head? = some (number md.any_member)
  real : md.real_member.map number = (ms.find? (·.2)).map (·.1)
  several : several ord ↔ 1 < (rows (start o) ms).length
  twice : twice ord ↔ Twin (start o) (ms.map (·.1))
  listed : row.map (·.val.map view) = if 1 < (rows (start o) ms).length then some (rows (start o) ms) else none

/-- The first real definer after one more definition. -/
def firm (md : Metadata) (m : MemberIndex) (real : Bool) : Metadata :=
  { md with real_member := if real then md.real_member.or (some m) else md.real_member }

variable {o : ScanOrder} {ms : List (Nat × Bool)} {ord : NameOrdinal} {md : Metadata} {row : Option (alloc.vec.Vec Provider)}

theorem Named.firm (n : Named o ms ord md row) (m : MemberIndex) (real : Bool) :
    (NameRow.firm md m real).real_member.map number = ((ms ++ [(number m, real)]).find? (·.2)).map (·.1) := by
  have := n.real
  rw [List.find?_append]
  cases real <;> cases h : md.real_member <;> cases k : ms.find? (·.2) <;> simp_all [NameRow.firm]

/-- A name of one archive has one leader, its first definer. -/
theorem Named.lone (n : Named o ms ord md row) (r : Rowed (start o)) (sorted : (ms.map (·.1)).Pairwise (· ≤ ·)) (one : ¬NameOrdinals.several ord) :
    rows (start o) ms = [(number md.any_member, (ms.find? (·.2)).map (·.1))] ∧ ∀ d ∈ ms, start o d.1 = start o (number md.any_member) := by
  have l := NameHeads.heads_exact r _ sorted
  rw [← NameHeads.rows_heads] at l
  have short : (rows (start o) ms).length ≤ 1 := Nat.not_lt.mp fun c => one (n.several.mpr c)
  have firstIn := n.first
  obtain ⟨d, rest, e⟩ : ∃ d rest, ms = d :: rest := by
    cases ms with
    | nil => cases firstIn
    | cons d rest => exact ⟨d, rest, rfl⟩
  have ed : d.1 = number md.any_member := by rw [e] at firstIn; simpa using firstIn
  have least : ∀ x ∈ ms, d.1 ≤ x.1 := by
    intro x hx
    rw [e, List.map_cons, List.pairwise_cons] at sorted
    rw [e] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact sorted.1 _ (List.mem_map_of_mem hx)
  have leads : d.1 ∈ (rows (start o) ms).map (·.1) := (l.mem _).mpr ⟨by rw [e]; simp, fun j hj lt => by
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp hj
    have := least x hx
    omega⟩
  match h : rows (start o) ms, short, leads with
  | [p], _, leads =>
    have ep : d.1 = p.1 := by simpa using leads
    have all : ∀ x ∈ ms, start o x.1 = start o d.1 := by
      intro x hx
      obtain ⟨w, last, same⟩ := l.last ((ms.map (·.1)).getLast (by rw [e]; simp)) (List.getLast?_eq_some_getLast _)
      rw [h] at last
      have ew : w = d.1 := by rw [ep]; simpa using last.symm
      have up := r.up (least x hx)
      have below : x.1 ≤ (ms.map (·.1)).getLast (by rw [e]; simp) := by
        have hm : x.1 ∈ ms.map (·.1) := List.mem_map_of_mem hx
        rcases List.eq_nil_or_concat (ms.map (·.1)) with c | ⟨a, z, c⟩
        · rw [c] at hm; cases hm
        · simp only [List.concat_eq_append] at c
          simp only [c, List.getLast_append_singleton]
          rw [c] at hm sorted
          rcases List.mem_append.mp hm with hm | hm
          · exact (List.pairwise_append.mp sorted).2.2 _ hm _ (by simp)
          · exact Nat.le_of_eq (by simpa using hm)
      have top := r.up below
      rw [ew] at same
      omega
    refine ⟨?_, fun x hx => ed ▸ all x hx⟩
    have str := NameHeads.rows_strong r ms sorted p (by rw [h]; simp)
    have : p.2 = (ms.find? (·.2)).map (·.1) := by
      rw [str, ← ep, NameHeads.strong]
      congr 1
      refine List.find?_congr fun x hx => ?_
      simp [all x hx]
    rw [← this, ← ed, ep]

/-- A new definition by a member of the only archive that has the name. -/
theorem Named.stay (n : Named o ms ord md row) (r : Rowed (start o)) {m : MemberIndex} {real : Bool} {new : NameOrdinal}
    (sorted : ((ms ++ [(number m, real)]).map (·.1)).Pairwise (· ≤ ·)) (one : ¬NameOrdinals.several ord)
    (near : start o (number m) ≤ number md.any_member)
    (kept : NameOrdinals.several new ↔ NameOrdinals.several ord)
    (pair : NameOrdinals.twice new ↔ NameOrdinals.twice ord ∨ number md.any_member ≠ number m) :
    Named o (ms ++ [(number m, real)]) new (NameRow.firm md m real) row := by
  have sorted' := sorted
  rw [List.map_append, List.map_singleton] at sorted'
  obtain ⟨before, -, below⟩ := List.pairwise_append.mp sorted'
  obtain ⟨lone, all⟩ := n.lone r before one
  have le : number md.any_member ≤ number m := below _ (List.mem_of_mem_head? n.first) _ (by simp)
  have same : start o (number md.any_member) = start o (number m) := r.row _ _ near le
  have next : (rows (start o) (ms ++ [(number m, real)])).length = 1 := by
    rw [NameHeads.rows_snoc, lone]; simp [push, same]
  have few : ¬ 1 < (rows (start o) ms).length := by rw [lone]; simp
  refine ⟨?_, n.firm m real, ?_, ?_, ?_⟩
  · rw [List.map_append, List.head?_append, n.first]; rfl
  · rw [kept, n.several, next, lone]; simp
  · rw [pair, n.twice, List.map_append, List.map_singleton, NameHeads.twin_snoc r sorted', ← NameHeads.rows_heads, lone]
    simp [same]
  · rw [n.listed, ite_eq_right few, ite_eq_right (by omega)]

/-- The list that a provider in another archive than the first goes into. -/
def base (row : Option (alloc.vec.Vec Provider)) (p : Provider) : List Row := (row.map (·.val.map view)).getD [view p]

/-- A new definition of a name that several archives have, or now have. -/
theorem Named.spread (n : Named o ms ord md row) (r : Rowed (start o)) {m : MemberIndex} {real : Bool} {new : NameOrdinal}
    (sorted : ((ms ++ [(number m, real)]).map (·.1)).Pairwise (· ≤ ·))
    (far : NameOrdinals.several ord ∨ number md.any_member < start o (number m)) {p : Provider}
    (member : p.member = md.any_member)
    (strong_ : p.strong = (NameRow.firm md m real).real_member.filter fun x => decide (start o (number x) = start o (number md.any_member))) :
    base row p = rows (start o) ms ∧
    ∀ (dup : Bool) (next : alloc.vec.Vec Provider), next.val.map view = push (start o) (base row p) (number m, real) →
      (dup = true ↔ ∃ h, (base row p).getLast?.map (·.1) = some h ∧ start o h = start o (number m) ∧ h ≠ number m) →
      (NameOrdinals.several new ↔ NameOrdinals.several ord ∨ 1 < next.val.length) → (NameOrdinals.twice new ↔ NameOrdinals.twice ord ∨ dup = true) →
      Named o (ms ++ [(number m, real)]) new (NameRow.firm md m real) (some next) := by
  have sorted' := sorted
  rw [List.map_append, List.map_singleton] at sorted'
  obtain ⟨before, -, below⟩ := List.pairwise_append.mp sorted'
  have le : number md.any_member ≤ number m := below _ (List.mem_of_mem_head? n.first) _ (by simp)
  have start_ : base row p = rows (start o) ms ∧ 1 < (push (start o) (rows (start o) ms) (number m, real)).length := by
    by_cases many : NameOrdinals.several ord
    · have long := n.several.mp many
      refine ⟨by rw [base, n.listed, ite_eq_left long]; rfl, ?_⟩
      unfold push
      split
      · split <;> simp <;> omega
      · rename_i none_
        rw [List.getLast?_eq_none_iff.mp none_] at long
        simp at long
    · obtain ⟨lone, all⟩ := n.lone r before many
      have few : ¬ 1 < (rows (start o) ms).length := by rw [lone]; simp
      have out := (r.before le).mp (far.resolve_left many)
      refine ⟨?_, by rw [lone]; simp [push, out]⟩
      have firm := n.firm m real
      have old := n.real
      rw [base, n.listed, ite_eq_right few, lone]
      show [view p] = _
      rw [view, member, strong_]
      congr 2
      cases h : md.real_member with
      | some x =>
        rw [h] at old
        have : (NameRow.firm md m real).real_member = some x := by cases real <;> simp [NameRow.firm, h]
        obtain ⟨d, hd, ed⟩ := Option.map_eq_some_iff.mp old.symm
        have near := all d (List.mem_of_find?_eq_some hd)
        rw [ed] at near
        rw [this, ← old]
        simp [near]
      | none =>
        rw [h] at old
        rw [← old]
        cases real <;> simp [NameRow.firm, h, Ne.symm out]
  refine ⟨start_.1, fun dup next push_ dup_ several_ twice_ => ?_⟩
  rw [start_.1] at push_ dup_
  rw [← NameHeads.rows_snoc] at push_
  have size : next.val.length = (rows (start o) (ms ++ [(number m, real)])).length := by rw [← push_]; simp
  have long : 1 < (rows (start o) (ms ++ [(number m, real)])).length := by rw [NameHeads.rows_snoc]; exact start_.2
  refine ⟨?_, n.firm m real, ?_, ?_, ?_⟩
  · rw [List.map_append, List.head?_append, n.first]; rfl
  · rw [several_, size]; exact ⟨fun _ => long, .inr⟩
  · rw [twice_, dup_, n.twice, List.map_append, List.map_singleton, NameHeads.twin_snoc r sorted', ← NameHeads.rows_heads, List.getLast?_map]
  · rw [ite_eq_left long, ← push_]; rfl

/-- The first definition of a name. -/
theorem fresh (o : ScanOrder) (m : MemberIndex) (real : Bool) {ord : NameOrdinal} (one : ¬several ord) (single : ¬twice ord) :
    Named o [(number m, real)] ord ⟨m, if real then some m else none⟩ none := by
  refine ⟨rfl, by cases real <;> rfl, ?_, ?_, rfl⟩
  · simp [one, rows, push]
  · simp [single, Twin]

end NameRow
