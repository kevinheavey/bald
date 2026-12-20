import LinkDemandRowsMir
import LinkDemandObjects

/-! A symbol table used by the following edit. Work per exact name so
unrelated synthetic symbols need no counterpart in the input objects. -/
namespace LinkDemand.Elf
open LinkObjects

abbrev Table := List (Nat × Nat)

/-- A successful lookup reports the size of the implementation. Absence
and ambiguity are safe because both trigger the resize check. -/
def Accurate (a : Snapshot) (table : Table) (k : Nat) :=
  ∀ n, previous table k = some n → n = a.symbolSize k

/-- The arguments of each call to Definition::rows on the nonlocal,
non-TLS path. Section and string lookups use different namespaces. -/
structure Publication where
  symbol : Rows.Symbol
  offset : Nat
  base : Nat
  pin : Nat
  jump : Nat

def emit (lookup : Nat → Nat) (strings : Nat → List Nat) : List Publication → Option Table
  | [] => some []
  | u :: us => do
    let (entry,_) ← Rows.publish lookup u.symbol u.offset u.base u.pin u.jump
    let rest ← emit lookup strings us
    return if Mir.eligible (entry.info / 16) (entry.other % 4) entry.sectionId then
      (key (strings entry.name),entry.size) :: rest else rest

private theorem emitted {lookup strings us table}
    (ok : emit lookup strings us = some table) {z} (hit : z ∈ table) :
    ∃ u ∈ us, z = (key (strings u.offset),u.symbol.size) := by
  induction us generalizing table with
  | nil => cases ok; simp at hit
  | cons u us ih =>
    simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨entry,exported⟩,out,rest,tail,eq⟩ := ok
    dsimp only [Rows.publish] at out
    split at out
    · cases out
      cases eq
      dsimp only at hit
      split at hit
      · rcases List.mem_cons.mp hit with h | h
        · exact ⟨u,by simp,h⟩
        · obtain ⟨v,m,eq⟩ := ih tail h
          exact ⟨v,List.mem_cons_of_mem _ m,eq⟩
      · obtain ⟨v,m,eq⟩ := ih tail hit
        exact ⟨v,List.mem_cons_of_mem _ m,eq⟩
    · contradiction

/-- Keep a whole group of old rows for an unchanged name, or discard it.
Removing just one of two ambiguous entries could reveal a stale singleton.
The table can be reordered freely and any number of rows may be added. -/
theorem refresh {a b : Snapshot} {x : Decoded} {l lld len jumps}
    (made : build x l lld len jumps = some b)
    {old kept added next : Table} {lookup : Nat → Nat} {strings : Nat → List Nat}
    {us : List Publication} {k : Nat}
    (retain : (kept.filter fun z => z.1 == k) = [] ∨
      ((kept.filter fun z => z.1 == k).Perm (old.filter fun z => z.1 == k) ∧
        Accurate a old k ∧ a.symbolSize k = b.symbolSize k))
    (inputs : ∀ u ∈ us, key (strings u.offset) = k → declared x.job k = some u.symbol.size)
    (written : emit lookup strings us = some added)
    (order : next.Perm (kept ++ added)) : Accurate b next k := by
  intro n hit
  have perm := (order.symm.filter (fun z => z.1 == k)).map Prod.snd
  rw [(previous_iff _ _ _).mp hit] at perm
  have one := perm.eq_singleton
  rw [List.filter_append,List.map_append] at one
  cases keptHits : (kept.filter fun z => z.1 == k).map Prod.snd with
  | nil =>
    rw [keptHits,List.nil_append] at one
    have mem : n ∈ (added.filter fun z => z.1 == k).map Prod.snd := by simp [one]
    obtain ⟨z,matchKey,val⟩ := List.mem_map.mp mem
    obtain ⟨m,test⟩ := List.mem_filter.mp matchKey
    have eq : z.1 = k := by simpa using test
    obtain ⟨u,mem,rfl⟩ := emitted written m
    have win := inputs u mem eq
    unfold build at made
    split at made
    · cases made
      simp [win,← val]
    · contradiction
  | cons first rest =>
    rw [keptHits,List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at one
    obtain ⟨rfl,rfl,_⟩ := one
    rcases retain with empty | ⟨same,prior,stable⟩
    · simp [empty] at keptHits
    have was := same.symm.map Prod.snd
    rw [keptHits] at was
    exact (prior _ ((previous_iff _ _ _).mpr was.eq_singleton)).trans stable

/-- A size change must enter the next pending list even at a stable
pin. This also covers a missing or ambiguous previous symbol. -/
theorem pending_change {a : Snapshot} {table : Table} {p : Attempt} {r : Definition}
    {seen : List Nat} (accurate : Accurate a table r.key) (read : p.previous = previous table)
    (mem : r ∈ p.defs) (unseen : r.key ∉ seen) (diff : a.symbolSize r.key ≠ r.size) :
    r.key ∈ pendingSizes p seen := by
  refine List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mem,by simpa using unseen⟩,?_⟩,rfl⟩
  rw [read]
  cases hit : previous table r.key with
  | none => rfl
  | some n => simp [Mir.resized,accurate n hit,diff]

/-- Supply the old-lookup obligation of the planner's producer contract
from the published table. The planner still supplies the new binding. -/
theorem published {a b : Snapshot} {table : Table} {p : Attempt} {ps : List Nat} {r : Definition}
    (accurate : Accurate a table r.key) (read : p.previous = previous table)
    (mem : r ∈ p.defs) (pin : a.point r.key = some r.pin.address)
    (body : LinkClosure.address b.source b.layout r.key = some r.placed)
    (now : b.point r.key = some r.entry.1) (size : r.size = b.symbolSize r.key) :
    accounts a b p ps r.key := by
  refine .inr (.inr ⟨r,mem,rfl,pin,body,now,?_,size⟩)
  intro n hit
  rw [read] at hit
  cases eq : previous table r.key with
  | none => simp [eq] at hit
  | some value =>
    have same : n = value := by simpa [eq] using hit
    exact same.trans (accurate _ eq)

end LinkDemand.Elf
