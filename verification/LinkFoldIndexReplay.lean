import LinkFold

/-! The full-link fold inventory includes zero-size markers. Rust treats
them as one byte when testing overlap. Model its partition point and
reverse search without discarding those markers. -/
namespace LinkObjects.Fold.Index
open Relr.Elf

abbrev Range := Nat × Nat

def stop (x : Range) := min (2^64 - 1) (x.1 + max 1 x.2)

def Before (x y : Range) := x.1 ≤ y.1 ∧ stop x ≤ stop y

instance (x y : Range) : Decidable (Before x y) := by unfold Before; infer_instance

def partition (rs : List Range) (q : Range) :=
  rs.takeWhile (fun x => decide (x.1 < stop q))

/-- The reverse takeWhile count is nonzero exactly when its first
element exists and passes the predicate. -/
def holds (rs : List Range) (q : Range) :=
  (partition rs q).getLast?.any fun x => decide (q.1 < stop x)

theorem partition_exact {rs : List Range} (order : rs.Pairwise Before) (x q : Range) :
    x ∈ partition rs q ↔ x ∈ rs ∧ x.1 < stop q := by
  unfold partition
  induction rs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp order
    simp only [List.takeWhile_cons,decide_eq_true_eq]
    split
    · rename_i hit
      simp only [List.mem_cons,ih tail]
      constructor
      · rintro (rfl | ⟨m,h⟩)
        · exact ⟨.inl rfl,hit⟩
        · exact ⟨.inr m,h⟩
      · rintro ⟨m,h⟩
        exact m.imp_right fun mem => ⟨mem,h⟩
    · rename_i miss
      simp only [List.not_mem_nil,List.mem_cons,false_iff]
      rintro ⟨rfl | m,h⟩
      · exact miss h
      · exact miss (Nat.lt_of_le_of_lt (lo x m).1 h)

theorem exact {rs : List Range} (order : rs.Pairwise Before) (q : Range) :
    holds rs q ↔ ∃ x ∈ rs, x.1 < stop q ∧ q.1 < stop x := by
  have sorted : (partition rs q).Pairwise Before :=
    order.sublist (List.takeWhile_sublist _)
  unfold holds
  cases last : (partition rs q).getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp last
    constructor
    · intro h; contradiction
    · rintro ⟨x,m,hit,_⟩
      have hm := (partition_exact order x q).mpr ⟨m,hit⟩
      rw [empty] at hm
      contradiction
  | some y =>
    obtain ⟨pre,e⟩ := List.getLast?_eq_some_iff.mp last
    simp only [Option.any,decide_eq_true_eq]
    constructor
    · intro hit
      have hm : y ∈ partition rs q := by simp [e]
      obtain ⟨m,lt⟩ := (partition_exact order y q).mp hm
      exact ⟨y,m,lt,hit⟩
    · rintro ⟨x,m,lo,hi⟩
      have hm := (partition_exact order x q).mpr ⟨m,lo⟩
      rw [e] at hm sorted
      rcases List.mem_append.mp hm with h | h
      · exact Nat.lt_of_lt_of_le hi ((List.pairwise_append.mp sorted).2.2 x h y (by simp)).2
      · simp only [List.mem_singleton] at h
        exact h ▸ hi

/-- A zero-size marker may change an overlap answer unless the one
byte it protects already lies within an actual shared contribution. -/
def Covers (rs core : List Range) :=
  (∀ x ∈ core, x ∈ rs) ∧
  ∀ x ∈ rs, ∃ y ∈ core, y.1 ≤ x.1 ∧ stop x ≤ stop y

instance (rs core) : Decidable (Covers rs core) := by unfold Covers; infer_instance

theorem protected_exact {rs core : List Range} {j first}
    (order : rs.Pairwise Before) (bounded : Covers rs core)
    (inv : Inventory j first core) (q : Range) :
    holds rs q ↔ ∃ x ∈ shared j first,
      x.base.file < stop q ∧ q.1 < stop (x.base.file,x.size) := by
  rw [exact order]
  constructor
  · rintro ⟨x,m,lo,hi⟩
    obtain ⟨y,n,left,right⟩ := bounded.2 x m
    obtain ⟨p,hp,rfl⟩ := (inv.2 y).mp n
    exact ⟨p,hp,Nat.lt_of_le_of_lt left lo,Nat.lt_of_lt_of_le hi right⟩
  · rintro ⟨p,hp,lo,hi⟩
    have m := (inv.2 (p.base.file,p.size)).mpr ⟨p,hp,rfl⟩
    exact ⟨_,bounded.1 _ m,lo,hi⟩

/-- Keep the markers for queries. Check that each is covered by a
nonempty extent from this same record before using the reverse search. -/
def readIndex (cache side : ByteArray) : ResultOf (List Range) := do
  let core ← held cache side
  let rs := extents (payload side)
  if rs.Pairwise Before ∧ Covers rs core then return rs
  else throw "nonmonotone fold extent or marker protects an unowned byte"

theorem readIndex_exact {cache side rs j first}
    (ok : readIndex cache side = .ok rs)
    (inv : Inventory j first (rs.filter fun r => r.2 != 0)) :
    checkedTrailer side ∧ ∀ q, holds rs q ↔ ∃ x ∈ shared j first,
      x.base.file < stop q ∧ q.1 < stop (x.base.file,x.size) := by
  unfold readIndex at ok
  cases h : held cache side with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok core =>
    simp only [h, Bind.bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · rename_i guards
      injection ok with e
      subst rs
      obtain ⟨check,_,eq⟩ := held_iff.mp h
      rw [eq] at inv
      exact ⟨check,protected_exact guards.1 guards.2 inv⟩
    · contradiction

def check (cache side : ByteArray) (rows : List String) : ResultOf Nat := do
  let rs ← readIndex cache side
  let core := rs.filter fun r => r.2 != 0
  need (decide (¬ Covers ((0,0)::rs) core)) "unowned marker control failed"
  for row in rows do
    let [a,n,h] := row.splitOn " " | throw "bad fold probe"
    let some offset := a.toNat? | throw "bad probe offset"
    let some len := n.toNat? | throw "bad probe length"
    need (offset < 2^64 && len < 2^64 &&
      h == (if holds rs (offset,len) then "1" else "0")) "fold query disagrees"
  return rows.length

end LinkObjects.Fold.Index

def main (paths : List String) : IO Unit := do
  let mut total := 0
  for path in paths do
    let dir := System.FilePath.mk path
    let queries := (← IO.FS.readFile (dir / "queries")).trimAscii.toString.splitOn "\n"
    let n ← IO.ofExcept (LinkObjects.Fold.Index.check (← IO.FS.readBinFile (dir / "cache"))
      (← IO.FS.readBinFile (dir / "cache.elf-folds")) queries)
    if n < 100 then throw (IO.userError "insufficient overlap queries")
    total := total + n
  IO.println s!"Checked {total} Rust fold lookups against the interval proof."
