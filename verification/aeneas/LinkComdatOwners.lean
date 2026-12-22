import LinkComdat
import LinkComdatRefines

/-! A stable scan of one signature shard. The table is represented
by its occupied keys. Rust compares the confirmation word and both
signature lengths, widened from u32 to usize. -/
open Aeneas Aeneas.Std Result LinkResolve
namespace LinkReference.Comdat
set_option maxHeartbeats 2000000

structure Key where
  shard : Nat
  confirm : Std.U64
  length : Std.U32

def Key.view (k : Key) : LinkComdat.Mir.Key := ⟨k.shard,k.confirm.val,k.length.val⟩

def compareKey (a b : Key) : Result Bool :=
  if a.shard = b.shard then
    bald_resolve_types.same_name a.confirm (UScalar.cast .Usize a.length)
      b.confirm (UScalar.cast .Usize b.length)
  else ok false

theorem compared (a b : Key) : compareKey a b = ok (LinkComdat.Mir.hit a.view b.view) := by
  by_cases eq : a.shard = b.shard
  · rw [compareKey,ite_eq_left eq,LinkComdat.Extracted.comparator b.shard]
    simp [Key.view,eq]
  · simp [compareKey,eq,LinkComdat.Mir.hit,Key.view]

def occupied (k : Key) : List Key → Result Bool
  | [] => ok false
  | a :: tail => do
    let hit ← compareKey a k
    if hit then ok true else occupied k tail

theorem occupied_ok (k : Key) (seen : List Key) :
    occupied k seen = ok ((seen.map Key.view).any fun a => LinkComdat.Mir.hit a k.view) := by
  induction seen with
  | nil => rfl
  | cons a tail ih =>
    rw [occupied,compared,bind_ok]
    cases h : LinkComdat.Mir.hit a.view k.view <;> simp [h,ih]

abbrev Keys := Nat → Key
def project (keys : Keys) (id : Nat) := (keys id).view

def choose (keys : Keys) : List Key → List Group → Result (List Group)
  | _, [] => ok []
  | seen, g :: gs => do
    let k := keys g.signature
    let hit ← occupied k seen
    if hit then
      let rest ← choose keys seen gs
      ok (g :: rest)
    else choose keys (k :: seen) gs

theorem chosen (keys : Keys) (seen : List Key) (gs : List Group) :
    ∃ lost, choose keys seen gs = ok lost ∧ lost ⊆ gs ∧
      lost.flatMap Group.sections = LinkComdat.scan (project keys) (seen.map Key.view) gs := by
  induction gs generalizing seen with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons g gs ih =>
    let k := keys g.signature
    rw [choose,occupied_ok,bind_ok,LinkComdat.scan]
    simp only [show project keys g.signature = k.view from rfl]
    cases hit : (seen.map Key.view).any (fun a => LinkComdat.Mir.hit a k.view) with
    | false =>
      obtain ⟨lost,run,sub,eq⟩ := ih (k :: seen)
      refine ⟨lost,?_,List.Subset.trans sub (List.subset_cons_of_subset _ (List.Subset.refl _)),?_⟩
      · simpa [k] using run
      · simpa [project,k,LinkComdat.Mir.action] using eq
    | true =>
      obtain ⟨lost,run,sub,eq⟩ := ih seen
      refine ⟨g :: lost,?_,List.cons_subset_cons _ sub,?_⟩
      · simp [run]
      · simp [LinkComdat.Mir.action,eq]

end LinkReference.Comdat
