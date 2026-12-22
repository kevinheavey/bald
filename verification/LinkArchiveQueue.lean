import Std

/-! Ordinary lazy archives. Keep a queue of strong references and search for each
provider on demand. A selected file stays in the search list, but every
key it defines is marked as supplied. It can never answer
another pending reference, even if a second file also defines that key. -/
namespace LinkArchiveQueue
open Std
variable {α : Type}

def owns (keys : α → List Nat) (k : Nat) (x : α) := (keys x).any (· == k)

def request (keys : α → List Nat) (live pool : List α) (k : Nat) :=
  if live.any (owns keys k) then none else pool.find? (owns keys k)

private def probe (first : Nat → Option α) (seen : HashSet Nat) (k : Nat) :=
  if k ∈ seen then none else first k

/-- Discard a prefix of supplied or missing names.
All of them stay unavailable as the live list grows. -/
private def takeNext (find : Nat → Option α) : List Nat → Option (α × List Nat)
  | [] => none
  | k :: ks =>
    match find k with
    | some x => some (x,ks)
    | none => takeNext find ks

private theorem taken (find : Nat → Option α) (ks : List Nat) :
    (takeNext find ks).map Prod.fst = ks.findSome? find ∧
    ∀ x rest, takeNext find ks = some (x,rest) →
      ∃ before k, ks = before ++ k :: rest ∧
        (∀ a ∈ before, find a = none) ∧ find k = some x := by
  induction ks with
  | nil => simp [takeNext]
  | cons k ks ih =>
    cases h : find k with
    | none =>
      refine ⟨by simp [takeNext,h,ih.1],fun x rest e => ?_⟩
      obtain ⟨past,a,rfl,dead,got⟩ := ih.2 x rest (by simpa [takeNext,h] using e)
      exact ⟨k :: past,a,rfl,List.forall_mem_cons.mpr ⟨h,dead⟩,got⟩
    | some x =>
      refine ⟨by simp [takeNext,h],fun y rest e => ?_⟩
      simp only [takeNext,h,Option.some.injEq,Prod.mk.injEq] at e
      exact ⟨[],k,by simp [e.2],by simp,by rw [h,e.1]⟩

private theorem skipped (find : Nat → Option α) {xs : List Nat}
    (h : ∀ k ∈ xs, find k = none) : xs.findSome? find = none := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp h
    simp [first,ih more]

private def loop (keys needs : α → List Nat) (first : Nat → Option α) :
    Nat → HashSet Nat → List Nat → List α → List α
  | 0, _, _, acc => acc.reverse
  | n+1, seen, todo, acc =>
    match takeNext (probe first seen) todo with
    | none => acc.reverse
    | some (x,rest) => loop keys needs first n
      (seen ∪ HashSet.ofList (keys x)) (rest ++ needs x) (x :: acc)

/-- No up-front definition table for dormant members. A definition in
the first member can answer a request without visiting the last member. -/
def select (keys needs : α → List Nat) (live pool : List α) :=
  loop keys needs (fun k => pool.find? (owns keys k)) pool.length
    (HashSet.ofList (live.flatMap keys)) (live.flatMap needs) live.reverse

variable [DecidableEq α]

private theorem erase_other (p : α → Bool) (x : α) (h : p x = false) (xs : List α) :
    (xs.erase x).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : y = x
    · simp [e,h]
    · simp [List.find?_cons,e,ih]

private theorem request_step (keys : α → List Nat) (live pool : List α) (x : α) (k : Nat) :
    request keys (live ++ [x]) (pool.erase x) k =
      if k ∈ keys x then none else request keys live pool k := by
  by_cases h : k ∈ keys x
  · simp [request,owns,List.any_eq_true,h]
  · have miss : owns keys k x = false := by
      apply Bool.eq_false_iff.mpr
      simp [owns,List.any_eq_true,h]
    simp [request,miss,h,erase_other _ x miss pool]

/-- Compare directly with the demand-order search, including its
fuel bound and physical removal of each chosen member. -/
theorem exact (keys needs : α → List Nat) (drain : Nat → List α → List α → List α)
    (zero : ∀ live pool, drain 0 live pool = live)
    (step : ∀ n live pool, drain (n+1) live pool =
      match (live.flatMap needs).findSome? (request keys live pool) with
      | none => live
      | some x => drain n (live ++ [x]) (pool.erase x))
    (live pool : List α) : select keys needs live pool = drain pool.length live pool := by
  have run (first : Nat → Option α) (n : Nat) (seen : HashSet Nat) (live pool : List α)
      (past todo : List Nat) (rows : live.flatMap needs = past ++ todo)
      (valid : probe first seen = request keys live pool)
      (dead : ∀ k ∈ past, request keys live pool k = none) :
      loop keys needs first n seen todo live.reverse = drain n live pool := by
    induction n generalizing seen live pool past todo with
    | zero => simp [loop,zero]
    | succ n ih =>
      have next := taken (request keys live pool) todo
      rw [loop,valid,step,rows,List.findSome?_append,skipped _ dead,← next.1]
      cases h : takeNext (request keys live pool) todo with
      | none => simp
      | some pair =>
        obtain ⟨x,rest⟩ := pair
        obtain ⟨before,k,rfl,unavailable,hit⟩ := next.2 x rest h
        simp only [Option.map_some,Option.none_or]
        rw [show x :: live.reverse = (live ++ [x]).reverse by simp]
        apply ih _ _ _ (past ++ before ++ [k]) _
        · simp [List.flatMap_append,rows]
        · funext a
          rw [request_step,← valid]
          have mem : a ∈ seen ∪ HashSet.ofList (keys x) ↔ a ∈ seen ∨ a ∈ keys x := by
            exact HashSet.mem_union_iff.trans (or_congr Iff.rfl
              (HashSet.mem_ofList.trans List.contains_iff_mem))
          by_cases yes : a ∈ keys x <;> simp [probe,mem,yes]
        · intro a mem
          rw [request_step]
          rcases List.mem_append.mp mem with old | last
          · rcases List.mem_append.mp old with h | h
            · simp [dead a h]
            · simp [unavailable a h]
          · have eq := List.mem_singleton.mp last
            subst a
            have got : k ∈ keys x := by
              unfold request at hit
              split at hit
              · contradiction
              · simpa [owns,List.any_eq_true] using List.find?_some hit
            simp [got]
  apply run _ _ _ _ _ [] _ (by simp) _ (by simp)
  funext k
  simp [probe,request,HashSet.mem_ofList,owns,List.any_eq_true]

end LinkArchiveQueue
