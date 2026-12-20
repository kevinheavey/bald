import ClaimAccept

/-! Each result is observed in request order. The final map contains
the exact multiset of approved claims, with no replacement or removal. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map claims
namespace Wasm.Claim

abbrev Answers := List (Option Std.U64)

def model (xs : Rows) : Rows → Answers × Rows
  | [] => ([],xs)
  | (a,n)::qs =>
    let (answer,ys) := request xs a n
    let (answers,last) := model ys qs
    (answer::answers,last)

def run (m : Index) : Rows → Result (Answers × Index)
  | [] => ok ([],m)
  | (a,n)::qs => do
    let (answer,after) ← Claimed.claim m a n
    let (answers,last) ← run after qs
    ok (answer::answers,last)

private theorem size (xs : Rows) (a n : Std.U64) :
    (request xs a n).2.length ≤ xs.length+1 := by
  unfold request
  split <;> simp

theorem history {m : Index} (v : Valid m) {xs : Rows} (prev : m.entries.Perm xs)
    (qs : Rows) (room : xs.length + qs.length ≤ Std.Usize.max) :
    ∃ after : Index, run m qs = ok ((model xs qs).1,after) ∧
      Valid after ∧ after.entries.Perm (model xs qs).2 := by
  induction qs generalizing m xs with
  | nil => exact ⟨m,rfl,v,prev⟩
  | cons t qs ih =>
    obtain ⟨a,n⟩ := t
    simp only [List.length_cons] at room
    obtain ⟨mid,first,vm,pm,_⟩ := accept v (by rw [prev.length_eq]; omega) prev a n
    have small := size xs a n
    obtain ⟨last,rest,valid,perm⟩ := ih vm pm (by omega)
    refine ⟨last,?_,valid,?_⟩
    · simp [run,first,rest,model]
    · simpa [model] using perm

abbrev start : Index := ⟨[],false⟩

theorem initial : empty = ok start ∧ Valid start := by
  refine ⟨?_,by constructor <;> simp⟩
  simp [empty,Claimed.Insts.CoreDefaultDefault.default,BTreeMap.default,BTreeMap.new,start]

theorem fresh (qs : Rows) (room : qs.length ≤ Std.Usize.max) :
    ∃ after : Index, (do let m ← empty; run m qs) = ok ((model [] qs).1,after) ∧
      Valid after ∧ after.entries.Perm (model [] qs).2 := by
  rw [initial.1,bind_ok]
  exact history initial.2 (xs := []) (List.Perm.refl _) qs (by simpa using room)

#print axioms history
#print axioms fresh

end Wasm.Claim
