import DynScriptBankExpressions

/-! Account for each token in a bank expression and connect every
accepted bound to the script evaluator before the first output is placed. -/
namespace Relr.Dynamic.Script.BankExpr
open Region (Memory)

theorem partition (ts : Words) (depth : Nat) :
    (split depth ts).1 ++ (split depth ts).2 = ts := by
  induction ts generalizing depth with
  | nil => rfl
  | cons x xs ih =>
    rw [split]
    split
    · rfl
    · simp only [List.cons_append,ih]

theorem computed {ms ts n} (ok : value ms ts = some n) :
    ∃ t v, t.render = ts ∧ closed ms t ∧ eval (initial false ms) t = some v ∧
      n = (publish (initial false ms) v).1 ∧ n < Place.bound := by
  unfold value at ok
  obtain ⟨t,read,ok⟩ := bind_ok.mp ok
  obtain ⟨_,safe,ok⟩ := bind_ok.mp ok
  obtain ⟨v,ev,ok⟩ := bind_ok.mp ok
  obtain ⟨_,small,ok⟩ := bind_ok.mp ok
  cases ok
  refine ⟨t,v,faithful _ read,guard_ok safe,ev,rfl,?_⟩
  by_cases h : (publish (initial false ms) v).1 < Place.bound
  · exact h
  · simp [guard,h] at small

theorem declared {ms name ts m rest} (ok : declaration ms name ts = some (m,rest)) :
    m.name ∉ ms.map Memory.name ∧ m.cur = m.bank.origin ∧
    ∃ xs a len b, header ts = some (m.attrs,xs) ∧
      xs = a ++ [",",len,"="] ++ b ++ rest ∧
      value ms a = some m.bank.origin ∧ value ms b = some m.bank.length := by
  unfold declaration at ok
  obtain ⟨_,fresh,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨attrs,xs⟩,head,ok⟩ := bind_ok.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i _ a len ys eq
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨start,first,ok⟩ := bind_ok.mp ok
  obtain ⟨size,last,ok⟩ := bind_ok.mp ok
  cases ok
  refine ⟨?_,rfl,xs,a,len,_,head,?_,first,last⟩
  · have h := (Bool.and_eq_true ..).mp (guard_ok fresh)
    simpa [List.mem_map] using h.2
  · have firstPart := partition xs 0
    rw [eq] at firstPart
    simpa [List.append_assoc,partition] using firstPart.symm

def Initialized (ms : List Memory) := (ms.map Memory.name).Nodup ∧ ∀ m ∈ ms, m.cur = m.bank.origin

theorem initialized {k ms ts banks rest} (start : Initialized ms)
    (ok : declarations k ms ts = some (banks,rest)) : Initialized banks := by
  induction k, ms, ts using declarations.induct with
  | case1 k ms ts =>
    simp only [declarations,Option.some.injEq,Prod.mk.injEq] at ok
    rw [← ok.1]
    simp only [Initialized,List.map_reverse,List.mem_reverse]
    exact ⟨(List.reverse_perm _).symm.nodup start.1,start.2⟩
  | case2 k ms ts ih =>
    rw [declarations.eq_2] at ok
    exact ih start ok
  | case3 k ms name ts h₁ h₂ ih =>
    rw [declarations.eq_3 _ _ _ _ h₁ h₂] at ok
    obtain ⟨⟨m,xs⟩,added,more⟩ := bind_ok.mp ok
    obtain ⟨fresh,cur,_⟩ := declared added
    apply ih m xs _ more
    exact ⟨List.nodup_cons.mpr ⟨fresh,start.1⟩,List.forall_mem_cons.mpr ⟨cur,start.2⟩⟩
  | case4 k ms ts h₁ h₂ h₃ =>
    rw [declarations.eq_4 _ _ _ h₁ h₂ h₃] at ok
    contradiction

end Relr.Dynamic.Script.BankExpr
