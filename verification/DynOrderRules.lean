import DynMergeRust

/-! The rank and RELRO rules shared by the translated functions and the input proofs. -/
open Relr.Dynamic.Merge

namespace RankLink
def slots : List Name := [str ".igot",str ".igot.plt",str ".iplt"]
def tables : List Name := [str ".toc",str ".got2"]

/-- The rank, from the one of the name, the flags and the type. -/
def linked (now : Bool) (n : Name) (flags r : Nat) : Nat :=
  if flags &&& 3 = 3 ∧ (now && slots.contains n) = true then 34 else if r = 34 ∧ tables.contains n = true then 37 else if r = 37 ∧ n = str ".bss" then 40 else r

end RankLink

namespace RelroNames
def always : List Name := [str ".preinit_array",str ".init_array",str ".fini_array",str ".ctors",str ".dtors",str ".jcr",str ".dynamic",
  str ".got",str ".toc",str ".data.rel.ro",str ".bss.rel.ro"]
def plts : List Name := [str ".plt",str ".iplt"]
def tables : List Name := [str ".toc",str ".got2"]
def ifuncs : List Name := [str ".igot",str ".igot.plt"]
def others : List Name := [str ".opd",str ".toc1",str ".got2"]
def got : List Name := [str ".got.plt"]

/-- `relro::is_relro`. -/
def named (n : Name) (flags : Nat) (now : Bool) : Bool :=
  flags &&& 1024 != 0 || always.contains n || now && (got.contains n || plts.contains n && flags &&& 5 == 1)

/-- `relro::in_relro_for` in GNU mode. -/
def kept (n : Name) (flags ty rank : Nat) (now lazy : Bool) : Bool :=
  flags &&& 1 != 0 && !(flags &&& 1024 != 0 && ty == 8) && (now || !lazy) &&
    if named n flags now then rank == 34 || !tables.contains n
    else ifuncs.contains n && (now || rank == 34) || others.contains n && rank == 34 || got.contains n && !lazy

end RelroNames

namespace RankFits
def tails : List Name := [str ".data.rel.ro",str ".bss.rel.ro"]

private theorem one (f k : Nat) : f &&& 2^k = if f.testBit k then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases e : k = i
  · subst e; cases b : f.testBit k <;> simp
  · cases b : f.testBit k <;> simp [e]

theorem bits (f : Nat) : f &&& 1 = (if f.testBit 0 then 1 else 0) ∧ f &&& 2 = (if f.testBit 1 then 2 else 0) ∧
    f &&& 4 = (if f.testBit 2 then 4 else 0) ∧ f &&& 1024 = (if f.testBit 10 then 1024 else 0) ∧
    f &&& 3 = (if f.testBit 0 then 1 else 0) ||| (if f.testBit 1 then 2 else 0) ∧
    f &&& 5 = (if f.testBit 0 then 1 else 0) ||| (if f.testBit 2 then 4 else 0) ∧
    f &&& 268436484 = (if f.testBit 28 then 268435456 else 0) ||| ((if f.testBit 2 then 4 else 0) ||| (if f.testBit 10 then 1024 else 0)) := by
  have a := one f 0
  have b := one f 1
  have c := one f 2
  have d := one f 10
  have e := one f 28
  simp only [Nat.reducePow] at a b c d e
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · rw [show 3 = 1 ||| 2 by decide,Nat.and_or_distrib_left,a,b]
  · rw [show 5 = 1 ||| 4 by decide,Nat.and_or_distrib_left,a,c]
  · rw [show 268436484 = 268435456 ||| (4 ||| 1024) by decide,Nat.and_or_distrib_left,Nat.and_or_distrib_left,e,c,d]

end RankFits
