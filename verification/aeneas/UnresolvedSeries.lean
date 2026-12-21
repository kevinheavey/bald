import UnresolvedBudget

/-! Missing exports arrive one at a time. A positive limit retains at
most one additional hard error across the complete input. A pre-existing
excess is left intact. Warning calls are independent of the queue. -/
open Aeneas Aeneas.Std Result unresolved
namespace Wasm.Undefined

def kept (a : Action) (f q : Bool) (b n : Nat) (names : List Str) : List Report :=
  if severe f q a then
    (if b = 0 then names else names.take (b + 1 - n)).map report
  else []

def warnings (a : Action) (f q : Bool) (names : List Str) : List Report :=
  if notify f q a then names.map report else []

theorem next (a : Action) (f q : Bool) (b n : Nat) (s : Str) (ss : List Str) :
    let extra := if record a f q n b then [report s] else []
    kept a f q b n (s::ss) = extra ++ kept a f q b (n + extra.length) ss := by
  cases hard : severe f q a with
  | false => simp [kept,record,hard]
  | true =>
    by_cases zero : b = 0
    · simp [kept,record,room,zero,hard]
    by_cases h : n ≤ b
    · have step : b + 1 - n = (b + 1 - (n+1)) + 1 := by omega
      simp [kept,record,room,h,zero,hard,step]
    · have stop : b + 1 - n = 0 := by omega
      simp [kept,record,room,h,zero,hard,stop]

def events (p : Policy) (b : Std.Usize) (f q : Bool) :
    List Str → Errors → Result (Errors × List Report)
  | [], xs => ok (xs,[])
  | s::ss, xs => do
    let (ys,w) ← route p b f q s xs
    let (zs,ws) ← events p b f q ss ys
    ok (zs,w.toList ++ ws)

theorem series (p : Policy) (b : Std.Usize) (f q : Bool) (names : List Str) (xs : Errors)
    (space : xs.val.length + (kept p.action f q b.val xs.val.length names).length ≤ Std.Usize.max) :
    ∃ ys, events p b f q names xs = ok (ys,warnings p.action f q names) ∧
      ys.val = xs.val ++ kept p.action f q b.val xs.val.length names := by
  induction names generalizing xs with
  | nil =>
    refine ⟨xs,?_,?_⟩
    · simp [events,warnings]
    · simp [kept]
  | cons s ss ih =>
    let extra := if record p.action f q xs.val.length b.val then [report s] else []
    have step : kept p.action f q b.val xs.val.length (s::ss) =
        extra ++ kept p.action f q b.val (xs.val.length + extra.length) ss := next ..
    rw [step,List.length_append] at space
    have cap : record p.action f q xs.val.length b.val → xs.val.length < Std.Usize.max := by
      intro h
      have one : extra.length = 1 := by simp [extra,h]
      omega
    obtain ⟨ys,w,head,contents,warn⟩ := delivery p b f q s xs cap
    change ys.val = xs.val ++ extra at contents
    have size := congrArg List.length contents
    rw [List.length_append] at size
    obtain ⟨zs,tail,done⟩ := ih ys (by rw [size]; omega)
    refine ⟨zs,?_,?_⟩
    · cases h : notify f q p.action <;> simp [events,head,tail,warn,warnings,h]
    · rw [done,step,size,contents,List.append_assoc]

#print axioms next
#print axioms series
end Wasm.Undefined
