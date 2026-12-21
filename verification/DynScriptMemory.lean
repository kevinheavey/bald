import DynScriptOrder

/-! A bank has its own cursor. An explicit address overrides the
suggested start but still has to fit, including trailing padding. -/
namespace Relr.Dynamic.Script

def preamble : Words → Option (List Region.Memory × Words)
  | "SECTIONS"::"{"::ts => some ([],ts)
  | "MEMORY"::"{"::ts => do
    let (banks,"SECTIONS"::"{"::rest) ← Region.declarationsWith (literal false) ts.length ts | none
    guard (!banks.isEmpty)
    return (banks,rest)
  | _ => none

def configured (cs : List Command) : List Region.Memory :=
  (cs.head?.map Command.banks).getD []

def initial (lld : Bool) (banks : List Region.Memory) : Env :=
  {lld,banks,regions := banks.map fun m => (m.name,m.bank.origin,m.bank.length)}

def Command.attr (c : Command) : Region.Attr :=
  ⟨c.flags.testBit 0,true,c.flags.testBit 2,!c.nobits⟩

def selection (e : Env) (c : Command) : Option (Option Region.Memory) := do
  if e.banks.isEmpty then
    guard c.bank.isNone
    return none
  some <$> Region.choose e.banks c.bank c.attr e.lld

def suggested (e : Env) (c : Command) (al : Nat) : Option Nat := do
  if c.flags == 0 && c.bank.isNone then return Place.Script.Mir.align e.dot al
  let some m ← selection e c | return Place.Script.Mir.align e.dot al
  Region.allocate m.bank m.cur al 0

def spend (e : Env) (c : Command) (a stop : Nat) : Option (List Region.Memory) := do
  let some m ← selection e c | return e.banks
  guard (m.cur ≤ a && a ≤ stop && stop ≤ Region.high)
  let (n,err) := Region.place m.bank m.cur ⟨a,stop-a,true,false,e.lld⟩
  guard (!err && n == stop)
  return Region.assign e.banks m.name n

/-- The checker for the translated region operation accepts the exact
interval, and the next use of this bank begins at its end. -/
theorem spent {e : Env} {c : Command} {m : Region.Memory} {a stop banks}
    (selected : selection e c = some (some m))
    (ok : spend e c a stop = some banks) :
    m.cur ≤ a ∧ a ≤ stop ∧ stop ≤ m.bank.stop ∧ (e.lld = false → m.bank.origin ≤ a) ∧
      Region.place m.bank m.cur ⟨a,stop-a,true,false,e.lld⟩ = (stop,false) ∧
      banks = Region.assign e.banks m.name stop := by
  unfold spend at ok
  obtain ⟨_,value,ok⟩ := bind_ok.mp ok
  rw [selected] at value
  cases value
  obtain ⟨_,fit,ok⟩ := bind_ok.mp ok
  obtain ⟨_,accepted,ok⟩ := bind_ok.mp ok
  cases ok
  have h := guard_ok fit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have chk := guard_ok accepted
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at chk
  have result : Region.place m.bank m.cur ⟨a,stop-a,true,false,e.lld⟩ = (stop,false) :=
    Prod.ext chk.2 chk.1
  have inside := Region.fits result (by dsimp; omega) rfl
  simp only [Nat.add_sub_of_le h.1.2] at inside
  exact ⟨h.1.1,h.1.2,inside.1,inside.2,result,by rw [chk.2]⟩

end Relr.Dynamic.Script
