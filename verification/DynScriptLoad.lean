import DynScriptMemory
import DynScriptSelectors

/-! AT expressions and named load regions. The address used by relocations
and the address from which the output can be copied are independent. -/
namespace Relr.Dynamic.Script

def loadSuffix : Words → Option String × Words
  | "AT"::">"::n::ts => (some n,ts)
  | ts => (none,ts)

/-- Split off a trailing AT expression without confusing a colon in a
conditional address with the delimiter of the output description. -/
def loadPrefix (ts : Words) : Option (Words × Option Tree) := do
  if let ":"::rev := ts.reverse then return (rev,none)
  let i := ts.findIdx (· == "AT")
  let p ← cut ts i
  let ":"::rev := p.left.reverse | none
  let "("::rest := p.right | none
  let q ← argument rest
  guard (p.op == "AT" && q.right.isEmpty)
  return (rev,some (← expression q.left))

namespace Load

structure Target where
  home : String
  vma : Nat
  request : Option Nat
  source : Option Region.Memory

def Target.lma (t : Target) := t.request.getD t.vma

/-- An implicit output in the same region can continue a previous
load-region request. Explicit addresses and automatic bank selection
terminate this form of inheritance in GNU mode. -/
def bank (e : Env) (c : Command) (prev : Option LoadBase) :=
  c.loadBank.orElse fun _ =>
    if !e.lld && c.address.isNone && c.bank.isSome then prev.bind LoadBase.bank else none

/-- An output's address and alignment are known at AT. Its own
LOADADDR is circular. A SIZEOF query needs a later placement pass. -/
def ready (known : Bool) (name : String) : Tree → Bool
  | .atom _ => true
  | .unary _ a => ready known name a
  | .infixOp _ a b | .pair _ a b => ready known name a && ready known name b
  | .call fn a => match a with
    | .atom k => unquote k != name || (fn != "LOADADDR" && (fn != "SIZEOF" || known))
    | _ => ready known name a
  | .branch t a b => ready known name t && ready known name a && ready known name b

def start (e : Env) (c : Command) (a al : Nat) (survey : Bool := false) : Option Target := do
  let region ← selection e c
  let key := (region.map (·.name)).getD ""
  if let some t := c.load then
    let prior := e.later.bind fun l => l.sections.lookup c.name
    guard (c.loadBank.isNone && ready (survey || prior.isSome) c.name t)
    let self : Section := ⟨a,a,(prior.map (·.size)).getD 0,al⟩
    let ctx := {e with sections := (c.name,self)::e.sections}
    let v ← (eval ctx t).orElse fun _ => if survey then some (number e a) else none
    return ⟨key,a,some (publish ctx v).1,none⟩
  let prev := e.loads.bases.lookup key
  if let some n := bank e c prev then
    if n == key then return ⟨key,a,some a,none⟩
    let m ← e.banks.find? (·.name == n)
    let gap := if c.address.isSome then 0 else a - (region.map (·.cur)).getD e.dot
    let pos := if e.lld then Place.Mir.up (m.cur+gap) al else m.cur
    return ⟨key,a,some pos,some m⟩
  if let some b := prev then
    if b.bank.isNone then
      guard (b.addr ≤ a)
      let pos := b.load + (a-b.addr)
      let pos := if e.lld || c.address.isSome then pos else Place.Mir.up pos al
      return ⟨key,a,some pos,none⟩
  return ⟨key,a,none,none⟩

def Disjoint (a z : Nat) (range : Nat × Nat) := z ≤ range.1 ∨ range.2 ≤ a

instance (a z range) : Decidable (Disjoint a z range) := by unfold Disjoint; infer_instance

/-- Only initialized bytes occupy the copy source. Until a script
actually changes the load coordinate, VMA order already proves
separation and no search through earlier ranges is necessary. -/
def store (s : LoadState) (p : Target) (n : Nat) (zero : Bool)
    (survey : Bool := false) : Option LoadState := do
  guard (decide (p.lma + n ≤ 2^64))
  let active := p.request.isSome || !s.bases.isEmpty
  let bases := if active then
      (p.home,LoadBase.mk p.vma p.lma (p.source.map (·.name))) :: s.bases
    else []
  if zero || n == 0 then return {s with bases}
  -- Provisional LMAs can overlap before SIZEOF or a forward symbol
  -- resolves. Only a strict replay can produce an accepted image.
  if active && !survey then guard (s.stored.all fun r => decide (Disjoint p.lma (p.lma+n) r))
  return ⟨bases,(p.lma,p.lma+n)::s.stored⟩

/-- Debit the VMA cursor first and then the independently selected
load bank. GNU NOLOAD spends no room in a separate bank. -/
def charge (p : Target) (n : Nat) (skip : Bool) (bs : List Region.Memory) : Option (List Region.Memory) := do
  let some m := p.source | return bs
  let stop := if skip then m.cur else p.lma+n
  guard (m.bank.origin ≤ p.lma && m.cur ≤ p.lma && stop ≤ m.bank.stop)
  return Region.assign bs m.name stop

theorem charged {p : Target} {m n bs after}
    (selected : p.source = some m) (used : charge p n false bs = some after) :
    m.bank.origin ≤ p.lma ∧ m.cur ≤ p.lma ∧ p.lma+n ≤ m.bank.stop ∧
    after = Region.assign bs m.name (p.lma+n) := by
  simp only [charge,selected,Bool.false_eq_true,ite_false] at used
  obtain ⟨_,test,eq⟩ := bind_ok.mp used
  cases eq
  have h := guard_ok test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2,rfl⟩

theorem separation {s : LoadState} {p : Target} {n after}
    (active : p.request.isSome || !s.bases.isEmpty)
    (nonempty : 0 < n) (ok : store s p n false = some after) :
    p.lma+n ≤ 2^64 ∧ (∀ r ∈ s.stored, Disjoint p.lma (p.lma+n) r) ∧
      after.stored = (p.lma,p.lma+n)::s.stored := by
  unfold store at ok
  obtain ⟨_,cap,ok⟩ := bind_ok.mp ok
  simp only [active,Bool.false_or,Bool.not_false,Bool.and_true,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt nonempty),
    Bool.false_eq_true,ite_false,ite_true] at ok
  obtain ⟨_,fits,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨of_decide_eq_true (guard_ok cap),fun r m =>
    of_decide_eq_true (List.all_eq_true.mp (guard_ok fits) r m),rfl⟩

end Load
end Relr.Dynamic.Script
