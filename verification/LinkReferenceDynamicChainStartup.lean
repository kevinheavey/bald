import DynFlowInput
import LinkReferenceDynamicChainStartupOrder

/-! Locate callbacks in each layout using their relocated addresses.
The requesting object and array ordinal need not identify the callee.
An interposed, versioned function can reside in another object. -/
namespace LinkReference.Dynamic.Compare.Chain.Startup
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Loaded src files}

structure Slot where
  owner : Name
  tag : Nat
  index : Nat
  deriving DecidableEq

abbrev Pointer := Slot × Nat

def entries (r : Record) (tag : Nat) (xs : List Nat) : List Pointer :=
  xs.indexed.map fun (i,v) => (⟨r.node.soname,tag,i⟩,v)

def pointers (rs : List Record) : List Pointer :=
  rs.flatMap (fun r => entries r 32 r.pre) ++
    rs.flatMap (fun r => entries r 12 r.direct ++ entries r 25 r.init)

/-- Compare identities, including exported aliases, without comparing
physical addresses. Local callbacks are identified by their slot and
provider, and execute under the same trace comparison as public ones. -/
structure Key where
  slot : Slot
  provider : Name
  names : List Scope.Key
  deriving DecidableEq

structure Launch (g : Loaded src files) where
  key : Key
  area : Region g
  pc : Nat

def aliases (o : Dso) (addr : Nat) :=
  ((o.symbols.filter (fun s => publicRow s && s.addr == addr)).map Scope.key).mergeSort
    (fun a b => compare a b != .gt)

/-- For a hidden constructor the dynamic table need not have a symbol.
Bound the code by its file-backed executable section. A public sized
entry can be checked directly even in a stripped library. -/
def body (root : Region g) (o : Member g) (addr : Nat) : Except String (Region g) := do
  if o.val.dir.soname == g.main.dir.soname then return root
  if let some s := o.val.symbols.find? (fun s => publicRow s && s.addr == addr) then
    if let .ok a := region g s 2 addr then return a
  let b := o.val.src.bytes
  let p := addr-o.val.src.bias
  let ss ← Flow.Input.sections b false
  let [s] := ss.filter (fun s =>
      s.kind == 1 && s.addr ≤ p && p < s.addr+s.size &&
      (number b (number b 40 8+64*s.idx+8) 8 &&& 7) == 6 &&
      Relr.Mapping.mapRange o.val.dir.ss b.size s.addr s.size == some s.off)
    | throw "startup target outside executable section"
  return ⟨o,p,s.addr+s.size-p,none⟩

def address (a : Launch g) := a.area.file.val.src.bias + a.area.base + a.pc

def Located (p : Pointer) (a : Launch g) :=
  let o := a.area.file.val
  a.key.slot = p.1 ∧ a.key.provider = o.dir.soname ∧ a.key.names = aliases o p.2 ∧
  address a = p.2 ∧ p.2 < 2^47 ∧ Lifecycle.executable o p.2 ∧ a.pc < a.area.size

instance (p) (a : Launch g) : Decidable (Located p a) := by
  unfold Located
  infer_instance

def launch (root : Region g) (p : Pointer) : Except String (Launch g) := do
  let [o] := g.objects.attach.filter (fun o => Lifecycle.executable o.val p.2)
    | throw "missing or ambiguous executable startup target"
  let area ← body root o p.2
  let a : Launch g := ⟨⟨p.1,o.val.dir.soname,aliases o.val p.2⟩,area,p.2-o.val.src.bias-area.base⟩
  if _ : Located p a then
    let _ ← area.text (initial g)
    return a
  throw "invalid startup entry"

def plan (root : Region g) : Except String (List (Launch g)) := do
  (pointers (← schedule g)).mapM (launch root)

end LinkReference.Dynamic.Compare.Chain.Startup
