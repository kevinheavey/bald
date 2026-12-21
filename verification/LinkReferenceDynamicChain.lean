import LinkReferenceDynamicExit
import LinkReferenceDynamicCompareScope

/-! Follow imported calls and reads in a whole dependency group. Code
and data come from the selected definition in this particular layout.
Every memory operation has a corresponding loaded interpretation. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf

variable {j : Job} {b : ByteArray} {g : Group j b}

abbrev Member (g : Group j b) := {o : Dso // o ∈ g.objects}

def Clean (o : Dso) (p n : Nat) := ∀ r ∈ o.rs, r.site+8 ≤ p ∨ p+n ≤ r.site

instance (o p n) : Decidable (Clean o p n) := by
  unfold Clean
  infer_instance

/-- The interpreter never reads arbitrary memory. Each transfer
uses a decoded request and each scalar load excludes loader writes. -/
structure View (g : Group j b) where
  code : Member g → Fetch
  slot : (o : Member g) → (e : Binding) → e.request ∈ o.val.rs → (v : Nat) →
    resolve (scopeOf g.objects) e.sym = some v → Option Nat
  data : (o : Member g) → (p n : Nat) → Clean o.val p n → Nat

def initial (g : Group j b) : View g :=
  ⟨fun o => fetch o.val o.val.mem,fun _ _ _ v _ => some (v % 2^64),
   fun o p n _ => peek n o.val.mem p⟩

structure Region (g : Group j b) where
  file : Member g
  base : Nat
  size : Nat
  entry : Bool := false

def Region.text (r : Region g) (m : View g) := m.code r.file r.base r.size

/-- A call can use either a near branch through a PLT stub or a
GOT-indirect operand. A RIP-relative MOV must read a GLOB_DAT. -/
def operand (o : Dso) (code : Fetch) (p : Nat) (viaPlt : Bool) : Except String Binding := do
  let target ← destination code p
  let site ← if viaPlt then do
      need ((← code target 2) == [255,37]) "invalid indirect stub"
      destination code (target+2)
    else pure target
  if let some s := globAt o site then return ⟨site,s,false⟩
  need viaPlt "missing GLOB_DAT"
  let (q,s) ← stub o code target
  need (q == site) "PLT site differs"
  return ⟨site,s,true⟩

def fromInput (pc width : Nat) : Operand → Bool
  | .inr r => width == 5 && r.offset == pc+1
  | .inl a => a.operand.opcode.length+4 == width && a.offset+4 == pc+width

/-- Read the function or object extent from this provider's own
symbol table. A numeric match alone cannot identify the winning row. -/
def region (g : Group j b) (s : Relr.Dynamic.Symbol) (kind addr : Nat) :
    Except String (Region g) := do
  let some o := g.objects.attach.find? (·.val.dir.soname == s.owner)
    | throw "missing provider"
  let i := o.val.symbols.idxOf s
  let some r := o.val.raw[i]? | throw "missing provider row"
  let some p := o.val.dir.ts.lookup 6 | throw "missing DT_SYMTAB"
  let n := peek 8 o.val.mem (p+24*i+16)
  need (o.val.symbols[i]? == some s && publicRow s && r.info%16 == kind &&
    r.shndx < 0xff00 && n > 0 && addr == s.addr && addr == o.val.src.bias+r.value &&
    addr+n < 2^47) "invalid selected definition"
  return ⟨o,addr-o.val.src.bias,n,false⟩

structure Target (g : Group j b) where
  area : Region g
  reference : Scope.Key
  provider : Scope.Key

def follow (m : View g) (r : Region g) (pc width kind : Nat) :
    Except String (Target g) := do
  let o := r.file.val
  let code := m.code r.file
  let e ← operand o code (r.base+pc+width-4) (width == 5)
  if r.entry then
    let some op := (operands j).find? (fromInput pc width) | throw "missing input operand"
    let expected ← decode j o code r.base op
    need (expected.request == e.request) "redirected input operand"
  let scope := scopeOf g.objects
  let some s := search false scope e.sym | throw "missing binding"
  if site : e.request ∈ o.rs then
    if resolved : resolve scope e.sym = some s.addr then
      let some addr := m.slot r.file e site s.addr resolved | throw "unbound slot"
      return ⟨← region g s kind addr,Scope.key e.sym,Scope.key s⟩
    throw "binding does not select this definition"
  throw "missing request"

def scalar (m : View g) (r : Region g) (off n : Nat) : Except String Nat := do
  let o := r.file.val
  let p := r.base+off
  need (off+n ≤ r.size && o.dir.ss.indexed.any fun (i,s) =>
    s.kind == 1 && s.vaddr ≤ p && p+n ≤ s.vaddr+s.memsz &&
    number o.src.bytes (number o.src.bytes 32 8 + 56*i + 4) 4 &&& 4 == 4)
    "read outside mapped object"
  if clean : Clean o p n then return m.data r.file p n clean
  throw "read overlaps relocation"

end LinkReference.Dynamic.Compare.Chain
