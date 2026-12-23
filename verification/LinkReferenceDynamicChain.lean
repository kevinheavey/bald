import LinkReferenceDynamicExit
import LinkReferenceDynamicCompareScope

/-! Follow imported calls and reads in a whole dependency group. Code
and data come from the selected definition in this particular layout.
Every memory operation has a corresponding loaded interpretation. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf

variable {src : Source} {files : List Source} {g : Loaded src files}

abbrev Member (g : Loaded src files) := {o : Dso // o ∈ g.objects}

def Clean (o : Dso) (p n : Nat) := ∀ r ∈ o.rs, r.site+8 ≤ p ∨ p+n ≤ r.site

instance (o p n) : Decidable (Clean o p n) := by
  unfold Clean
  infer_instance

/-- The interpreter never reads arbitrary memory. Each transfer
uses a decoded request and each scalar load excludes loader writes. -/
structure View (g : Loaded src files) where
  code : Member g → Fetch
  slot : (o : Member g) → (e : Binding) → e.request ∈ o.val.rs → (v : Nat) →
    resolve (scopeOf g.objects) e.sym = some v → Option Nat
  data : (o : Member g) → (p n : Nat) → Clean o.val p n → Nat

def initial (g : Loaded src files) : View g :=
  ⟨fun o => fetch o.val o.val.mem,fun _ _ _ v _ => some (v % 2^64),
   fun o p n _ => peek n o.val.mem p⟩

structure Region (g : Loaded src files) where
  file : Member g
  base : Nat
  size : Nat
  /-- In the program's own code, what the inputs ask for at an instruction of this size. -/
  own : Option (Nat → Nat → Binding → Except String Unit) := none

def Region.text (r : Region g) (m : View g) := m.code r.file r.base r.size

/-- A call can use either a near branch through a PLT stub or a
GOT-indirect operand. A RIP-relative MOV must read a GLOB_DAT. -/
def operand (o : Dso) (code : Fetch) (p : Nat) (viaPlt : Bool) : Except String Binding := do
  let target ← destination code p
  let site ← if viaPlt then do
      -- Some linkers always start an entry with ENDBR64.
      let jump := if (← code target 4) == [243,15,30,250] then target+4 else target
      need ((← code jump 2) == [255,37]) "invalid indirect stub"
      destination code (jump+2)
    else pure target
  if let some s := globAt o site then return ⟨site,s,false⟩
  need viaPlt "missing GLOB_DAT"
  let (q,s) ← stub o code target
  need (q == site) "PLT site differs"
  return ⟨site,s,true⟩

def fromInput (pc width : Nat) : Operand → Bool
  | .inr r => width == 5 && r.offset == pc+1
  | .inl a => a.operand.opcode.length+4 == width && a.offset+4 == pc+width

/-- What is known of a program before it runs: where its own code is, and what the inputs
ask for in each call and load. It says nothing about how the files were made. -/
class Program (src : Source) (files : List Source) where
  /-- The address of the code, its size and the position where it starts running. -/
  locate : Dso → Fetch → Except String (Nat × Nat × Nat)
  check : Dso → Fetch → (base pc width : Nat) → Binding → Except String Unit

instance (j : Job) (b : ByteArray) : Program (j.root b) j.libraries where
  locate o code := do
    let some (_,pc) := j.startup | throw "expected a PIE entry point"
    let some p := j.pieces.find? (·.label == ".text") | throw "missing caller"
    return (← callerAt j o code (Code.fields j),p.content.length,pc)
  check o code base pc width e := do
    let some op := (operands j).find? (fromInput pc width) | throw "missing input operand"
    let expected ← decode j o code base op
    need (expected.request == e.request) "redirected input operand"

/-- Read the function or object extent from this provider's own
symbol table. A numeric match alone cannot identify the winning row. -/
def region (g : Loaded src files) (s : Relr.Dynamic.Symbol) (kind addr : Nat) :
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
  return ⟨o,addr-o.val.src.bias,n,none⟩

structure Target (g : Loaded src files) where
  area : Region g
  reference : Scope.Key
  provider : Scope.Key
  offset : Nat := 0

def follow (m : View g) (r : Region g) (pc width kind : Nat) :
    Except String (Target g) := do
  let o := r.file.val
  let code := m.code r.file
  let e ← operand o code (r.base+pc+width-4) (width == 5)
  if let some check := r.own then check pc width e
  let scope := scopeOf g.objects
  let some s := search false scope e.sym | throw "missing binding"
  if site : e.request ∈ o.rs then
    if resolved : resolve scope e.sym = some s.addr then
      let some addr := m.slot r.file e site s.addr resolved | throw "unbound slot"
      return ⟨← region g s kind addr,Scope.key e.sym,Scope.key s,0⟩
    throw "binding does not select this definition"
  throw "missing request"

def readable (r : Region g) (off n : Nat) : Except String Unit := do
  let o := r.file.val
  let p := r.base+off
  need (off+n ≤ r.size && o.dir.ss.indexed.any fun (i,s) =>
    s.kind == 1 && s.vaddr ≤ p && p+n ≤ s.vaddr+s.memsz &&
    number o.src.bytes (number o.src.bytes 32 8 + 56*i + 4) 4 &&& 4 == 4)
    "read outside mapped object"
  need (decide (Clean o p n)) "read overlaps relocation"

end LinkReference.Dynamic.Compare.Chain
