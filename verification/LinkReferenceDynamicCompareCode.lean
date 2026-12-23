import LinkReferenceDynamicIndependent

/-! Compare functions reached from the same ET_REL caller when the
providers have also been relinked. Compare the exact visible definition
and its entire executable extent, without equating addresses. -/
namespace LinkReference.Dynamic.Compare.Code
open Relr.Dynamic Relr.Elf

structure Function where
  owner : Name
  name : Name
  version : Option Name
  hidden : Bool
  weak : Bool
  visibility : Nat
  body : List Nat
  deriving DecidableEq

def image (s : Relr.Dynamic.Symbol) (body : List Nat) : Function :=
  ⟨s.owner,s.name,s.versionName,s.hiddenVersion,s.weak,s.visibility,body⟩

def Declared (o : Dso) (s : Relr.Dynamic.Symbol) (i : Nat) (r : DynSym) (n : Nat) :=
  o.dir.soname = s.owner ∧ o.symbols[i]? = some s ∧ publicRow s ∧
  o.raw[i]? = some r ∧ r.info%16 = 2 ∧ r.shndx < 0xff00 ∧
  0 < n ∧ (o.dir.ts.lookup 6).map (fun p => peek 8 o.mem (p+24*i+16)) = some n ∧
  s.addr = o.src.bias+r.value ∧ s.addr+n < 2^64

instance (o s i r n) : Decidable (Declared o s i r n) := by
  unfold Declared
  infer_instance

def Located (os : List Dso) (s : Relr.Dynamic.Symbol) (f : Function) :=
  ∃ o ∈ os, ∃ i r, Declared o s i r f.body.length ∧
    f = image s f.body ∧ fetch o o.mem r.value f.body.length = .ok f.body

/-- Use the winning row, including its owner and address, to read the
size from DT_SYMTAB. A zero size cannot witness function equality. -/
def locate (os : List Dso) (s : Relr.Dynamic.Symbol) :
    Except String {f : Function // Located os s f} := do
  match h : os.find? (·.dir.soname == s.owner) with
  | none => throw "missing provider"
  | some o =>
    let i := o.symbols.idxOf s
    let some r := o.raw[i]? | throw "missing function symbol"
    let some table := o.dir.ts.lookup 6 | throw "missing provider symbol table"
    let n := peek 8 o.mem (table+24*i+16)
    if decl : Declared o s i r n then
      match code : fetch o o.mem r.value n with
      | .error e => throw e
      | .ok body =>
        if len : body.length = n then
          return ⟨image s body,o,List.mem_of_find?_eq_some h,i,r,len.symm ▸ decl,rfl,len.symm ▸ code⟩
        throw "short function read"
    throw "expected a sized function definition"

def fields (j : Job) := (j.fixups.indirect.map Access.offset) ++ j.calls.map Reference.offset

/-- The program's own code: where it is, and the calls and loads through the PLT and GOT that
its inputs ask for. It says nothing about how the files were made. -/
class Caller (src : Source) (files : List Source) where
  Op : Type
  operands : List Op
  locate : Dso → Fetch → Except String Nat
  decode : Dso → Fetch → (base : Nat) → Op → Except String Binding
  /-- The code's size and the position where it starts running. -/
  entry : Except String (Nat × Nat)
  /-- Whether the operand belongs to a call instruction of this position and size. -/
  calls : (pc size : Nat) → Op → Bool

def atCall (pc size : Nat) : Operand → Bool
  | .inl a => match a.operand with
    | .call => size == 6 && a.offset == pc+2
    | _ => false
  | .inr r => size == 5 && r.offset == pc+1

instance (j : Job) (b : ByteArray) : Caller (j.root b) j.libraries where
  Op := Operand
  operands := Compare.operands j
  locate o code := callerAt j o code (fields j)
  decode o code base op := Compare.decode j o code base op
  entry := do
    let some (_,start) := j.startup | throw "expected a PIE entry point"
    let some p := j.pieces.find? (·.label == ".text") | throw "missing caller"
    return (p.content.length,start)
  calls := atCall

variable {src : Source} {files : List Source} [c : Caller src files]

def check (g : Loaded src files) (base : Nat) (op : c.Op) : Except String Function := do
  let e ← c.decode g.main (fetch g.main g.main.mem) base op
  let scope := scopeOf g.objects
  let some s := search false scope e.sym | throw "missing function definition"
  need (decide (e.request ∈ g.main.rs ∧ resolve scope e.sym = some s.addr))
    "binding does not select this function"
  return (← locate g.objects s).val

def observe (g : Loaded src files) : Except String (List Function) := do
  need (!c.operands.isEmpty) "expected at least one imported function operand"
  let base ← c.locate g.main (fetch g.main g.main.mem)
  c.operands.mapM (check g base)

/-- Two programs, each with its own libraries and layout, whose calls and loads reach the same
functions, with the same code. -/
structure Twin {src dst : Source} {files others : List Source} [Caller src files] [Caller dst others]
    (left : Loaded src files) (right : Loaded dst others) where
  values : List Function
  first : observe left = .ok values
  second : observe right = .ok values

structure Agreement (j : Job) (b : ByteArray) (libs : List InputFile)
    extends Independent j b libs where
  values : List Function
  lean : observe left = .ok values
  alternate : observe right = .ok values

def compare (j : Job) (other : ByteArray) (libs : List InputFile) :
    Except String (Agreement j other libs) := do
  let pair ← independent j other libs
  match l : observe pair.left, r : observe pair.right with
  | .error e,_ | _,.error e => throw e
  | .ok xs,.ok ys =>
    if eq : xs = ys then return ⟨pair,xs,l,eq.symm ▸ r⟩
    throw "selected functions differ"

end LinkReference.Dynamic.Compare.Code
