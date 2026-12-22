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

variable {j : Job} {b : ByteArray}

def check (g : Group j b) (base : Nat) (op : Operand) : Except String Function := do
  let e ← decode j g.main (fetch g.main g.main.mem) base op
  let scope := scopeOf g.objects
  let some s := search false scope e.sym | throw "missing function definition"
  need (decide (e.request ∈ g.main.rs ∧ resolve scope e.sym = some s.addr))
    "binding does not select this function"
  return (← locate g.objects s).val

def observe (g : Group j b) : Except String (List Function) := do
  need (!(operands j).isEmpty) "expected at least one imported function operand"
  let base ← callerAt j g.main (fetch g.main g.main.mem) (fields j)
  (operands j).mapM (check g base)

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
