import LinkReferenceDynamicProgramSymbols
import LinkReferenceDynamicChain

/-! Enumerate input occurrences before looking at either output. A
near branch may reach a short eager stub, including one sharing a
GOT word with an indirect call. Each route must still select the
planned physical symbol. -/
namespace LinkReference.Dynamic.Publication.Program
open Relr.Dynamic Relr.Elf Compare

inductive Use where
  | plt (r : Reference)
  | got (r : Access)
  | pointer (r : Reference)
  | relative (p : LocalPointer)
  | fixed (r : FixedAccess)

def uses (j : Job) :=
  j.calls.map Use.plt ++ j.fixups.indirect.map Use.got ++ j.pointers.map Use.pointer ++
    j.fixups.locals.map Use.relative ++ j.fixups.fixed.map Use.fixed

def Use.sym : Use → Option Nat
  | .plt r | .pointer r => some r.sym
  | .got r => some r.sym
  | _ => none

def Use.localTarget : Use → Option (String × Nat)
  | .relative p => some (p.label,p.addend)
  | .fixed r => some (r.anchor.label,r.anchor.offset)
  | _ => none

def fields (j : Job) :=
  j.calls.map Reference.offset ++ j.fixups.indirect.map Access.offset ++
    j.fixups.fixed.map FixedAccess.offset

def text (j : Job) (o : Dso) (code : Fetch) :=
  callerAt j o code (fields j)

def start (j : Job) (o : Dso) (code : Fetch) (name : String) : Option (Nat × Nat) := do
  if name == ".text" then
    let p ← j.pieces.find? (·.label == name)
    return (← (text j o code).toOption,p.content.length)
  Pointers.area {j with startup := none} o name

def relocated (j : Job) (name : String) (i : Nat) :=
  if name == ".text" then
    (fields j ++ (Local.fields j).map Direct.offset).any fun p => p ≤ i && i < p+4
  else Pointers.inside j name i

def Body (j : Job) (o : Dso) (p : Piece) :=
  ∃ t ∈ (start j o (fetch o o.mem) p.label).toList, t.2 = p.sec.size ∧
    if p.label = ".bss" then ZeroTail o t.1 t.2
    else p.content.length = t.2 ∧
      ∀ i ∈ List.range t.2, relocated j p.label i = false →
        Pointers.Untouched o (t.1+i) ∧ p.content[i]? = some (o.mem (t.1+i))

def pieces (j : Job) :=
  j.pieces.filter (fun p => ![".got",".eh_frame",".eh_frame_hdr"].contains p.label)

def Mapped (j : Job) (o : Dso) :=
  j.extended = false ∧ (j.pieces.map Piece.label).Nodup ∧
  (∀ f ∈ j.direct, f.source = ".text") ∧
  (∀ p ∈ pieces j, Body j o p) ∧
  (∀ e ∈ j.exports, ∃ p ∈ pieces j, p.sec.index = e.sect ∧
    ∃ a ∈ (start j o (fetch o o.mem) p.label).toList,
      (Compare.address o e).toOption = some a.1) ∧
  ∀ x ∈ pieces j, ∀ y ∈ pieces j, x.label ≠ y.label →
    ∀ a ∈ (start j o (fetch o o.mem) x.label).toList,
      ∀ z ∈ (start j o (fetch o o.mem) y.label).toList,
        a.1+a.2 ≤ z.1 ∨ z.1+z.2 ≤ a.1

instance (j o p) : Decidable (Body j o p) := by
  unfold Body
  infer_instance
instance (j o) : Decidable (Mapped j o) := by
  unfold Mapped
  infer_instance

def fieldAddress (j : Job) (o : Dso) (code : Fetch) (ref : Use) : Except String Nat := do
  match ref with
  | .pointer r => return ← pointer r.source r.offset
  | .relative r => return ← pointer r.source r.offset
  | .plt r => return (← Chain.operand o code ((← text j o code)+r.offset) true).site
  | .got r => destination code ((← text j o code)+r.offset) r.operand.width
  | .fixed r => destination code ((← text j o code)+r.offset) r.operand.width
where
  pointer (name : String) (off : Nat) := do
    let some (a,n) := start j o code name | throw "no source for input pointer"
    need (off+8 ≤ n) "data pointer past end of contribution"
    return a+off

def Use.accepts (ref : Use) (e : Expr) :=
  match ref,e with
  | .plt _,.jump _ | .plt _,.glob _ | .got _,.glob _ => true
  | .pointer r,.absolute _ a => a == r.addend
  | .relative _,.relative _ | .relative _,.relr _ | .fixed _,.relative _ | .fixed _,.relr _ => true
  | _,_ => false

def Follows (j : Job) (o : Dso) (code : Fetch) (ref : Use) (r : Request) :=
  ref.accepts r.expr ∧
  match ref.sym,ref.localTarget with
  | some i,none =>
    i ≠ 0 ∧ i ∈ indices j ∧ r.expr.ref = o.symbols[ordinal j o i]? ∧ r.expr.ref.isSome
  | none,some (name,off) =>
    ∃ a ∈ (start j o code name).toList, off < a.2 ∧ Local.relative r.expr = some (a.1+off)
  | _,_ => False

instance (j o code ref r) : Decidable (Follows j o code ref r) := by
  unfold Follows
  cases ref <;> simp only [Use.sym,Use.localTarget] <;> infer_instance

def route (j : Job) (o : Dso) (code : Fetch) (ref : Use) : Except String Request := do
  let p ← fieldAddress j o code ref
  let some r := o.rs.find? (·.site == p) | throw "missing physical relocation"
  if _ : Follows j o code ref r then return r
  throw "relocation does not select the input target"

def routes (j : Job) (o : Dso) := (uses j).mapM (route j o (fetch o o.mem))

end LinkReference.Dynamic.Publication.Program
