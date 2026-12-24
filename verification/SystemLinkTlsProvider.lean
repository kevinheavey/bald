import SystemLinkCompare
import LinkReferenceDynamicRuntimeLeafProofs

/-! Two shared objects of one command that supply thread-local variables, without any program that uses them. Both
have the same template, and each exported variable has the same offset, size, first bytes and storage of its own. -/
namespace SystemLink.Compare
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Tls (Module)
open LinkReference.Dynamic (Export)
open LinkReference.Dynamic.RuntimeCompare (Template)
open LinkReference.Dynamic.RuntimeCompare.Leaf (Extent Exported Observed observe)

/-- The thread-local block of a shared object, as the file itself describes it. -/
structure Supplier (b : ByteArray) where
  obj : Mixed.Image
  decoded : Mixed.image ⟨b,0,some (LinkReference.Dynamic.ascii "<file>")⟩ = .ok obj
  mod : Module
  own : mod.file = b ∧ mod.name = obj.dir.soname ∧ mod.defs = obj.raw.drop 1
  /-- The only thread-local segment, whose initial bytes are in the file. -/
  template : obj.dir.ss.filter (·.kind == 7) = [mod.segment] ∧ mod.segment.filesz ≤ mod.segment.memsz ∧
    Relr.Mapping.mapRange obj.dir.ss b.size mod.segment.vaddr mod.segment.filesz = some mod.segment.offset
  aligned : 0 < mod.align ∧ mod.segment.vaddr % mod.align = 0

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

def supplier (b : ByteArray) (align : Nat) : Result (Supplier b) := do
  match read : Mixed.image ⟨b,0,some (LinkReference.Dynamic.ascii "<file>")⟩ with
  | .error e => throw e
  | .ok o =>
    let some s := o.dir.ss.find? (·.kind == 7) | throw "missing thread-local segment"
    let m : Module := ⟨b,o.dir.soname,s,align,1,(s.memsz+align-1)/align*align,o.raw.drop 1⟩
    let template ← need _ "invalid thread-local segment"
    let aligned ← need _ "invalid alignment of the thread-local segment"
    return ⟨o,read,m,⟨rfl,rfl,rfl⟩,template.down,aligned.down⟩

/-- The thread-local variables that the plan exports. -/
def threadExports (x : Image) : List Export :=
  x.tables.rows.toList.filterMap fun r =>
    if r.defined && r.kind == 6 then some ⟨⟨letters r.name,1,16*r.binding+r.kind,r.visibility,0,r.size⟩,none,false⟩ else none

/-- Both files have the variable at the same offset in their blocks, with its whole size inside. -/
def SameVariable (l : Supplier one) (r : Supplier two) (v : Template) (e : Export) : Prop :=
  0 < e.size ∧ ∃ d ∈ l.mod.defs, d.name = e.name ∧ d.value+e.size ≤ v.size ∧
    Exported l.mod l.obj e d.value ∧ Exported r.mod r.obj e d.value

instance (l : Supplier one) (r : Supplier two) (v e) : Decidable (SameVariable l r v e) := by unfold SameVariable; infer_instance

structure SameSupply (x : Image) (one two : ByteArray) (folding : Option Folding) where
  first : Agreement x one none
  second : Agreement x two folding
  left : Supplier one
  right : Supplier two
  block : Template
  here : Extent left.mod block
  there : Extent right.mod block
  same : ∀ e ∈ threadExports x, SameVariable left right block e
  /-- Neither file exports another thread-local variable. -/
  complete : ∀ d ∈ left.obj.raw.drop 1 ++ right.obj.raw.drop 1, d.info%16 = 6 → d.shndx ≠ 0 → d.name ∈ (threadExports x).map (·.name)

def sameSupply (x : Image) (one two : ByteArray) (freedom : Freedom) : Result (SameSupply x one two freedom.folds) := do
  CoreLink.require x.plan.shared "expected a shared object"
  let first ← run x one
  let second ← run x two freedom
  let align := fun (v : View) => (v.template.map (·.2.2.2)).getD 0
  let left ← supplier one (align first.view)
  let right ← supplier two (align second.view)
  let v := LinkReference.Dynamic.RuntimeCompare.Leaf.shape left.mod
  let here ← need _ "invalid thread-local template"
  let there ← need _ "different thread-local templates"
  let same ← need _ "a thread-local variable has a different offset"
  let complete ← need _ "different thread-local exports"
  return ⟨first,second,left,right,v,here.down,there.down,same.down,complete.down⟩

/-- Wherever each loader puts the blocks, and whatever number it gives the module: a lookup of the name finds the
same offset in both, the variable starts with the same bytes in each new thread, and no other block of any thread touches it. -/
theorem SameSupply.same_variable {x : Image} {one two : ByteArray} {f : Option Folding} (p : SameSupply x one two f) {e : Export} (mem : e ∈ threadExports x) :
    ∃ off, off+e.size ≤ p.block.size ∧ Observed p.left.mod p.left.obj p.block e off ∧ Observed p.right.mod p.right.obj p.block e off := by
  obtain ⟨_,d,_,_,bound,l,r⟩ := p.same e mem
  exact ⟨d.value,bound,observe l p.here bound,observe r p.there bound⟩

end SystemLink.Compare
