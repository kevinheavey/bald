import LinkReferenceDynamicExtended
import LinkReferenceDynamicCopyAlias

/-! A COPY is both a lookup in the dependencies and a new definition
in the executable. Check the two scopes against the decoded symbol,
version, size, writable BSS extent and physical relocation. -/
namespace LinkReference.Dynamic.Copies
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Entry)

def Reservation (o : Image) (p n : Nat) :=
  ∃ s ∈ o.dir.ss.indexed, s.2.kind = 1 ∧ s.2.vaddr+s.2.filesz ≤ p ∧
    p+n ≤ s.2.vaddr+s.2.memsz ∧ Protection.flags o.src.bytes s.1 = 6

instance (o p n) : Decidable (Reservation o p n) := by
  unfold Reservation
  infer_instance

def dest (j : Job) (x : CopySlot) := addr (plan j).spots ".bss" + x.offset

/-- The provider owns the entire relocated source range. Use absolute
addresses so independently biased libraries can share an st_value. -/
def SourceRange (libs : List Image) (s : Entry) (n : Nat) :=
  ∃ r ∈ Runtime.spans libs, r.1 = s.sym.owner ∧ r.2.1 ≤ s.sym.addr ∧ s.sym.addr+n ≤ r.2.2

instance (libs s n) : Decidable (SourceRange libs s n) := by
  unfold SourceRange
  infer_instance

def Actual (j : Job) (o : Image) (libs : List Image) (cs : List Runtime.Cell)
    (i : Nat) (x : CopySlot) (p := dest j x) (index := j.copyIndex i) (alignment := x.align) :=
  let rows := Runtime.entries libs
  let scope := Runtime.entries (o::libs)
  Reservation o p x.size ∧ p%alignment = 0 ∧ x.size > 0 ∧
  Runtime.Record.mk p 5 index 0 false ∈ (Runtime.records o).toOption.getD [] ∧
  ∃ d ∈ (Runtime.atIndex o index).toList,
    d.sym.addr = p ∧ d.sym.name = x.source.name ∧ d.sym.versionName = x.source.version ∧
    d.sym.defined ∧ d.size = x.size ∧ d.raw.info = x.info ∧
  ∃ s ∈ rows,
    search false (rows.map Entry.sym) d.sym = some s.sym ∧
    search false (scope.map Entry.sym) s.sym = some d.sym ∧
    s.sym.owner = x.source.provider ∧ s.sym.name = d.sym.name ∧
    s.sym.versionName = d.sym.versionName ∧ s.sym.visibility = 0 ∧
    s.size = x.size ∧ s.raw.info = x.info ∧
    Runtime.Cell.mk p (.copy s.sym.addr x.size x.size) ∈ cs ∧
    SourceRange libs s x.size ∧
    Aliases j x p o rows scope s

instance (j o libs cs i x p index alignment) : Decidable (Actual j o libs cs i x p index alignment) := by
  unfold Actual
  infer_instance

structure Certificate (j : Job) (main : Option Nat) (b : ByteArray)
    (answer : Ifunc.Returns) extends Extended.Checked j main b where
  group : Extended.Group j main root answer
  uses : ∀ x ∈ j.copies, ∃ r ∈ j.direct, r.label = ".bss" ∧ r.value = x.offset ∧
    r.source = ".text" ∧ r.branch = false
  slots : ∀ ix ∈ j.copies.indexed, Actual j root group.libs group.batches.flatten ix.1 ix.2

def audit (j : Job) (main : Option Nat) (b : ByteArray)
    (answer : Ifunc.Returns := fun _ _ => 0) : Except String (Certificate j main b answer) := do
  let a ← Extended.inspect j main b
  let g ← Extended.group j main a.root answer
  let ⟨uses⟩ ← Extended.require (∀ x ∈ j.copies, ∃ r ∈ j.direct,
    r.label = ".bss" ∧ r.value = x.offset ∧ r.source = ".text" ∧ r.branch = false)
    "COPY without a direct reference"
  let ⟨slots⟩ ← Extended.require (∀ ix ∈ j.copies.indexed,
    Actual j a.root g.libs g.batches.flatten ix.1 ix.2) "invalid COPY source or destination"
  return ⟨a,g,uses,slots⟩

def link (j : Job) (main : Option Nat) : Except String ByteArray := do
  let some b := (plan j).build | throw "invalid dynamic layout"
  let _ ← audit j main b
  return b

end LinkReference.Dynamic.Copies
