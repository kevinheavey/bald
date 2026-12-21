import LinkReferenceDynamicExceptions

/-! Additional x86-64 PIE relocations needed by Rust std. The GOT
contains one GLOB_DAT per imported function used by indirect calls.
Local addresses in read-only-after-relocation input data need the load
bias, so publish a RELATIVE request for each pointer. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf
open Relr.Dynamic.PltX86 (disp fits)
open LinkLayout (Field)

structure LocalPointer where
  offset : Nat
  label : String
  addend : Nat

def LocalPointer.value (p : LocalPointer) (m : Map) := addr m p.label + p.addend

structure Access where
  offset : Nat
  sym : Nat
  operand : RustStd.Operand

structure Fixups where
  indirect : List Access
  locals : List LocalPointer

namespace Fixups

def slots (x : Fixups) := (x.indirect.map Access.sym).eraseDups

def got (x : Fixups) : List Piece :=
  if x.slots.isEmpty then [] else
    let n := 8*x.slots.length
    [⟨".got",⟨0,1,3,0,n,0,0,0⟩,8,List.replicate n 0⟩]

def target (x : Fixups) (m : Map) (r : Access) :=
  addr m ".got" + 8*x.slots.idxOf r.sym

def relas (x : Fixups) (m : Map) :=
  x.slots.indexed.map (fun (i,sym) => Rela.mk ".got" (8*i) 6 sym 0) ++
    x.locals.map fun p => Rela.mk ".data" p.offset 8 0 (p.value m)

/-- Reserve all the relocation rows before computing addends. -/
def layout (x : Fixups) (j : Job) :=
  if x.locals.isEmpty then planWith (x.relas []) j else
    planWith (x.relas (planWith (x.relas []) j).spots) j

def requests (x : Fixups) (m : Map) (o : Relr.Dynamic.Dso) :
    List (Option Relr.Dynamic.Request) :=
  x.slots.indexed.map (fun (i,sym) =>
    o.symbols[sym]?.map fun s => ⟨addr m ".got"+8*i,.glob s⟩) ++
    x.locals.map fun p => some ⟨addr m ".data"+p.offset,.relative (p.value m)⟩

def fields (x : Fixups) (m : Map) : List Field :=
  x.indirect.map fun r =>
    let p := addr m ".text"+r.offset
    ⟨.pc32,p,p,x.target m r,-4⟩

def opcodes (x : Fixups) (base : Nat) : List Field :=
  x.indirect.flatMap fun r =>
    let p := base+r.offset
    (List.range r.operand.opcode.length).map fun i => ⟨.literal,p-(i+1),p-(i+1),0,0⟩

def Installed (x : Fixups) (m : Map) (b : ByteArray) (o : Relr.Dynamic.Dso) :=
  (∀ r ∈ x.indirect,
    let p := addr m ".text"+r.offset
    let dest := x.target m r
    let op := r.operand.opcode
    Relr.Store.read (bytes b) (p-op.length) op.length = op ∧
    fits dest (p+4) ∧ number b p 4 = disp dest (p+4) ∧
    ∃ s ∈ o.symbols[r.sym]?.toList, Relr.Dynamic.Request.mk dest (.glob s) ∈ o.rs) ∧
  ∀ p ∈ x.locals,
    Relr.Dynamic.Request.mk (addr m ".data"+p.offset) (.relative (p.value m)) ∈ o.rs

instance (x : Fixups) (m : Map) (b : ByteArray) (o : Relr.Dynamic.Dso) :
    Decidable (x.Installed m b o) := by
  unfold Installed fits
  infer_instance

end Fixups
end LinkReference.Dynamic.Libc
