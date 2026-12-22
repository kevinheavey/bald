import DynRuntimeElf
import DynPltExtra

/-! Some GNU x86-64 shared objects put TLSDESC records in JMPREL and
advertise a single PLT trampoline. Verify both tags together, including
the GOT words reserved for the loader. -/
namespace LinkReference.Dynamic.TlsStub
open Relr.Elf Relr.Mapping
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Dynamic.PltX86 (fits)
open Relr.Dynamic.PltExtra (descriptor)
open Relr.Store (read)

def plt := 0x6ffffef6
def got := 0x6ffffef7

def Free (o : Image) (rs : List Record) (width : Record → Nat) (p n : Nat) :=
  p+n < 2^64 ∧ (mapRange o.dir.ss o.src.bytes.size p n).isSome = true ∧
  ∀ r ∈ rs, r.offset + width r ≤ p ∨ p+n ≤ r.offset

def Tables (o : Image) (p n : Nat) :=
  let ts := o.dir.ts
  (∀ t ∈ [(5,10),(7,8),(23,2),(36,35)], ∀ a ∈ ts.lookup t.1, ∀ k ∈ ts.lookup t.2,
    k = 0 ∨ a+k ≤ p ∨ p+n ≤ a)

def Reserved (o : Image) (rs : List Record) (width : Record → Nat) (p n : Nat) :=
  Free o rs width p n ∧ p%8 = 0 ∧ permission o p n 1 = true ∧ permission o p n 0 = false ∧
  Tables o p n ∧
  (∀ r ∈ rs, r.kind = 16 → r.index = 0 → r.offset+16 ≤ p ∨ p+n ≤ r.offset) ∧
  (∀ s ∈ o.dir.ss, s.kind = 2 ∨ s.kind = 7 →
    s.filesz = 0 ∨ s.vaddr+s.filesz ≤ p ∨ p+n ≤ s.vaddr)

def Trampoline (o : Image) (rs : List Record) (width : Record → Nat) (p g slot : Nat) :=
  let m := Relr.Dynamic.memory o.src o.dir
  (∃ r ∈ rs, r.kind = 36 ∧ r.plt = true) ∧
  p%16 = 0 ∧ permission o p 16 0 = true ∧ permission o p 16 1 = false ∧
  Free o rs width p 16 ∧
  fits (g+8) (p+10) ∧ fits slot (p+16) ∧ read m p 16 = descriptor p g slot ∧
  Reserved o rs width g 24 ∧ Reserved o rs width slot 8 ∧
  (slot+8 ≤ g ∨ g+24 ≤ slot) ∧
  peek 8 m g = o.dir.dyn.vaddr ∧ peek 16 m (g+8) = 0 ∧ peek 8 m slot = 0

def Valid (o : Image) (rs : List Record) (width : Record → Nat) :=
  let ts := o.dir.ts
  Relr.Dynamic.validTags 62 true (ts.filter fun t => t.1 != plt && t.1 != got) true = true ∧
  match ts.lookup plt, ts.lookup got with
  | none, none => True
  | some p, some slot => ∃ g ∈ ts.lookup 3, Trampoline o rs width p g slot
  | _, _ => False

instance (o rs width p n) : Decidable (Reserved o rs width p n) := by
  unfold Reserved Free Tables
  infer_instance

instance (o rs width p g slot) : Decidable (Trampoline o rs width p g slot) := by
  unfold Trampoline Free fits
  infer_instance

instance (o rs width) : Decidable (Valid o rs width) := by
  unfold Valid
  dsimp only
  split <;> infer_instance

end LinkReference.Dynamic.TlsStub
