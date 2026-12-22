import LinkReferenceDynamicProvider

/-! Startup objects in x86-64 TLS providers. The dynamic loader calls
DT_INIT and DT_FINI directly. Array addresses come from relative
relocations, including packed RELR, or a dynamic function lookup.
Optional hooks have a separate contract from ordinary imports. -/
namespace LinkReference.Dynamic.TlsCrt
open Relr.Elf Relr.Mapping
open Relr.Dynamic (DynSym)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)

def finalize := ascii "__cxa_finalize"
def libc := ascii "libc.so.6"
def abi := ascii "GLIBC_2.2.5"
def version : Relr.Dynamic.Version := ⟨abi,false,some libc⟩

/-- Accept the four optional GNU CRT hooks only as undefined weak
references. GNU ld and Bald can use version index 1 or 0 for the
unversioned hooks. When linked to libc the finalizer needs its ABI. -/
def hook (o : Image) (i : Nat) (s : DynSym) :=
  s.shndx == 0 && s.visibility == 0 && s.value == 0 && o.size i == 0 &&
  !o.ver.hiddenGlobals.contains i &&
  if s.name == finalize then
    if o.dir.needed.contains libc then s.info == 0x22 && o.ver.entries[i]? == some (some version)
    else (s.info == 0x20 || s.info == 0x22) && o.ver.entries[i]? == some none
  else
    s.info == 0x20 && o.ver.entries[i]? == some none &&
    [ascii "__gmon_start__",ascii "_ITM_registerTMCloneTable",
      ascii "_ITM_deregisterTMCloneTable"].contains s.name

/-- Bald marks the version requirement weak when the finalizer is
the only reference. No strong import may depend on a weak version. -/
def Weak (o : Image) :=
  ∀ v ∈ o.ver.weakRequirements, v = (libc,abi) ∧
    (∃ e ∈ o.raw.indexed, o.ver.entries[e.1]? = some (some version)) ∧
    ∀ e ∈ o.raw.indexed, o.ver.entries[e.1]? = some (some version) →
      hook o e.1 e.2 = true

def Target (o : Image) (p : Nat) :=
  Provider.executable o p 1 = true ∧ permission o p 1 1 = false

def Direct (o : Image) (tag : Nat) := ∀ p ∈ o.dir.ts.lookup tag, Target o p

/-- First check the physical relocation in the file. On reopening the
complete application, require the actual function lookup as well. -/
def Table (o : Image) (rs : List Record) (p n : Nat) (bound : Record → Bool) :=
  0 < n ∧ n%8 = 0 ∧ p%8 = 0 ∧ n/8 ≤ rs.length ∧
  (mapRange o.dir.ss o.src.bytes.size p n).isSome = true ∧
  ∀ i ∈ List.range (n/8), ∃ r ∈ rs,
    (r = Record.mk (p+8*i) 8 0 r.addend false ∧ Target o r.addend) ∨
    (r = Record.mk (p+8*i) 1 r.index 0 false ∧ 0 < r.index ∧
      (∃ d ∈ o.raw[r.index]?, d.info % 16 = 2 ∧ d.visibility = 0) ∧ bound r = true)

def ArrayAt (o : Image) (rs : List Record) (bound : Record → Bool) (tag size : Nat) :=
  match o.dir.ts.lookup tag, o.dir.ts.lookup size with
  | none, none => True
  | some p, some n => Table o rs p n bound
  | _, _ => False

def Separate (o : Image) :=
  match o.dir.ts.lookup 25, o.dir.ts.lookup 26 with
  | some a, some b =>
    a + (o.dir.ts.lookup 27).getD 0 ≤ b ∨ b + (o.dir.ts.lookup 28).getD 0 ≤ a
  | _, _ => True

def Published (o : Image) (p n : Nat) :=
  (o.dir.ts.lookup 25 = some p ∧ o.dir.ts.lookup 27 = some n) ∨
  (o.dir.ts.lookup 26 = some p ∧ o.dir.ts.lookup 28 = some n)

def Valid (o : Image) (rs : List Record) (bound : Record → Bool := fun _ => true) :=
  Weak o ∧ o.dir.ts.lookup 32 = none ∧ o.dir.ts.lookup 33 = none ∧
  Direct o 12 ∧ Direct o 13 ∧ ArrayAt o rs bound 25 27 ∧ ArrayAt o rs bound 26 28 ∧
  Separate o ∧
  ∀ e ∈ o.raw.indexed, hook o e.1 e.2 = true →
    ∃ r ∈ rs, r = Record.mk r.offset 6 e.1 0 false

instance (o rs bound tag size) : Decidable (ArrayAt o rs bound tag size) := by
  unfold ArrayAt Table Target
  split <;> infer_instance

instance (o) : Decidable (Separate o) := by
  unfold Separate
  split <;> infer_instance

instance (o rs bound) : Decidable (Valid o rs bound) := by
  unfold Valid Direct Target Weak
  infer_instance

end LinkReference.Dynamic.TlsCrt
