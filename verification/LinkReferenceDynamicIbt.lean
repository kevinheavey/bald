import LinkReferenceDynamicRuntimeMapping

/-! Reopen GNU properties through the program headers. For a split
x86-64 PLT, a cold JUMP_SLOT points to its own ENDBR64 and push.
A direct call goes to the separate bound entry in .plt.sec. -/
namespace LinkReference.Dynamic.Ibt
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Store (read)
open TlsCompare (Target initial)
open RuntimeCompare (Code)

/-- The stock x86-64 glibc entry object may also declare the baseline
ISA. The application cannot lose an ISA requirement or add a CET bit. -/
def baseline (rows : LinkProperty.Rows) :=
  let code := LinkProperty.isaNeeded
  let old := (rows.lookup code).getD 0
  rows.filter (·.1 < code) ++ [(code,old ||| 1)] ++ rows.filter (·.1 > code)

def Notes (j : Job) (b : ByteArray) :=
  (PropertyAudit.program j.properties b).toOption.isSome = true ∨
    (j.startup.isSome = true ∧
      (PropertyAudit.program (baseline j.properties) b).toOption.isSome = true)

instance (j b) : Decidable (Notes j b) := by unfold Notes; infer_instance

def jumps (rs : List Record) := rs.filter fun r => r.plt && r.kind == 7

def Header (o : Image) (rs : List Record) (p : Nat) :=
  let m := initial o
  ∃ g ∈ o.dir.ts.lookup 3,
    peek 2 m p = 0x35ff ∧ Target o (p+2) (g+8) ∧
    peek 2 m (p+6) = 0x25ff ∧ Target o (p+8) (g+16) ∧
    (read m (p+12) 4 = [15,31,64,0] ∨ read m (p+12) 4 = [144,144,144,144]) ∧
    TlsStub.Reserved o rs (RuntimeCompare.width o) g 24 ∧
    peek 8 m g = o.dir.dyn.vaddr ∧ peek 16 m (g+8) = 0

def Tail (o : Image) (p i : Nat) (r : Record) :=
  let m := initial o
  let q := p+16*(i+1)
  peek 8 m r.offset = q ∧ peek 4 m q = 0xfa1e0ff3 ∧
    peek 1 m (q+4) = 0x68 ∧ peek 4 m (q+5) = i ∧ i < 2^31 ∧
    peek 1 m (q+9) = 0xe9 ∧ Target o (q+10) p ∧ peek 2 m (q+14) = 0x9066 ∧
    r.offset % 8 = 0 ∧ Relr.Dynamic.Runtime.permission o r.offset 8 1 = true ∧
    Relr.Dynamic.Runtime.permission o r.offset 8 0 = false ∧
    (Relr.Mapping.mapRange o.dir.ss o.src.bytes.size r.offset 8).isSome = true

def Cold (o : Image) (rs : List Record) (p : Nat) :=
  let js := jumps rs
  p % 16 = 0 ∧ Code o rs p (16*(js.length+1)) ∧ Header o rs p ∧
    ∀ e ∈ js.indexed, Tail o p e.1 e.2

instance (o rs p) : Decidable (Cold o rs p) := by
  unfold Cold Header Tail Target Relr.Dynamic.PltX86.fits
  infer_instance

/-- A separate jump-only table may be indexed by the PLT relocation
order or contain GOT stubs that use GLOB_DAT requests. -/
def EntryAt (o : Image) (q dst : Nat) :=
  let m := initial o
  peek 4 m q = 0xfa1e0ff3 ∧ peek 2 m (q+4) = 0x25ff ∧
  Target o (q+6) dst ∧ read m (q+10) 6 = [102,15,31,68,0,0]

def Bound (o : Image) (rs : List Record) (p n : Nat) :=
  let js := jumps rs
  0 < n ∧ p%16 = 0 ∧ n%16 = 0 ∧ Code o rs p n ∧
    ((n = 16*js.length ∧ ∀ e ∈ js.indexed, EntryAt o (p+16*e.1) e.2.offset) ∨
     ∀ i ∈ List.range (n/16), ∃ r ∈ rs, r.kind = 6 ∧ EntryAt o (p+16*i) r.offset)

instance (o rs p n) : Decidable (Bound o rs p n) := by
  unfold Bound EntryAt Target Relr.Dynamic.PltX86.fits
  infer_instance

def Stubs (o : Image) (rs : List Record) :=
  ∀ r ∈ (jumps rs).head?, Cold o rs (peek 8 (initial o) r.offset - 16)

instance (o rs) : Decidable (Stubs o rs) := by unfold Stubs; infer_instance

/-- Ordinary helpers in a mixed application use the same property
and cold-slot checks as the TLS libraries that depend on them. -/
def Root (j : Job) (b : ByteArray) :=
  Notes j b ∧ (j.ibt = true →
    ∃ o ∈ (Relr.Dynamic.Mixed.image (j.root b)).toOption,
      ∃ rs ∈ (Relr.Dynamic.Runtime.records o).toOption, Stubs o rs)

instance (j b) : Decidable (Root j b) := by unfold Root; infer_instance

def checkRoot (j : Job) (b : ByteArray) : Except String (PLift (Root j b)) :=
  if ok : Root j b then .ok ⟨ok⟩ else .error "different GNU properties or split PLT"

def Compatible (j : Job) (b : ByteArray) (o : Image) (rs : List Record) :=
  Notes j b ∧ (j.ibt = true → Stubs o rs)

instance (j b o rs) : Decidable (Compatible j b o rs) := by unfold Compatible; infer_instance

/-- Reopen each provider independently for --against. The direct and
runtime-only dependencies appear in loader order on both sides. -/
def recorded (b : ByteArray) : Option LinkProperty.Rows := do
  guard (Stripped.bounded b)
  match (loads b).filter PropertyAudit.property with
  | [] => return []
  | [p] => (LinkProperty.decode b p.segment.offset p.segment.filesz).toOption
  | _ => none

def Advertised (rows : LinkProperty.Rows) (o : Image) :=
  (PropertyAudit.program rows o.src.bytes).toOption.isSome = true ∧
  (((rows.lookup LinkProperty.feature1).getD 0).testBit 0 = true →
    ∃ rs ∈ (Relr.Dynamic.Runtime.records o).toOption, Stubs o rs)

def Same (left right : List Image) :=
  left.length = right.length ∧ ∀ pair ∈ left.indexed, ∃ other ∈ right[pair.1]?,
    pair.2.dir.soname = other.dir.soname ∧ ∃ rows ∈ recorded pair.2.src.bytes,
      Advertised rows pair.2 ∧ Advertised rows other

instance (left right) : Decidable (Same left right) := by
  unfold Same Advertised
  infer_instance

end LinkReference.Dynamic.Ibt
