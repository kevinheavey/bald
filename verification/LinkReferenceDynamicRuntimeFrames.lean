import LinkReferenceDynamicRuntimeCode
import LinkReferenceCfaRows

/-! Decode physical x86-64 zR and zPLR streams from the addresses
in PT_GNU_EH_FRAME. The search table has PC order, while the stream
can group functions by personality in any order. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip fits disp)
open Relr.Store (File read)
open TlsCompare (initial)

def point (m : File) (field : Nat) := rip field (peek 4 m field)

/-- Unlike an instruction's next RIP, the base is the field itself
for pcrel or the beginning of the header for datarel. -/
def Relative (m : File) (field base target : Nat) :=
  fits target base ∧ peek 4 m field = disp target base

instance (m p q v) : Decidable (Relative m p q v) := by unfold Relative fits; infer_instance

inductive Kind where
  | regular
  | startup
  | handler (slot : Nat)
  deriving DecidableEq

def Kind.bytes (base : Nat) : Kind → List Nat
  | .regular => LinkObjects.Cfi.cie
  | .startup => LinkObjects.Cfi.cie.take 22 ++ [7,16]
  | .handler slot => LinkObjects.Cfi.exceptionCie (Relr.serialize 4 false [disp slot (base+19)])

def Kind.first : Kind → Nat
  | .handler .. => 21
  | _ => 17

structure Frame where
  row : LinkObjects.Unwind.Row
  cie : Nat
  kind : Kind
  size : Nat
  lsda : Nat
  ops : List Frames.Cfa.Op
  deriving DecidableEq

def Frame.instructions (f : Frame) (mem : File) :=
  read mem (f.row.fde+f.kind.first) (f.size-f.kind.first)

def Frame.edges (f : Frame) (m : File) :=
  let p := f.row.fde
  match f.kind with
  | .handler slot =>
    peek 1 m (p+16) = 4 ∧ Relative m (p+17) (p+17) f.lsda ∧ f.lsda ≠ p+17 ∧
      Relative m (f.cie+19) (f.cie+19) slot ∧ slot ≠ f.cie+19
  | _ => peek 1 m (p+16) = 0 ∧ f.lsda = 0

instance (f : Frame) (m) : Decidable (f.edges m) := by
  unfold Frame.edges
  split <;> infer_instance

def Frame.valid (f : Frame) (o : Image) (rs : List Record) :=
  let p := f.row.fde
  let a := f.row.span
  let m := initial o
  Code o rs a.start a.size ∧ 0 < a.size ∧
  f.cie + (f.kind.bytes f.cie).length ≤ p ∧ f.kind.first ≤ f.size ∧
  read m f.cie (f.kind.bytes f.cie).length = f.kind.bytes f.cie ∧
  peek 4 m p + 4 = f.size ∧ f.cie + peek 4 m (p+4) = p+4 ∧
  Relative m (p+8) (p+8) a.start ∧ peek 4 m (p+12) = a.size ∧ f.edges m ∧
  Frames.Cfa.decode (f.instructions m) = some f.ops ∧
  (Frames.Cfa.interpret f.ops a.size).isSome = true

instance Frame.decideValid (f : Frame) (o rs) : Decidable (f.valid o rs) := by
  unfold Frame.valid
  infer_instance

def classify (o : Image) (p n : Nat) : Except String Kind := do
  let m := initial o
  let kind := if n == 32 then Kind.handler (point m (p+19))
    else if peek 2 m (p+22) == 0x1007 then .startup else .regular
  need ((kind.bytes p).length == n && read m p n == kind.bytes p) "invalid runtime CIE"
  return kind

def decodeFrame (o : Image) (r : LinkObjects.Unwind.Row) (cie : Nat) (kind : Kind) (n : Nat) : Except String Frame := do
  need (kind.first ≤ n) "truncated runtime FDE"
  let m := initial o
  let lsda := if kind.first == 21 then point m (r.fde+17) else 0
  let f : Frame := ⟨r,cie,kind,n,lsda,[]⟩
  let some ops := Frames.Cfa.decode (f.instructions m) | throw "unsupported runtime CFA instruction"
  return {f with ops}

def walk (o : Image) (d : Directory) : Except String (List Frame × Nat) := do
  let mut p := d.frame
  let mut cies : List (Nat × Kind) := []
  let mut remaining := d.rows.mergeSort (·.fde ≤ ·.fde)
  let mut fs := []
  let m := initial o
  -- Each CIE must have a user. Only a completed stream may meet
  -- the end of a read-only LOAD without the final zero length.
  for _ in [:2*d.rows.length+1] do
    if remaining.isEmpty then
      if !o.dir.ss.any (fun g => g.kind == 1 && g.vaddr+g.filesz == p) then
        let _ ← readonly o p 4
        need (peek 4 m p == 0) "unterminated or unindexed runtime frames"
        p := p+4
      need (cies.all fun pair => fs.any fun (f : Frame) => f.cie == pair.1)
        "unreferenced runtime CIE"
      return (fs.reverse,p)
    let _ ← readonly o p 8
    let n := peek 4 m p + 4
    let back := peek 4 m (p+4)
    need (n ≥ 20 && n%4 == 0) "invalid runtime record size"
    let _ ← readonly o p n
    if back == 0 then
      cies := (p,← classify o p n) :: cies
    else
      let some (origin,kind) := cies.find? fun (q,_) => q+back == p+4
        | throw "runtime FDE misses its CIE"
      let r :: rest := remaining | throw "unindexed runtime FDE"
      need (r.fde == p) "runtime frame index does not match record boundaries"
      fs := (← decodeFrame o r origin kind n) :: fs
      remaining := rest
    p := p+n
  throw "missing runtime FDE"

end LinkReference.Dynamic.RuntimeCompare.Unwind
