import LinkReferenceDynamicPatch
import LinkReferenceDynamicPack

/-! Final TLS bindings in an x86-64 executable. A regular definition is
not preemptible, even if the caller was compiled for initial-exec.
Keep its original instruction and share one immutable offset per target. -/
namespace LinkReference.Dynamic.ExecTls
open Relr.Elf LinkLayout

/-- The GD call becomes a TP load and LEA. A descriptor becomes
a signed immediate and a two-byte NOP. A local-dynamic call loads TP
once and its separate DTPOFF operands become TPOFF fields. -/
inductive Form where
  | plain | gd | desc | dtp
  deriving DecidableEq

def tpLoad := [0x64,0x48,0x8b,0x04,0x25,0,0,0,0]

def Form.opcode : Form → List Nat
  | .gd => tpLoad ++ [0x48,0x8d,0x80]
  | .desc => [0x48,0xc7,0xc0]
  | _ => []

def Form.suffix : Form → List Nat
  | .desc => [0x66,0x90]
  | _ => []

structure Direct where
  source : String
  offset : Nat
  anchor : Anchor
  addend : Int
  wide : Bool
  form : Form
  deriving DecidableEq

structure Indirect where
  offset : Nat
  anchor : Anchor
  opcode : List Nat
  deriving DecidableEq

inductive Use where
  | direct (r : Direct)
  | indirect (r : Indirect)
  | moduleBase (field : Nat) (got : Bool)
  | moduleDescriptor (field : Nat)
  deriving DecidableEq

def Use.opcode : Use → List Nat
  | .direct r => r.form.opcode
  | .moduleBase _ got => List.replicate (if got then 4 else 3) 0x66 ++ tpLoad.take 5
  | .moduleDescriptor _ => Form.desc.opcode
  | .indirect _ => []

def Use.suffix : Use → List Nat
  | .direct r => r.form.suffix
  | .moduleDescriptor _ => Form.desc.suffix
  | _ => []

def Use.start : Use → Nat
  | .direct r => r.offset-r.form.opcode.length
  | .indirect r => r.offset-3
  | .moduleBase p got => p - (if got then 9 else 8)
  | .moduleDescriptor p => p-3

def Use.stop : Use → Nat
  | .direct r => r.offset + (if r.wide then 8 else 4) + r.form.suffix.length
  | .indirect r => r.offset+4
  | .moduleBase p _ => p+4
  | .moduleDescriptor p => p+6

def indirect (uses : List Use) :=
  uses.filterMap fun u => match u with
    | .indirect r => some r
    | _ => none

def slots (uses : List Use) := ((indirect uses).map Indirect.anchor).eraseDups

def label := ".got.tpoff"

def slot (uses : List Use) (m : Map) (a : Anchor) :=
  addr m label + 8*(slots uses).idxOf a

def slotField (uses : List Use) (m : Map) (tp : Nat) (a : Anchor) : Field :=
  let p := slot uses m a
  ⟨.abs64,p,p,a.address m,-(tp : Int)⟩

def Direct.field (m : Map) (tp : Nat) (r : Direct) : Field :=
  let p := addr m r.source + r.offset
  ⟨if r.wide then .abs64 else .signed32,p,p,r.anchor.address m,signed64 (r.addend-tp)⟩

def Indirect.field (uses : List Use) (m : Map) (r : Indirect) : Field :=
  let p := addr m ".text" + r.offset
  ⟨.pc32,p,p,slot uses m r.anchor,-4⟩

def Use.field (uses : List Use) (m : Map) (tp : Nat) : Use → Field
  | .direct r => r.field m tp
  | .indirect r => r.field uses m
  | .moduleBase p _ | .moduleDescriptor p =>
    ⟨.signed32,addr m ".text"+p,addr m ".text"+p,0,0⟩

def fields (uses : List Use) (m : Map) (tp : Nat) :=
  uses.map (Use.field uses m tp) ++ (slots uses).map (slotField uses m tp)

def Use.rewrites (u : Use) : List Relr.Store.Write :=
  (if u.opcode.isEmpty then [] else [⟨u.start,u.opcode⟩]) ++
    (if u.suffix.isEmpty then [] else [⟨u.stop-u.suffix.length,u.suffix⟩])

def Intact (us : List Use) (m : Map) (safe : Nat → Nat → Prop) (b : ByteArray) :=
  ∀ u ∈ us, ∀ w ∈ u.rewrites,
    let p := addr m ".text"+w.offset
    Relr.Store.read (bytes b) p w.bytes.length = w.bytes ∧ safe p w.bytes.length

def Checked (uses : List Use) (m : Map) (tp : Nat) (fs : List Field)
    (safe : Nat → Nat → Prop) (b : ByteArray) :=
  (∀ f ∈ fields uses m tp, f ∈ fs ∧ safe f.file f.width) ∧
  (∀ r ∈ indirect uses,
    let p := addr m ".text" + r.offset
    let dest := slot uses m r.anchor
    Relr.Store.read (bytes b) (p-3) 3 = r.opcode ∧ safe (p-3) 3 ∧
      Relr.Dynamic.PltX86.fits dest (p+4) ∧ number b p 4 = Relr.Dynamic.PltX86.disp dest (p+4)) ∧
  Intact uses m safe b

end LinkReference.Dynamic.ExecTls
