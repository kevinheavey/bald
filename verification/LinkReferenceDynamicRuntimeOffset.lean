import LinkReferenceDynamicRuntimeTemplate

/-! The operand can be a signed immediate, a constant GOT word or an
executable's own TPOFF64 request. Resolve a dynamic word from the sized
TLS definition before comparing offsets. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open LinkLayout (Form signed64)
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)
open Relr.Store (File)

/-- Signed displacements from TP. In a module-base sequence the
positive immediate of SUB represents a negative displacement. -/
inductive Operand where
  | immediate (p : Nat) (wide : Bool)
  | subtract (p : Nat)
  | got (p slot : Nat)
  deriving DecidableEq

def Operand.eval (mem : File) (bias : Nat) : Operand → Int
  | .immediate p false => Form.signed.extend (peek 4 mem p)
  | .immediate p true => signed64 (peek 8 mem p)
  | .subtract p => -Form.signed.extend (peek 4 mem p)
  | .got p _ =>
    let slot := rip (bias+(p+4)) (peek 4 mem p) - bias
    signed64 (peek 8 mem slot)

def encoded (v : Template) (k : Nat) := (k + 2^64 - v.delta) % 2^64

def LocalSymbol (v : Template) (o : Image) (i : Nat) (d : Relr.Dynamic.DynSym) :=
  o.raw[i]? = some d ∧ 0 < i ∧ d.info = 0x16 ∧ d.visibility = 0 ∧
  d.shndx ≠ 0 ∧ d.shndx < 0xff00 ∧ 0 < o.size i ∧ d.value+o.size i ≤ v.size ∧
  o.ver.entries[i]? = some none ∧ i ∉ o.ver.locals ∧
  (o.raw.filter (·.name == d.name)) = [d]

instance (v o i d) : Decidable (LocalSymbol v o i d) := by unfold LocalSymbol; infer_instance

def Supplied (v : Template) (o : Image) (rs : List Record) (slot : Nat) (value : Int) :=
  (Mapped o rs slot 8 ∧ signed64 (peek 8 (initial o) slot) = value) ∨
  ∃ r ∈ rs, r.offset = slot ∧ r.kind = 18 ∧ r.addend = 0 ∧ r.plt = false ∧
    ∃ d ∈ o.raw[r.index]?, LocalSymbol v o r.index d ∧ signed64 (encoded v d.value) = value

instance (v o rs slot value) : Decidable (Supplied v o rs slot value) := by
  unfold Supplied
  infer_instance

def Operand.Installed (v : Template) (o : Image) (rs : List Record) (value : Int) : Operand → Prop
  | .immediate p wide =>
    Code o rs p (if wide then 8 else 4) ∧ Operand.eval (initial o) 0 (.immediate p wide) = value
  | .subtract p =>
    Code o rs p 4 ∧ Operand.eval (initial o) 0 (.subtract p) = value
  | .got p slot => Code o rs p 4 ∧ Target o p slot ∧ Supplied v o rs slot value

instance (op : Operand) (v o rs value) : Decidable (op.Installed v o rs value) := by
  cases op <;> unfold Operand.Installed <;> infer_instance

def offset (x : Subject) (a : Anchor) (add : Int) :=
  (a.address x.layout.spots : Int) + add - tlsBase x.layout.spots

def withinPart (x : Subject) : ExecTls.Use → Int
  | .direct r => offset x r.anchor r.addend
  | .indirect r => offset x r.anchor 0
  | .moduleBase .. | .moduleDescriptor .. => 0

def isModule : ExecTls.Use → Bool
  | .moduleBase .. | .moduleDescriptor .. => true
  | _ => false

def isDtp : ExecTls.Use → Bool
  | .direct r => r.form == .dtp
  | _ => false

def desired (x : Subject) (v : Template) (shift : Nat) (u : ExecTls.Use) :=
  if isModule u then -(shift : Int) else
    withinPart x u - v.delta + if isDtp u then (shift : Int) else 0

variable {x : Subject} {b : ByteArray}

/-- A schedule can include arbitrary other actions. For a local
TPOFF64 request, use this executable's aligned static placement. -/
structure Load (s : Scan x b) (v : Template) extends Schedule s where
  safe : Relr.Dynamic.Runtime.valid cells
  installed : ∀ r ∈ s.rows, r.kind = 18 → r.addend = 0 →
    ∀ d ∈ s.obj.raw[r.index]?, LocalSymbol v s.obj r.index d →
      Relr.Dynamic.Runtime.Cell.mk r.offset (.data (Relr.Dynamic.Runtime.word (encoded v d.value))) ∈ cells

end LinkReference.Dynamic.RuntimeCompare
