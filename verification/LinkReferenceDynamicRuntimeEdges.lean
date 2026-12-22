import LinkReferenceDynamicRuntimeWeak

/-! A frame can retain its size and CFA instructions even if a call
has been redirected. Check the local PC fields, PLT and GOT calls of
each covered function. Relaxed TLS calls have a separate decoder. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)

structure CallSite where
  offset : Nat
  sym : Nat
  indirect : Bool

def calls (x : Subject) :=
  let direct := x.job.calls.map fun r => CallSite.mk r.offset r.sym false
  let indirect := x.job.fixups.indirect.filterMap fun r =>
    if r.operand.branch then some (CallSite.mk r.offset r.sym true) else none
  (direct ++ indirect).filter fun r => !x.imports.any fun u =>
    u.slot.model == .gd && u.field+8 == r.offset

def Symbol (x : Subject) (o : Image) (sym i : Nat) :=
  0 < sym ∧ 0 < i ∧
  ((∃ a ∈ x.job.imports[sym-1]?, Requested x o i a) ∨
   (i ∉ o.ver.locals ∧ x.job.imports.length < sym ∧ ∃ e ∈ x.job.exports[sym-x.job.imports.length-1]?,
    e.kind = 2 ∧ e.other = 0 ∧ o.ver.entries[i]? = some e.version ∧
    ∃ d ∈ o.raw[i]?, d.name = e.name ∧ d.info = e.info ∧ d.visibility = 0 ∧
      0 < d.shndx ∧ d.shndx < 0xff00 ∧ o.size i = e.size))

instance (x o sym i) : Decidable (Symbol x o sym i) := by unfold Symbol; infer_instance

def CallSite.index (r : CallSite) (o : Image) (rs : List Record) (p : Position) :=
  let slot := cell o (p.pc r.offset) r.indirect
  ((rs.find? (·.offset == slot)).map (·.index)).getD 0

def CallSite.Bound (r : CallSite) (x : Subject) (o : Image) (rs : List Record) (p : Position) :=
  let field := p.pc r.offset
  let i := r.index o rs p
  Symbol x o r.sym i ∧ Branch o rs field r.indirect (cell o field r.indirect) i

instance CallSite.decideBound (r : CallSite) (x o rs p) : Decidable (r.Bound x o rs p) := by
  unfold CallSite.Bound
  infer_instance

def codeFields (x : Subject) :=
  let regular := x.job.direct.filter fun r => r.source == ".text" && r.label == ".text"
  let n := ((x.job.pieces.find? (·.label == ".text")).map (·.content.length)).getD 0
  let more := (compact x).filterMap fun f =>
    if f.width == 4 && x.text ≤ f.target && f.target < x.text+n && x.text ≤ f.place then
      some (Direct.mk ".text" (f.place-x.text) ".text" (f.target-x.text) f.addend (f.kind == .plt32))
    else none
  regular ++ more

variable {x : Subject} {b : ByteArray}

/-- The callee may be a sized assembly routine without CFI. Require
its entire body in lieu of a frame. A covered target must still use
the exact address paired by the frame alignment. -/
def Destination (s : Scan x b) (ref : Bool) (vs : List Visit) (k : Nat) (w : Position) :=
  w ∈ vs.map Visit.caller ∨
  ((∀ v ∈ vs, covers v.caller.label k 1 = false) ∧ Caller s ref w)

def landings (s : Scan x b) (ref : Bool) (vs : List Visit) (k : Nat) :=
  let covered := (vs.map Visit.caller).filter fun p => covers p.label k 1
  if !covered.isEmpty then covered else
    (x.labels.filter fun f => covers f k 1).filterMap fun f =>
      (position x s.obj (symbols s.obj) ref f).toOption

def Landing (s : Scan x b) (ref : Bool) (p : Position) (vs : List Visit) (r : Direct) :=
  let off := (r.value : Int) + r.addend + 4
  0 ≤ off ∧ ∃ w ∈ landings s ref vs off.toNat,
    Destination s ref vs off.toNat w ∧ covers w.label off.toNat 1 = true ∧
    Target s.obj (p.pc r.offset) (w.pc off.toNat)

instance (s : Scan x b) (ref p vs r) : Decidable (Landing s ref p vs r) := by
  unfold Landing Destination
  infer_instance

def Edges (s : Scan x b) (ref : Bool) (vs : List Visit) :=
  ∀ v ∈ vs,
    (∀ r ∈ calls x, covers v.caller.label r.offset 4 = true → r.Bound x s.obj s.rows v.caller) ∧
    (∀ r ∈ codeFields x, covers v.caller.label r.offset 4 = true → Landing s ref v.caller vs r) ∧
    (∀ r ∈ weakSites x, covers v.caller.label r.offset 4 = true →
      Guard x s.obj s.rows v.caller r)

instance (s : Scan x b) (ref vs) : Decidable (Edges s ref vs) := by unfold Edges; infer_instance

end LinkReference.Dynamic.RuntimeCompare.Unwind
