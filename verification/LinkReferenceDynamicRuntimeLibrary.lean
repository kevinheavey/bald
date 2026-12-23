import LinkReferenceDynamicRuntimeRoutines

/-! A direct TLS or ordinary dependency can itself import a function
or object. Follow these requests through the full library search,
including the runtime-only suffix. A GOT slot and a lazy call may
denote the same binding. Their physical addresses need not coincide. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Library
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Runtime (Record)
open TlsUse.Dependencies

structure Site where
  obj : Object
  row : Record

structure Binding where
  request : Import
  provider : Option Name
  weak : Bool
  hiddenVersion : Bool
  addend : Nat
  target : Option Import
  deriving DecidableEq

def Site.addend (s : Site) := if s.row.kind == 7 then 0 else s.row.addend

def binding (s : Site) (d : Runtime.Entry) (w : Option Runtime.Entry) : Binding :=
  ⟨Copies.key d,s.obj.ver.entries[s.row.index]?.join.bind (·.provider),
    d.sym.weak,d.sym.hiddenVersion,s.addend,w.map Copies.key⟩

def imported (o : Object) (r : Record) :=
  [1,6,7].contains r.kind && (Runtime.atIndex o r.index).any (!·.sym.defined)

variable {x y : TlsUse.Dependencies.Program} {a b : Object}

/-- The system driver can add four weak CRT hooks to an ordinary
DSO. Exempt only unresolved slots with the matching init, fini,
frame registration and destructor code. A real winner is observable. -/
def Extra (g : Group x a) (o : Object) (rs : List Record) (r : Record) :=
  let v : Crt.View := ⟨o,rs⟩
  (r.kind = 6 ∨ r.kind = 7) ∧ r.addend = 0 ∧
  (∃ d ∈ o.raw[r.index]?, TlsCrt.hook o r.index d = true ∧
    (r.kind = 7 → d.name = TlsCrt.finalize)) ∧
  (∃ d ∈ Runtime.atIndex o r.index,
    search false ((Runtime.entries (a::g.libs)).map Runtime.Entry.sym) d.sym = none) ∧
  Crt.system v = true ∧ Crt.Checked v 12 ∧ Crt.Checked v 13 ∧
  Routines.Shape v true ∧ Routines.Shape v false ∧
  TlsCrt.Valid o rs (callbackBound x a g.libs o)

instance (g : Group x a) (o rs r) : Decidable (Extra g o rs r) := by
  unfold Extra Routines.Shape
  infer_instance

def sites (g : Group x a) :=
  g.libs.flatMap fun o => (Runtime.records o).toOption.toList.flatMap fun rs =>
    (rs.filter fun r => appRow x a o r && imported o r && !decide (Extra g o rs r)).map (Site.mk o)

def lower (os : List Object) (s : Site) :=
  Runtime.lowerCell (Extended.config fun _ _ => 0) os [] s.obj s.row

def Writes (s : Site) (d : Runtime.Entry) (w : Option Runtime.Entry) (c : Runtime.Cell) :=
  let dst := (w.map (·.sym.addr)).getD 0
  d.sym.defined = false ∧ d.sym.bindLocal = false ∧ d.sym.visibility = 0 ∧
    (w.isSome = true ∨ d.sym.weak = true) ∧ (∀ t ∈ w, t.raw.info%16 ≠ 10) ∧
    c.site = s.obj.src.bias+s.row.offset ∧
    (c.action = .data (Runtime.word (dst+s.addend)) ∨
      (s.row.kind = 7 ∧ c.action = .jump
        (s.obj.src.bias + peek 8 (TlsCompare.initial s.obj) s.row.offset) (some ⟨.direct dst,0⟩)))

instance (s d w c) : Decidable (Writes s d w c) := by unfold Writes; infer_instance

def key (os : List Object) (s : Site) : Option Binding := do
  let d ← Runtime.atIndex s.obj s.row.index
  let w ← (Runtime.choose false (Runtime.entries os) d.sym).toOption
  let c ← (lower os s).toOption
  guard (Writes s d w c)
  return binding s d w

/-- Compare both ways, allowing a linker to share a GOT slot with
a PLT entry or to emit multiple requests for one definition. -/
def Covers (l : Group x a) (r : Group y b) :=
  ∀ s ∈ sites l, ∃ k ∈ key (a::l.libs) s,
    ∃ t ∈ sites r, key (b::r.libs) t = some k

instance (l : Group x a) (r : Group y b) : Decidable (Covers l r) := by
  unfold Covers
  infer_instance

end LinkReference.Dynamic.RuntimeCompare.Application.Library
