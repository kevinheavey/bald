import LinkReferenceFrameAudit
import LinkReferenceNamed
import LinkReferenceOrder

/-! The runtime contract for linkers that pool strings, which the
reference does only without TLS and unwind records. An index of the unwind
records is needed only if the command asked for one. -/
namespace LinkReference.Frames.Audit
open LinkPlan LinkObjects Relr.Elf

/-- Divide strings before the thread pointer turns TLS uses into offsets. -/
def cut (j : Job) (es : List Entities.Entry) : Job := if es.isEmpty then j else Entities.lower j es

/-- The adjusted code. Unlike Tls.Audit.code, its parts carry the
adjusted fields as well, because pooling rebuilds the blocks from them. -/
def adjusted (j : Job) (h : Tls.Audit.Template) : Job :=
  let ps := j.parts.map fun p =>
    {p with block := LinkReference.Tls.lowerBlock (LinkResolve.lookup j.source.input) (Tls.Audit.pointer h) p.block}
  {j with parts := ps, source := {j.source with blocks := ps.map Part.block, gc := false}}

/-- The same with initial TLS data, which can point to divided strings, too. -/
def initial (x : Input) (ids : List Nat) : List Part :=
  if ids.isEmpty then x.tls else x.tls.map (Named.stored ids)

def moved (x : Input) (ids : List Nat) (es : List Entities.Entry) : List Part :=
  if es.isEmpty then initial x ids else
    (initial x ids).flatMap (Entities.parts (oracle x.job.source.input) es)

def Follows (x : Input) (j : Job) (es : List Entities.Entry) : Prop :=
  let before := oracle j.source.input
  let after := oracle (cut j es).source.input
  ∀ p ∈ x.tls, ∀ a ∈ p.block.sites, Entities.Movable before es a ∧ a.key.bind after = a.key.bind before

/-- One correct entry for each live function, found through the program headers. -/
structure Indexed (x : Input) (l : Layout) (b : ByteArray) where
  tables : Unwind.Tables
  regions : Option Stream.Regions
  decoded : Stream.read b x.records.length x.job.options.sharedCode = .ok ⟨tables,regions⟩
  correct : Stream.Correct b (x.records.map (placed l)) tables

/-- The contract. The command names the inputs in `named` itself. -/
structure Pooled (x : Input) (b : ByteArray) (index : Bool) (named : List Nat) where
  layout : Layout
  block : Tls.Audit.Template
  /-- Zero-filled sections that the linker stores in the file. -/
  backed : List Nat
  entries : List Entities.Entry
  extents : InCode x
  divided : entries = [] ∨ Entities.Divides (Named.store x.job backed) entries
  implements :
    let j := cut (Named.store x.job backed) entries
    Implements (Tls.Audit.code j block) layout b ∨ Named.Holds (adjusted j block) layout b
  contained : Contained (Tls.Audit.withParts x.job x.tls block)
  follows : entries = [] ∨ Follows x (Named.store x.job backed) entries
  fields : ValidAt (Tls.Audit.withParts (cut (Named.store x.job backed) entries)
    (moved x backed entries) block).source layout b
  template : Tls.Audit.Serves b (initial x backed) layout block
  ordered : Order.Kept named (cut (Named.store x.job backed) entries) layout b
  indexed : index = true → Nonempty (Indexed x layout b)

/-- An audited image without a script meets this contract. The audit
checks the order while it locates the sections. -/
def Certificate.pooled {x b named} (c : Certificate x b) (plain : x.reserved.options.script = none)
    (ordered : Order.Kept named x.job c.layout b) (index : Bool) : Pooled x b index named where
  layout := c.layout
  block := c.block
  backed := []
  entries := []
  extents := c.extents
  divided := .inl rfl
  implements := .inl c.implements
  contained := c.contained
  follows := .inl rfl
  fields := c.fields
  ordered := ordered
  template := by
    have load : Script.tlsLoad x.reserved c.regions b = none := by
      unfold Script.tlsLoad Script.auxiliary
      rw [plain]
      rfl
    have align : Script.tlsAlignment x.reserved c.regions b = 1 := by
      unfold Script.tlsAlignment
      rw [plain]
      rfl
    exact Tls.Audit.Valid.serves (align ▸ load ▸ c.template)
  indexed _ := ⟨c.tables,c.regions,c.decoded,c.correct⟩

end LinkReference.Frames.Audit
