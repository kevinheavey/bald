import LinkPicHints
import LinkReferenceSectionBounds

/-! Locate named sections reached through the GOT. A PC-relative
load may point to the slot or, after relaxation, to the endpoint.
The resulting addresses are hints. The audit still checks the entire
pointer array, every relocated use and every occupied slot. -/
namespace LinkReference.Pic.Sections
open LinkObjects LinkObjects.Hints LinkPlan LinkResolve Relr.Elf SectionBounds

def recovered (j : Job) (b : ByteArray) (relax : Bool) (known : Addresses) (e : Edge) : Option Nat :=
  let ps := segments b
  j.parts.findSome? fun p =>
    let us := uses j relax p
    p.block.sites.findSome? fun a => do
      guard (a.key == some (key e.name.bytes))
      guard ((p.got.lookup a.offset).isNone || a.kind == .pc32 || a.kind == .pc64)
      let owner ← known.lookup a.owner
      -- A direct load can convey the endpoint itself. The opcode
      -- provides a hint only. The complete relocation check follows.
      if relax && keeps us a && a.kind == .pc32 && a.offset ≥ 3 &&
          literalAt p (a.offset-2) == some 0x8b then
        let op ← Relr.Elf.word b 1 ps (owner+a.offset-2)
        if op == 0xc7 then
          return ← Hints.recover b ps {a with kind := .signed32, addend := 0} owner 0
        if op == 0x8d then return ← Hints.recover b ps a owner 0
      let addr ← Hints.recover b ps a owner 0
      if keeps us a then Relr.Elf.word b 8 ps addr else some addr

def evidence (v : View) (j : Job) (relax : Bool) (es : List Edge) : Addresses := Id.run do
  let .audit b true := v | return []
  if es.isEmpty then return []
  let follow := Audit.discover j b (segments b) relax j.parts.length
  let notes := (NoteAudit.hints j b true).toOption.getD []
  let known := follow (Stripped.seed j b ++ notes)
  return followGroups (withGot j relax) b es (recovered j b relax) follow es.length known

/-- Static GOT output allocates its slots alongside the actual
contributions, without applying the ordinary linker's merge pass. -/
def view : View → View
  | .ordinary => .declared programs
  | v => v

def bindAll (v : View) (j : Job) (relax : Bool) (es : List Edge) :=
  es.mapM (binding (view v) (withGot j relax) (evidence v j relax es))

def Stable (v : View) (j : Job) (relax : Bool) (ignored : List Edge) (xs : List SectionBounds.Binding) : Prop :=
  let known := evidence v j relax (xs.map SectionBounds.Binding.edge)
  (j.options.hints.map Prod.fst).Nodup ∧
  (∀ e ∈ ignored, e.used j = false) ∧
  ∀ x ∈ xs, x.edge.used j = true ∧
    (measure (view v) (withGot j relax) known x.edge).toOption = some x.target

instance (v : View) (j : Job) (relax : Bool) (ignored : List Edge) (xs : List SectionBounds.Binding) :
    Decidable (Stable v j relax ignored xs) := by
  unfold Stable
  infer_instance

end LinkReference.Pic.Sections
