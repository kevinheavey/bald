import LinkReferenceScriptDataBounds
import LinkReferenceScriptPhdr

/-! A declared property note is real output storage. Use one retained,
private contribution for the merge of the selected objects, including
extracted archive members. The metadata reader and literal reader of
the intermediate object share the same payload. -/
namespace LinkReference.ScriptPhdr.Property
open LinkObjects Packing Relr.Elf

/-- SHF_GNU_RETAIN keeps the payload through GC. The second section
describes the same bytes to the property merger, so adding this
generated input cannot clear a required feature. -/
def encode (props : LinkProperty.Rows) : ResultOf ByteArray := do
  let data := LinkProperty.encode props
  let syms := 64 + data.length
  let names := syms + 24
  let tab := LinkReserved.ascii ".symtab"
  let strings := LinkReserved.ascii ".strtab"
  let entries := [ScriptWords.propertyName,LinkProperty.name,tab,strings]
  let dictionary := pool entries
  let id := NameIndex.lookup entries
  let off := roundTo 8 (names + dictionary.length)
  let hdr := (elfHeader 0 0 0 off 5 1 62 0).filter fun c => c.pos != 32 && c.pos != 54
  let sections :=
    sectionCells (off+64) (id.find ScriptWords.propertyName) 1 0x200002 0 64 data.length 0 0 8 0 ++
    sectionCells (off+128) (id.find LinkProperty.name) 7 2 0 64 data.length 0 0 8 0 ++
    sectionCells (off+192) (id.find tab) 2 0 0 syms 24 4 1 8 24 ++
    sectionCells (off+256) (id.find strings) 3 0 0 names dictionary.length 0 0 1 0
  let some b := Cell.pack (off+320)
      (hdr ++ literalCells 64 data ++ literalCells names dictionary ++ sections)
    | throw "cannot encode merged property note"
  return b

def attach (draft : Option Draft) (r : Request) : ResultOf Request := do
  let some d := draft | return r
  if !d.decls.any (·.kind == propertyKind) then return r
  let j ← ScriptData.initial r
  need (!j.propertyRows.isEmpty) "empty declared GNU property note"
  need (!j.parts.any (·.name == ScriptWords.propertyName)) "reserved script property name"
  let built ← ScriptData.append r (← encode j.propertyRows)
  let final ← ScriptData.initial built
  need (final.propertyRows == j.propertyRows) "generated input changed GNU properties"
  return built

theorem preserves {draft r result} (ok : attach (some draft) r = .ok result)
    (declared : draft.decls.any (·.kind == propertyKind)) :
    ∃ j k, ScriptData.initial r = .ok j ∧ ScriptData.initial result = .ok k ∧
      k.propertyRows = j.propertyRows := by
  simp only [attach,declared,Bool.not_true,Bool.false_eq_true,ite_false] at ok
  obtain ⟨j,original,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨k,placed,ok⟩ := bind_read ok
  obtain ⟨_,same,ok⟩ := bind_read ok
  cases ok
  exact ⟨j,k,original,placed,eq_of_beq (checked same)⟩

end LinkReference.ScriptPhdr.Property
