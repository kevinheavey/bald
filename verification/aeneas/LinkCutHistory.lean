import LinkCutControl
import LinkHistoryArchProofs
import LinkFieldProgram

/-! Use the projected source and destination fields to determine the
gap requests before checking any result. The iteration assumes the
standard order of iter, chain and get, widening u32 on a 64-bit host,
and capacity for the window table plus its sentinel. -/
namespace LinkPatch.Relax.Extracted
open Control_bald_input_patch_spans LinkHistoryArch
open Relr Relr.Elf Relr.Store LinkPlan

def value (s : Cursor.Span) : Coordinate → Nat
  | .first => s.start
  | .limit => s.stop
  | .shifted => s.dest

def Build.entry (b : Build) (s : Cursor.Span) : Cursor.Span :=
  ⟨value s b.start,value s b.stop,value s b.dest⟩

def project (b : Body) : Option (List Cursor.Span) := do
  let recipe ← decode fn_copies data_fn_copies
  let gaps ← Cursor.run b.src.input.length b.src.windows b.cuts
  return gaps.map recipe.entry

theorem coordinates (b : Body) :
    project b = Cursor.run b.src.input.length b.src.windows b.cuts := by
  have idEq : normal.entry = id := by funext s; rfl
  simp only [project,recognized,Option.bind_eq_bind,Option.bind_some,idEq]
  cases Cursor.run b.src.input.length b.src.windows b.cuts <;> simp

structure Emitted (old data file : ByteArray) (b : Body) (spans : List Cursor.Span) : Prop where
  computed : project b = some spans
  compared : b.tag = 0 ↔ ∀ w ∈ spans.map (Cursor.Span.write b.src.base b.src.input),
    read (bytes old) w.offset w.bytes.length = w.bytes
  applied :
    let ws := if b.tag = 0 then [] else spans.map (Cursor.Span.write b.src.base b.src.input)
    program data old.size = .ok ws ∧ ByteStore.batch old ws = some file ∧
      ∀ host, ∃ fit, Field.Steps (Field.buffer old host) ws (Field.buffer file fit)

theorem emitted {old data file b} (made : Verified old data b file) :
    ∃ spans, Emitted old data file b spans := by
  obtain ⟨spans,computed,compared,selected,wrote⟩ := Cursor.observed made
  obtain ⟨_,_,_,room,_⟩ := program_exact selected
  exact ⟨spans,by rw [coordinates]; exact computed,compared,selected,wrote,
    Field.execute wrote room⟩

theorem publication {initial final : Option ByteArray} {pre post : List Sample}
    {obj rest old raw data file fresh}
    (ok : replay initial (pre ++ ⟨obj,rest,.patch old raw data,file,fresh⟩ :: post) = .ok final) :
    pre.foldl advance initial = some old ∧
    ∃ p j l r spans, Equivalent p file fresh j l ∧ parse old raw = .ok r ∧
      Matched p obj old raw r ∧ Emitted old data file r.body spans ∧
      ∀ i, (h : i < r.body.src.input.length) → protectedAt r.body.cuts i = false →
        let pos := i - removed r.body.cuts i
        Same file fresh (atId l r.index) (atId (LinkReference.layout j) r.index) pos
          (if protectedAt r.body.src.windows i then bytes old (r.body.src.base+pos)
           else r.body.src.input[i]) := by
  obtain ⟨prior,p,j,l,r,_,eq,parsed,matched,made,_,reads⟩ := LinkHistoryArch.publication ok
  obtain ⟨spans,done⟩ := emitted made
  exact ⟨prior,p,j,l,r,spans,eq,parsed,matched,done,reads⟩

end LinkPatch.Relax.Extracted

#print axioms LinkPatch.Relax.Extracted.coordinates
#print axioms LinkPatch.Relax.Extracted.publication
