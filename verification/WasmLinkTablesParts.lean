import WasmLinkTablesCodec

/-! Bytes divided into numbered parts, such as the sections of a module or
the subsections of its `name` section. -/
namespace WasmLink.Tables
open CoreLink

/-- An identifier and contents. -/
abbrev Part := UInt8 × ByteArray

def frames : Block (Array Part) := (Codec.pair .byte .blob).all

/-- The parts that are there. -/
def present (parts : List (UInt8 × Option ByteArray)) : List Part :=
  parts.filterMap fun (id, contents) => contents.map (id, ·)

theorem present_ids (parts : List (UInt8 × Option ByteArray)) :
    ((present parts).map (·.1)).Sublist (parts.map (·.1)) := by
  induction parts with
  | nil => exact .slnil
  | cons part parts ih =>
    obtain ⟨id, _ | contents⟩ := part
    · exact .cons id ih
    · exact .cons_cons id ih

/-- Each part can be found by its identifier. -/
theorem present_lookup {id : UInt8} {contents : Option ByteArray}
    (parts : List (UInt8 × Option ByteArray)) (distinct : (parts.map (·.1)).Nodup)
    (h : (id, contents) ∈ parts) : (present parts).lookup id = contents := by
  induction parts with
  | nil => simp at h
  | cons part parts ih =>
    obtain ⟨i, c⟩ := part
    simp only [List.map_cons, List.nodup_cons] at distinct
    have absent : (present parts).lookup i = none := by
      rw [List.lookup_eq_none_iff]
      intro q m
      have := (present_ids parts).subset (List.mem_map_of_mem m)
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact distinct.1 this
    rcases List.mem_cons.mp h with same | rest
    · cases same
      cases contents with
      | none => exact absent
      | some c => simp [present]
    · have differs : id ≠ i := by
        rintro rfl
        exact distinct.1 (List.mem_map_of_mem (f := (·.1)) rest)
      cases c with
      | none => exact ih distinct.2 rest
      | some c => simpa [present, List.lookup_cons, beq_eq_false_iff_ne.mpr differs] using ih distinct.2 rest

/-- A part that is left out when it would have no entries. -/
def _root_.CoreLink.Block.part (c : Block (Array α)) (values : Array α) : Option ByteArray :=
  if values.isEmpty then none else some (c.put values)

def _root_.CoreLink.Block.find (c : Block (Array α)) (what : String) (part : Option ByteArray) : Result (Array α) :=
  match part with
  | none => .ok #[]
  | some b => label what (c.get b)

theorem _root_.CoreLink.Block.find_part (c : Block (Array α)) (values : Array α) (h : c.ok values) :
    c.find what (c.part values) = .ok values := by
  unfold Block.part Block.find
  split
  next e =>
    split at e
    next empty => simp [Array.isEmpty_iff.mp empty]
    next => cases e
  next e =>
    split at e
    · cases e
    · cases e; simp [c.exact _ h, label, Except.mapError]

/-- A part with one value. -/
def _root_.CoreLink.Block.maybe (c : Block α) (value : Option α) : Option ByteArray := value.map c.put

def _root_.CoreLink.Block.findMaybe (c : Block α) (what : String) (part : Option ByteArray) : Result (Option α) :=
  match part with
  | none => .ok none
  | some b => label what (some <$> c.get b)

theorem _root_.CoreLink.Block.find_maybe (c : Block α) (value : Option α) (h : value.all c.ok) :
    c.findMaybe what (c.maybe value) = .ok value := by
  cases value with
  | none => rfl
  | some v => simp [Block.maybe, Block.findMaybe, c.exact v (by simpa using h), label, Except.mapError,
      Functor.map, Except.map]

/-- Bytes whose parts have increasing positions in `order`. Each part
appears at most once, and an unknown one is an error. -/
def getParts (order : List UInt8) (parts : List Part) : Result Unit :=
  require ((parts.map (·.1)).isSublist order) s!"unknown, repeated or misplaced part among {parts.map (·.1)}"

theorem getParts_present (h : parts.map (·.1) = order) : getParts order (present parts) = .ok () := by
  have : ((present parts).map (·.1)).isSublist order := by
    rw [List.isSublist_iff_sublist, ← h]; exact present_ids parts
  simp [getParts, this, require]

end WasmLink.Tables
