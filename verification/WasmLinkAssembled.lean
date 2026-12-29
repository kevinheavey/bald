import WasmLinkFrames

/-! A file put together section by section decodes to the module that the sections hold. Unlike what `encode` makes, sizes can be spelled in any
way, and the number of data segments can be there without need. -/
namespace WasmLink.Tables
open CoreLink

/-- The sections of a module in their order, with a data count if there is one. `code` and `data` have the contents of these two sections. -/
def standard (m : Module) (count : Option Nat) (code data : Option ByteArray) : List (UInt8 × Option ByteArray) := [
  (1, typeSection.part m.types),
  (2, importSection.part m.imports),
  (3, functionSection.part (m.functions.map (·.type))),
  (4, tableSection.part m.tables),
  (5, memorySection.part m.memories),
  (13, tagSection.part m.tags),
  (6, globalSection.part m.globals),
  (7, exportSection.part m.exports),
  (8, startSection.maybe m.start),
  (9, elementSection.part m.elements),
  (12, countSection.maybe count),
  (10, code),
  (11, data)]

/-- What has to fit for that, and what the other two sections read as. -/
structure Fits (m : Module) (count : Option Nat) (code data : Option ByteArray) : Prop where
  types : typeSection.ok m.types = true
  imports : importSection.ok m.imports = true
  signatures : functionSection.ok (m.functions.map (·.type)) = true
  tables : tableSection.ok m.tables = true
  memories : memorySection.ok m.memories = true
  tags : tagSection.ok m.tags = true
  globals : globalSection.ok m.globals = true
  exports : exportSection.ok m.exports = true
  start : m.start.all startSection.ok = true
  elements : elementSection.ok m.elements = true
  counted : count.all countSection.ok = true
  count : count.all (· == m.data.size) = true
  bodies : codeSection.find "code section" code = .ok (m.functions.map (·.body))
  data : dataSection.find "data section" data = .ok m.data
  customs : ∀ c ∈ m.customs.toList, customSection.ok c = true

theorem holds_standard {m : Module} {count : Option Nat} {code data : Option ByteArray} (fits : Fits m count code data) : Holds (present (standard m count code data)) m.customs m := by
  have ids : (standard m count code data).map (·.1) = order := rfl
  have size : (standard m count code data).length = 13 := rfl
  have found (i : Nat) (k : i < 13) := present_lookup (standard m count code data) (by rw [ids]; decide) (List.getElem_mem (size ▸ k))
  obtain ⟨h1, h2, h3, h4, h5, h13, h6, h7, h8, h9, h12, same, h10, h11, -⟩ := fits
  constructor
  · exact List.isSublist_iff_sublist.mpr (ids ▸ present_ids _)
  · rw [show (present (standard m count code data)).lookup 1 = _ from found 0 (by decide)]; exact Block.find_part _ _ h1
  · rw [show (present (standard m count code data)).lookup 2 = _ from found 1 (by decide)]; exact Block.find_part _ _ h2
  · rw [show (present (standard m count code data)).lookup 3 = _ from found 2 (by decide)]; exact Block.find_part _ _ h3
  · rw [show (present (standard m count code data)).lookup 4 = _ from found 3 (by decide)]; exact Block.find_part _ _ h4
  · rw [show (present (standard m count code data)).lookup 5 = _ from found 4 (by decide)]; exact Block.find_part _ _ h5
  · rw [show (present (standard m count code data)).lookup 13 = _ from found 5 (by decide)]; exact Block.find_part _ _ h13
  · rw [show (present (standard m count code data)).lookup 6 = _ from found 6 (by decide)]; exact Block.find_part _ _ h6
  · rw [show (present (standard m count code data)).lookup 7 = _ from found 7 (by decide)]; exact Block.find_part _ _ h7
  · rw [show (present (standard m count code data)).lookup 8 = _ from found 8 (by decide)]; exact Block.find_maybe _ _ h8
  · rw [show (present (standard m count code data)).lookup 9 = _ from found 9 (by decide)]; exact Block.find_part _ _ h9
  · refine ⟨count, ?_, same⟩
    rw [show (present (standard m count code data)).lookup 12 = _ from found 10 (by decide)]; exact Block.find_maybe _ _ h12
  · rw [show (present (standard m count code data)).lookup 10 = _ from found 11 (by decide)]; exact h10
  · rw [show (present (standard m count code data)).lookup 11 = _ from found 12 (by decide)]; exact h11
  · rfl

/-- **A file with these sections, and custom ones before and after them, decodes to the module.** -/
theorem decode_assembled {m : Module} {count : Option Nat} {code data : Option ByteArray} {fs : List Frame} {first last : List Custom} (fits : Fits m count code data)
    (good : ∀ f ∈ fs, f.Good) (customs : m.customs.toList = first ++ last)
    (parts : fs.map Frame.part = customParts first ++ (present (standard m count code data) ++ customParts last)) : decode (file fs) = .ok m := by
  have kept := present_kept (standard m count code data) (by show 0 ∉ order; decide)
  refine decode_file good (customs := m.customs.toList) ?_ ?_
  · rw [parts, List.filter_append, List.filter_append, customs_kept, customs_kept, kept.2, List.nil_append]
    rw [show customParts first ++ customParts last = customParts m.customs.toList by simp [customs, customParts]]
    exact customs_exact _ fits.customs
  · rw [parts, List.filter_append, List.filter_append, customs_dropped, customs_dropped, kept.1, List.nil_append, List.append_nil]
    exact holds_standard fits

/-- Bytes that are the start of a file with these sections. -/
def Laid (b : ByteArray) (parts : List Part) : Prop := ∃ fs : List Frame, (∀ f ∈ fs, f.Good) ∧ b = file fs ∧ fs.map Frame.part = parts

theorem laid_header : Laid header [] := ⟨[], nofun, by simp [file], rfl⟩

theorem Laid.frame {b : ByteArray} {parts : List Part} (h : Laid b parts) {f : Frame} (good : f.Good) : Laid (b ++ f.bytes) (parts ++ [f.part]) := by
  obtain ⟨fs, all, rfl, rfl⟩ := h
  refine ⟨fs ++ [f], ?_, ?_, by simp⟩
  · simpa [or_imp, forall_and] using ⟨all, good⟩
  · have : putAll Frame.bytes (fs ++ [f]) = putAll Frame.bytes fs ++ f.bytes := by
      induction fs with
      | nil => simp [putAll]
      | cons g fs ih =>
        rw [List.cons_append, putAll_cons, putAll_cons, ih fun f m => all f (List.mem_cons_of_mem _ m), ByteArray.append_assoc]
    rw [file, file, this, ByteArray.append_assoc]

/-- A section that is left out if it would be empty. -/
theorem Laid.part {b : ByteArray} {parts : List Part} (h : Laid b parts) {α : Type} (c : Block (Array α)) (id : UInt8) (xs : Array α)
    (small : (c.put xs).size < 2^32) :
    Laid (b ++ if xs.isEmpty then .empty else (Frame.plain id (c.put xs)).bytes) (parts ++ present [(id, c.part xs)]) := by
  cases e : xs.isEmpty with
  | true => simpa [present, Block.part, e] using h
  | false => simpa [present, Block.part, e, Frame.part, Frame.plain] using h.frame (Frame.plain_good (id := id) small)

/-- A section with any contents, if there is one. -/
theorem Laid.given {b : ByteArray} {parts : List Part} (h : Laid b parts) (id : UInt8) (c : Option ByteArray) (small : ∀ x ∈ c, x.size < 2^32) :
    Laid (b ++ c.elim .empty fun x => (Frame.plain id x).bytes) (parts ++ present [(id, c)]) := by
  cases c with
  | none => simpa [present] using h
  | some x => simpa [present, Frame.part, Frame.plain] using h.frame (Frame.plain_good (id := id) (small x rfl))

/-- The groups of sections that Bald writes together. -/
theorem standard_groups (m : Module) (count : Option Nat) (code data : Option ByteArray) : present (standard m count code data) =
    present [(1, typeSection.part m.types), (2, importSection.part m.imports), (3, functionSection.part (m.functions.map (·.type))),
      (4, tableSection.part m.tables), (5, memorySection.part m.memories), (13, tagSection.part m.tags)] ++
    present [(6, globalSection.part m.globals), (7, exportSection.part m.exports), (8, startSection.maybe m.start), (9, elementSection.part m.elements)] ++
    present [(12, countSection.maybe count)] ++ present [(10, code)] ++ present [(11, data)] := by
  simp only [present, ← List.filterMap_append]
  rfl

/-- **A finished file decodes to the module.** -/
theorem Laid.decode {b : ByteArray} {m : Module} {count : Option Nat} {code data : Option ByteArray} {first last : List Custom} (fits : Fits m count code data)
    (customs : m.customs.toList = first ++ last) (h : Laid b (customParts first ++ (present (standard m count code data) ++ customParts last))) :
    decode b = .ok m := by
  obtain ⟨fs, good, rfl, parts⟩ := h
  exact decode_assembled fits good customs parts

#print axioms Laid.decode
#print axioms standard_groups
#print axioms decode_assembled
end WasmLink.Tables
