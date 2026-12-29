import WasmLinkAssembled
import WasmLinkStages

/-! Stage `Encoded`, from the sections that a linker writes one after another. -/
namespace WasmLink.Tables
open CoreLink

/-- The sections up to the tags. -/
def early (m : Module) : List Part :=
  present [(1, typeSection.part m.types), (2, importSection.part m.imports), (3, functionSection.part (m.functions.map (·.type))),
    (4, tableSection.part m.tables), (5, memorySection.part m.memories), (13, tagSection.part m.tags)]

/-- The sections from the globals to the elements. -/
def middle (m : Module) : List Part :=
  present [(6, globalSection.part m.globals), (7, exportSection.part m.exports), (8, startSection.maybe m.start), (9, elementSection.part m.elements)]

/-- **A file with these sections, one after another, is an encoding of the module.** `code` and `data` are the contents of the code and data
sections, `p` has where each body is in the first of them, and `first` and `last` are the custom sections before and after all others. -/
theorem encoded_whole {s : Settings} {l : Meaning.Link} {b : ByteArray} {m : Module} {p : Meaning.Positions} {count : Option Nat}
    {code data : Option ByteArray} {first last : List Custom} (fits : Fits m count code data) (customs : m.customs.toList = first ++ last)
    (h : Laid b (customParts first ++ early m ++ middle m ++ present [(12, countSection.maybe count)] ++ present [(10, code)] ++
      present [(11, data)] ++ customParts last))
    (imported : p.imported = (Meaning.importsOf m Meaning.isFunc).size) (parts : p.parts = Meaning.partStarts (l.joins s.strip))
    (bodies : m.functions.size = 0 ∨ ∃ c, code = some c ∧ p.bodies.size = m.functions.size ∧
      ∀ x ∈ p.bodies.toList.zip (m.functions.map (·.body)).toList, Stands c x.2 x.1) : Meaning.Encoded s l m p b := by
  have whole : Laid b (customParts first ++ (present (standard m count code data) ++ customParts last)) := by
    rw [standard_groups]
    simpa only [early, middle, List.append_assoc] using h
  refine ⟨whole.decode fits customs, ?_⟩
  obtain ⟨fs, good, rfl, same⟩ := whole
  refine located_file good (Laid.decode fits customs ⟨fs, good, rfl, same⟩) imported parts (bodies.imp id ?_)
  rintro ⟨c, rfl, size, all⟩
  have there : ((10 : UInt8), c) ∈ fs.map Frame.part := by
    rw [same, standard_groups]
    simp [present]
  obtain ⟨f, mem, is⟩ := List.mem_map.mp there
  simp only [Frame.part, Prod.mk.injEq] at is
  exact ⟨f, mem, is.1, size, is.2 ▸ all⟩

#print axioms encoded_whole
end WasmLink.Tables
