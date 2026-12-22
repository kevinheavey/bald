import LinkReferenceTables
import LinkReferenceInput

namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects

def ConstantRow (inputs : List ByteArray) (a : Absolute) : Prop :=
  ∃ (idx : Nat) (b : ByteArray) (f : FileInfo) (i : Nat), inputs[idx]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
    f.symbols[i]? = some a.symbol ∧ a.symbol.sect = inputAbs ∧ a.symbol.kind ≠ 4 ∧
    a.defn = fromSymbol idx i a.symbol

private theorem constant_rows {live} {inputs : List ByteArray} {units : List UnitFile}
    (mapped : (inputs.indexed.mapM (inputUnit live .reference)) = .ok units)
    (a : Absolute) : a ∈ units.flatMap UnitFile.absolute ↔ ConstantRow inputs a := by
  constructor
  · intro mem
    obtain ⟨u,um,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨idx,b⟩,orig,parsed⟩ := (read_map mapped _).mp um
    obtain ⟨f,_,file,_,_,eq,_⟩ := input_facts parsed
    rw [eq] at m
    obtain ⟨⟨i,sym⟩,atRow,test⟩ := List.mem_filterMap.mp m
    dsimp only at test
    split at test <;> try contradiction
    rename_i h
    cases test
    refine ⟨idx,b,f,i,List.mk_mem_indexed_iff_getElem?.mp orig,file,?_,?_⟩
    · simpa using List.mk_mem_indexed_iff_getElem?.mp atRow
    · simpa using h
  · rintro ⟨idx,b,f,i,slot,file,row,abs,kind,eq⟩
    obtain ⟨u,um,parsed⟩ := read_all mapped (idx,b) (List.mk_mem_indexed_iff_getElem?.mpr slot)
    obtain ⟨f',_,file',_,_,recovered,_⟩ := input_facts parsed
    rw [file] at file'
    cases file'
    refine List.mem_flatMap.mpr ⟨u,um,?_⟩
    rw [recovered]
    refine List.mem_filterMap.mpr ⟨(i,a.symbol),List.mk_mem_indexed_iff_getElem?.mpr ?_,?_⟩
    · simpa using row
    · simp [abs,kind,← eq]

theorem parse_constants {reg arc gc opt j}
    (ok : parseWith reg arc gc opt .reference = .ok j) (a : Absolute) :
    a ∈ j.absolute ↔ ConstantRow (reg ++ arc) a ∧ lookup j.source.input a.defn.key = some a.defn := by
  obtain ⟨parts,read⟩ := (parsed_plan ok).inputs
  obtain ⟨units,loaded,more⟩ := bind_read read
  obtain ⟨_,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  rw [← assembled.2.2,← assembled.1,List.mem_filter,constant_rows mapped,decide_eq_true_eq]

end LinkObjects
