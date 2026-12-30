import GcEdgeWord
import Straight

/-! The edge that a relocation gives: to its symbol if that is global, else to the section
that defines the symbol. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open GcEdgeWord
namespace SymbolEdge
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The section that a symbol table entry names, from its st_shndx and its row in SHT_SYMTAB_SHNDX. -/
def home (row : Option Nat) (field : Nat) : Option Nat :=
  if field = 0xffff then row else if field = 0 ∨ 0xff00 ≤ field then none else some field

/-- The section that defines a symbol. -/
def homeOf (obj : bald_input_types.ObjectFile) (i : Nat) : Option Nat :=
  obj.symbols.val[i]?.bind fun s => home (obj.shndx_ext.val[i]?.map (·.val)) s.st_shndx.val

/-- The word of the edge. A symbol has the highest bit set. -/
def target (obj : bald_input_types.ObjectFile) (i : Nat) : Option Nat :=
  if obj.symbols.val.length ≤ i then none else if obj.first_global.val ≤ i then some (2^31 + i) else homeOf obj i

theorem read {α} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec s i h)
  rw [run,is]

theorem home_exact (obj : bald_input_types.ObjectFile) (i : Std.Usize) (h : i.val < obj.symbols.val.length)
    (row : obj.symbols.val[i.val].st_shndx.val = 0xffff → i.val < obj.shndx_ext.val.length) :
    ∃ s : Option Std.U32, bald_input_types.ObjectFile.sym_real_section obj i = ok s ∧ s.map (·.val) = homeOf obj i.val := by
  unfold homeOf home bald_input_types.ObjectFile.sym_real_section
  rw [read _ _ h,List.getElem?_eq_getElem h]
  simp only [bind_ok,Option.bind_some,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,
    bald_input_types.SectionId.from_u32,lift]
  generalize obj.symbols.val[i.val].st_shndx = raw at row ⊢
  have none_ : (raw != 0#u16) = decide (raw.val ≠ 0) := by
    by_cases h : raw.val = 0
    · simp [show raw = 0#u16 from UScalar.eq_of_val_eq (by simpa using h)]
    · have : raw ≠ 0#u16 := fun e => h (by simp [e])
      simp [this,h]
  have escape : raw = 65535#u16 ↔ raw.val = 0xffff := ⟨fun e => by simp [e],fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
  have low : raw < 65280#u16 ↔ raw.val < 0xff00 := by simp [UScalar.lt_equiv]
  by_cases far : raw.val = 0xffff
  · have inside := row far
    refine ⟨some obj.shndx_ext.val[i.val],?_,by simp [far,inside]⟩
    simp only [none_,escape,low,far,read _ _ inside,bind_ok]
    simp
  · by_cases plain : raw.val = 0 ∨ 0xff00 ≤ raw.val
    · refine ⟨none,?_,by simp [far,plain]⟩
      rcases plain with zero | high
      · simp [none_,escape,zero]
      · simp [none_,escape,low,far,show ¬raw.val < 0xff00 by omega]
    · refine ⟨some (UScalar.cast .U32 raw),?_,?_⟩
      · simp [none_,low,show raw.val ≠ 0 by omega,show raw.val < 0xff00 by omega]
      · simp only [far,plain,ite_false,Option.map_some]
        congr 1

theorem edge_exact (obj : bald_input_types.ObjectFile) (symbol : Std.U32) (few : obj.symbols.val.length ≤ 2^31)
    (row : ∀ s, obj.symbols.val[symbol.val]? = some s → s.st_shndx.val = 0xffff → symbol.val < obj.shndx_ext.val.length)
    (sections : ∀ n ∈ homeOf obj symbol.val, n < 2^31) :
    ∃ e : Option bald_gc_edges.GcEdge, bald_gc_section_scan.symbol_edge obj symbol = ok e ∧
      e.map Edge.raw = target obj symbol.val := by
  have wide : (UScalar.cast .Usize symbol : Std.Usize).val = symbol.val := by simp
  have length : (Slice.len obj.symbols).val = obj.symbols.val.length := by simp
  unfold bald_gc_section_scan.symbol_edge target
  simp only [lift,bind_ok,ge_iff_le,UScalar.le_equiv,wide,length]
  by_cases out : obj.symbols.val.length ≤ symbol.val
  · exact ⟨none,by simp only [out,ite_true],by simp only [out,ite_true,Option.map_none]⟩
  simp only [out,ite_false]
  have inside : symbol.val < obj.symbols.val.length := by omega
  by_cases global : obj.first_global.val ≤ symbol.val
  · obtain ⟨e,made,is⟩ := Edge.global_made symbol (by omega)
    have made : bald_gc_edges.GcEdge.global_symbol symbol = ok e := by
      simpa only [bald_gc_edges.GcEdge.global_symbol,bald_gc_edges.GcEdge.global_dense,bald_input_types.SymbolId.get,bind_ok] using made
    exact ⟨some e,by simp only [global,ite_true,bald_input_types.SymbolId.from_u32,bind_ok,made],
      by simp only [global,ite_true,Option.map_some,is]⟩
  simp only [global,ite_false]
  obtain ⟨s,found,is⟩ := home_exact obj (UScalar.cast .Usize symbol) (by rw [wide]; exact inside)
    (by simp only [wide]; exact row _ (List.getElem?_eq_getElem inside))
  rw [wide] at is
  rw [found,bind_ok]
  cases s with
  | none => exact ⟨none,rfl,is⟩
  | some n =>
    refine ⟨some n,?_,is⟩
    have made := Edge.local_made n (sections _ (is ▸ rfl))
    simp only [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleSectionIdGcEdge.call_once,made]
    exact Straight.pass rfl _
/-- The section that holds a global symbol: the one that its definition names, in the file of the definition. -/
theorem definition_exact (files : Slice bald_input_types.ObjectFile) (d : bald_resolve_types.Definition)
    (known : ∀ r, d = .Section r → ∃ obj s, files.val[r.file.val]? = some obj ∧ obj.symbols.val[r.sym.val]? = some s ∧
      (s.st_shndx.val = 0xffff → r.sym.val < obj.shndx_ext.val.length)) :
    ∃ o, bald_gc_state.definition_section files d = ok o ∧ o.map (fun s => (s.file.val,s.section.val)) = match d with
      | .Section r => files.val[r.file.val]?.bind fun obj => (homeOf obj r.sym.val).map (r.file.val,·)
      | _ => none := by
  cases d
  case Section r =>
    obtain ⟨obj,s,file,symbol,row⟩ := known r rfl
    have wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
    obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp file
    obtain ⟨there,at_⟩ := List.getElem?_eq_some_iff.mp symbol
    have load : Slice.index_usize files (UScalar.cast .Usize r.file) = ok obj := by
      rw [read _ _ (by rw [wide]; exact inside)]
      simp only [wide,is]
    obtain ⟨o,run,same⟩ := home_exact obj (UScalar.cast .Usize r.sym) (by rw [wide]; exact there)
      (by simp only [wide,at_]; exact row)
    rw [wide] at same
    simp only [bald_gc_state.definition_section,bald_input_types.FileId.index,bald_input_types.SymbolId.index,bind_ok,load,run,
      file,Option.bind_some,← same]
    cases o with
    | none => exact ⟨none,rfl,rfl⟩
    | some n => exact ⟨some ⟨r.file,n⟩,by simp only [bald_input_types.InputSectionId.new,bind_ok],rfl⟩
  all_goals exact ⟨none,rfl,rfl⟩

#print axioms definition_exact
#print axioms home_exact
#print axioms edge_exact
end SymbolEdge
