import LinkBatchNames
import LinkSelectionRaw
import GlobalSlot.Funs

/-! Read the declarations of a selected file with their original
ELF type and binding. Keep duplicate rows in their physical order. -/
open Aeneas Aeneas.Std Result
open LinkResolve LinkObjects Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
open Interleaved
set_option maxHeartbeats 2400000

private def abi (s : Binding.Sym) : _root_.Slots.bald_elf_abi.Sym :=
  ⟨s.name,s.info,s.other,UScalar.cast .U16 s.shndx,s.value,s.size⟩

def readDefinition (b : ByteArray) (f : FileInfo) (file i : Nat) : Result (Option Defn) := do
  let raw ← Binding.rowAt b f i
  match raw with
  | none => fail .arrayOutOfBounds
  | some (s,nm) =>
    let kind ← _root_.Slots.bald_elf_abi.Sym.impl.sym_type (abi s)
    let binding ← bald_elf_replace_resolve.bald_elf_replace_elf.Symbol.impl.binding s
    match Binding.sectionIndex b f i s.shndx.val with
    | .error _ => fail .arrayOutOfBounds
    | .ok sectionId =>
      let sym : Objects.Symbol :=
        ⟨nm.val.map UScalar.val,sectionId,s.info.val,s.other.val,s.value.val,s.size.val⟩
      if defines f sym then
        ok (some {fromSymbol file i sym with kind := kind.val, binding := binding.val})
      else ok none

def fileDefinitions (b : ByteArray) (f : FileInfo) (file : Nat) : Result (List Defn) := do
  let rows ← f.symbols.toList.indexed.mapM fun row => readDefinition b f file row.1
  ok (rows.filterMap id)

variable {b : ByteArray} {f : FileInfo} {file : Nat} {o : Object}

theorem definition_row (real : Tables b f) (size : b.size ≤ Std.Usize.max)
    (file : Nat) {i : Nat} {sym : Objects.Symbol} (slot : f.symbols[i]? = some sym) :
    readDefinition b f file i =
      ok (if defines f sym then some (nativeDef file i sym) else none) := by
  obtain ⟨s,nm,read,h,idx⟩ := Binding.read_indexed_row size real slot
  have eq : (⟨nm.val.map UScalar.val,sym.sect,s.info.val,s.other.val,s.value.val,s.size.val⟩ :
      Objects.Symbol) = sym := by
    rw [h.spelling,h.info,h.other,h.value,h.size]
  have kind : (s.info &&& 15#u8).val = sym.kind := h.header.2.1
  have bound := h.header.1
  simp only [readDefinition,read.rowAt_ok,idx,bind_ok,Binding.binding,eq,bound,kind,
    _root_.Slots.bald_elf_abi.Sym.impl.sym_type,abi]
  split <;> rfl

private def originals (file : Nat) (f : FileInfo) (row : Nat × Objects.Symbol) :=
  if defines f row.2 then some (nativeDef file row.1 row.2) else none

theorem file_definitions (real : Tables b f) (size : b.size ≤ Std.Usize.max)
    (decl : Declarations file b f o) :
    ∃ ds, fileDefinitions b f file = ok ds ∧ ds.map canonical = o.defs := by
  have run (xs : List (Nat × Objects.Symbol)) (within : xs ⊆ f.symbols.toList.indexed) :
      xs.mapM (fun row => readDefinition b f file row.1) = ok (xs.map (originals file f)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨i,sym⟩ := x
      obtain ⟨hit,rest⟩ := List.cons_subset.mp within
      have atRow : f.symbols[i]? = some sym := by
        simpa using List.mk_mem_indexed_iff_getElem?.mp hit
      rw [List.mapM_cons,definition_row real size file atRow]
      simp only [bind_tc_ok,ih rest]
      rfl
  refine ⟨_,by rw [fileDefinitions,run _ (List.Subset.refl _),bind_ok],?_⟩
  rw [decl.definitions,declarationRows,List.map_filterMap,List.filterMap_map,List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨i,sym⟩ _
  cases h : defines f sym <;> simp [originals,declaration,h,canonical_symbol]

end LinkReference.Batch
