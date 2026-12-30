import AssembledTablesExample
import MetadataTargets
import NamedRoots
import UndefinedFunctions
import OwnedSections
import MarkerUses

/-! The global of the two files of `AssembledTablesExample`, which section 1 of file 0 defines. Here are the functions that look for roots and references by it. -/
open Aeneas Aeneas.Std Result bald_gc_mark RunForward
open bald_input_types (InputSectionId ObjectFile)
open bald_gc_pre
open AssembledTablesExample
namespace RootExamples

def global : bald_resolve_types.Global := ⟨(),0#u32,.Section ⟨0#u32,3#u32⟩,0#u8,0#u8,0#u8,0#u8,.None,false,false,(0#u8 : Std.U8)⟩
theorem files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]

theorem defined : ∀ r, global.def = .Section r → ∃ obj s, files.val[r.file.val]? = some obj ∧ obj.symbols.val[r.sym.val]? = some s ∧
    (s.st_shndx.val = 0xffff → r.sym.val < obj.shndx_ext.val.length) := by
  rintro r ⟨⟩
  exact ⟨object 17#u8,symbol 1#u16,by rw [files_]; rfl,by rw [symbols_are]; rfl,fun h => by simp [symbol] at h⟩

/-- An exported global keeps its section. -/
theorem exports : ∃ s, bald_gc_state.exported_section files global = ok (some s) ∧ (s.file.val,s.section.val) = (0,1) := by
  obtain ⟨o,run,is⟩ := ExportedSection.exported_exact files global defined
  have here : ExportedSection.sectionOf files.val global.def = some (0,1) := by
    simp [ExportedSection.sectionOf,global,files_,SymbolEdge.homeOf,symbols_are,symbol,SymbolEdge.home]
  rw [ite_eq_left (.inl rfl),here,Option.filter_some,ite_eq_left (by simp [ExportedSection.There,files_,object])] at is
  obtain ⟨s,rfl,same⟩ := Option.map_eq_some_iff.mp is
  exact ⟨s,run,same⟩

/-! ### Kept metadata -/

def names : bald_gc_state.Names := ⟨.from [global] (by simp; scalar_tac),.from [0#u32] (by simp; scalar_tac)⟩
def rows : bald_reloc_records.Relocations := .Full (.from [⟨0#u64,12884901889#u64,0#i64⟩] (by simp; scalar_tac))
def none_dropped : Slice (Option (alloc.vec.Vec Bool)) := .from [none,none] (by simp; scalar_tac)

/-- Metadata in file 1 that names the global keeps its section in file 0. -/
theorem kept_by_metadata : ∃ w, bald_gc_state.metadata_targets files names (1#usize,object 81#u8) rows none_dropped (.new _) = ok w ∧
    ∃ s ∈ w.val, MetadataTargets.spot s = (0,1) := by
  have run : ∃ w, bald_gc_state.metadata_targets files names (1#usize,object 81#u8) rows none_dropped (.new _) = ok w := by
    refine ⟨?_,?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [files,object,names,global,rows,none_dropped,symbol,header,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX]
      rfl
  obtain ⟨w,run⟩ := run
  refine ⟨w,run,?_⟩
  have reads : ScanSection.Reads rows [⟨0#u64,12884901889#u64,0#i64⟩] := by
    show List.Forall₂ _ _ _
    simp [Slice.from_val]
    rfl
  have := (MetadataTargets.metadata_exact (names := names) (by decide) ⟨sound _,by simp [names]; exact fun r h => by simpa using defined r h⟩ reads none_dropped (.new _) w run (0,1)).mpr
  refine this (.inr ⟨⟨_,List.mem_singleton.mpr rfl,?_⟩,?_⟩)
  · have : ScanRows.symbolOf ⟨0#u64,12884901889#u64,0#i64⟩ = 3 := rfl
    rw [this]
    simp [MetadataTargets.leads,ExportedSection.sectionOf,global,names,object,files,SymbolEdge.homeOf,symbol,SymbolEdge.home]
  · rintro ⟨mask,there,_⟩
    simp [none_dropped] at there

/-! ### Names and records -/

/-- The word `a` names a section, and `b` is a marker that selects one. -/
def words : bald_gc_unwind.roots.Named Unit :=
  ⟨fun _ w => ok (if w.val = [97#u8] then some ⟨0#u32,1#u32⟩ else none),fun _ w => ok (if w.val = [98#u8] then .from [⟨1#u32,1#u32⟩] (by simp; scalar_tac) else .new _)⟩
theorem named : ∃ w, bald_gc_unwind.roots.named_roots words (.from [.from [97#u8] (by simp; scalar_tac),.from [98#u8] (by simp; scalar_tac)] (by simp; scalar_tac)) () (.new _) = ok w ∧
    w.val = [⟨0#u32,1#u32⟩,⟨1#u32,1#u32⟩] := by
  have run : ∃ w, bald_gc_unwind.roots.named_roots words (.from [.from [97#u8] (by simp; scalar_tac),.from [98#u8] (by simp; scalar_tac)] (by simp; scalar_tac)) () (.new _) = ok w := by
    refine ⟨?_,?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [words]
      rfl
  obtain ⟨w,run⟩ := run
  refine ⟨w,run,(NamedRoots.names_exact (defined := fun n => if n = [97#u8] then some ⟨0#u32,1#u32⟩ else none) (selected := fun n => if n = [98#u8] then [⟨1#u32,1#u32⟩] else [])
    ⟨fun _ _ h => (ok_injective h).symm,fun word _ h => by rw [← ok_injective h]; split <;> simp⟩ _ _ w run).trans ?_⟩
  simp [NamedRoots.rootsOf]

/-- The function of a record that another file has to define: the global of file 1, if it is undefined there. -/
def outside : ObjectFile := { object 81#u8 with symbols := .from [symbol 0#u16,symbol 1#u16,symbol 65535#u16,symbol 0#u16] (by simp; scalar_tac) }
def leads : core.ops.function.Fn Unit bald_input_types.SymbolId (Option InputSectionId) :=
  let call (_ : Unit) (s : bald_input_types.SymbolId) : Result (Option InputSectionId) := ok (if UScalar.val (ty := .U32) s = 3 then some ⟨0#u32,1#u32⟩ else none)
  ⟨⟨⟨call⟩,fun _ s => do let r ← call () s; ok (r,())⟩,call⟩
theorem casts : ArmedRecords.Casts (σ := Unit) := fun ws ids run => by
  have run : ok ws = ok ids := run
  rw [← ok_injective run]
theorem found : ∃ w, bald_gc_unwind.roots.undefined_functions leads outside ⟨.from [3#u32,1#u32,1#u32] (by simp; scalar_tac)⟩ () = ok w ∧ w.val = [⟨0#u32,1#u32⟩] := by
  have run : ∃ w, bald_gc_unwind.roots.undefined_functions leads outside ⟨.from [3#u32,1#u32,1#u32] (by simp; scalar_tac)⟩ () = ok w := by
    refine ⟨?_,?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [leads,outside,object,symbol,header,bald_elf_abi.SHN_UNDEF,bald_elf_types.SHN_UNDEF]
      rfl
  obtain ⟨w,run⟩ := run
  refine ⟨w,run,(UndefinedFunctions.undefined_exact casts leads () (fun s => if s.val = 3 then some ⟨0#u32,1#u32⟩ else none) (fun _ _ h => (ok_injective h).symm) outside _ w run).trans ?_⟩
  have : UndefinedFunctions.Outside outside 3 := ⟨by simp [outside,object],symbol 0#u16,by simp [outside],by simp [symbol]⟩
  simp [ArmedRecords.parse,UndefinedFunctions.kept,this]

/-! ### Sections that describe others -/

def describing : ObjectFile := { object 81#u8 with
  sections := .from [header,header,{header with sh_flags := 130#u64, sh_link := 1#u32}] (by simp; scalar_tac)
  may_have_link_order := true, link_order_sections := .from [2#u32] (by simp; scalar_tac) }
/-- Section 1 keeps section 2, which describes it. -/
theorem described : ∃ g, bald_gc_unwind.link_order_group 1#usize describing = ok (some g) ∧ OwnedSections.pairs g = [(⟨1#u32,1#u32⟩,⟨1#u32,2#u32⟩)] := by
  obtain ⟨r,run,_,is⟩ := OwnedSections.group_exact 1#usize describing (by decide) (by simp [describing]) (by simp [describing]) (by simp [describing])
  rw [ite_eq_right (by simp [describing])] at is
  have : OwnedSections.owned ⟨BitVec.ofNat 32 (1#usize : Std.Usize).val⟩ describing.sections.val
      (if describing.e_machine.val ≠ 40 ∧ describing.link_order_sections.val ≠ [] then describing.link_order_sections.val.map (·.val) else List.range describing.sections.val.length) =
      [(⟨1#u32,1#u32⟩,⟨1#u32,2#u32⟩)] := by
    simp [describing,object,OwnedSections.owned,OwnedSections.owner,header]
    exact ⟨rfl,rfl⟩
  rw [this] at is
  cases r with
  | none => simp at is
  | some g => exact ⟨g,run,by simpa using is⟩

/-! ### Markers -/

/-- Global 0 is marker 5. -/
def markers : markers.Markers := ⟨.from [(0#u32,5#u32)] (by simp; scalar_tac),1#u64⟩
theorem good : MarkerRefs.Good markers := ⟨by simp [MarkerRefs.rowsOf,markers],by
  intro r mem
  obtain rfl : r = (0,5) := by simpa [MarkerRefs.rowsOf,markers] using mem
  decide⟩
theorem marker_of {s : Nat} : MarkerRefs.markOf markers 3 [0#u32] s = if s = 3 then some 5 else none := by
  unfold MarkerRefs.markOf
  by_cases h : s = 3
  · subst h; simp [MarkerRefs.lookup,MarkerRefs.rowsOf,markers]
  · rw [ite_eq_right h]
    split
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
    · rfl
set_option maxRecDepth 10000 in
theorem third : core.num.U64.trailing_zeros 8#u64 = 3#u32 := by decide
theorem zeroth : (0#u32 % 64#u32 : Result Std.U32) = ok 0#u32 := rfl
theorem lowest : (1#u64 <<< 0#u32 : Result Std.U64) = ok 1#u64 := rfl
/-- Without overflow checks, the search multiplies and adds so. -/
theorem first_word : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 0#usize 64#usize) (num .Usize 3 (below_two (by decide))) = 3#usize := by
  have zero : Std.Usize.wrapping_mul 0#usize 64#usize = num .Usize 0 (below_two (by decide)) := UScalar.eq_of_val_eq (by simp)
  rw [zero,RunForward.wrapping_add (by decide)]
theorem third_row : TargetBits.row 0 8#u64 = [3] := by
  have : TargetBits.rows 0 [8#u64] = [3] := (TargetBits.bits_exact _).trans (by decide)
  simpa [TargetBits.rows] using this
/-- The file refers to symbol 3, the first global, which has slot 0. -/
theorem marks : ∃ found, markers.marked_ranks markers (.from [8#u64] (by simp; scalar_tac)) (.from [0#u32,1#u32] (by simp; scalar_tac)) 3#usize (.from [0#u32] (by simp; scalar_tac)) 0#usize 1#usize = ok found ∧
    found.val.map (fun r => (r.1.val,r.2.val)) = [(0,5)] := by
  have run : ∃ found, markers.marked_ranks markers (.from [8#u64] (by simp; scalar_tac)) (.from [0#u32,1#u32] (by simp; scalar_tac)) 3#usize (.from [0#u32] (by simp; scalar_tac)) 0#usize 1#usize = ok found := by
    refine ⟨?_,?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [markers,third,zeroth,lowest,first_word,PreparedFileExample.divide]
      rfl
  obtain ⟨found,run⟩ := run
  have ranked : DenseRank.Ranked [8#u64] [0#u32,1#u32] := by
    refine ⟨rfl,fun w n h => ?_⟩
    rcases w with _ | _ | w
    · cases h; decide
    · cases h; decide
    · simp at h
  refine ⟨found,run,(MarkerRefs.marked_exact markers good _ _ (by simpa using ranked) (by simp) _ _ _ _ (by simp) run).trans ?_⟩
  simp [marker_of]
  rw [third_row]
  decide

/-- The same if the bitmap is searched in one part, and slot 0 is that of symbol 3. -/
theorem parted : MarkerUses.slotsOf [8#u64] (MarkerRefs.markOf markers 3 [0#u32]) = [(0,5)] := by
  rw [← MarkerUses.parts_exact markers [8#u64] 3 [0#u32] [(0,1)] rfl]
  simp [marker_of]
  rw [third_row]
  decide

#print axioms marks
#print axioms parted
#print axioms exports
#print axioms kept_by_metadata
#print axioms named
#print axioms found
#print axioms described
end RootExamples
