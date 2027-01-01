import TextNames

/-! `.text.b` comes before `.text.a` in its file, and behind it after the sort by name. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_ordering
namespace TextNamesExample
open TextNames (Id Entry)

def a : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,97#u8] (by simp; scalar_tac)
def b : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,98#u8] (by simp; scalar_tac)

inductive World : Type
instance : Foreign World := by constructor <;> exact Unit
/-- The names of the two headers. -/
instance : ForeignCalls World := ⟨fun _ h => ok (if h.sh_name = 0#u32 then b else a)⟩

def none_ {α : Type} : Slice α := Slice.from [] (by simp)

/-- It has `.text.b`, then `.text.a`. -/
def object : bald_input_types.ObjectFile where
  «name» := toStr ""
  cache_record := none
  data := none_
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ()
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := Slice.from [⟨0#u32,1#u32,6#u64,0#u64,0#u64,16#u64,0#u32,0#u32,4#u64,0#u64⟩,⟨8#u32,1#u32,6#u64,0#u64,0#u64,16#u64,0#u32,0#u32,4#u64,0#u64⟩] (by simp; scalar_tac)
  shstrtab := none_
  symbols := none_
  strtab := none_
  shndx_ext := none_
  first_global := 0#usize
  local_frames := none
  relas := ()
  lazy_relas := none_
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := none_
  comdat_order := none_
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := none_
  gsym_meta := none_
  sec_name_lens := none_
  sec_class := none_
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := none_
  version_codes := none_
  place_hints := none_
  decompressed := none

def files : Slice bald_input_types.ObjectFile := .from [object] (by simp; scalar_tac)
def first : Entry := (0#u64,⟨0#u32,0#u32⟩)
def second : Entry := (16#u64,⟨0#u32,1#u32⟩)

/-- The key of `.text.a` is smaller. -/
def rank (n : Slice Std.U8) : Std.U64 := if n = a then 1#u64 else 2#u64
def keys : core.ops.function.Fn Unit (Slice Std.U8) Std.U64 := ⟨⟨⟨fun _ n => ok (rank n)⟩,fun _ n => ok (rank n,())⟩,fun _ n => ok (rank n)⟩
def smaller (x y : Std.U64) : Ordering := compare x.val y.val

instance : Std.TransCmp smaller := inferInstanceAs (Std.TransCmp (compareOn fun x : Std.U64 => x.val))

theorem example_names : ∃ out, gnu_text.sort_by_name core.cmp.OrdU64 keys .alone files (alloc.vec.Vec.from [first,second] (by simp; scalar_tac)) () = ok out ∧ out.val = [second,first] := by
  have differ : b ≠ a := by decide
  have one : gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call core.cmp.OrdU64 keys (files,()) first = ok (2#u64,first) := by
    simp [gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call,first,bald_input_types.InputSectionId.impl.file,
      bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,bald_input_types.SectionId.index,Slice.index_usize,files,object,
      bald_input_types.ObjectFile.section_name,ForeignCalls.function0,keys,rank,differ]
  have two : gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call core.cmp.OrdU64 keys (files,()) second = ok (1#u64,second) := by
    simp [gnu_text.sort_by_name.closure.Insts.CoreOpsFunctionFnTupleShared3PairU64InputSectionIdTupleKU64InputSectionId.call,second,bald_input_types.InputSectionId.impl.file,
      bald_input_types.InputSectionId.impl.section,bald_input_types.FileId.index,bald_input_types.SectionId.index,Slice.index_usize,files,object,
      bald_input_types.ObjectFile.section_name,ForeignCalls.function0,keys,rank]
  obtain ⟨out,run⟩ := TextNames.names_end smaller (ord := core.cmp.OrdU64) (fun _ _ => rfl) (inst := keys) (par := .alone) (files := files) (key := ())
    (list := alloc.vec.Vec.from [first,second] (by simp; scalar_tac)) (g := fun x => if x.1 = 0#u64 then 2#u64 else 1#u64)
    (by simp only [alloc.vec.Vec.from_val,List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl | rfl); exacts [one,two])
  obtain ⟨same,keyed,is,own,order⟩ := TextNames.names_exact smaller (ord := core.cmp.OrdU64) (fun _ _ => rfl) run
  have key_one : TextNames.keyOf keys files () first.2 = ok 2#u64 := by
    simp [TextNames.keyOf,first,Slice.index_usize,files,object,bald_input_types.ObjectFile.section_name,ForeignCalls.function0,keys,rank,differ]
  have key_two : TextNames.keyOf keys files () second.2 = ok 1#u64 := by
    simp [TextNames.keyOf,second,Slice.index_usize,files,object,bald_input_types.ObjectFile.section_name,ForeignCalls.function0,keys,rank]
  refine ⟨out,run,?_⟩
  rw [alloc.vec.Vec.from_val] at same
  obtain ⟨x,y,e⟩ := List.length_eq_two.mp same.length_eq
  rw [e] at same is ⊢
  obtain ⟨⟨k,_⟩,⟨l,_⟩,rfl⟩ := List.length_eq_two.mp (show keyed.length = 2 by simpa using congrArg List.length is)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at is
  obtain ⟨rfl,rfl⟩ := is
  have mx := same.subset (List.mem_cons_self)
  have my := same.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have once := same.nodup_iff.mpr (show [first,second].Nodup by simp [first,second])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mx my
  rcases mx with rfl | rfl <;> rcases my with rfl | rfl
  · simp at once
  · -- Then the keys would fall.
    have k2 : ok 2#u64 = ok k := key_one.symm.trans (own (k,first) List.mem_cons_self)
    have l1 : ok 1#u64 = ok l := key_two.symm.trans (own (l,second) (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [ok.injEq] at k2 l1
    subst k2 l1
    have falls : smaller 2#u64 1#u64 = .gt := by decide
    exact absurd (by unfold TextNames.order; rw [falls]; rfl) ((List.pairwise_cons.mp order).1 _ List.mem_cons_self)
  · rfl
  · simp at once

#print axioms example_names
end TextNamesExample
