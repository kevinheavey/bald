import DriverStaticRowsDynamic

/-! Totality on the numbering and absent PLT links returned above.
This includes section types outside an ordinary static image. -/
namespace DriverStaticRows
open Aeneas Aeneas.Std Result bald_output_section_headers SectionNames
open bald_output_section_links (SectionNumbering)
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

private theorem compareBytes (s : Slice Std.U8) {n} (a : Std.Array Std.U8 n) :
    ∃ b, core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok b := by
  unfold core.array.equality.SliceArray.eq
  split
  · generalize s.val.zip a.val = pairs
    induction pairs with
    | nil => exact ⟨_,rfl⟩
    | cons p ps ih =>
      obtain ⟨b,run⟩ := ih
      rcases p with ⟨x,y⟩
      simp [run]
      split <;> try simp
      exact .inl rfl
  · exact ⟨_,rfl⟩

variable {l : TailLayout} {d : DynamicLinks}

private theorem strings (ord : Ordered l) (count : d.numbering.output_count = Slice.len l.order)
    (s : Section) :
    ∃ r, (do
      let i ← core.slice.Slice.iter l.order
      let (hit,_) ← core.slice.iter.IteratorSliceIter.position
        Raw.relations.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool i l.outsecs
      core.option.Option.map_or
        Raw.relations.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeTupleU32U32U64
        hit (0#u32,0#u32,s.entsize) d.numbering) = ok r := by
  obtain ⟨⟨hit,it⟩,run,bound⟩ := position
    Raw.relations.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool
    l.order l.outsecs (by
      intro id mem
      obtain ⟨x,read⟩ := index ord mem
      obtain ⟨b,test⟩ := compareBytes x.«name»
        (Array.make 8#usize [46#u8,115#u8,116#u8,97#u8,98#u8,115#u8,116#u8,114#u8])
      simp only [Raw.relations.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool,
        Raw.relations.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool.call_mut,
        read,alloc.boxed.AsRefBox.as_ref,bind_ok,test]
      split <;> exact ⟨_,rfl⟩)
  simp only [core.slice.Slice.iter,run,bind_ok,uncurry_apply_pair]
  cases hit with
  | none => exact ⟨_,rfl⟩
  | some i =>
    obtain ⟨v,got⟩ := output ord count (bound i rfl)
    exact ⟨(v,0#u32,12#u64),by simp [core.option.Option.map_or,
      Raw.relations.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeTupleU32U32U64,
      Raw.relations.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeTupleU32U32U64.call_once,got]⟩

private theorem mismatch {n : Std.Usize} (a : Std.Array Std.U8 n) {s : Slice Std.U8}
    : ∃ i, Slice.len s = n → core.intrinsics.slice_prefix_mismatch s a.to_slice n = ok i := by
  by_cases len : Slice.len s = n
  · have la := a.property
    obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec s a.to_slice n
      (by simp [← len]) (by simp [Slice.length,Array.to_slice,la]))
    exact ⟨i,fun _ => run⟩
  · exact ⟨0#i32,fun h => absurd h len⟩

theorem relations (ord : Ordered l) (arch : l.arch = .X86_64)
    (count : d.numbering.output_count = Slice.len l.order) (plt : d.plt_links = none)
    (k : Std.Usize) (s : Section) : ∃ r, Raw.relations l d k s = ok r := by
  obtain ⟨_,got⟩ := lookup ord count (Array.to_slice
    (Array.make 8#usize [46#u8,103#u8,111#u8,116#u8,46#u8,112#u8,108#u8,116#u8]))
  obtain ⟨_,fallback⟩ := lookup ord count (Array.to_slice
    (Array.make 4#usize [46#u8,112#u8,108#u8,116#u8]))
  obtain ⟨_,str⟩ := lookup ord count (Array.to_slice
    (Array.make 8#usize [46#u8,115#u8,116#u8,97#u8,98#u8,115#u8,116#u8,114#u8]))
  obtain ⟨_,stab⟩ := compareBytes s.«name»
    (Array.make 5#usize [46#u8,115#u8,116#u8,97#u8,98#u8])
  obtain ⟨_,search⟩ := strings ord count s
  have word : bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 := by simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
  obtain ⟨_,twice,_,_⟩ := Straight.times64 8#u64 2#u64 (by scalar_tac)
  have hash : Raw.bald_elf_types.Arch.sysv_hash_word .X86_64 = ok 4#u64 := by simp [Raw.bald_elf_types.Arch.sysv_hash_word]
  obtain ⟨_,entry,_⟩ := SectionRows.entry .X86_64
  obtain ⟨_,nine⟩ := mismatch (s := s.«name»)
    (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8])
  obtain ⟨_,eight⟩ := mismatch (s := s.«name»)
    (Array.make 8#usize [46#u8,114#u8,101#u8,108#u8,46#u8,112#u8,108#u8,116#u8])
  simp only [Raw.relations,arch,word,plt,alloc.boxed.AsRefBox.as_ref,lift,bind_ok,
    bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit,stab,got,fallback,str,entry,twice,hash,Raw.bald_output_section_bits.BackendMetadata.produced]
  split <;> try exact ⟨_,rfl⟩
  all_goals try (split <;> first | exact ⟨_,rfl⟩ | exact ⟨_,search⟩)
  all_goals
    repeat' first | exact ⟨_,rfl⟩ | simp (disch := assumption) only [bind_ok,Bool.false_eq_true,↓reduceIte,nine,eight] | split

#print axioms relations
end DriverStaticRows
