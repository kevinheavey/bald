import DriverEarlyClassifyImpl

/-! Concrete inhabitants of the translated types. Only section headers
are observable. The rest of each file can be arbitrary. -/
open Aeneas Aeneas.Std Result bald_elf_finish_resolution
open bald_layout_bin_classify bald_input_types
namespace LinkReference.Equivalence.DriverEarlyClassify.Controls

scoped instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,
  Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

scoped instance : Calls Unit where
  function0 _ _ _ := ok (.Err ())
  function1 _ _ _ _ := ok (.Err ())

private def empty {α : Type} : Slice α := .from [] (by simp)

private def obj (hs : Slice bald_elf_abi.Shdr) : ObjectFile where
  «name» := toStr "a.o"
  cache_record := none
  data := empty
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
  sections := hs
  shstrtab := empty
  symbols := empty
  strtab := empty
  shndx_ext := empty
  first_global := 0#usize
  local_frames := none
  relas := ()
  lazy_relas := empty
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := empty
  comdat_order := empty
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := empty
  gsym_meta := empty
  sec_name_lens := empty
  sec_class := empty
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := empty
  version_codes := empty
  place_hints := empty
  decompressed := none

private def header : bald_elf_abi.Shdr :=
  ⟨0#u32,1#u32,18#u64,0#u64,0#u64,4#u64,0#u32,0#u32,4#u64,4#u64⟩

/-- In particular a direct pair's table lengths have a representative
among translated inputs, independent of the unobserved fields. -/
theorem realize (sizes : List Nat) (few : sizes.length ≤ 64) (small : sizes.sum < 8192) :
    ∃ files : Slice ObjectFile, files.val.map (fun f => f.sections.val.length) = sizes := by
  have build : ∀ ns : List Nat, ns.sum < 8192 →
      ∃ fs : List ObjectFile, fs.map (fun f => f.sections.val.length) = ns := by
    intro ns
    induction ns with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons n ns ih =>
      simp only [List.sum_cons]
      intro h
      obtain ⟨fs,e⟩ := ih (by omega)
      have room : (List.replicate n header).length ≤ Std.Usize.max := by
        rw [List.length_replicate]
        have : 8192 ≤ Std.Usize.max := by scalar_tac
        omega
      exact ⟨obj (.from _ room) :: fs,by simp [obj,e]⟩
  obtain ⟨fs,e⟩ := build sizes small
  have room : fs.length ≤ Std.Usize.max := by
    have := congrArg List.length e
    rw [List.length_map] at this
    rw [this]
    scalar_tac
  exact ⟨.from fs room,by simpa only [Slice.from_val] using e⟩

-- Split the boundary across files so a per-file threshold would be wrong.
private def pair (n : Nat) (h : n ≤ 8191) : Slice ObjectFile :=
  .from [obj (.from [header] (by simp; scalar_tac)),
    obj (.from (List.replicate n header) (by simp; scalar_tac))] (by simp; scalar_tac)

private theorem run (n : Nat) (h : n ≤ 8191) (f : Bool) :
    classify_all .alone () (pair n h) empty .Keep (none,none) () f = ok (.Ok none) ↔
      f = false ∧ n < 8191 := by
  have size : count ((pair n h).val.map headers) = 1 + n := by
    simp [count,pair,headers,obj]
  have fits : count ((pair n h).val.map headers) ≤ Std.Usize.max := by
    rw [size]
    scalar_tac
  rw [classify_exact _ _ _ _ _ _ _ _ fits,size]
  exact and_congr_right fun _ => by omega

theorem boundary :
    classify_all .alone () (pair 8190 (by decide)) empty .Keep (none,none) () false = ok (.Ok none) ∧
    classify_all .alone () (pair 8191 (by decide)) empty .Keep (none,none) () false ≠ ok (.Ok none) ∧
    classify_all .alone () (pair 1 (by decide)) empty .Keep (none,none) ()
      (force true ((pair 1 (by decide)).val.map headers)) ≠ ok (.Ok none) := by
  refine ⟨(run _ _ _).mpr ⟨rfl,by decide⟩,fun e => ?_,fun e => ?_⟩
  · exact (Nat.lt_irrefl 8191) ((run _ _ _).mp e).2
  · have bad : true = false := ((run _ _ _).mp e).1
    contradiction

#print axioms realize
#print axioms boundary

end LinkReference.Equivalence.DriverEarlyClassify.Controls
