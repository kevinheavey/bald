import MergeSmallExamples
import MergeGroupedRows

/-! The section of MergeSmallExamples in a file, on the route for giant links. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup.Small
set_option linter.unusedSimpArgs false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_grouped bald_layout_merge_types

attribute [local instance] hashes

def shdr : bald_elf_abi.Shdr := ⟨0#u32,1#u32,50#u64,0#u64,0#u64,5#u64,0#u32,0#u32,4#u64,1#u64⟩

/-- A file whose only section has the strings -/
def object : bald_input_types.ObjectFile (σ := Unit) := {
  «name» := toStr "a", cache_record := none, data := data, e_machine := 62#u16, elf32 := false, big_endian := false, e_flags := 0#u32,
  origin := (), name_flags := (), section_features := (), common_storage := none, has_deplibs := false, attributes_section := none,
  sections := slice [shdr], shstrtab := slice [], symbols := slice [], strtab := slice [], shndx_ext := slice [], first_global := 0#usize,
  local_frames := none
  relas := (), lazy_relas := slice [], storage := (), alloc_rela_count := 0#usize, comdat_groups := slice [], comdat_order := slice [], comdat_offsets := Array.repeat 17#usize 0#u32,
  comdat_bytes := slice [], gsym_meta := slice [], sec_name_lens := slice [], sec_class := slice [], copied_bytes := 0#u64, section_sizes := (), merge_bytes := 0#u64, versioned_globals := false,
  symbol_features := (), has_merge_symbol := false, may_have_link_order := false, unknown_alloc_type := false, nonalloc_relocations := false, link_order_sections := slice [], version_codes := slice [],
  place_hints := slice [], decompressed := none }
def files : Slice (bald_input_types.ObjectFile (σ := Unit)) := slice [object]
def taken : Slice bald_input_types.InputSectionId := slice [⟨0#u32,0#u32⟩]

theorem bytes_read : object.section_bytes 0#usize = ok (.Ok data) := by
  obtain ⟨five,run,wraps,is⟩ := Straight.plusSize 0#usize 5#usize (by scalar_tac)
  obtain rfl : five = 5#usize := UScalar.eq_of_val_eq is
  have ran : bald_input_types.stored data shdr = ok data := by
    unfold bald_input_types.stored
    split
    · rename_i no; cases no
    · rename_i no; cases no
    simp only [shdr,lift,bind_ok,Bool.false_eq_true,ite_false,small64 0#u64 0#usize rfl (by decide),small64 5#u64 5#usize rfl (by decide),run,wraps]
    exact all_of data 5#usize (by rw [data_val]; rfl)
  have found : object.sections[0#usize]? = some shdr := rfl
  unfold bald_input_types.ObjectFile.section_bytes
  rw [show object.decompressed = none from rfl]
  simp only [core.slice.Slice.get,core.slice.index.Usize.get,found,bind_ok]
  rw [show object.data = data from rfl,ran,bind_ok]

theorem mergeable : Mergeable files ⟨0#u32,0#u32⟩ data true 1#usize where
  found := ⟨object,shdr,rfl,rfl,by rw [small32 0#u32 0#usize rfl]; exact bytes_read,by decide,(small64 1#u64 1#usize rfl (by decide)).symm⟩
  some_ := by decide
  filled := by rw [data_val]; decide
  small := by rw [data_val]; decide
  whole := by rw [data_val]; decide
  ends _ := by rw [data_val]; show ∀ j < 1, _; decide
  wide := by have : data.val.length = 5 := by rw [data_val]; rfl
             scalar_tac

theorem sized_ : section_size files ⟨0#u32,0#u32⟩ = ok 5#u64 := by
  unfold section_size
  simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.FileId.index,bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,bind_ok,small32 0#u32 0#usize rfl]
  simp [Slice.index_usize,files,slice,object,shdr]

def index : Slice Std.U32 := slice [0#u32]
theorem one_place {α : Type} {P : Nat → α → Prop} {a : α} (zero : P 0 a) : ∀ (i : Nat) (x : α), [a][i]? = some x → P i x
  | 0, _, h => by cases h; exact zero
  | _+1, _, h => by simp at h

theorem merging : Merging files taken ⟨index,names.sec_align.deref,names.merge_data.deref⟩ (fun _ => stages) (fun _ => 5) where
  known i lt := by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
    exact ⟨_,data,true,1#usize,rfl,rfl,mergeable,by rw [data_val]; rfl,by rw [data_val]; exact text_cut⟩
  headers := by rw [show taken.val = [_] from slice_val _ _]; exact one_place ⟨5#u64,sized_,by decide⟩
  names := rfl
  aligns := rfl
  datas := rfl
  short := by decide
  even al ma := by
    rw [show al = 4#u64 from List.mem_singleton.mp ma]; exact ⟨2,rfl⟩
  small _ _ := by decide

/-- One batch of the blocks of a linker script -/
theorem batched : Gives (dedup_in_batches (σ := Unit) .alone () files taken ⟨index,names.sec_align.deref,names.merge_data.deref⟩ (slice [3#usize]) true) fun r => ∀ tables outs, r = .Ok (some (tables,outs)) →
    tables.val.length = 1 := by
  have all := dedup_in_batches_sound hashable .alone () files taken _ (slice [3#usize]) true (fun _ => stages) (fun _ => 5) merging (by exact few (by decide))
  intro r run tables outs is
  obtain ⟨_,routed,_⟩ := all r run tables outs is
  exact routed.many

/-- The header that Bald reads -/
theorem header_read : Ends (read_header (σ := Unit) () files ⟨0#u32,0#u32⟩ ⟨true,false,false,false,false,false,false⟩) fun r => ∀ h, r = .Ok h → (∃ k, h.align.val = 2^k) ∧ h.data.val.length ≤ h.size.val :=
  read_header_ends () files ⟨0#u32,0#u32⟩ _ ⟨object,rfl,⟨shdr,rfl,⟨2,rfl⟩,.inr (.inr (by show 0 + 5 ≤ data.val.length; rw [data_val]; decide))⟩,fun _ no => by cases no⟩

/-- Give the three fragments the estimate that selects the grouped route. -/
def groupedNames : MergeNames := { names with representative_frags_by_name := vec [65536#usize] }

/-- The three rows written in parallel. Each has input offset, output offset, length, ownership and shard. -/
def written : bald_par.Par := .mk (fun _ => .whole)
  (fun k => ([0,0,2,1,1, 2,0,1,1,0, 3,0,2,1,2] : List Nat).getD k 0) fun _ => .alone

/-- `scan`, and `dedup_grouped` for what it finds. No shard is too large. -/
def both (par1 par2 : bald_par.Par) : Result (Option (PreDedupN 33#usize)) := do
  let r ← scan (σ := Unit) par1 files taken
  match r with
  | .Ok (some g) => do
    let d ← dedup_grouped (σ := Unit) par2 () g groupedNames (vec [zero])
    massert (d.toList.all fun x => x.shards.val.all fun s => s.sizes.val.all fun z => decide (z.val < 2^32))
    ok d
  | _ => ok none

#guard match (both .alone written).match with
  | .ok (some d) => (d.frag_tables.val.map fun table => table.val.map fun row => row.shard.val) == [[1,0,2]]
  | _ => false

/-- **The strings on the route for giant links.** Each row lies in its shard. -/
theorem grouped {par1 par2 : bald_par.Par} {d : PreDedupN 33#usize} (run : both par1 par2 = ok (some d)) :
    (d.frag_tables.val.all fun table => !table.val.isEmpty && table.val.all fun row => row.shard.val < 32) = true := by
  obtain ⟨r,scanned,run⟩ := bound run
  split at run
  · rename_i g
    obtain ⟨d',run,checked⟩ := bound run
    obtain ⟨_,small,same⟩ := bound checked
    cases Result.ok_injective same
    have tops : ∀ s ∈ d.shards.val, ∀ z ∈ s.sizes.val, z.val < 2^32 := by
      unfold massert at small
      split at small
      · rename_i all_; simpa [List.all_eq_true] using all_
      · simp at small
    have mine : (vec [zero]).val = [zero] := vec_val _ _
    have low : ∀ al ∈ names.sec_align.val, al.val < 2^32 := fun al ma => by rw [show al = 4#u64 from List.mem_singleton.mp ma]; decide
    have groups := dedup_grouped_sound hashable par1 par2 () files taken groupedNames (vec [zero]) index rfl rfl (fun _ => stages) (fun _ => 5) merging (by decide) low rfl _ scanned g rfl _ run d rfl
    have self : ∀ (i : Nat) (r : MergeInputId), (vec [zero]).val[i]? = some r → place r = i := by rw [mine]; exact one_place rfl
    have known : ∀ n ∈ names.sec_ni.val, n.val < names.names.val.length := fun n mn => by rw [show n = 0#u32 from List.mem_singleton.mp mn]; exact Nat.one_pos
    have _leaves := leaves_of_groups (names := groupedNames) merging groups rfl self rfl known (fun i lt => by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
        exact ⟨4#u64,0#u32,4#u64,rfl,rfl,rfl,Nat.le_refl _⟩)
      (P := fun id st => id = zero ∧ st = stages) (fun i r h => ⟨by rw [mine] at h; exact (first_is h).2,rfl⟩) (used := (· ∈ [[97#u8,0#u8],[0#u8],[98#u8,0#u8]])) fun k a b x y => by
        obtain ⟨⟨s,rfl,h,_⟩,ma⟩ := x
        obtain ⟨⟨s',rfl,h',_⟩,mb⟩ := y
        rw [← h'] at h
        exact apart ma mb h
    refine List.all_eq_true.mpr fun table mt => ?_
    obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp mt
    obtain ⟨_,_,_,_,_,some_,rows⟩ := group_rows_inside (names := groupedNames) merging groups rfl self rfl known (fun x mx => by rw [show x = data from List.mem_singleton.mp mx,data_val]; decide) tops t table ht
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,List.all_eq_true,decide_eq_true_eq]
    exact ⟨some_,fun row mr => (rows row mr).1⟩
  · cases Result.ok_injective run

#print axioms grouped
end bald_layout_bin_merge_dedup.Small
