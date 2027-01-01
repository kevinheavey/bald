import LaidOutEnds
import GnuTextSort

/-! Two inputs of 5 and 3 bytes, aligned to 4 and 8, change places in their output section. The theorems about sorts and new offsets apply. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_order bald_layout_bin_order.bald_arithmetic
namespace LaidOutExample
open StoredOffsets (Id)
open StoredRows (Table offset)
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false

/-- The functions of other crates don't matter here. -/
inductive World : Type
instance : Foreign World := by constructor <;> first | exact Unit | (intros; exact default)

/-! ## The packing -/

theorem place_is {n a r m s o e : Std.U64} (sub : m.val = a.val - 1) (pos : 1 ≤ a.val) (add : Std.U64.checked_add n m = some s) (mask : (s &&& ~~~m) = o)
    (room : Std.U64.checked_add o r = some e) : offsets.place n a r = ok (.Ok (o,e)) := by
  obtain ⟨old,run,run',ov⟩ := Straight.minus64 a 1#u64 (by simpa using pos)
  obtain rfl : old = m := UScalar.eq_of_val_eq (ov.trans (by rw [sub]; rfl))
  simp only [offsets.place,Pow2Alignment.checked_align_up,Pow2Alignment.align_down,run,run',lift,bind_ok,add,mask,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,room]

/-- `offsets::assign` on two rows. -/
theorem assign_two {x y : Std.U64 × Std.U64} {s : Slice (Std.U64 × Std.U64)} (is : s.val = [x,y]) (px : x.2.val.isPowerOfTwo) (py : y.2.val.isPowerOfTwo) {o p e f : Std.U64}
    (one : offsets.place 0#u64 x.2 x.1 = ok (.Ok (o,e))) (two : offsets.place e y.2 y.1 = ok (.Ok (p,f))) : ∃ new, offsets.assign s = ok (.Ok f,new) := by
  have made (a : Std.U64) (h : a.val.isPowerOfTwo) : Pow2Alignment.new a = ok (some a) := by
    unfold Pow2Alignment.new
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,h,decide_true,ite_true]
  have next (i : Nat) (z) (at_ : s.val[i]? = some z) : ∃ back, core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (some z,⟨s,i+1⟩,back) := by
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact ⟨_,by simp [core.slice.iter.IteratorIterMut.next,h]; exact ⟨rfl,rfl⟩⟩
  have past : ∃ back, core.slice.iter.IteratorIterMut.next ⟨s,2⟩ = ok (none,⟨s,2⟩,back) := ⟨_,by simp [core.slice.iter.IteratorIterMut.next,is]; rfl⟩
  obtain ⟨b0,n0⟩ := next 0 x (by rw [is]; rfl)
  obtain ⟨b1,n1⟩ := next 1 y (by rw [is]; rfl)
  obtain ⟨b2,n2⟩ := past
  have third (back) : ∃ it, offsets.assign_loop ⟨s,2⟩ back f = ok (.Ok f,it) :=
    ⟨back (b2 ⟨s,2⟩ none),LoopRounds.last (by simp only [offsets.assign_loop.body,n2,bind_ok,uncurry])⟩
  have second (back) : ∃ it, offsets.assign_loop ⟨s,1⟩ back e = ok (.Ok f,it) := by
    obtain ⟨it,rest⟩ := third fun im => back (b1 im (some (p,y.2)))
    refine ⟨it,(LoopRounds.more ?_).trans rest⟩
    simp only [offsets.assign_loop.body,n1,bind_ok,uncurry,made y.2 py,two,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
  have walk : ∃ it, offsets.assign_loop ⟨s,0⟩ (fun im => im) 0#u64 = ok (.Ok f,it) := by
    obtain ⟨it,rest⟩ := second fun im => (fun im => im) (b0 im (some (o,x.2)))
    refine ⟨it,(LoopRounds.more ?_).trans rest⟩
    simp only [offsets.assign_loop.body,n0,bind_ok,uncurry,made x.2 px,one,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨it,walk⟩ := walk
  exact ⟨it.slice,by simp only [offsets.assign,MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,core.slice.Slice.iter_mut,bind_ok,uncurry,walk]⟩

/-- 3 bytes at 0, and 5 bytes at 4. -/
theorem packs (s : Slice (Std.U64 × Std.U64)) (is : s.val = [(3#u64,8#u64),(5#u64,4#u64)]) : ∃ size new, offsets.assign s = ok (.Ok size,new) :=
  ⟨9#u64,assign_two is (o := 0#u64) (p := 4#u64) (e := 3#u64) (f := 9#u64) ⟨3,by decide⟩ ⟨2,by decide⟩
    (place_is (m := 7#u64) (s := 7#u64) (by decide) (by decide) (by decide) (by decide) (by decide)) (place_is (m := 3#u64) (s := 6#u64) (by decide) (by decide) (by decide) (by decide) (by decide))⟩

/-! ## The inputs -/

def none_ {α : Type} : Slice α := Slice.from [] (by simp)

def section_ (size align : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,2#u64,0#u64,0#u64,size,0#u32,0#u32,align,0#u64⟩

/-- Section 0 has 5 bytes and alignment 4, section 1 has 3 bytes and alignment 8. -/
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
  sections := Slice.from [section_ 5#u64 4#u64,section_ 3#u64 8#u64] (by simp; scalar_tac)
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

def files : Slice bald_input_types.ObjectFile := Slice.from [object] (by simp; scalar_tac)

def output : bald_layout_merge_types.OutputSection where
  «name» := Slice.from [] (by simp)
  flags := 0#u64
  sh_type := 1#u32
  script_command := none
  align := 8#u64
  size := 11#u64
  entsize := 0#u64
  addr := 0#u64
  lma := 0#u64
  offset := 0#u64
  rank := 0#u16
  mbind_node := 0#u16
  inputs := 0#u8
  script_name_primary := false
  backend_metadata := 0#u8
  script_input_policy := 0#u8

def table : Table :=
  Slice.from [Slice.from [⟨9#u32,0#u64⟩,⟨9#u32,8#u64⟩] (by simp; scalar_tac)] (by simp; scalar_tac)

def whole : bald_layout_placement.Deletions := ⟨⟨[]⟩,⟨[]⟩⟩
def later : Id := ⟨0#u32,1#u32⟩
def early : Id := ⟨0#u32,0#u32⟩

/-- What the functions read of them. -/
def g (i : Id) : Std.U64 × Std.U64 := if (show Std.U32 from i.section) = 1#u32 then (3#u64,8#u64) else (5#u64,4#u64)

theorem known : ∀ i ∈ [later,early], offset table i ≠ none := by simp [offset,StoredRows.row,table,later,early,StoredRows.file,StoredRows.sect]

theorem gives : ∀ i ∈ [later,early], input_geometry files whole i none = ok (g i) := by
  intro i m
  rcases List.mem_cons.mp m with rfl | m
  · obtain ⟨a,run,is⟩ := LaidOut.geometry_exact (files := files) (deletions := whole) (i := later) (f := object) (h := section_ 3#u64 8#u64) rfl rfl rfl rfl
    rw [run,show a = 8#u64 from UScalar.eq_of_val_eq (is.trans (by decide))]; simp [g,later,section_]
  · cases List.mem_singleton.mp m
    obtain ⟨a,run,is⟩ := LaidOut.geometry_exact (files := files) (deletions := whole) (i := early) (f := object) (h := section_ 5#u64 4#u64) rfl rfl rfl rfl
    rw [run,show a = 4#u64 from UScalar.eq_of_val_eq (is.trans (by decide))]; simp [g,early,section_]

def inputs : Slice Id := .from [later,early] (by simp; scalar_tac)
def sorted : Slice (Std.U64 × Id) := .from [(8#u64,later),(0#u64,early)] (by simp; scalar_tac)

theorem packed : [later,early].map g = [(3#u64,8#u64),(5#u64,4#u64)] := by simp [g,later,early]

/-- **`lay_out` puts the second input first.** -/
theorem example_laid : ∃ new out, lay_out files whole table output inputs = ok (.Ok (),new,out) ∧
    LaidOut.Placed (fun i => input_geometry files whole i none) table new output out [later,early] := by
  have once : inputs.val.Nodup := by simp [inputs,later,early]
  obtain ⟨new,out,run⟩ := LaidOutEnds.lay_out_ends (old := output) (inputs := inputs) once known gives fun s is => packs s (is.trans packed)
  exact ⟨new,out,run,LaidOut.lay_out_exact once known run⟩

/-- **So does `lay_out_reordered`**, given the inputs with their old offsets. -/
theorem example_reordered : ∃ new out, lay_out_reordered .alone files whole table output sorted false = ok (.Ok (),new,out) ∧
    LaidOut.Placed (fun i => input_geometry files whole i none) table new output out [later,early] := by
  have once : (sorted.val.map Prod.snd).Nodup := by simp [sorted,later,early]
  obtain ⟨new,out,run⟩ := LaidOutEnds.lay_out_reordered_ends (old := output) (inputs := sorted) (incremental := false) once known gives fun s is => packs s (is.trans packed)
  exact ⟨new,out,run,LaidOut.lay_out_reordered_exact once known run⟩

/-! ## The sorts -/

/-- Of two records, the one that describes the earlier section comes first. -/
theorem example_linked : ∃ out, sort_linked .alone (.from [⟨false,5#u64,1#u64,later,0#u32⟩,⟨false,2#u64,9#u64,early,0#u32⟩] (by simp; scalar_tac)) = ok out ∧
    out.val.Pairwise fun x y => x.rank.val < y.rank.val ∨ x.rank.val = y.rank.val ∧ x.offset.val ≤ y.offset.val := by
  obtain ⟨out,run,same,order⟩ := LinkedSort.sort_exact .alone (.from [⟨false,5#u64,1#u64,later,0#u32⟩,⟨false,2#u64,9#u64,early,0#u32⟩] (by simp; scalar_tac))
  have plain : ∀ x ∈ out.val, x.last = false := fun x m => by have := same.subset m; simp at this; rcases this with rfl | rfl <;> rfl
  exact ⟨out,run,order.imp_of_mem fun mx my le => LinkedSort.less le ((plain _ mx).trans (plain _ my).symm)⟩

/-- Output section 7 has two inputs of the first file and one of the second. -/
def placed : Table := .from [.from [⟨~~~7#u32,32#u64⟩,⟨~~~8#u32,0#u64⟩,⟨~~~7#u32,0#u64⟩] (by simp; scalar_tac),.from [⟨~~~7#u32,16#u64⟩] (by simp; scalar_tac)] (by simp; scalar_tac)

/-- The list has them once each, by offset. -/
theorem example_inputs : ∃ list, inputs_of .alone placed 7#u32 = ok list ∧ list.val.length = 3 ∧ (list.val.map Prod.snd).Nodup ∧
    list.val.Pairwise fun x y => GnuTextSort.key x ≤ GnuTextSort.key y := by
  have short : ∀ r ∈ placed.val, r.val.length < 2^32 := by simp [placed]
  have few : placed.val.length < 2^32 := by simp [placed]
  have three : (GnuTextSort.held 7#u32 placed.val).length = 3 := by decide +kernel
  obtain ⟨list,run⟩ := GnuTextSort.inputs_end .alone 7#u32 short few (by rw [three]; scalar_tac)
  obtain ⟨same,order⟩ := GnuTextSort.inputs_exact short few run
  exact ⟨list,run,same.length_eq.trans three,(same.map Prod.snd).nodup_iff.mpr (GnuTextSort.held_once 7#u32 short few),order⟩

#print axioms example_laid
#print axioms example_inputs
#print axioms example_reordered
#print axioms example_linked
end LaidOutExample
