import LayoutBuiltinReuse

open Aeneas Aeneas.Std Result bald_layout_builtin_reuse
namespace DriverHeaderPolicyCases

/-- Expose the Boolean passed to the counter as the returned number. -/
instance : Foreign Unit where
  function0 := fun _ _ _ map => ok (if map then 1#usize else 0#usize)

def empty {α : Type} : Slice α := .from [] (by scalar_tac)

def control : bald_layout_control.LayoutControl :=
  { xosegment := false, gnu_rosegment := false, lrodata_after_bss := false, linker_version := false
    nmagic_relro := false, no_toc_sort := false, no_multi_toc := false, section_order := ⟨empty⟩
    section_align := ⟨empty⟩, physical_image_base := none, filler := none, keep_text_section_prefix := false
    separate_code := none, max_page_size := none, rodata_segment := none, ldata_segment := none
    short_segment_starts := Array.make 3#usize [none,none,none], ld_lld := false, dot_addresses := false }

def HeaderPolicyFirst : List (Option (Bool × Nat)) := [5#u32,4#u32].map fun flags =>
  let g : bald_layout_placement.Segment :=
    ⟨flags,0#usize,0#usize,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩
  match (load_headers (.from [g] (by scalar_tac)) empty empty (empty,control,true,true)
      (.X86_64,.Normal,false,false) 4194304#u64 4096#u64).match with
  | .ok (a,n) => some (a,n.val)
  | _ => none

end DriverHeaderPolicyCases
