import LayoutAssignSectionOrder

/-! An ordinary link and one without headers, and the rules of a link with and without `-z now`. -/
open Aeneas Aeneas.Std Result bald_layout_assign_section_order
namespace OrdinaryOrderCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit

def bytes : alloc.vec.Vec α := ⟨.from [] (by scalar_tac)⟩

def control : bald_layout_control.LayoutControl :=
  { xosegment := false, gnu_rosegment := false, lrodata_after_bss := false, linker_version := false, nmagic_relro := false, no_toc_sort := false
    no_multi_toc := false, section_order := bytes, section_align := bytes, physical_image_base := none, filler := none
    keep_text_section_prefix := false, separate_code := none, max_page_size := none, rodata_segment := none, ldata_segment := none
    short_segment_starts := Array.make 3#usize [none,none,none], ld_lld := false, dot_addresses := false }

def options (headerless now : Bool) : OrderOptions (σ := Unit) :=
  { script := none, control, section_start := .from [] (by scalar_tac), orphan_diagnostics := ⟨.X86_64,false,false,.Place,false⟩, arch := .X86_64, bare_arm := false
    magic := .Normal, page_size := 4096#u64, lld := false, shared := false, headerless, execute_only := false, now, retention := none
    commons := none }

def OrderHeaders : List Bool := [false,true].map fun headerless =>
  match (ordinary.applies (options headerless false)).match with
  | .ok b => b
  | _ => false

def OrderNow : List Bool := [true,false].map fun now =>
  match (ordinary.rules (options false now)).match with
  | .ok r => r.now
  | _ => false

end OrdinaryOrderCases
