import LayoutAssignSectionOrder

/-! An ordinary link and one without headers, the rules of a link with and without `-z now`, a zero-filled `.data.rel.ro` before a GOT, and the first inputs. -/
open Aeneas Aeneas.Std Result bald_layout_assign_section_order
namespace OrdinaryOrderCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit

def bytes : alloc.vec.Vec α := ⟨.from [] (by scalar_tac)⟩

/-- The order has one number, 1 for an ordinary link and 2 for another one. -/
instance : Calls Unit where
  function0 _ outs _ _ _ _ := ok (⟨.from [1#u32] (by simp; scalar_tac)⟩,outs)
  function1 _ outs _ _ _ _ _ := ok (.Ok (⟨.from [2#u32] (by simp; scalar_tac)⟩,bytes,none),outs)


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

def OrderRoute : List (List Nat) := [false,true].map fun headerless =>
  match (order_sections () (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (.from [] (by scalar_tac)) (options headerless false)
    (.from [] (by scalar_tac)) (.from [] (by scalar_tac))).match with
  | .ok (.Ok (order,_,_),_) => order.val.map (·.val)
  | _ => []

def section_ (called : List Std.U8) (small : called.length ≤ Usize.max) (kind : Std.U32) : bald_layout_merge_types.OutputSection (σ := Unit) :=
  { «name» := .from called small, flags := 3#u64, sh_type := kind, script_command := none, align := 8#u64, size := 8#u64, entsize := 0#u64
    addr := 0#u64, lma := (), offset := (), rank := 0#u16, mbind_node := 0#u16, inputs := (), script_name_primary := false
    backend_metadata := (), script_input_policy := () }

/-- The types of the sections. -/
def OrderZeros : List Nat :=
  match (store_relro_zeros (.from [section_ [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8] (by simp; scalar_tac) 8#u32,
    section_ [46#u8,103#u8,111#u8,116#u8] (by simp; scalar_tac) 1#u32] (by simp; scalar_tac))).match with
  | .ok outs => outs.val.map (·.sh_type.val)
  | _ => []

/-- The first inputs of three output sections: the last one has the inputs 0 and 2, the first one input 1, and the other none. -/
def NoteRankLast : Option (List Nat) :=
  let place (id : Std.U32) : bald_layout_placement.Placement := { out_sec := ~~~id, offset := 0#u64 }
  match (input_ranks (σ := Unit) 3#usize (.from [.from [place 2#u32,place 0#u32,place 2#u32] (by simp; scalar_tac)] (by simp; scalar_tac)) (.from [] (by scalar_tac))).match with
  | .ok ranks => some (ranks.val.map (·.val))
  | _ => none

end OrdinaryOrderCases
