import LayoutAssignAddresses

/-! `ordinary::options` for an ordinary link and one without headers, and `ordinary::addresses` for an image that ends at 0x5000 in a file of
0x3000 bytes. `ordinary::route` joins the two. -/
open Aeneas Aeneas.Std Result bald_layout_assign_addresses
namespace OrdinaryRouteCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Std.U64
  type4 := Std.U32
  type5 := Unit
  type6 := Unit
  type7 := Std.Usize
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Unit

def bytes : alloc.vec.Vec α := ⟨.from [] (by scalar_tac)⟩

instance : Calls Unit where
  function0 _ _ _ _ := ok ⟨[]⟩
  function1 := ok ⟨bytes,⟨[]⟩,none,bytes,none,bytes,none,none⟩
  function2 _ _ := ok ()
  function3 link _ := ok (some ⟨link.base,link.headers,⟨link.page,link.relro_page⟩,link.separate,link.relro,link.reserved,link.word,link.apart,link.now⟩)
  function4 outs _ segments o := ok (.Ok ⟨o.base,segments,20480#u64,12288#u64,⟨8192#u64,8192#u64,4096#u64⟩⟩,outs)
  function5 := ok ⟨none,bytes,0#u64,bytes⟩
  function6 _ _ := ok ()

def control : bald_layout_control.LayoutControl :=
  { xosegment := false, gnu_rosegment := false, lrodata_after_bss := false, linker_version := false, nmagic_relro := false, no_toc_sort := false
    no_multi_toc := false, section_order := bytes, section_align := bytes, physical_image_base := none, filler := none
    keep_text_section_prefix := false, separate_code := none, max_page_size := some 2097152#u64, rodata_segment := none, ldata_segment := none
    short_segment_starts := Array.make 3#usize [none,none,none], ld_lld := false, dot_addresses := false }

def inputs (headerless : Bool) : AddressInputs (σ := Unit) :=
  { diagnostics := (), rosegment := true, execute_only := false, script := none, early_defined := none, section_start := .from [] (by scalar_tac)
    control, magic := .Normal, now := false, resolution := (), order := .from [] (by scalar_tac), script_dots := .from [] (by scalar_tac)
    script_plans := .from [] (by scalar_tac), script_objsyms := ⟨[]⟩, base := 4194304#u64, page := 2097152#u64, common_page := 4096#u64
    headers_size := 176#u64, headerless, arch := .X86_64, separate := .Code, headers_apart := false, ld_relro := false, relro_enabled := true
    join_loads := false }

def segment : bald_layout_placement.Segment := ⟨4#u32,0#usize,0#usize,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64⟩

/-- The page of RELRO and the header of a lazy GOT, with and without headers in the image. -/
def RouteHeaders : List (Option (List Nat)) := [false,true].map fun headerless =>
  match (ordinary.options (inputs headerless) (.from [segment] (by scalar_tac)) (.from [] (by scalar_tac))).match with
  | .ok (some o) => let page : Std.U64 := o.pages.relro; some [page.val,o.lazy.val]
  | _ => none

/-- The ends of the image and of its file. -/
def RouteEnd : Option (List Nat) :=
  match (ordinary.addresses (inputs false) ⟨4194304#u64,176#u64,⟨4096#u64,4096#u64⟩,.Code,true,24#u64,8#u64,false,false⟩
    (.from [] (by scalar_tac)) bytes bytes).match with
  | .ok (.Ok a,_) => some [a.vaddr.val,a.file_data_end.val]
  | _ => none

/-- Whether the link is done, for a link without and with sections that a script placed. -/
def RouteTaken : List Bool := [false,true].map fun planned =>
  match (ordinary.route (inputs false) planned (.from [] (by scalar_tac)) ⟨.from [segment] (by scalar_tac)⟩ bytes).match with
  | .ok (r,_) => r.isSome
  | _ => false

end OrdinaryRouteCases
