import LayoutSectionOverlap

/-! One section of an ordinary link. The functions that must not run set its address to 0 and the end of the file to 9. -/
open Aeneas Aeneas.Std Result bald_layout_section_overlap
namespace AddressedCases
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

def outsecs (address : Std.U64) : Slice (bald_layout_merge_types.OutputSection (σ := Unit)) :=
  .from [{ «name» := .from [] (by scalar_tac), flags := 2#u64, sh_type := 1#u32, script_command := none, align := 8#u64, size := 8#u64
           entsize := 0#u64, addr := address, lma := (), offset := (), rank := 0#u16, mbind_node := 0#u16, inputs := ()
           script_name_primary := false, backend_metadata := (), script_input_policy := () }] (by scalar_tac)

instance : Calls Unit where
  function0 _ _ _ _ := ok (.Ok ())
  function1 segments _ := ok segments
  function2 _ _ _ _ _ := ok (9#u64,outsecs 0#u64)
  function3 _ _ _ := ok (.Ok (),outsecs 0#u64)
  function4 _ _ := ok (.Ok ())
  function5 _ _ _ _ := ok (.Ok none)

def AddressedRoom : List Nat :=
  match (make_room (σ := Unit) none (false,false) (.from [] (by scalar_tac)) (outsecs 8#u64) (.from [] (by scalar_tac)) 7#u64).match with
  | .ok (finish,_,_) => [finish.val]
  | _ => []

def AddressedCheck : List Nat :=
  match (check_sections (σ := Unit) () (outsecs 8#u64) (.from [] (by scalar_tac)) (true,.X86_64) (false,false,false) none).match with
  | .ok (_,outs) => outs.val.map (·.addr.val)
  | _ => []

/-- The headers end at 0x120. The LOADs begin at 0 and 0x1000. The first one maps the headers, then it does not. -/
def AddressedHeaders : List (Option (Bool × Nat)) := [0x200#u64,0x100#u64].map fun size =>
  let load (offset size : Std.U64) : bald_layout_placement.Segment := ⟨4#u32,0#usize,0#usize,offset,offset,offset,size,size,4096#u64⟩
  match (header_table (.from [load 0#u64 size,load 0x1000#u64 0x100#u64] (by scalar_tac)) (64#u64,0x120#u64) (true,false) 4#u64).match with
  | .ok (kept,count) => some (kept,count.val)
  | _ => none

/-- No LOAD maps the headers. A link in GNU mode needs its PT_PHDR if it has a loader. -/
def AddressedLoader : List (Option (Bool × Nat)) := [true,false].map fun loader =>
  match (do
    let phdr ← bald_layout_segments.headers.has_phdr_header loader false .Normal false
    header_table (.from [] (by scalar_tac)) (64#u64,0x120#u64) (phdr,loader) 4#u64).match with
  | .ok (kept,count) => some (kept,count.val)
  | _ => none

/-- A PT_PHDR that the program needs stays, though no LOAD maps the headers. -/
def AddressedNeeded : Option (Bool × Nat) :=
  match (header_table (.from [] (by scalar_tac)) (64#u64,0x120#u64) (true,true) 4#u64).match with
  | .ok (kept,count) => some (kept,count.val)
  | _ => none

end AddressedCases
