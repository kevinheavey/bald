import PeWriteHeaders

/-! Observations of PE headers in a file of 512 bytes, all of them 0xff before, for a plan without sections. -/
open Aeneas Aeneas.Std Result bald_pe_write_headers
namespace HeaderCases

def image (pe32 : Bool) : bald_pe_write_plan.ImageOptions :=
  { machine := if pe32 then 0x14c#u16 else 0x8664#u16, base := 0x400000#u64, subsystem := 3#u16, entry := "", dll := false, dll_name := ⟨alloc.vec.Vec.new _⟩,
    fixed := false, dynamic_base := true, nx_compat := true, high_entropy_va := false, large_address_aware := true, file_characteristics := 0#u16,
    dll_characteristics := 0#u16, file_alignment := 512#u32, section_alignment := 4096#u32, stack_reserve := 11#u64, stack_commit := 12#u64,
    heap_reserve := 13#u64, heap_commit := 14#u64, os_version := (6#u16,1#u16), version := (2#u16,3#u16), subsystem_version := (10#u16,4#u16) }

def none2 : Std.Array Std.U64 2#usize := Array.make 2#usize [0#u64,0#u64]

def filled (n : Nat) (h : n ≤ Std.Usize.max) : Slice Std.U8 := .from (List.replicate n 255#u8) (by simpa using h)

def inputs (pe32 : Bool) (stub : Option (Slice Std.U8)) : HeaderInputs :=
  { options := ⟨false,image pe32,4096#u32,0#u32,false,false⟩, dos_stub := stub, output_sections := .from [] (by simp), section_order := .from [] (by simp),
    statement_only := .from [] (by simp), text_section := none, entry_rva := 0x1234#u64, image_end := 0x2000#u64, headers_size := 512#u64,
    reloc_rva := 0x5000#u64, reloc_size := 12#u64, import_dirs := Array.make 4#usize [0#u64,0#u64,0#u64,0#u64], exception_dir := none2, export_dir := none2,
    tls_dir := none2, debug_dir := none2, delay_dir := none2, load_config_dir := none2, resource_dir := none2 }

/-- The numbers at these places in the file, `(place, bytes)` each. -/
def read (file : Slice Std.U8) (places : List (Nat × Nat)) : List Nat :=
  places.map fun (at_,n) => ((file.val.drop at_).take n).foldr (fun b rest => b.val + 256 * rest) 0

def written (pe32 : Bool) (stub : Option (Slice Std.U8)) (places : List (Nat × Nat)) : Option (List Nat) :=
  match (write_headers_inner (filled 512 (by scalar_tac)) (inputs pe32 stub)).match with
  | .ok (.Ok _,file) => some (read file places)
  | _ => none

/-- The PE header is 120 bytes in and the optional header 144. -/
def HeaderStack := written true none [(144+72,4),(144+76,4),(144+80,4),(144+84,4)]
def HeaderHeap := written false none [(144+72,8),(144+80,8),(144+88,8),(144+96,8)]
def HeaderVersion := written false none [(144+40,2),(144+42,2),(144+44,2),(144+46,2),(144+48,2),(144+50,2),(144+68,2)]
def HeaderFlags := written false none [(120+22,2),(144+70,2)]
def HeaderReloc := written true none [(144+96+32,8),(144+96+40,4),(144+96+44,4)]
/-- A program of 65 bytes puts the header at 72. -/
def HeaderPlace := written false (some (filled 65 (by scalar_tac))) [(0x3c,4),(72,4)]

/-- With a section `.x` of 4 bytes at 0x1000, and at 1024 in the file, that programs can read, write and run. Its row is
120 + 24 + 240 bytes in. -/
def sectioned (places : List (Nat × Nat)) : Option (List Nat) :=
  let plan := inputs false none
  match (write_headers_inner (filled 1024 (by scalar_tac)) {plan with
      output_sections := .from [⟨none,⟨.from [46#u8,120#u8] (by simp; scalar_tac)⟩,0xe0000020#u32,16#u64,4#u64,0x1000#u64,1024#u64,true,none⟩] (by simp; scalar_tac)
      section_order := .from [0#u32] (by simp; scalar_tac)}).match with
  | .ok (.Ok _,file) => some (read file places)
  | _ => none

def HeaderAccess := sectioned [(120+6,2),(120+24+240+12,4),(120+24+240+36,4)]
def HeaderSize := sectioned [(120+24+240+8,4),(120+24+240+16,4)]
def HeaderStored := sectioned [(120+24+240+16,4),(120+24+240+20,4)]

/-- The warning and the bytes that change, from a load configuration at byte 1 of a file of `n` bytes. -/
def flags (pe32 : Bool) (size : Std.U8) (n : Nat) (h : n + 6 ≤ Std.Usize.max) : Option (Bool × List (Nat × Nat)) :=
  match (write_dependent_load_flags (.from (0#u8 :: size :: 0#u8 :: 0#u8 :: 0#u8 :: List.replicate n 0#u8) (by simp; omega)) (some 1#usize) ⟨⟨0x201#u16,by decide⟩⟩ pe32).match with
  | .ok (w,file) => some (w.isSome,(file.val.zipIdx.map fun (x,i) => (i,x.val)).filter fun p => p.2 ≠ 0 ∧ p.1 ≠ 1)
  | _ => none

/-- The structure says that it ends a byte before the field does. -/
def FlagsSize := flags true 0x37#u8 60 (by scalar_tac)
def FlagsPlace := flags false 0x50#u8 80 (by scalar_tac)

/-! ### The finished image -/

/-- The hash is always 0x01020304. -/
instance : Foreign Unit := ⟨fun _ => ok 0x01020304#u128⟩

/-- 128 bytes with the PE header at 8. -/
def finished : Slice Std.U8 := .from (List.replicate 60 0#u8 ++ 8#u8 :: List.replicate 67 0#u8) (by simp; scalar_tac)

/-- The bytes that aren't zero, with their places. -/
def nonzero (r : Result (Slice Std.U8)) : Option (List (Nat × Nat)) :=
  match r.match with
  | .ok file => some ((file.val.zipIdx.map fun (x,i) => (i,x.val)).filter fun p => p.2 ≠ 0)
  | _ => none

def summed := write_checksum .alone finished
def stamped := write_reproducible_timestamp finished (.from [100#usize] (by simp; scalar_tac))
def SealSum := nonzero summed
def SealStamp := nonzero stamped

end HeaderCases
