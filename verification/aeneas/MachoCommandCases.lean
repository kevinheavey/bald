import MachoCommands

/-! A segment of one section whose last bytes are kept out of the file, a path whose command needs padding, and the header and load
commands of a small library and a small program. -/
open Aeneas Aeneas.Std Result
open bald_macho_commands
namespace MachoCommandCases

def part : bald_macho_core.OutSec :=
  ⟨"__DATA","__data",0#u32,3#u32,⟨10#u64,3#u64⟩,64#u64,32#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩

/-- The size in the section's record. -/
def X113 : Option Nat :=
  match (put_segment_with_sects (Array.to_slice (Array.repeat 152#usize 0#u8)) 0#usize (.from [part] (by simp; scalar_tac)) .Arm64
    ⟨toStr "__DATA",64#u64,10#u64,32#u64,10#u64,3#i32,3#i32,0#u32,.from [0#u32] (by simp; scalar_tac)⟩).match with
  | .ok (.Ok (),out,_) => out.val[112]?.map (·.val)
  | _ => none

def RpathSize : Option Nat :=
  match (bald_macho_core.padded_string_size 12#u32 4#u32).match with
  | .ok r => r.map (·.val)
  | _ => none

/-- The last byte of the command, over a byte that was not zero. -/
def RpathPad : Option Nat :=
  match (bald_macho_core.put_rpath (Array.to_slice (Array.repeat 16#usize 255#u8)) 0#usize (.from [47#u8] (by simp; scalar_tac))).match with
  | .ok (out,_) => out.val[15]?.map (·.val)
  | _ => none

/-! ## Whole headers -/

def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)
def vec {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)
def usual : bald_macho_core.DylibUse := ⟨false,false,false,false,false,false,none⟩
def noSections : Slice bald_macho_core.OutSec := few []

/-- A library or program for arm64 with a section, two libraries and a run path. The second library is weak. -/
def sample (mode : bald_macho_core.OutputMode) (size : Std.U32) (minimum : Std.U32 := 0xb0000#u32) (platform : Std.U32 := 1#u32)
    (arch : bald_macho_core.Arch := .Arm64) (chained : Bool := true) : CommandInputs where
  header := {
    mode, install_name := toStr "a", flat_namespace := false, compatibility_version := some 5#u32, current_version := some 6#u32
    platform_version := (platform,minimum,0xc0000#u32), dylib_uses := vec [usual,{ usual with weak := true }]
    weak_defines := true, binds_to_weak := false, dylib_names := vec ["b","c"], dylib_versions := vec [(1#u32,2#u32),(3#u32,4#u32)]
    rpaths := few [vec [47#u8]], chained, cputype := 0x0100000c#i32, cpusubtype := 0#i32, arch
    options := {
      call_graph_profile_sort := false, objc_stubs_small := false, encryptable := false, platform_variant := none, keep_icf_stabs := false
      cpu_subtype := none, app_extension_safe := false, dead_strippable_dylib := false, stack_size := 0x100000#u64, umbrella := none
      no_uuid := false, no_function_starts := false, no_code_signature := false, pagezero_size := none, image_base := 0x1000#u64
      source_version := 7#u64, no_source_version := false, no_version_command := false, no_dysymtab := false, incremental := false
      no_pie := false, init_offsets := false, no_data_in_code := false, string_commands := vec [], segment_protections := few []
      data_const := none, data_const_default := true, section_renames := few [], segment_renames := few [], export_dynamic := false
      deduplicate_strings := none, separate_cstring_literals := false, local_symbols := none } }
  segments := {
    sizeofcmds := size, text_vmsize := 0x4000#u64, text_filesize := 0x4000#u64
    data_segs := vec [⟨"__DATA",0x8000#u64,0x4000#u64,0x4000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩]
    linkedit_fileoff := 0x8000#u64, linkedit_vmaddr := 0xc000#u64, linkedit_vmsize := 0#u64, linkedit_size := 100#u64
    entry_addr := 0x4400#u64, init_routine := none, base := 0x4000#u64, page := 0x4000#u64 }
  linkedit := {
    rebase := ⟨11#u32,1#u32,()⟩, bind := ⟨12#u32,2#u32,()⟩, weak_bind := ⟨13#u32,0#u32,()⟩, «export» := ⟨14#u32,4#u32,()⟩, chained := ⟨15#u32,5#u32,()⟩
    func_starts := ⟨16#u32,6#u32,()⟩, data_in_code := ⟨17#u32,0#u32,()⟩, symoff := 18#u32, nsyms := 7#u32, nlocal := 3#u32, ndef := 2#u32, nundef := 2#u32
    indirect_off := 19#u32, nindirect := 8#u32, stroff := 20#u32, strsize := 9#u32, code_sig := ⟨21#u32,10#u32,()⟩ }

def section_ : bald_macho_core.OutSec :=
  ⟨"__TEXT","__text",0#u32,3#u32,⟨10#u64,0#u64⟩,0x4400#u64,0x400#u32,false,0#u32,0#u32,vec []⟩

/-- What the writer leaves, or the size that the commands need. -/
def wrote (c : CommandInputs) : Except (Option Nat) (List Nat) :=
  match (write_commands (Array.to_slice (Array.repeat 1500#usize 255#u8)) c (few [section_]) (few [0#u32])).match with
  | .ok (.Ok _,out) => .ok (out.val.map (·.val))
  | .ok (.Err (.Written _ n),_) => .error (some n.val)
  | _ => .error none

/-- The numbers of the 32 bits at some places. -/
def at_ (c : CommandInputs) (places : List Nat) : Option (List Nat) := do
  let out ← (wrote c).toOption
  places.mapM fun p => return (← out[p]?)+256*(← out[p+1]?)+2^16*(← out[p+2]?)+2^24*(← out[p+3]?)

/-- Where the writer says that the UUID goes. -/
def stamped (c : CommandInputs) : Option Nat :=
  match (write_commands (Array.to_slice (Array.repeat 1500#usize 255#u8)) c (few [section_]) (few [0#u32])).match with
  | .ok (.Ok p,_) => p.map (·.val)
  | _ => none

def library := sample .Dylib 656#u32
def program := sample .DynamicExecutable 752#u32
/-- A bundle for an Intel Mac with macOS 10.13, whose version command is the older one. -/
def bundle := sample .Bundle 632#u32 0xa0d00#u32 1#u32 .X86_64 false

/-! The flags, the number of commands and the processor's subtype. -/
def HeadPie := at_ library [24]
def HeadNames := at_ library [24]
def HeadCount := at_ library [16]
def HeadModern := at_ (sample .DynamicExecutable 760#u32 0xa0500#u32 1#u32 .X86_64 false) [8]
/-! Whether the second command is `__TEXT`, and the size of `__LINKEDIT`. -/
def SegZero := (wrote (sample .Dylib 728#u32)).toOption.map List.length
def SegPage := at_ library [256+32]
/-! Empty tables, and the import range of the symbol table. -/
def TabEmpty := at_ bundle [328+24]
def TabData := at_ library [592+8]
def TabSizes :=
  let row (n : Nat) (a : Nat) (h : n = n := rfl) : List Std.U32 := (List.range n).map fun k => (Std.U32.ofNat ((a+k)%2^32) (by scalar_tac))
  match (CommandLinkedit.new (Array.make 11#usize (row 11 1) (by simp [row])) (Array.make 9#usize (row 9 21) (by simp [row]))
    (Array.make 2#usize (row 2 31) (by simp [row])) ⟨1#u32,1#u32,0#u32,0#u32,1#u32⟩).match with
  | .ok l => some l.chained.size.val
  | _ => none
def TabImports := at_ library [384+24]
/-! A library's own versions, and those of the libraries it loads. -/
def LibOwn := at_ library [464+16,464+20]
def LibVersions := at_ library [496+16,496+20]
def LibWeak := at_ library [528]
def LibSecond := at_ library [528+16]
/-! The system's version, the loader's name, the start of a program, and the source version. -/
def VerOld := at_ bundle [616,616+8]
def VerSource := at_ library [656+8]
/-! Where the UUID goes, behind the words of its command. -/
def VerStamp := stamped library
def MainName := at_ program [632+8]
def MainStart := at_ program [664+8]
/-! Commands that need less than the header says. -/
def Rest := (wrote (sample .Dylib 664#u32)).toOption.map List.length

end MachoCommandCases
