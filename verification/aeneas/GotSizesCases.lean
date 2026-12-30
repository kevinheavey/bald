import LayoutDyn
/-! A table of the GOT with thread-local words, `.plt` for IBT, the room of a copy, `.rela.dyn`, the interpreter, and the notes. -/
open Aeneas Aeneas.Std Result bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies
namespace GotSizesCases

/-- The records for an offset, a pair and the module of a program that the loader starts. It finds the first two names. -/
def GotThreadRecords : Option Nat :=
  match (count_tls_relocations uses ⟨⟨[]⟩,none,.from [(.TpOff (target 0),0#u64),(.TlsIndex (target 1),8#u64),(.TlsLdIndex,24#u64)] (by simp; scalar_tac),32#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
      false true ()).match with
  | .ok n => some n.val
  | _ => none
where
  target (n : Nat) : bald_got_key.GotTarget := .Global ⟨BitVec.ofNat 32 n⟩
  uses : core.ops.function.Fn Unit bald_got_key.GotTarget Bool :=
    let once : core.ops.function.FnOnce Unit bald_got_key.GotTarget Bool := ⟨fun _ _ => ok true⟩
    ⟨⟨once,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩

/-- `.plt` for two names whose code calls `.plt.sec`. -/
def LazyEntries : Option Nat :=
  match (lazy_entries {append_descriptions := false,secs := alloc.vec.Vec.new _,by_name := [],by_command := ⟨[]⟩} 6#u64 2#u64).match with
  | .ok (_,out) => (out.secs.val[0]?).map (·.size.val)
  | _ => none

/-- The room of a copy when a larger and a smaller object follow. -/
def CopyShared : List (Option Nat) := [12#u64,4#u64].map fun size =>
  match (Slot.fit ⟨0#usize,.Copy 0#usize,8#u64,8#u64,false,false⟩ size (.Copy 1#usize)).match with
  | .ok r => some r.size.val
  | _ => none

/-- `.rela.dyn` for three relocations. -/
def LoaderRecords : Option Nat :=
  match (bald_layout_dyn_sections.configure_dynamic_relocations {append_descriptions := false,secs := alloc.vec.Vec.new _,by_name := [],by_command := ⟨[]⟩} ⟨3#u64,none,.X86_64,false,false⟩).match with
  | .ok (_,out) => (out.secs.val[0]?).map (·.size.val)
  | _ => none

/-- The section for PT_INTERP when only inputs have one. -/
def InterpreterNamed : Option Nat :=
  let word : Slice Std.U8 := (Array.make 7#usize [46#u8,105#u8,110#u8,116#u8,101#u8,114#u8,112#u8]).to_slice
  let out : bald_layout_script_types.OutSecs := ⟨false,alloc.vec.Vec.new _,[(word,5#u32)],⟨[]⟩⟩
  match (bald_layout_dyn_sections.interpreter_header out none true).match with
  | .ok found => found.map (·.val)
  | _ => none

/-- The name of the section for packed relocations. -/
def RelativeNamed : Option (List Nat) :=
  match (bald_layout_dyn_sections.configure_relative_relocations {append_descriptions := false,secs := alloc.vec.Vec.new _,by_name := [],by_command := ⟨[]⟩} ⟨0#u64,some 8#u64,.X86_64,false,false⟩).match with
  | .ok (_,out) => (out.secs.val[0]?).map (·.name.val.map (·.val))
  | _ => none

private def nothing : bald_layout_script_types.OutSecs := {append_descriptions := false,secs := alloc.vec.Vec.new _,by_name := [],by_command := ⟨[]⟩}

private def note (r : Result (bald_layout_merge_types.OutputSectionId × bald_layout_script_types.OutSecs)) : Option (Nat × Nat) :=
  match r.match with
  | .ok (_,out) => (out.secs.val[0]?).map fun s => (s.size.val,s.align.val)
  | _ => none

/-- The note with 16 bytes of properties, with its alignment. -/
def PropertySeat : Option (Nat × Nat) := note (bald_layout_script_types.own_sections.properties_note nothing bald_elf_types.SHT_NOTE false 16#u64)

/-- The note with a build ID of 20 bytes, with its alignment. -/
def IdentitySeat : Option (Nat × Nat) := note (bald_layout_script_types.own_sections.build_id_note nothing false 20#u64)

end GotSizesCases
