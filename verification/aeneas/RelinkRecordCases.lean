import FastRelinkCache

/-! A command, an input and an output that changed in one respect. -/
open Aeneas Aeneas.Std Result bald_fast_relink_cache
namespace RelinkRecordCases

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
instance : Calls Unit := by constructor <;> intros <;> exact fail .undef

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- The exact hash is another one. -/
def RelinkCommandAny : Option Bool :=
  (value (manifest.CommandMatch.check (.Strict ⟨⟨7#u64,by decide⟩⟩) 9#u64 0#u64)).map fun
    | .Ok .Strict => true
    | _ => false

def input : bald_fast_relink_plan.input.FileCheck :=
  { cache_path := toStr "a.o", path := toStr "a.o", disk_path := .Borrowed (toStr "a.o"), renamed := false,
    size := 8#u64, mtime_ns := 5#u64, stamp := 3#u32, chash := 6#u64, fields := (), path_field_off := 0#usize }

/-- A read that ended early, with the recorded hash. -/
def RelinkShortRead : Option Bool :=
  (value (bald_fast_relink_inspect.contents .SameSize input 4#u64 6#u64)).map fun
    | .Recorded => true
    | _ => false

/-- The file was replaced, and its modification time put back. -/
def RelinkStamp : Option Bool :=
  (value (bald_fast_relink_sweep.judge input 8#u64 ⟨5#u64,4#u32⟩)).map fun
    | .Unchanged => true
    | _ => false

def bytes : Slice Std.U8 := (Std.Array.empty Std.U8).to_slice

def cached : bald_input_cache_format.Loaded :=
  { entries := bytes, generation := Std.Array.repeat 16#usize 0#u8,
    code_root := Std.Array.repeat 16#usize 0#u8, elf_state := none, index := (), key_check := 0#u32, args_hash := 7#u64,
    rename_args_hash := 0#u64, strict_churn := (), out_size := 8#u64, out_mtime_ns := 5#u64, out_ino := 1#u64,
    out_dev := 1#u64, out_ctime_ns := 6#u64, out_digest := none, note_region := ⟨bytes,0#usize⟩, base := 0#usize,
    file := ⟨0#u64,0#u64,0#u64,0#u64⟩, bid_off := 0#u64, bid_len := 0#u32, bid_kind := 0#u8, incremental := true,
    recent_relink := false, size_relocations := false }

/-- The output is the same file, but shorter. -/
def RelinkOutputSize : Option Bool :=
  value (bald_input_cache_io.is_loaded_output cached ⟨(),⟨4#u64,5#u64,1#u64,1#u64⟩,6#u64⟩ false none)

/-- The output has not changed. -/
def RelinkOutputSame : Option Bool :=
  value (bald_input_cache_io.is_loaded_output cached
    ⟨(),⟨cached.out_size,cached.out_mtime_ns,cached.out_ino,cached.out_dev⟩,cached.out_ctime_ns⟩ false none)

/-- The second of two renamed inputs changed. -/
def RelinkPlaces : Option (List Nat) :=
  (value (bald_fast_relink_inspect.sorted (R := Unit) (C := Unit) (.from [.Same (),.Changed ()] (by simp; scalar_tac)))).map
    fun (_,changed) => changed.val.map (·.1.val)

/-- A file is there that the link had looked for in vain. -/
def RelinkAppeared : Option Bool :=
  (value (bald_fast_relink_sweep.changed ⟨.new _,.new _,.new _,none,false⟩ (some (.new _)) false)).map Option.isSome

def exact : core.cmp.Eq Std.U64 := { partialEqInst := core.cmp.PartialEqU64 }
def copy : core.marker.Copy Std.U64 := ⟨core.clone.CloneU64⟩
def hash : core.hash.Hash Std.U64 := ⟨fun _ _ s => ok s⟩
def always : core.ops.function.Fn Unit (Std.U64 × Std.U64) Bool :=
  let once : core.ops.function.FnOnce Unit (Std.U64 × Std.U64) Bool := ⟨fun _ _ => ok false⟩
  ⟨⟨once,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩

def slice {T : Type} (a b : T) : Slice T := .from [a,b] (by simp; scalar_tac)

/-- Two inputs would both be under the name 9. -/
def RelinkOneName : Option Bool :=
  (value (manifest.paired copy exact hash always (slice (1#u64,0#usize) (2#u64,0#usize)) (slice 9#u64 9#u64) ())).map Option.isSome

/-- The second input is gone, and the first is still there. -/
def RelinkGone : Option (List (Option Nat)) :=
  (value (manifest.fates copy exact hash exact hash (slice 1#u64 2#u64) (slice 5#u64 6#u64) ⟨[(5#u64,7#u64)]⟩)).map
    fun fates => fates.entries.map fun entry => entry.2.map (·.val)

/-- The second input has a new name. -/
def RelinkListed : Option (List (String × String)) :=
  (value (manifest.rename_direct (slice (toStr "a.o",0#usize) (toStr "b.o",8#usize)) (slice (toStr "a.o") (toStr "c.o"))
    ⟨.new _,.new _,.new _,0#u64,0#u64⟩)).map fun plan => plan.renamed.val

/-- One input has new bytes. -/
def RelinkHanded : Option Bool :=
  (value (retry.verdict ⟨none,.new _,none,false,.new _⟩ (.from [⟨"a.o","a.o",bytes,1#u64,none,none,none⟩] (by simp; scalar_tac)))).map fun
    | .Changed _ => true
    | _ => false

end RelinkRecordCases
