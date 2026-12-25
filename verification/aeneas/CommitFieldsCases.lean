import FastRelinkCommit

/-! The writes for one input whose section has another size and now one relocation byte. -/
open Aeneas Aeneas.Std Result bald_fast_relink_commit bald_input_cache_patch
namespace CommitFieldsCases

instance : Foreign Unit := ⟨fun _ => Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
/-- The note is at 100. -/
instance : Calls Unit where
  function0 _ := ok 10#usize
  function1 _ := ok 20#usize
  function2 _ := ok 30#usize
  function3 _ := ok 100#usize
  function4 _ := ok 108#usize
  function5 _ := ok 116#usize

def vec {T : Type} (l : List T) (h : l.length ≤ 12 := by simp) : alloc.vec.Vec T := .from l (by scalar_tac)

def file : PatchFile (σ := Unit) :=
  { protected_tails := vec [], route_changes := vec [], member_drifts := none, branches_changed := false, symbol_sizes_changed := false, path := "", data := .Read (vec []),
    input_size := 1#u64, secs := vec [⟨some ⟨none,0#u64,0#usize,.Resize 0#u64 0#u64 (vec []) 7#usize (vec [9#u8])⟩,some ⟨5#usize,3#u64⟩,none⟩], drifted := vec [],
    symsize_commits := vec [⟨6#usize,4#u32⟩], note := (), entry_mtime_off := 40#usize, new_chash := 2#u64, new_patch_check := 0#u32, additional_checks := vec [], key_renames := vec [],
    verified_time := none }

/-- The places that were written with the first byte for each, and whether all went well. The write to 7 fails. -/
def log : Option (List (Nat × Nat) × Bool) :=
  let write : core.ops.function.FnMut (List (Nat × Nat)) (Std.Usize × Slice Std.U8) Bool :=
    ⟨⟨fun _ _ => fail .panic⟩,fun done w => ok (w.1 != 7#usize,done ++ [(w.1.val,(w.2.val.headD 0#u8).val)])⟩
  match (write_patch_fields write { lld := true, metadata := none, originals := vec [], repairs := vec [], code_rewrites := vec [], files := vec [file], build_id := none } []).match with
  | .ok (valid,done) => some (done,valid)
  | _ => none
def CommitHash : Bool := (log.map (·.1)).any (·.contains (116,2))
def CommitSize : Bool := (log.map (·.1)).any (·.contains (6,4))
def CommitRecords : Bool := log.map (·.2) == some false

end CommitFieldsCases
