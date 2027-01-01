import InputCachePatchPlan

/-! The verdict about a section of ten bytes that was recorded with eight. It has no room to grow, so there is none. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
namespace PlanVerdictCases

def verdict : Option (Option Nat) :=
  match (inspect ⟨fun _ _ => ok .Changed⟩ ⟨fun _ _ => ok none⟩ { check := .Hashed, flags := 2#u8, size := 8#u32, sechash := 1#u64, winhash := 1#u64 }
    { sechash := 2#u64, winhash := 1#u64, eligible := true, pad := true, executable := true, body := ⟨0#usize,10#usize⟩, rela := none,
      alloc := true, relocated := false, check := .Hashed } () ()).match with
  | .ok (some .Skip) => some (some 0)
  | .ok (some (.Defer _)) => some (some 1)
  | .ok (some (.Restore _)) => some (some 2)
  | .ok (some .Resize) => some (some 3)
  | .ok none => some none
  | _ => none

def PlanRoom := verdict

/-! The output part of a section at 40, for an input of twelve bytes. Slots are multiples of 16. -/

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
theorem room {T : Type} (l : List T) (h : l.length ≤ 12) : l.length ≤ Std.Usize.max := by scalar_tac
def vec {T : Type} (l : List T) (h : l.length ≤ 12 := by simp) : alloc.vec.Vec T := .from l (room _ h)
def bytes (n : Nat) (h : n ≤ 12 := by simp) : Slice Std.U8 := .from (List.replicate n 0#u8) (room _ (by simpa using h))

def record (size : Std.U32) (dels : List (bald_input_types.SectionId × alloc.vec.Vec (Std.U32 × Std.U32))) : bald_input_cache_fingerprint.PatchBlobView (σ := Unit) :=
  { window_proofs := (), aggregate_hash := 0#u64, branch_hash := 5#u64, tls_shape := 0#u64, notes := 0#u64, arch := .X86_64, shdr_hash := 0#u64, strtab_hash := 0#u64,
    incremental := true, has_dynsym := false, symtab_idx := none, masked_symtab_hash := 0#u64, out_symtab_off := 0#u64, out_dynsym_off := 0#u64, dynsym_slots := ⟨[]⟩,
    eh_struct_hash := 0#u64, eh_shndx := none, fdes := vec [], sym_sizes := vec [], sym_size_off := 0#usize, sym_slots := ⟨[]⟩, flags := .from [2#u8] (room _ (by simp)),
    sizes := vec [size], sizes_off := 0#usize, sechash_off := 0#usize, winhash_off := 0#usize, sechash := vec [0#u64], sechash_slot := vec [], winhash := vec [0#u64],
    window_slot := vec [], rela_snap := vec [], jobs := ⟨[]⟩, deletions := ⟨dels⟩, blob := bytes 0 }

def fresh : bald_input_fingerprint.Fingerprint :=
  { arch := .X86_64, size_relocations := false, branch_hash := 0#u64, shdr_hash := 0#u64, strtab_hash := 0#u64, masked_symtab_hash := 0#u64,
    symtab_idx := none, sym_sizes := vec [], eh := none, secs := vec [], patch_windows := none, window_proofs := vec [], rela_target := vec [],
    aggregate_hash := 0#u64, tls_shape := 0#u64, notes := 0#u64 }

def section_ (len : Std.Usize) : bald_input_fingerprint.SecFp :=
  { sechash := 2#u64, winhash := 1#u64, eligible := true, pad := true, executable := true, body := ⟨2#usize,len⟩, rela := none, alloc := true, relocated := false, check := .Hashed }

/-- The other functions are not asked. The first relocation has the type 1 and the offset 20, and a record and an offset are 0 otherwise. A size is the lowest byte that it has. -/
instance : Calls Unit where
  function0 _ _ := ok (some 1#u32)
  function1 d at_ := ok (some (if at_ = 0#usize then 20#u64 else if at_ = 16#usize then UScalar.cast .U64 (d.val[16]?.getD 0#u8) else 0#u64))
  function2 _ := fail .panic
  function3 _ := fail .panic
  function4 _ _ := fail .panic
  function5 _ := fail .panic
  function6 _ _ := fail .panic
  -- An input of eleven bytes has code that runs off the end of its section.
  function7 d := ok (d.val.length == 11)
  function8 _ fill _ := ok fill
  function9 _ _ _ := ok (some (vec []))
  function10 _ _ _ := ok true
  function11 _ := ok false
  function12 size := ok (some (UScalar.ofNatCore ((size.val / 17 + 1) * 16 % 2^64) (Nat.mod_lt _ (by decide))))
  function13 _ symbol := ok (some (UScalar.cast .Usize symbol))
  function14 _ := ok 0#usize
  function15 _ _ := ok (some ⟨some 3#usize,some 5#usize⟩)
  function16 _ s := ok (if s = (0#u32 : Std.U32) then .Ignored else if s = (3#u32 : Std.U32) then .Output else .Hashed)
  -- Section 1 has a recorded relocation of two bytes, all zero.
  function17 _ s := ok (some ⟨3#usize,if s = (1#u32 : Std.U32) then bytes 2 else bytes 0⟩)
  function18 _ := ok (some (record 10#u32 []))
  function19 r _ := match r with
    | .Decoded v => ok (some v.deref)
    | _ => fail .panic
  function20 _ _ _ := ok 0#u64
  -- The new input of twelve bytes has other section headers, that of nine bytes another section, and that of eight bytes other names.
  function21 d _ _ :=
    let other (n : Nat) : Std.U64 := if d.val.length == n then 1#u64 else 0#u64
    let two := if d.val.length == 9 then vec [section_ 10#usize,section_ 10#usize] else vec [section_ 10#usize]
    ok (some { fresh with
      shdr_hash := other 12
      strtab_hash := other 8
      secs := two
      patch_windows := some (if d.val.length == 9 then vec [.Explicit (vec []),.Explicit (vec [])] else vec [.Explicit (vec [])]) })
  function22 d := match d with
    | .Read v => ok v.deref
    | _ => fail .panic
  -- An output of eleven bytes has the input's, and one of ten where the section has no place.
  function23 _ _ _ place _ o := ok (if o.val.length == 11 || o.val.length == 10 && place.isNone then .Unchanged else .Changed)
  -- One transplant, whose old offset is the length of the body.
  function24 _ _ _ body := ok (some ⟨vec [⟨UScalar.cast .U32 (Slice.len body),0#u32,.Abs .B4⟩],vec []⟩)
  function25 _ _ := fail .panic
  function26 _ _ := fail .panic
  function27 i := ok (UScalar.cast .U32 i)
  function28 i := ok (UScalar.cast .U32 i)
  function29 _ := fail .panic
  function30 _ _ := fail .panic
  function31 _ := fail .panic
  function32 _ := ok false

/-- Size in the output, and what the copy or the resize says. -/
def told (o : OutputPatch) : Nat × List Nat := (o.size.val,match o.mode with
  | .Window _ z => [z.val]
  | .Gaps c z => [c.val.length,z.val]
  | .Resize n s t _ _ => [n.val,s.val] ++ t.val.map (·.old_offset.val)
  | .FieldWrites _ => [])

def kept (job : Std.U64) (len : Std.Usize) (dels : List (bald_input_types.SectionId × alloc.vec.Vec (Std.U32 × Std.U32))) (expected : Option (Nat × List Nat)) : Bool :=
  match (restored (record 8#u32 dels) (0#u32 : Std.U32) (section_ len) (40#u64,job) (.Explicit (vec [⟨4#usize,8#usize⟩]),.Changed) true).match with
  | .ok o => o.map told == expected
  | _ => false

/-- Another slot. -/
def KeptSlot : Bool := kept 10#u64 20#usize [] none
/-- Two bytes of ten are deleted, in the window from 4 to 8. -/
def KeptTail : Bool := kept 8#u64 10#usize [((0#u32 : Std.U32),vec [(4#u32,2#u32)])] (some (8,[2,0]))

def resized (size : Std.U32) (job : Std.U64) (len : Std.Usize) (expected : Option (Nat × List Nat)) : Bool :=
  match (grown (record size []) fresh (bytes 12) (0#usize,(0#u32 : Std.U32),section_ len) (40#u64,job) 100#usize
      (.from (List.replicate 80 0#u8) (by rw [List.length_replicate]; scalar_tac))).match with
  | .ok o => o.map (told ·.output) == expected
  | _ => false

def GrownSlot : Bool := resized 20#u32 20#u64 10#usize none
def GrownSize : Bool := resized 8#u32 8#u64 10#usize (some (8,[10,16,10]))
def GrownBody : Bool := GrownSize

/-- Where the relocation records of section 1 go in the cache, which starts at 100, and what goes there: they are now `records`. -/
def recorded (records : List Std.U8) (h : records.length ≤ 12 := by simp) : Option (Nat × List Nat) :=
  match (grown (record 8#u32 []) fresh (bytes 12) (0#usize,(1#u32 : Std.U32),{ section_ 10#usize with rela := some (.Decoded (vec records h)) }) (40#u64,8#u64) 100#usize
      (.from (List.replicate 80 0#u8) (by rw [List.length_replicate]; scalar_tac))).match with
  | .ok (some g) => match g.output.mode with
    | .Resize _ _ _ at_ copy => some (at_.val,copy.val.map (·.val))
    | _ => none
  | _ => none
def RecordsPlace : Bool := recorded [7#u8,9#u8] == some (103,[7,9])
def RecordsCopy : Bool := RecordsPlace
def RecordsLength : Bool := recorded [7#u8] == none

/-- Symbols 1 and 2 have new sizes, one smaller and one larger. The cache has the size of symbol `k` at `k`. -/
def sizeCommits : Option (List (Nat × Nat)) :=
  match (secs_symsize_commits 100#usize { record 10#u32 [] with sym_sizes := vec [3#u32,3#u32,3#u32] } { fresh with sym_sizes := vec [3#u32,1#u32,5#u32] }).match with
  | .ok (some all) => some (all.val.map fun c => (c.cache_offset.val,c.size.val))
  | _ => none
def SizeShrunk : Bool := sizeCommits == some [(101,1),(102,5)]
def SizePlace : Bool := SizeShrunk

/-! The step for a section of ten bytes with new contents and old relocation windows, which the output has at 40. -/

def renewed : Option (Nat × Nat) :=
  match (new_hashes (record 10#u32 []) 0#usize (section_ 10#usize) ⟨some 3#usize,some 5#usize⟩ 100#usize).match with
  | .ok (_,some h) => some (h.offset.val,h.value.val)
  | _ => none
def WindowRenewed : Bool := renewed == some (105,1)

/-- A record of the section, which is in the output. -/
def placed : bald_input_cache_fingerprint.PatchBlobView (σ := Unit) :=
  { record 10#u32 [] with jobs := ⟨[((0#u32 : Std.U32),(40#u64,10#u64))]⟩, winhash := vec [1#u64], flags := .from [3#u8] (room _ (by simp)) }

def planned : Option (Option Nat) :=
  match (planned_section (placed,{ fresh with rela_target := vec [none] },bytes 12,bytes 12) (0#usize,(0#u32 : Std.U32),section_ 10#usize,.Hashed)
      (.Explicit (vec [])) 100#usize true (vec [])).match with
  | .ok (some .Kept,all) => match all.val with
    | [part] => some (part.section_hash.map (·.offset.val))
    | _ => none
  | _ => none
def HashLost : Bool := planned == some (some 103)

/-! The step's note in the plan, and the loop over a section that no comparison needs. -/

def noted : Option (List Bool) :=
  match (note_section ⟨vec [],vec [],vec [false],vec [false],vec [],false,false,vec [],vec [],vec []⟩ 0#usize .Kept 0#usize 10#usize).match with
  | .ok plan => some plan.patched.val
  | _ => none
def PatchNoted : Bool := noted == some [true]

def looped : Option Nat :=
  match (planned_sections placed { fresh with rela_target := vec [none], secs := vec [section_ 10#usize] } (bytes 12) (bytes 12)
      (vec [.Explicit (vec [])]) 100#usize true).match with
  | .ok (some plan) => some plan.drifted.val.length
  | _ => none
def CheckAsked : Bool := looped == some 0

/-! The tables that follow the sections. -/

def windowed (relas : List (Std.U64 × Std.U64)) (h : relas.length ≤ 12 := by simp) : Option (List (Nat × Nat)) :=
  match (frame_windows (.from relas (room _ h)) 10#usize 30#usize).match with
  | .ok (some ws) => some (ws.val.map fun w => (w.start.val,w.end.val))
  | _ => none
/-- A field at 20 in the record at 10. -/
def FrameWindow : Bool := windowed [(20#u64,4#u64)] == some [(4,8),(10,14)]

def framed : Option (List (Option Nat)) :=
  match (frame_parts { record 10#u32 [] with fdes := vec [⟨2#u32,8#u32,some 40#u64⟩] } (0#usize,section_ 10#usize) (.from [⟨2#u32,8#u32⟩] (room _ (by simp)))
      (.from [] (room _ (by simp))) ⟨none,none⟩ 100#usize (vec [])).match with
  | .ok (.Ok _,all) => some (all.val.map fun p => p.output.map (·.src_off.val))
  | _ => none
def FramePlace : Bool := framed == some [some 4]

def FieldWidth : Bool :=
  match (frame_fields .X86_64 (.from (List.replicate 24 0#u8) (by rw [List.length_replicate]; scalar_tac))).match with
  | .ok (some fields) => fields.val.map (fun f => (f.1.val,f.2.val)) == [(20,8)]
  | _ => false

/-- The unwind section has records with another structure. -/
def RecordShape : Bool :=
  match (unwind_parts ({ record 10#u32 [] with eh_shndx := some (0#u32 : Std.U32) },
      { fresh with eh := some ⟨(0#u32 : Std.U32),1#u64,vec []⟩, secs := vec [section_ 10#usize], rela_target := vec [none] },bytes 12,bytes 12) 100#usize (vec [])).match with
  | .ok (.Err _,_) => true
  | _ => false

def moved : bald_input_fingerprint.Fingerprint :=
  { fresh with secs := vec [{ section_ 10#usize with rela := some (.Decoded (vec [])) }], rela_target := vec [some (0#u32 : Std.U32)] }

/-- The relocation windows of a section differ, which has its size and its place. -/
def RouteWindows : Bool :=
  match (rerouted { placed with winhash := vec [0#u64] } moved (bytes 12) 0#usize 100#usize true (vec [],vec [])).match with
  | .ok (.Err _,_,_) => true
  | _ => false

/-- The table's section was not written anew, and its windows differ. -/
def TableTarget : Bool :=
  match (relocation_parts ({ placed with winhash := vec [0#u64] },moved,bytes 12) (vec [0#usize]) (.from [false] (room _ (by simp))) 100#usize true
      (vec [],vec []) (vec [],vec [])).match with
  | .ok (.Err _,_) => true
  | _ => false

/-- The hashes that are written for the table of a section that was written anew, with their places. The table's own are 2 and 1. -/
def tableHashes : Option (List (Option (Nat × Nat) × Option (Nat × Nat))) :=
  match (relocation_parts ({ placed with winhash := vec [0#u64] },moved,bytes 12) (vec [0#usize]) (.from [true] (room _ (by simp))) 100#usize true
      (vec [],vec []) (vec [],vec [])).match with
  | .ok (.Ok _,_,_,_,parts) => some (parts.val.map fun m => (m.section_hash.map fun h => (h.offset.val,h.value.val),m.window_hash.map fun h => (h.offset.val,h.value.val)))
  | _ => none
def TableHash : Bool := tableHashes == some [(some (103,2),some (105,1))]
def TableWindows : Bool := tableHashes == some [(some (103,2),some (105,1))]

/-- What goes into the cache for relocation 1 of the records at 5 of a blob at 100, whose first and last of four words changed. -/
def rewords : Option (List (Nat × Nat)) :=
  match (route_checks (vec [⟨1#u32,Std.Array.make 4#usize [6#u32,7#u32,8#u32,9#u32],9#u8⟩]) 100#usize 0#u32 5#usize (vec [],vec [])).match with
  | .ok (.Ok _,checks,_) => some (checks.val.map fun c => (c.1.val,c.2.val))
  | _ => none
def RouteField : Bool := rewords == some [(137,6),(149,9)]
def RouteMask : Bool := RouteField

def field (entry : Std.U64) : Option (Option Nat) :=
  match (size_field (.from (List.replicate 48 0#u8) (by rw [List.length_replicate]; scalar_tac)) entry 0#u8 0#u64).match with
  | .ok (some f) => some (f.map (·.val))
  | _ => none
def SizeField : Bool := field 0#u64 == some (some 16)

def SizeSlot : Bool :=
  match (slot_write (.from (List.replicate 64 0#u8) (by rw [List.length_replicate]; scalar_tac)) (8#u64,some 1#usize) 0#u8 0#u64 7#u64).match with
  | .ok (some (some w)) => (w.output_offset.val,w.value.val) == (48,7)
  | _ => false

/-- A symbol whose size changed in a section that was not written anew. -/
def SizeSection : Bool :=
  match (size_writes { record 10#u32 [] with sym_sizes := vec [1#u32] } { fresh with sym_sizes := vec [2#u32], secs := vec [section_ 40#usize] }
      (.from (List.replicate 48 0#u8) (by rw [List.length_replicate]; scalar_tac)) 0#usize (.from [false] (room _ (by simp))) (bytes 12)).match with
  | .ok none => true
  | _ => false

/-- What is written for the second symbol, whose size changed from 0 to 5 and whose section was written anew. Its byte for type and binding is `info`. Its entry in
the symbol table is number 2 and the one in the dynamic table is number 1. Both tables start at 8 in the output. -/
def entries (info : Std.U8) : Option (List (Nat × Nat)) :=
  let pb := { record 10#u32 [] with
    sym_sizes := vec [0#u32,0#u32], sym_slots := ⟨[((1#u32 : Std.U32),(2#u32 : Std.U32))]⟩, dynsym_slots := ⟨[((1#u32 : Std.U32),(1#u32 : Std.U32))]⟩,
    has_dynsym := true, out_symtab_off := 8#u64, out_dynsym_off := 8#u64 }
  let input := List.replicate 30 0#u8 ++ [info,0#u8,1#u8] ++ List.replicate 9 0#u8 ++ [5#u8] ++ List.replicate 7 0#u8
  match (size_writes pb { fresh with sym_sizes := vec [0#u32,5#u32], secs := vec [section_ 48#usize,section_ 10#usize] }
      (.from input (by simp [input]; scalar_tac)) 0#usize (.from [false,true] (room _ (by simp))) (.from (List.replicate 120 0#u8) (by rw [List.length_replicate]; scalar_tac))).match with
  | .ok (some ws) => some (ws.val.map fun w => (w.output_offset.val,w.value.val))
  | _ => none
def SizeEntry : Bool := entries 16#u8 == some [(72,5),(48,5)]
def ExportedEntry : Bool := entries 16#u8 == some [(72,5),(48,5)]
/-- A local symbol. -/
def LocalEntry : Bool := entries 0#u8 == some [(72,5)]

/-- Other symbols, but for their sizes. -/
def SymbolShape : Bool :=
  match (symbol_part ({ record 10#u32 [] with symtab_idx := some (0#u32 : Std.U32) },{ fresh with masked_symtab_hash := 1#u64, secs := vec [section_ 10#usize] },
      bytes 12,bytes 12) (.from [] (room _ (by simp))) 100#usize (vec [])).match with
  | .ok (none,_) => true
  | _ => false

def built (n : Nat) (record : Nat := 1) (out : Nat := 12) (h : n ≤ 12 := by simp) (h' : record ≤ 12 := by simp) (h'' : out ≤ 12 := by simp) : Option Bool :=
  match (build_patch_file ⟨bytes record h',100#usize,0#usize,true⟩ ⟨toStr "",toStr "",false,0#u64,0#u64,0#u64,⟨⟨1#usize,by simp⟩⟩,0#usize⟩
      (.Read (vec (List.replicate n 0#u8) (by simpa using h))) 0#u64 none (bytes out h'')).match with
  | .ok file => some file.isSome
  | _ => none
def HeaderHash : Bool := built 12 == some false
/-- An input of ten bytes has a plan. -/
def OwnCode : Bool := built 10 == some true && built 11 == some false

def ComparedOutput : Bool :=
  match (build_patch_file.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call placed 1#usize).match with
  | .ok false => true
  | _ => false

/-- A section that is compared with the output, which has it as it is. -/
def ComparedFile : Bool :=
  match (planned_section (placed,{ fresh with rela_target := vec [none] },bytes 12,bytes 11) (0#usize,(0#u32 : Std.U32),section_ 10#usize,.Output)
      (.Explicit (vec [])) 100#usize true (vec [])).match with
  | .ok (some .Nothing,_) => true
  | _ => false

/-- The second section keeps its size of ten, the third grows from eight to ten. The cache holds the sizes of both. -/
def SizeCursor : Bool :=
  let pb := { record 8#u32 [] with jobs := ⟨[((2#u32 : Std.U32),(40#u64,8#u64))]⟩, flags := .from [3#u8,3#u8,3#u8] (room _ (by simp)) }
  let pb := { pb with sizes := vec [0#u32,10#u32,8#u32], sechash := vec [0#u64,2#u64,0#u64], winhash := vec [1#u64,1#u64,1#u64] }
  match (planned_sections pb { fresh with rela_target := vec [none,none,none], secs := vec [section_ 10#usize,section_ 10#usize,section_ 10#usize] } (bytes 12)
      (.from (List.replicate 80 0#u8) (by rw [List.length_replicate]; scalar_tac)) (vec [.Explicit (vec []),.Explicit (vec []),.Explicit (vec [])]) 100#usize true).match with
  | .ok (some plan) => plan.sizes.val.map (fun c => (c.cache_offset.val,c.size.val)) == [(104,10)]
  | _ => false

/-- What needs a record, one record for each section, the same names, and one hash over the sections that may not change. -/
def EmptyRecord : Bool := built 10 (record := 0) (h' := by omega) == some false
def SectionCount : Bool := built 9 == some false
def NameHash : Bool := built 8 == some false
def AggregateHash : Bool := built 10 == some true
/-- The output is not asked for code that runs off the end of its section. -/
def OwnBytes : Bool := built 10 (out := 11) == some true
/-- No unwind record changed. -/
def FramesAsked : Bool := built 10 == some true

def AggregateOnly : Bool :=
  match (build_patch_file.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call placed 3#usize).match with
  | .ok false => true
  | _ => false

/-- The hashes of a section and of its windows, each at its own offset. -/
def hashes (pb : bald_input_cache_fingerprint.PatchBlobView (σ := Unit)) : Option (Option (Nat × Nat) × Option (Nat × Nat)) :=
  match (new_hashes pb 0#usize (section_ 10#usize) ⟨some 3#usize,some 5#usize⟩ 100#usize).match with
  | .ok (a,b) => some (a.map fun h => (h.offset.val,h.value.val),b.map fun h => (h.offset.val,h.value.val))
  | _ => none
def SectionRenewed : Bool := hashes (record 10#u32 []) == some (some (103,2),some (105,1))
def WindowOffset : Bool := SectionRenewed
def WindowField : Bool := SectionRenewed
/-- Only the section changed. -/
def WindowChange : Bool := hashes placed == some (some (103,2),none)

/-- What the step says about section `i` of ten bytes, for an output of `out` bytes. -/
def outcome (pb : bald_input_cache_fingerprint.PatchBlobView (σ := Unit)) (i : Std.Usize) (s : Std.U32) (out : Nat) (h : out ≤ 12 := by simp) : Option Nat :=
  match (planned_section (pb,{ fresh with rela_target := vec [none,none] },bytes 12,bytes out h) (i,s,section_ 10#usize,.Output) (.Explicit (vec [])) 100#usize true (vec [])).match with
  | .ok (some p,_) => match p with
    | .Nothing => some 0
    | .Defer .Relocations => some 1
    | .Defer .Symbols => some 2
    | .Defer .Frames => some 3
    | .Unplaced => some 4
    | .Kept => some 5
    | .Grown .. => some 6
  | _ => none
def ComparedPlace : Bool := outcome placed 0#usize 0#u32 10 == some 5
def TableFrames : Bool := outcome placed 0#usize 0#u32 12 == some 5
def SymbolTable : Bool := outcome { placed with symtab_idx := some (0#u32 : Std.U32) } 0#usize 0#u32 12 == some 2
/-- The second section has a record of its own. -/
def second : bald_input_cache_fingerprint.PatchBlobView (σ := Unit) :=
  let pb := { record 10#u32 [] with jobs := ⟨[((1#u32 : Std.U32),(40#u64,10#u64))]⟩, flags := .from [0#u8,3#u8] (room _ (by simp)) }
  { pb with sizes := vec [0#u32,10#u32], sechash := vec [0#u64,0#u64], winhash := vec [9#u64,1#u64] }
def FlagIndex : Bool := outcome second 1#usize 1#u32 12 == some 5
def RecordedWindows : Bool := FlagIndex

def SkipNoted : Bool :=
  match (note_section ⟨vec [],vec [],vec [false],vec [false],vec [],false,false,vec [],vec [],vec []⟩ 0#usize .Nothing 0#usize 10#usize).match with
  | .ok plan => plan.drifted.val.length == 0
  | _ => false

def KeptPlace : Bool :=
  match (restored (record 10#u32 []) (0#u32 : Std.U32) (section_ 10#usize) (40#u64,10#u64) (.Explicit (vec []),.Changed) true).match with
  | .ok (some o) => o.out_off.map (·.val) == some 40
  | _ => false

/-- The loop does not end before the third section. -/
def EarlyEnd : Bool := SizeCursor

end PlanVerdictCases
