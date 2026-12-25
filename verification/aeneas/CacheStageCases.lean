import InputCacheFormat

/-! A small cache with one input, written, damaged and read. The hash is the sum of the bytes. -/
open Aeneas Aeneas.Std Result bald_input_cache_format
namespace CacheStageCases
set_option linter.unusedVariables false

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
instance : Calls Unit where
  function0 _ := ok 24#usize
  function1 _ := ok 8#usize
  function2 s := ok (UScalar.ofNatCore ((s.val.foldl (fun n b => n + b.val) 0) % 2 ^ 128) (Nat.mod_lt _ (by decide)))
  function3 := ok
  function4 := ok
  function5 := ok 9#u64
  function6 _ _ _ := fail .panic

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def bytes (n : Nat) : Slice Std.U8 := Slice.from ((List.replicate n 0#u8).take 9000) (by have := List.length_take_le 9000 (List.replicate n 0#u8); scalar_tac)
def edit (s : Slice Std.U8) (at_ : Nat) (b : Std.U8) : Slice Std.U8 := Slice.from (s.val.set at_ b) (by simp)
def zeros (n : Std.Usize) : Std.Array Std.U8 n := .from (List.replicate n.val 0#u8) (by simp)

/-- An input whose path is the magic number of the file. Its patch is the byte after it. -/
def record : CacheEntryRecord := ⟨0#usize,8#usize,1#u64,2#u64,3#u32,4#u32,5#u32,6#u64,0#usize,7#u64,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,
  0#usize,0#usize,8#usize,1#usize⟩
def entry : Result (Slice Std.U8) := do
  let (_,d) ← record.encode_at (edit (edit (bytes 8608) 0 1#u8) 8 5#u8) 0#usize
  let (_,d) ← CacheEntryRecord.seal_at (σ := Unit) d 0#usize none
  ok d
def read (at_ : Nat) (b : Std.U8) : Option (Option (Option (Nat × Nat))) := got do
  let d ← entry
  let row ← row_at (σ := Unit) (edit d at_ b) 0#usize
  ok (row.map (·.map fun r => (r.record.stamp.val,r.checks.patch.val)))

/-- The stamp and the checksum of the patch, as written. -/
def EntryStamp := read 0 1#u8
def PUB5 := read 0 1#u8
def EntryPatch := read 0 1#u8
/-- Another path. -/
def EntryPath := read 0 2#u8

def patch (check : Std.U32) : Option Bool := got do
  let empty := bytes 0
  let v : EntryView (σ := Unit) := ⟨0#u32,check,0#u64,0#u64,0#u32,0#u32,0#u32,0#u64,0#u64,⟨.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩,0#u32,(),
    empty,empty,edit (bytes 1) 0 5#u8,(),0#usize,0#usize,0#usize,()⟩
  v.patch_intact
def PatchDamaged := patch 6#u32

/-- Notes at 44 of a file whose checksum at 40 is zero. -/
def NotesDamaged := got do
  let r ← sealed_notes (σ := Unit) (edit (bytes 46) 45 3#u8) 44#usize 2#usize
  ok (r.val.map (·.val))

def TablesKeys := got do
  let r ← bald_input_cache_check.table_check (σ := Unit) 1#u32 2#u32 (Std.Array.make 2#usize [bytes 0,bytes 0])
  ok r.val

def set (d : Slice Std.U8) (x : Nat × Nat) := edit d x.1 (UScalar.ofNatCore (x.2 % 256) (Nat.mod_lt _ (by decide)))
/-- A file without inputs: the bytes set here, and the checksum that fits. -/
def empty : Result (Slice Std.U8) := do
  let magic := [66,65,76,68,72,67,71,0,152,0,0,0,24].zipIdx.map fun (b,i) => (i,b)
  let length := [(24,8456 % 256),(25,8456 / 256)]
  let revision := (List.range 16).map fun i => (232 + i,255)
  let d := (magic ++ length ++ revision ++ [(104,9),(100,2)]).foldl set (bytes 8456)
  let check ← CacheHeader.static_check (σ := Unit) d
  ok (((List.range 4).map fun i => (60 + i,check.val / 256 ^ i)).foldl set d)
def opened (at_ : Nat) (b : Std.U8) := got do
  let d ← empty
  let h ← CacheHeader.decode_prefix (σ := Unit) (edit d at_ b) 8456#usize
  ok (h.map fun h => (h.notes_len.val,h.build_id_kind.val))
def HeaderKind := opened 0 66#u8
/-- A damaged key. -/
def HeaderKeys := opened 300 1#u8

/-- The second of two keys. -/
def KeysWritten := got do
  let d ← CacheHeader.encode_prefix_loop ⟨⟨.from [7#u64,8#u64] (by simp; scalar_tac),0⟩,0#usize⟩ (bytes 300)
  ok (d.val.getD 256 0#u8).val

/-- A digest that is there, but counts as absent. -/
def DigestKind := got do
  let o ← bald_cache_output_identity.OutputDigest.decode (.from ((List.replicate 40 0#u8).set 20 1#u8) (by simp))
  ok (o.map (·.isSome))


/-! ### Notes -/

/-- The checksum that `seal_notes` puts at 40 for the notes 1, 2, 3 at the end of a file. -/
def NotesSealed := got do
  let d := [(72,8456 % 256),(73,8456 / 256),(80,3),(8456,1),(8457,2),(8458,3)].foldl set (bytes 8459)
  let (o,e) ← seal_notes (σ := Unit) d
  ok (o.map fun _ => (List.range 4).map fun i => (e.val.getD (40 + i) 0#u8).val)

/-- A file note whose path is the byte 65, in 40 bytes after the counts. -/
def note : Result (Slice Std.U8) := do
  let (_,d) ← bald_input_cache_notes.encode_note (edit (bytes 56) 0 1#u8) 16#usize ⟨.from [65#u8] (by simp; scalar_tac),4#u64,⟨5#u64,3#u32⟩,6#u64⟩
  ok d
def stamp := got do
  let d ← note
  let (v,_) ← bald_input_cache_notes.CacheNotesCursor.next_note ⟨d,100#usize,16#usize⟩
  ok (v.map fun v => (v.stamp.val,v.size.val,v.path_field_offset.val))
def NoteRead := stamp
def NoteWritten := stamp
/-- One note is as long as the notes have to be, two are too long. -/
def NotesShort := got do
  let d ← note
  let o ← bald_input_cache_notes.DecodedCacheNotes.decode (edit (bytes 48) 0 1#u8) 0#usize
  let t ← bald_input_cache_notes.DecodedCacheNotes.decode (edit d 0 2#u8) 0#usize
  ok (o.isSome,t.isSome)

/-- Certify a command with the hashes of a link. -/
def certified (full churn command : Std.U64) (h : command.val ≠ 0) : Option Nat :=
  let run := do
    let stamp ← recorded.StrictChurn.from_hashes full churn
    recorded.StrictChurn.for_command stamp (some ⟨⟨command,h⟩⟩)
  match run.match with
  | .ok found => found.map fun r => r.inner.val.val
  | _ => none

/-- A link whose hashes differ. -/
def StampChurn := certified 5#u64 6#u64 5#u64 (by simp)
/-- Another command. -/
def StampCommand := certified 5#u64 5#u64 7#u64 (by simp)

/-- Where a patch of the header goes, and its first byte and the ninth. -/
def headerPatch {N : Std.Usize} (r : Result (CacheHeaderPatch N)) : Option (Nat × Nat × Nat) :=
  (got r).map fun p => (p.offset.val,(p.bytes.val.getD 0 0#u8).val,(p.bytes.val.getD 8 0#u8).val)
def PatchStrict := headerPatch (CacheHeader.args_hash_patch 5#u64)
def PatchRename := headerPatch (CacheHeader.rename_args_hash_patch 5#u64)
def PatchIdentity := headerPatch (CacheHeader.output_identity_patch ⟨3#u64,4#u64,5#u64,6#u64,7#u64,none⟩)
def PatchTimes := headerPatch (CacheHeader.output_times_patch 5#u64 6#u64)

end CacheStageCases
