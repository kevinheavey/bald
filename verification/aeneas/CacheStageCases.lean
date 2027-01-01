import InputCacheWriter

/-! A small cache with one input, written, damaged and read. The hash is the sum of the bytes. -/
open Aeneas Aeneas.Std Result bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
namespace CacheStageCases
set_option linter.unusedVariables false

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
/-- As many values as wanted, if there are so many. -/
def exactly {T : Type} (N : Std.Usize) (l : List T) : Result (Std.Array T N) := if h : l.length = N.val then ok (.from l h) else fail .panic
def slice {T : Type} (l : List T) : Result (Slice T) := if h : l.length ≤ Std.Usize.max then ok (.from l h) else fail .panic
/-- The parts one after the other, each from its start to the next one. -/
def parts {P : Type} (I : parallel.Parts P) (n : Nat) (p : P) : Nat → Slice Std.U8 → Result (core.result.Result Unit Std.Str × Slice Std.U8)
  | 0, d => ok (.Ok (),d)
  | k+1, d => do
    let i : Std.Usize := UScalar.ofNatCore ((n - (k+1)) % 2 ^ 32) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]))
    let s ← I.start p i
    let e ← if k = 0 then ok d.val.length else do let j ← i + 1#usize; let e ← I.start p j; ok e.val
    let t ← slice ((d.val.drop s.val).take (e - s.val))
    let (r,t) ← I.fill p i t
    let d ← slice (d.val.take s.val ++ t.val ++ d.val.drop e)
    match r with
    | .Ok _ => parts I n p k d
    | .Err x => ok (.Err x,d)
instance : Calls Unit where
  function0 inst a f := do
    let l ← a.val.mapM fun x => do let (y,_) ← inst.call_mut f x; ok y
    exactly _ l
  function1 _ := ok 24#usize
  function2 _ := ok 8#usize
  function3 _ := ok 8#usize
  function4 f x := f x
  function5 f x := do let y ← f x; ok (y,f)
  function6 s := slice (s.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩)
  function7 f x := f x
  function8 f x := do let y ← f x; ok (y,f)
  function9 _ := ok true
  function10 _ _ _ := ok (Slice.new _)
  function11 s := ok (UScalar.ofNatCore ((s.val.foldl (fun n b => n + b.val) 0) % 2 ^ 128) (Nat.mod_lt _ (by decide)))
  function12 := ok 9#u64
  function13 := ok
  function14 := ok
  function15 _ _ _ t := ok (.Ok (),t)
  function16 I _ d n p := parts I n.val p n.val d

/-- Whether a step that yields nothing succeeded. -/
def succeeded (r : core.result.Result Unit bald_failure.Failure) : Option Unit := match r with | .Ok u => some u | .Err _ => none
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
  ok (succeeded o |>.map fun _ => (List.range 4).map fun i => (e.val.getD (40 + i) 0#u8).val)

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

/-! ### The places and tables of an input -/

open bald_input_cache_image
def input : bald_input_cache_records.Record (σ := Unit) :=
  { path := toStr "ab", size := 1#u64, mtime_ns := 2#u64, stamp := 3#u32, nsyms := 4#u32, first_global := 5#u32, strtab_len := 6#u64, symtab_hash := 7#u64,
    «meta» := Slice.new _, sig := Slice.new _, seclens := Slice.new _, gcpre := none, mergescan := alloc.vec.Vec.new _, data := Slice.new _, jobs := alloc.vec.Vec.new _,
    «opaque» := Slice.new _, deletions := alloc.vec.Vec.new _, sym_slots := alloc.vec.Vec.new _, fde_slots := alloc.vec.Vec.new _, dynsym_slots := alloc.vec.Vec.new _ }
def one : Slice (bald_input_cache_records.Record (σ := Unit)) := .from [input] (by simp; scalar_tac)
/-- 1 byte of the GC table, 2 of merged fragments and 3 of the patch. -/
def encoded : core.ops.function.FnMut Unit (bald_input_cache_records.Record (σ := Unit)) (Option (Encoded Unit)) :=
  { FnOnceInst := ⟨fun _ _ => ok (some ⟨(),1#usize,2#usize,3#usize⟩)⟩, call_mut := fun _ _ => ok (some ⟨(),1#usize,2#usize,3#usize⟩,()) }
def places (paths : Std.Usize) := place (σ := Unit) encoded one paths ()
def blank (n : Nat) : Slice Std.U8 := .from ((List.replicate n 0#u8).take 9000) (by have := List.length_take_le 9000 (List.replicate n 0#u8); scalar_tac)
def at_ (d : Slice Std.U8) (a n : Nat) : List Nat := ((d.val.drop a).take n).map (·.val)

/-- Where the last table ends. -/
def ImageOrder := got do
  let o ← places 100#usize
  ok (o.map (·.2.val))

/-- Where the entry says that the merged fragments are, and the path. -/
def ImageEntry := got do
  let o ← places 8608#usize
  match o with
  | none => ok none
  | some (rows,_) =>
    let (o,d) ← write_entries (σ := Unit) (blank 8700) one rows.deref 8608#usize
    ok (succeeded o |>.map fun _ => (at_ d (8456 + 120) 3,at_ d 8608 2))

def fills : core.ops.function.FnOnce Nat (Slice Std.U8) (core.result.Result Unit bald_failure.Failure × Slice Std.U8) :=
  ⟨fun n t => ok (.Ok (),.from (t.val.map fun _ => ⟨BitVec.ofNat 8 n⟩) (by simp))⟩
/-- The encoded tables in the part of the file that starts at 8616. -/
def ImageCopy := got do
  let o ← places 8608#usize
  match o.bind fun x => x.1.val.head? with
  | none => ok none
  | some row =>
    let (o,d) ← fill (σ := Unit) fills fills fills (blank 48) 8616#usize input row 7 8 9
    ok (succeeded o |>.map fun _ => at_ d 24 20)

/-! ### Merged fragments -/

open bald_input_cache_merge_scan
def fitted {T : Type} (w : List T) : Slice T := if h : w.length ≤ Usize.max then Slice.from w h else Slice.new _

/-- One fragment, two long lengths and an offset table of two words. -/
def part (order : Nat) (hashed2 : Bool) : MergeScanSec :=
  { shndx := (7#u32 : Std.U32), offsets := fitted [0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8], long := fitted (List.replicate 2 (Array.repeat 8#usize 3#u8)),
    order := fitted (List.replicate order (Array.repeat 2#usize 5#u8)), frags := fitted [Array.repeat 20#usize 9#u8], hashed2 }

def planOf (secs : List MergeScanSec) : Option (Option Nat) :=
  match (MergeScanEncodePlan.new (fitted secs)).match with
  | .ok p => some (p.map (·.encoded_len.val))
  | _ => none

def PlanLength := planOf [part 1 true]
def PlanOrder := planOf [part 2 true]

/-- Some bytes of the blob. -/
def stored (secs : List MergeScanSec) (size : Std.Usize) (spots : List Nat) : Option (List Nat) :=
  match (MergeScanEncodePlan.encode_into ⟨fitted secs,1#u32,8#u32,size⟩ (fitted (List.replicate size.val 0xa5#u8))).match with
  | .ok (.Ok _,b) => some (spots.map fun i => (b.val.getD i 0#u8).val)
  | _ => none

/-- The top byte of the width tag needs the second hash of every section. -/
def BlobTag := stored [part 1 true,part 1 false] 128#usize [4,7]

/-- The numbers of fragments and long lengths, then the first long byte and the padding. -/
def OPT2 := stored [part 1 true] 68#usize [12,16,28,66]

/-- A buffer one byte longer than the plan. -/
def BlobLength : Option Bool :=
  match (MergeScanEncodePlan.encode_into ⟨fitted [part 1 true],1#u32,8#u32,68#usize⟩ (fitted (List.replicate 69 0#u8))).match with
  | .ok (r,_) => some (succeeded r).isSome
  | _ => none

/-! ### The whole file -/

/-- 1 byte of the GC table, one section of merged fragments and 3 bytes of the patch. -/
def planned : core.ops.function.FnMut Unit (bald_input_cache_records.Record (σ := Unit)) (Option (Encoded EntryPlan)) :=
  let plan : Result (Option (Encoded EntryPlan)) := do
    let p ← MergeScanEncodePlan.new (fitted [part 1 true])
    ok (p.map fun p => ⟨⟨none,p⟩,1#usize,p.encoded_len,3#usize⟩)
  { FnOnceInst := ⟨fun _ _ => plan⟩, call_mut := fun _ _ => do let p ← plan; ok (p,()) }
/-- A note of a file that may have changed while it was read. -/
def racy : bald_input_note.Note (σ := Unit) := ⟨"a",4#u64,⟨5#u64,3#u32⟩,true,Slice.new _,true,.Missing⟩
/-- What the image of one input with this note is written from. -/
def image : Result (Option (bald_input_cache_writer.Image (σ := Unit))) := do
  let o ← place (σ := Unit) planned one 8608#usize ()
  ok (o.map fun (rows,e) =>
    let identity : bald_cache_output_identity.CacheOutputIdentity := ⟨3#u64,4#u64,5#u64,6#u64,7#u64,none⟩
    let header : CacheHeader := ⟨zeros _,zeros _,none,1#usize,1#u64,2#u64,none,identity,e,56#usize,0#u64,0#u32,0#u8,true,false,false⟩
    ⟨header,.from (List.replicate (1026#usize : Std.Usize).val 0#u64) List.length_replicate,.from [racy] (by simp; scalar_tac),.from [6#u64] (by simp; scalar_tac),
      Slice.new _,Slice.new _,one,rows.deref,.from [none] (by simp; scalar_tac),⟨true,true,0#u64,none⟩,8608#usize,1#usize⟩)

/-- Sealing gives the only entry of a file its checksum. -/
def WriterSeals := got do
  let d ← slice (blank 8608).val
  let (r,e) ← «seal» (σ := Unit) (edit d (8456 + 20) 1#u8) 1#usize 5#u32
  match r with
  | .Ok _ => ok (some (at_ e (8456 + 44) 4))
  | .Err _ => ok none
/-- The stamp that is kept of the note. -/
def WriterStamp := got do
  let (n,_) ← Image.front.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4NoteShared6U64CacheNoteRecord.call_mut (σ := Unit) () (racy,6#u64)
  ok n.time.stamp.val
/-- Where the merged fragments are, which start with the number of their sections. -/
def WriterTables := got do
  let o ← image
  match o with
  | none => ok none
  | some image =>
    let (r,d) ← image.tables (blank (image.header.notes_offset.val + 56))
    match r with
    | .Ok _ => ok (some ((d.val.drop 8616).findIdx (·.val = 1)))
    | .Err _ => ok none

/-- An object and a member of an archive get the path "x", if they may. -/
def RenamedMember := got do
  let member := { input with path := toStr "a(b)" }
  let find : core.ops.function.FnMut Unit (bald_input_cache_records.Record (σ := Unit)) (Option Str) :=
    ⟨⟨fun _ _ => ok (some (toStr "x"))⟩,fun _ _ => ok (some (toStr "x"),())⟩
  let l ← slice [input,member]
  let l ← bald_input_cache_records.rename_members find l ()
  ok (l.val.map fun r => r.path.val.map (·.val))

/-- Two items of four bytes from 1 on, and where the next table starts. -/
def GcTable := got do
  let l ← slice ((List.range 10).map fun n => (UScalar.ofNatCore (n % 256) (Nat.mod_lt _ (by decide)) : Std.U8))
  let (t,next) ← bald_cache_gc_codec.table l 1#usize 2#usize 4#usize
  ok (t.map (·.val.map (·.val)),next.val)

/-- Header revisions for GNU and LLD mode. -/
def GcRevision := got do
  let gnu ← bald_cache_gc_codec.revision false
  let lld ← bald_cache_gc_codec.revision true
  ok (gnu.val,lld.val)

end CacheStageCases
