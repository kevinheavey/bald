import MachoUnwindWrite

/-! Small unwind tables, frames and lists of entries. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
namespace MachoUnwindCases

section
abbrev Item := bald_macho_unwind_table.UnwindEntry

def items : core.iter.traits.iterator.Iterator (List Item) Item where
  next
    | [] => ok (none,[])
    | x :: rest => ok (some x,rest)

def list : core.iter.traits.collect.IntoIterator (List Item) Item (List Item) where
  iteratorInst := items
  into_iter := ok

/-- Refuse the first entry that differs from the expected order. -/
def expect : core.ops.function.FnMut (List Nat) Item Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut
    | n :: rest, x => if x.encoding.val = n then ok ((),rest) else fail .panic
    | [], _ => fail .panic

def sent (kept added : List Item) (order : List Nat) : Option Nat :=
  match (merge_prefix list items expect kept ⟨added,none⟩ order).match with
  | .ok rest => some (rest.1.iter.length + (rest.1.peeked.bind id).toList.length)
  | _ => none

def UnwindTie := sent [⟨4#u32,1#u32,none⟩] [⟨4#u32,2#u32,none⟩,⟨5#u32,3#u32,none⟩] [1]
def UnwindFirst := sent [⟨4#u32,0#u32,none⟩] [⟨4#u32,2#u32,none⟩] [2,0]

def UnwindKeep := match (keep ⟨7#u32,0#u32,none⟩ 7#u32).match with
  | .ok b => some b
  | _ => none

/-- A function and its end. -/
def UnwindRepeat : Option Nat :=
  match (compact (.from [⟨4#u32,1#u32,none⟩,⟨8#u32,0#u32,none⟩] (by simp; scalar_tac)) 9#u32).match with
  | .ok r => some r.1.val
  | _ => none

def word (r : Result Std.U32) : Option Nat := match r.match with
  | .ok x => some x.val
  | _ => none

def UnwindNumber := word (linked 0#u32 1#u32 false)
/-- An offset that needs 25 bits. -/
def UnwindFarFrame := word (deferred 50331648#u32 16777217#u32)

/-- Whether the end of a function is an entry of its own. -/
def UnwindHas : Option Bool := match (has_entry (.from [⟨4#u32,0#u32,none⟩] (by simp; scalar_tac)) 0#usize 4#u32).match with
  | .ok r => some r.1
  | _ => none

/-- Two ends that meet. -/
def UnwindMet : Option Nat := match (drop_met_end (.from [⟨4#u32,0#u32,none⟩] (by simp; scalar_tac)) (some ⟨4#u32,0#u32,none⟩)).match with
  | .ok r => some r.val.length
  | _ => none

/-- Two entries that go between one and the room at its end. -/
def UnwindPlace : Option (List Nat) :=
  match (merge_loop (.from [⟨5#u32,2#u32,none⟩,⟨6#u32,3#u32,none⟩] (by simp; scalar_tac))
    (.from [⟨4#u32,1#u32,none⟩,⟨0#u32,9#u32,none⟩,⟨0#u32,9#u32,none⟩] (by simp; scalar_tac)) 1#usize).match with
  | .ok r => some (r.val.map (·.encoding.val))
  | _ => none

/-- One section of 32 bytes at 16. The atom at 20 has the only record: of a function of `length` bytes, by section. -/
def atom : bald_macho_ids.AtomId := ⟨0#u32,0#u32⟩
def code : bald_macho_core.OutSec where
  segname := ""
  sectname := ""
  flags := 2147483648#u32
  align_pow2 := 0#u32
  extent := ⟨32#u64,0#u64⟩
  addr := 16#u64
  offset := 0#u32
  zerofill := false
  reserved1 := 0#u32
  reserved2 := 0#u32
  parts := .from [(atom,4#u64)] (by simp; scalar_tac)
def object : bald_macho_input.MachoObject where
  copy_hashes := none
  «name» := ""
  data := .new _
  cputype := 0#i32
  cpusubtype := 0#i32
  flags := 0#u32
  layout_order := 0#u32
  platform := 0#u8
  minimum_os := 0#u32
  has_weak_definitions := false
  lto_generated := false
  lto_mtime := 0#u32
  lto_weak_losers := none
  outranked := false
  sections := .from [⟨toStr "",toStr "",0#u64,8#u64,0#u32,0#u32,0#u64,0#u32,0#u32,.new _,none⟩] (by simp; scalar_tac)
  symbols := .new _
  references := ()
  has_indirect_symbols := false
  sym_name_lens := .new _
  sym_name_starts := .new _
  sym_name_hashes := .new _
  linker_options := .new _
  optimization_hints := .new _
  data_in_code := (0#u32,0#u32)
  sym_sect := .new _
  strtab_off := 0#usize
  strtab_len := 0#usize
def inputs (fdes : Slice bald_macho_unwind.Fde) (room : Room) : UnwindInfoInputs where
  arch := .X86_64
  unwind_sec := 0#u32
  out_secs := .from [code] (by simp; scalar_tac)
  placements := ⟨⟨.from [0#usize,1#usize] (by simp; scalar_tac),.from [some ⟨0#u32,4#u64⟩] (by simp; scalar_tac)⟩⟩
  objects := .from [object] (by simp; scalar_tac)
  imports := ⟨fun _ => none,fun _ => none,⟨[]⟩,fun _ => none,fun _ => none,fun _ => none,(),fun _ => none,fun _ => none,⟨[]⟩,⟨[]⟩⟩
  object_names := fun _ => 0#u32
  personality_indices := ⟨[]⟩
  globals := fun _ => none
  fde_offsets := fdes
  base := 0#u64
  folds := none
  compressed := false
  room := room

def never : core.ops.function.FnMut Unit Std.U32 Bool := ⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩
/-- The rows for a function of 8 bytes that has only a record in `__eh_frame`. -/
def UnwindFrameEnd : Option (List Nat) :=
  match (add_dwarf_entries never (inputs (.from [⟨20#u64,7#u32,8#u64⟩] (by simp; scalar_tac)) .Unknown) (.new _) 0#u32 ()).match with
  | .ok r => some (r.1.val.map (·.func_off.val))
  | _ => none

instance : Foreign Unit := ⟨fun _ _ _ => ok none⟩
/-- The entry of a record of a function of `length` bytes. -/
def record (length : Std.U8) (room : Room) : Option (List Nat) :=
  let bytes := .from (List.replicate 8 0#u8 ++ [length] ++ List.replicate 23 0#u8) (by simp; scalar_tac)
  let i := inputs (.new _) room
  match (CuResolver.entry ⟨i.out_secs,i.placements,i.objects,0#u32,bytes,⟨[(0#i64,⟨0#i32,1#u32⟩)]⟩,0#u64⟩ i 0#usize ⟨.new _,0#usize⟩ ⟨none,none⟩).match with
  | .ok (.Ok (some r),_) => some (r.val.map (·.func_off.val))
  | .ok (.Ok none,_) => some []
  | _ => none

/-- An empty function has no entry. -/
def UnwindNothing := record 0#u8 .Unknown

/-- The entry of a function with an exception table, but no rules besides those in `__eh_frame`. -/
def UnwindRuleless : Option Nat :=
  let i := inputs (.new _) .Unknown
  match (CuResolver.encoding ⟨i.out_secs,i.placements,i.objects,0#u32,.new _,⟨[]⟩,0#u64⟩ .X86_64 0#u32 0#u32 true 20#u64
    ⟨.from [⟨20#u64,7#u32,8#u64⟩] (by simp; scalar_tac),0#usize⟩).match with
  | .ok (.Ok code,_) => some code.val
  | _ => none

/-- The number of a personality function. The object defines it, and nothing else sees it. -/
def UnwindPersonNumber : Option Nat :=
  let i := inputs (.new _) .Unknown
  let own : bald_macho_ids.InputSymbolId := ⟨0#u32,0#u32⟩
  let o := { object with symbols := .from [⟨0#u32,14#u8,1#u8,0#u16,0#u64⟩] (by simp; scalar_tac) }
  match (CuResolver.personality ⟨i.out_secs,i.placements,.from [o] (by simp; scalar_tac),0#u32,.new _,⟨[(16#i64,⟨16#i32,134217728#u32⟩)]⟩,0#u64⟩ 0#usize
    ⟨[(.Local own,0#u32)]⟩ i.object_names ⟨none,none⟩).match with
  | .ok (.Ok n,_) => some n.val
  | _ => none

/-- The place that a field at 24 names by section, whose first address in the object is 4. The field has 6. -/
def field (at_ : Std.Usize) (find : CuResolver → Std.Usize → Result (Option Std.U64)) : Option Nat :=
  let i := inputs (.new _) .Unknown
  let s : bald_macho_input.MachoSection := ⟨toStr "",toStr "",4#u64,8#u64,0#u32,0#u32,0#u64,0#u32,0#u32,.new _,none⟩
  let o := { object with sections := .from [s] (by simp; scalar_tac) }
  let bytes := .from (List.replicate 24 0#u8 ++ [6#u8] ++ List.replicate 7 0#u8) (by simp; scalar_tac)
  match (find ⟨i.out_secs,i.placements,.from [o] (by simp; scalar_tac),0#u32,bytes,⟨[(24#i64,⟨24#i32,1#u32⟩)]⟩,0#u64⟩ at_).match with
  | .ok (some n) => some n.val
  | .ok none => some 0
  | _ => none

def UnwindRebase := field 24#usize CuResolver.resolve
def UnwindTableField := field 0#usize fun self i => do
  let r ← CuResolver.lsda self i (fun _ => none) (fun _ => 0#u32)
  match r with
  | .Ok (some n) => ok (some (UScalar.cast .U64 n))
  | _ => ok none

/-- The relocation of the field at 8. -/
def UnwindOffset : Option (List Int) := match (by_offset (Slice.from [⟨8#i32,0#u32⟩] (by scalar_tac))).match with
  | .ok m => some (m.entries.map fun e => e.1.val)
  | _ => none

/-- The room behind an atom can be less than the function needs. -/
def UnwindRoom := record 8#u8 (.Slots ⟨[(atom,24#u64)]⟩)

/-- The cell of the only personality function, in an image at 16. -/
def UnwindCell : Option (List Nat) :=
  let i := inputs (.new _) .Unknown
  match (personalities { i with base := 16#u64, personality_indices := ⟨[(.Name 0#u32,0#u32)]⟩, imports := { i.imports with got := fun _ => some 24#u64 } }).match with
  | .ok (.Ok names) => some (names.val.map (·.val))
  | _ => none
end

section
open bald_macho_unwind
/-- Byte `i` of a section with a record of 9 bytes, then `n` zeros before
the next part. -/
def after (n : Nat) (small : n < 100) (i : Nat) : Option Nat :=
  let l := [5#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,9#u8] ++ List.replicate n 0#u8
  match (pad_contribution_gaps (.from l (by simp [l]; scalar_tac))
    (.from [0#usize,⟨BitVec.ofNat _ (9+n)⟩] (by simp; scalar_tac))).match with
  | .ok r => r.val[i]?.map (·.val)
  | _ => none

/-- The CIE's version. -/
def PadVersion := after 13 (by decide) 17
/-- The length of the grown record. -/
def PadGrow := after 3 (by decide) 0
/-- The length of the CIE. -/
def PadLength := after 14 (by decide) 9
/-- The length of the grown record, if only a terminator is between it and
the next part. -/
def PadCarry : Option Nat :=
  let l := [5#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,9#u8,0#u8,0#u8,0#u8,0#u8]
  match (pad_contribution_gaps (.from l (by simp [l]; scalar_tac))
    (.from [0#usize,9#usize,13#usize] (by simp; scalar_tac))).match with
  | .ok r => r.val[0]?.map (·.val)
  | _ => none

/-- A relative pointer of eight zero bytes at offset 1 of a section at 5. -/
def MAC6 : Option Nat :=
  match (read_encoded (.from (List.replicate 9 0#u8) (by simp; scalar_tac)) 1#usize 16#u8 5#u64).match with
  | .ok v => v.map (·.val)
  | _ => none

def FrameSize : Option Nat := match (encoded_size 11#u8).match with
  | .ok v => v.map (·.val)
  | _ => none

def nowhere : core.ops.function.FnOnce Unit Unit (Option (Std.U64 × Std.U64)) := ⟨fun _ _ => ok none⟩

/-- Whether a symbol in a section that was dropped has an offset. -/
def X151 : Option Bool :=
  match (symbol_offset nowhere ⟨0#u32,14#u8,1#u8,0#u16,0#u64⟩ (.from (List.replicate 8 0#u8) (by simp; scalar_tac)) 0#usize 0#u64 ()).match with
  | .ok v => some v.isSome
  | _ => none
end

section
open bald_macho_unwind_table
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice α := .from l h

def one : Slice UnwindEntry := slice [⟨4#u32,1#u32,none⟩]

/-- The regular table of one function that starts at the end offset. -/
def table : Option (List Std.U8) := match (regular one (slice []) 4#u32).match with
  | .ok (.Ok v) => some v.val
  | _ => none

/-- The number of rows in the index, which has one more than the pages. -/
def UnwindIndexRows : Option Nat := table.bind fun l => (l[24]?).map (·.val)

def UnwindSentinel : Option Nat := table.map (·.length)

def UnwindSize : Option Nat := match (regular_size 1#usize 0#usize 0#usize).match with
  | .ok (.Ok n) => some n.val
  | _ => none

/-- Two encodings that are not common. -/
def UnwindLocal : Option (List Nat) :=
  match (plan.fill (slice [⟨4#u32,1#u32,none⟩,⟨8#u32,2#u32,none⟩]) (alloc.vec.Vec.new Std.U32)
      (Std.Array.repeat 512#usize 0#u16)).match with
  | .ok r => some (r.1.val.map (·.val))
  | _ => none

def UnwindFoldLsda : Option Nat :=
  match (plan.fold (slice [⟨4#u32,1#u32,none⟩,⟨8#u32,1#u32,some 9#u32⟩]) false).match with
  | .ok v => some v.val.length
  | _ => none

/-- The encoding of the row that ends a function. -/
def UnwindStop : Option Nat := match (UnwindEntry.with_end ⟨4#u32,1#u32,none⟩ 4#u32).match with
  | .ok (some r) => r.val[1]?.map (·.encoding.val)
  | _ => none
end

section
open bald_macho_unwind
def many {T : Type} (l : List T) : Slice T := if h : l.length ≤ Std.Usize.max then .from l h else .from [] (by simp)
def data (l : List Nat) : Slice Std.U8 := many (l.map fun n => ⟨BitVec.ofNat 8 n⟩)

/-- A CIE after its version, with these letters. -/
def encoding (version : Nat) (letters rest : List Nat) : Option Nat := match (fde_encoding (data ([version] ++ letters ++ [0] ++ rest))).match with
  | .ok (some e) => some e.val
  | _ => none

/-- `zR` with a code alignment factor of two bytes. -/
def FrameFactor := encoding 1 [122,82] [128,1,120,16,1,27]
/-- `zPR`: the pointer to the personality function comes first. -/
def FramePerson := encoding 1 [122,80,82] [1,120,16,6,155,0,0,0,0,27]
/-- Version 3 can have a register of two bytes. -/
def FrameRegister := encoding 3 [122,82] [1,120,144,1,1,27]

def cie : List Nat := [12,0,0,0, 0,0,0,0, 1,0,1,120,16,0,0,0]
/-- A function at address 5 with 3 bytes. Its CIE lies `back` bytes before its second word. -/
def fdeOf (back : Nat) : List Nat := [20,0,0,0, back,0,0,0, 5,0,0,0,0,0,0,0, 3,0,0,0,0,0,0,0]
def triples (v : List Fde) : List (Nat × Nat × Nat) := v.map fun f => (f.address.val,f.offset.val,f.length.val)
def scan (l : List Nat) (start : Std.Usize) : Option (List (Nat × Nat × Nat)) := match (fde_offsets (data l) 0#u64 start).match with
  | .ok v => some (triples v.val)
  | _ => none

/-- A section can start with zeros. -/
def FrameZeros := scan ([0,0,0,0] ++ cie ++ fdeOf 20) 0#usize
def FrameFrom := scan (cie ++ fdeOf 20) 100#usize
/-- Another CIE, with other pointers, stands between the first and its function. -/
def FrameOlder := scan (cie ++ [16,0,0,0, 0,0,0,0, 1,122,82,0,1,120,16,1,27,0,0,0] ++ fdeOf 40) 0#usize

/-- Four records at three addresses. -/
def FrameOnce : Option (List (Nat × Nat × Nat)) :=
  let fdes := [(1,8,4),(5,12,4),(5,16,4),(9,20,4)].map fun (a,o,n) => (⟨⟨BitVec.ofNat 64 a⟩,⟨BitVec.ofNat 32 o⟩,⟨BitVec.ofNat 64 n⟩⟩ : Fde)
  match (one_of_each (many fdes)).match with
  | .ok (n,s) => some (triples (s.val.take n.val))
  | _ => none

/-- Parts that are not in the order of the section. -/
def FrameOrder : Option (List Nat) :=
  let part (p : Std.U64) : bald_macho_ids.AtomId × Std.U64 := (⟨0#u32,0#u32⟩,p)
  match (part_starts ⟨"","",0#u32,0#u32,⟨16#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,⟨many [part 8#u64,part 4#u64]⟩⟩ 16#usize).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- The first of three parts. -/
def FramePart : Option (List (Nat × Nat × Nat)) :=
  match (part_frames (data (cie ++ fdeOf 20 ++ cie ++ fdeOf 20)) 0#u64 (many [0#usize,40#usize,80#usize]) 0#usize).match with
  | .ok v => some (triples v.val)
  | _ => none

/-- A CIE of 16 bytes and two functions, of which the first goes. -/
def three : List Nat := cie ++ fdeOf 20 ++ fdeOf 44
def spans3 : List prune.Span := [⟨0#usize,16#usize,true⟩,⟨16#usize,40#usize,false⟩,⟨40#usize,64#usize,false⟩]
def bytesOf (l : List Std.U8) : List Nat := l.map (·.val)

/-- Where the records end. -/
def PruneSpans : Option (List Nat) := match (prune.spans (data three)).match with
  | .ok (some v) => some (v.val.map (·.end.val))
  | _ => none
/-- The CIE of the last record stays. -/
def PruneCies : Option (List Bool) := match (prune.keep_cies (data three) (many spans3) (many [false,false,true])).match with
  | .ok (_,k) => some k.val
  | _ => none
/-- Where the records go. -/
def PrunePack : Option (List Nat) := match (prune.pack (data three) (many spans3) (many [true,false,true])).match with
  | .ok (_,m) => some (m.val.map (·.val))
  | _ => none
/-- A record of 4 bytes after its length, in a section that has to be a multiple of 16. -/
def PruneGrow : Option (List Nat) := match (prune.grow ⟨data [4,0,0,0, 9,9,9,9]⟩ 0#usize 16#usize).match with
  | .ok o => some (bytesOf (o.val.take 5))
  | _ => none
/-- The second function, right after the CIE. -/
def PruneBack : Option (List Nat) :=
  match (prune.repoint (data three) (many spans3) (many [true,false,true]) (many [0#usize,16#usize,16#usize]) (data (cie ++ fdeOf 44))).match with
  | .ok o => some (bytesOf ((o.val.drop 20).take 4))
  | _ => none
end

end MachoUnwindCases
