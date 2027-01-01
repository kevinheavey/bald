import UndefinedDiagnose

/-! Three globals: one that is defined, one with a strong reference and one with a weak reference. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose bald_undefined_collect.candidates bald_undefined_collect
namespace UndefinedCandidatesCases

instance : Foreign Unit := by constructor; exact fun _ => Unit; all_goals exact Unit

private def frame : List Std.U8 :=
  [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8] -- .eh_frame

/-- A file whose only section has these relocations, and nothing that is discarded. -/
instance : Calls Unit where
  function0 _ := ok ()
  function1 inst _ f := inst.call_once f ()
  function2 _ _ _ := ok .eq
  function3 _ _ _ := ok none
  function4 _ _ := ok ()
  function5 _ _ := ok false
  function6 c _ := ok (false,c)
  function7 _ _ _ := ok .eq
  function8 _ _ _ _ _ _ := ok ⟨[]⟩
  function9 _ s := ok s
  function10 _ _ := ok none
  function11 _ := ok ()
  function12 _ _ := ok .eq
  function13 := ok ""
  function14 s _ := ok s
  function15 s _ := ok s
  function16 _ := ok ""
  function17 _ _ := ok ()
  function18 _ _ := ok ()
  function19 _ _ := ok (.Borrowed (toStr ""))
  function20 _ := ok 0#usize
  function21 _ _ _ := ok ""
  function22 _ _ := ok none
  function23 _ _ _ _ _ _ := ok (.Ok ())
  function24 _ _ _ _ _ := ok (alloc.vec.Vec.new _)
  function25 _ _ _ _ _ := ok (alloc.vec.Vec.new _)
  function26 _ _ := ok false
  function27 _ _ _ _ _ := ok none
  function28 _ _ _ _ _ _ _ _ := ok false
  function29 r := ok (UScalar.cast .U32 r.r_info)
  function30 _ := ok 1#u32
  function31 := ok 40#u16
  function32 := ok 2#u64
  function33 := ok 0x80000000#u64
  function34 := ok 0#u16
  function35 := ok 0xff00#u16
  function36 := ok 0xffff#u16
  function37 _ _ := ok ()
  function38 _ := ok (Slice.new Std.U8)
  function39 _ _ := ok (Slice.new Std.U8)
  function40 _ _ := ok ()
  function41 _ := ok false -- LinkStorage.lld_input_validation, GNU input
  function42 _ _ := ok (Slice.new Std.U8) -- ObjectFile.section_name
  function43 bytes lld := -- bald_section_class.is_eh_frame
    ok (bytes.val == frame || (!lld && (frame ++ [46#u8]).isPrefixOf bytes.val))
  function44 _ _ := ok (.Ok (Slice.new Std.U8))
  function45 _ _ := ok (.Ok (.Full (Slice.from [⟨16#u64,1#u64,0#i64⟩,⟨24#u64,2#u64,0#i64⟩] (by scalar_tac))))
  function46 _ _ _ _ := ok .Dropped
  function47 _ := ok false
  function48 _ := ok false
  function49 _ _ _ _ := ok false
  function50
    | .Full it => do let (r,it) ← core.slice.iter.IteratorSliceIter.next it; ok (r,.Full it)
    | it => ok (none,it)
  function51
    | .Full s => ok (.Full ⟨s,0⟩)
    | .Compact s => ok (.Compact ⟨s,0⟩)
  function52 _ _ := ok false
  function53 _ _ _ _ := ok ""
  function54 _ _ _ _ _ last := ok ("",last)
  function55 _ := ok ()
  function56 _ _ _ _ _ _ := ok none

def global (rank : Std.U8) (strong : Std.U32) : bald_resolve_types.Global (σ := Unit) :=
  ⟨(),strong,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

/-- The numbers of the candidates, for a static executable. -/
def StrongOnly : Option (List Nat) :=
  match (undefined_candidates (σ := Unit) (Slice.from [global 3#u8 1#u32,global 0#u8 1#u32,global 0#u8 0#u32] (by scalar_tac))
      (Slice.from [0#u32,1#u32,2#u32] (by scalar_tac),3#usize) (Slice.new _) ⟨false,false,false,false⟩).match with
  | .ok cs => some (cs.val.map fun c => (show Std.U32 from c.1).val)
  | _ => none

def object : bald_input_types.ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := Slice.new _
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ()
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := Slice.from [⟨0#u32,1#u32,6#u64,0#u64,0#u64,32#u64,0#u32,0#u32,16#u64,0#u64⟩] (by scalar_tac)
  shstrtab := Slice.new _
  symbols := Slice.new _
  strtab := Slice.new _
  shndx_ext := Slice.new _
  first_global := 1#usize
  local_frames := none
  relas := ()
  lazy_relas := Slice.new _
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := Slice.new _
  comdat_order := Slice.new _
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := Slice.new _
  gsym_meta := Slice.new _
  sec_name_lens := Slice.new _
  sec_class := Slice.new _
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := Slice.new _
  version_codes := Slice.new _
  place_hints := Slice.new _
  decompressed := none

-- Check the translated object method with its storage mode and the foreign
-- classifier in LLD mode. Only GNU treats a dotted suffix as an unwind table.
private def frameModes (bytes : Slice Std.U8) : Option (Bool × Bool) :=
  match (bald_input_types.ObjectFile.is_eh_frame object bytes).match,
      (bald_section_class.is_eh_frame (σ := Unit) bytes true).match with
  | .ok gnu, .ok lld => some (gnu,lld)
  | _, _ => none

#guard frameModes (Slice.from frame (by unfold frame; scalar_tac)) == some (true,true)
#guard frameModes (Slice.from (frame ++ [46#u8,120#u8]) (by unfold frame; scalar_tac)) == some (true,false)
#guard frameModes (Slice.from (frame ++ [120#u8]) (by unfold frame; scalar_tac)) == some (false,false)

/-- Symbol 1 has global 0, symbol 2 has global 1, and only the second one is a candidate. The numbers of the global, of the
section and the offset of each use. -/
def FoundUses : Option (List (Nat × Nat × Nat)) :=
  match (file_references (σ := Unit) ⟨Slice.new _,Slice.from [Slice.from [0#u32,1#u32] (by scalar_tac)] (by scalar_tac),Slice.new _,Slice.new _,
      Slice.from [false,true] (by scalar_tac),none,false,false,.Keep⟩ (false,none) 0#usize object).match with
  | .ok (live,_) => some (live.val.map fun u => ((show Std.U32 from u.1).val,u.2.1.val,u.2.2.val))
  | _ => none

/-- 0: accepted, 1: only dropped sections use it, 2: used without a strong reference, 3: an error, 4: a warning or report -/
def shown (r : Result verdict.Verdict) : Option Nat := match r.match with
  | .ok .Accepted => some 0
  | .ok .Dropped => some 1
  | .ok (.Unrooted _) => some 2
  | .ok (.Undefined _ .Fail) => some 3
  | .ok (.Undefined _ _) => some 4
  | _ => none

/-- A strong reference from file 0 that no section has any more, and one that a live section has. -/
def VerdictLive : List (Option Nat) := [none, some 0#usize].map fun live =>
  shown (verdict.judge ⟨false, false, false, .Default, .Fail⟩ ⟨0#u8, false, false⟩ ⟨live, false⟩ (some (.File 0#u32)))

/-- How many errors an undefined name with a strong reference gives: with a file that uses it, and without. -/
def Refused : List (Option Nat) := [[object],[]].map fun files =>
  match (if h : files.length ≤ Std.Usize.max then diagnose_undefined (σ := Unit) .alone () (alloc.vec.Vec.from [(1#u32,some (.File 0#u32),0#u8)] (by scalar_tac))
      (Slice.from [global 0#u8 1#u32,global 0#u8 1#u32] (by scalar_tac)) (Slice.from [Slice.from [0#u32,1#u32] (by scalar_tac)] (by scalar_tac))
      ⟨false,false,false,none,Slice.new _,Slice.from files h,.Default,.Fail,Slice.new _,Slice.new _,false,false,false,.Keep⟩ (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    else fail .panic).match with
  | .ok (_,errors) => some errors.val.length
  | _ => none

def Marked : List (Option Nat) := Refused

/-- Two files use name 1: the first file, and how many places are listed. -/
def JoinedPlaces : Option (Nat × Nat) :=
  match (join (alloc.vec.Vec.from [(alloc.vec.Vec.from [(1#u32,0#usize,24#u64)] (by scalar_tac),alloc.vec.Vec.new _),
      (alloc.vec.Vec.from [(1#u32,3#usize,8#u64)] (by scalar_tac),alloc.vec.Vec.new _)] (by scalar_tac)) false).match with
  | .ok (first,_,places) => match first.entries, places.entries with
    | [(_,file)], [(_,l)] => some (file.val,l.sites.val.length)
    | _, _ => none
  | _ => none

end UndefinedCandidatesCases
