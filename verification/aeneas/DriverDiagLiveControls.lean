import DriverDiagLiveUse

/-! One ordinary x86-64 code section referring to symbol 1. The controls
change the discard bit, the binding or the diagnostic option independently. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverDiagLive.Controls
open bald_input_types (ObjectFile GlobalId)
open bald_elf_abi (Rela Sym Shdr)
open bald_undefined_collect DriverDiagnosticRoom

local instance : Foreign Unit := by constructor; exact fun _ => Unit; all_goals exact Unit

-- nop followed by lea x(%rip), %rax. The displacement occupies bytes 4–7.
private def code : Slice Std.U8 :=
  Slice.from [0x90#u8,0x48#u8,0x8d#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] (by scalar_tac)

private def call : Rela := ⟨4#u64,0x100000002#u64,(-4)#i64⟩
private def recordsAt (s : Std.Usize) : Slice Rela :=
  if s = 1#usize then Slice.from [call] (by scalar_tac) else Slice.new _

-- The calls in this translation include the input validation mode and
-- section classifier. Supply the ELF64 accessors and the full-table iterator.
local instance : Calls Unit where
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
  function29 r := ok ⟨BitVec.ofNat 32 (r.r_info.val / 2^32)⟩
  function30 r := ok (UScalar.cast .U32 r.r_info)
  function31 := ok 40#u16
  function32 := ok 2#u64
  function33 := ok 0x80000000#u64
  function34 := ok 0#u16
  function35 := ok 0xff00#u16
  function36 := ok 0xffff#u16
  function37 _ _ := ok ()
  function38 _ := ok (Slice.from [120#u8] (by scalar_tac))
  function39 _ _ := ok (Slice.from [120#u8] (by scalar_tac))
  function40 _ _ := ok ()
  function41 _ := ok false
  function42 _ h := ok (if h.sh_name = 1#u32 then textName else Slice.new _)
  function43 _ _ := ok false
  function44 _ s := ok (.Ok (if s = 1#usize then code else Slice.new _))
  function45 _ s := ok (.Ok (.Full (recordsAt s)))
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

private def global (rank : Std.U8) (strong : Std.U32) : bald_resolve_types.Global (σ := Unit) :=
  ⟨(),strong,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def text : Shdr :=
  ⟨1#u32,1#u32,6#u64,0#u64,0#u64,8#u64,0#u32,0#u32,16#u64,0#u64⟩

private def symbol (weak : Bool) : Sym :=
  ⟨1#u32,if weak then 0x20#u8 else 0x10#u8,0#u8,0#u16,0#u64,0#u64⟩

private def obj (weak : Bool) : ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := code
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
  sections := Slice.from [
    ⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,text] (by scalar_tac)
  symbols := Slice.from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,symbol weak] (by scalar_tac)
  strtab := Slice.from [0#u8,120#u8,0#u8] (by scalar_tac)
  shstrtab := Slice.from [0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,0#u8] (by scalar_tac)
  shndx_ext := Slice.new _
  first_global := 1#usize
  local_frames := none
  relas := ()
  lazy_relas := Slice.new _
  storage := ()
  alloc_rela_count := 1#usize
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

private def mask (dead : Bool) := alloc.vec.Vec.from [false,dead] (by scalar_tac)

private def inputs (dead weak : Bool) : UndefinedDiagnosticInputs (σ := Unit) :=
  ⟨true,false,false,none,Slice.from [some (mask dead)] (by scalar_tac),Slice.from [obj weak] (by scalar_tac),
   .Default,.Fail,Slice.new _,Slice.new _,false,false,false,.Keep⟩

private def names : Slice GlobalId := Slice.from [0#u32] (by scalar_tac)

private def resolution (weak : Bool) : bald_resolve_types.Resolution (σ := Unit) where
  lld_symbol_ranks := alloc.vec.Vec.new _
  lazy_definitions := alloc.vec.Vec.new _
  lazy_default_versions := alloc.vec.Vec.new _
  name_hash_keys := ()
  globals := alloc.vec.Vec.from [global 0#u8 (if weak then 0#u32 else 3#u32)] (by scalar_tac)
  values := alloc.vec.Vec.new _
  file_globals := alloc.vec.Vec.from [names] (by scalar_tac)
  shards := ⟨alloc.vec.Vec.new _,none⟩
  start_stop_defined := alloc.vec.Vec.new _
  start_stop_renamed := alloc.vec.Vec.new _
  linker_aliases := alloc.vec.Vec.new _
  defsym_aliases := alloc.vec.Vec.new _
  has_common := false
  mixed_tls := false
  undefined := alloc.vec.Vec.new _
  undefined_tail := 0#usize
  positional_history := alloc.vec.Vec.new _
  strong_dynamic_references := alloc.vec.Vec.new _
  absolute_assigned := alloc.vec.Vec.new _
  fixed_assigned := alloc.vec.Vec.new _
  moving_absolute_assigned := alloc.vec.Vec.new _
  script_symbols := alloc.vec.Vec.new _
  dso_name_globals := alloc.vec.Vec.new _
  rejected_symbols := alloc.vec.Vec.new _
  active_script_provides := .Resolved
  script_locals := ⟨[]⟩
  inherited_version_nodes := none
  original_script_defs := ⟨[]⟩
  discarded_dynamic_sizes := ⟨[]⟩
  excluded_visibility := none
  gc_parents := none
  gc_dead_globals := alloc.vec.Vec.new _
  undefined_assigned := alloc.vec.Vec.new _
  script_sections := none
  cross_ref_sections := none
  debug_unwraps := alloc.vec.Vec.new _

private def rows (_ : ObjectFile (σ := Unit)) (n : Nat) : List Rela :=
  if n = 1 then [call] else []

private theorem reads (s : Std.Usize) : Reads (obj false) s (rows (obj false) s.val) := by
  refine ⟨.Full (recordsAt s),.Full ⟨recordsAt s,0⟩,rfl,rfl,?_⟩
  by_cases eq : s = 1#usize
  · subst s
    refine .cons (it' := .Full ⟨recordsAt 1#usize,1⟩) ?_
      (.nil (it' := .Full ⟨recordsAt 1#usize,1⟩) ?_)
    all_goals exact bind_ok _ _
  · have ne : s.val ≠ 1 := fun h => eq (UScalar.eq_of_val_eq h)
    simp only [rows,ne,ite_false,recordsAt,eq]
    exact .nil (it' := .Full ⟨Slice.new _,0⟩) (bind_ok _ _)

private theorem tables : Consistent (resolution false) (inputs false false) := by
  have unique : ∀ (i : GlobalId) g, (resolution false).globals.val[(show Std.U32 from i).val]? = some g →
      g = global 0#u8 3#u32 := by
    intro i g h
    exact List.mem_singleton.mp (show g ∈ [global 0#u8 3#u32] from List.mem_of_getElem? h)
  constructor
  · intro i g h bad
    rw [unique i g h] at bad
    exact absurd bad (by simp [global])
  · intro i g h small
    rw [unique i g h] at small
    exact absurd small (by decide)

private def ref : Reference (resolution false) (inputs false false) 0#u32 where
  sym := symbol false
  source := ⟨0,obj false,rfl,1#u32,rfl,by decide,names,rfl,rfl⟩
  info := rfl
  missing := by
    intro s occ
    have file : occ.obj = obj false :=
      List.mem_singleton.mp (show occ.obj ∈ [obj false] from List.mem_of_getElem? occ.atFile)
    have mem := List.mem_of_getElem? occ.atSymbol
    rw [file] at mem
    change s ∈ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,symbol false] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  inRange := by change 0 < 1; decide

private def site : PC32 ref rows where
  machine := rfl
  wide := rfl
  little := rfl
  sec := 1#usize
  header := text
  atSection := rfl
  code := rfl
  flags := rfl
  allocFlag := rfl
  exclude := rfl
  named := rfl
  validation := rfl
  classified := rfl
  mask := mask false
  atMask := rfl
  clear := rfl
  relocation := call
  within := by decide
  packed := by decide
  decode := fun _ => rfl
  recorded := List.mem_cons_self
  available := ⟨.Full (recordsAt 1#usize),rfl⟩

private def scan (weak : Bool) :=
  let res := resolution weak
  candidates.undefined_candidates res.globals.deref (res.undefined.deref,res.undefined_tail)
    res.start_stop_defined.deref ⟨false,false,false,false⟩

theorem fileCandidate {out} (run : scan false = ok out) :
    ∃ f visibility, (0#u32,some (.File f),visibility) ∈ out.val := by
  exact active tables ref (by change 1 < 2^32; decide) rfl
    (rules := ⟨false,false,false,false⟩) rfl rfl run

private def candidatesFound (weak : Bool) : Option (List Nat) :=
  match (scan weak).match with
  | .ok cs => some (cs.val.filterMap fun c => match c.2.1 with
      | some (.File f) => some (show Std.U32 from f).val
      | _ => none)
  | _ => none

#guard candidatesFound false == some [0]
#guard candidatesFound true == some []

/-- Changing only the discard mask rules out placement for every marking. -/
theorem discarded (marks needDead noload) :
    ¬ Placed (seen (resolution false).globals.deref (resolution false).file_globals.deref
      (inputs true false) marks needDead) noload 0#usize (obj false) 1#usize := by
  intro placedSite
  have bit : is_discarded (inputs true false).discarded 0#usize 1#usize = ok true := by
    simp only [is_discarded,core.slice.Slice.get,core.slice.index.Usize.get,
      core.option.Option.copied,core.option.Option.unwrap_or,bind_ok]
    rfl
  have contradiction := bit.symm.trans placedSite.kept
  simp at contradiction

private def offsets (dead : Bool) : Option (List Nat) :=
  let res := resolution false
  let collectInputs := seen res.globals.deref res.file_globals.deref (inputs dead false)
    (Slice.from [true] (by scalar_tac)) true
  match (file_references collectInputs (true,none) 0#usize (obj false)).match with
  | .ok (sites,_) => some (sites.val.map fun site => site.2.2.val)
  | _ => none

#guard offsets false == some [4]
#guard offsets true == some []

/-- For the fixture only the host width and a returning extraction remain. -/
theorem live {result after back} (host : Std.Usize.max = 2^64 - 1)
    (run : diagnose_live_undefined .alone () (resolution false) (inputs false false) =
      ok (result,after,back)) : ∃ e, result = .Err e := by
  apply serialPC32 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ tables site run host
  · change 1 < 2^32; decide
  · change 1 ≤ 2^32; decide
  · intro o mem
    have eq : o = obj false := List.mem_singleton.mp (show o ∈ [obj false] from mem)
    subst o
    exact fun s _ _ _ => reads s
  · exact fun s _ _ _ => ⟨_,reads s⟩
  · intro o mem
    have eq : o = obj false := List.mem_singleton.mp (show o ∈ [obj false] from mem)
    subst o
    change 1 < 2^32; decide
  · rfl

private def refused (dead weak ignore : Bool) : Option Bool :=
  let options := inputs dead weak
  let options := if ignore then { options with unresolved := .IgnoreAll } else options
  match (diagnose_live_undefined .alone () (resolution weak) options).match with
  | .ok (.Err _,_,_) => some true
  | .ok (.Ok _,_,_) => some false
  | _ => none

#guard refused false false false == some true
#guard refused true false false == some false
#guard refused false true false == some false
#guard refused false false true == some false

#print axioms fileCandidate
#print axioms discarded
#print axioms live
end bald_undefined_diagnose.DriverDiagLive.Controls
