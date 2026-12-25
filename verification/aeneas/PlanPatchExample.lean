import PlanBuild
import PlanPatch

/-! **All assumptions of `patch_leaves_full_link` can hold together.** One object with a function that grows from six to seven bytes, a call in it whose field moves by
one byte, and the function's size in the symbol table. Its sections are an empty one, the code, the symbol table and the relocations.

The output has a header, the symbol table at 8 and the code at 64, with a slot of 16 bytes. That the planner makes a plan and that the check accepts it is
not proved but run (`#guard`). -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PatchedLink (Piece Written Steady Keeps Apart)
namespace PlanPatchExample

theorem room {T : Type} (l : List T) (h : l.length ≤ 100) : l.length ≤ Std.Usize.max := by scalar_tac
def vec {T : Type} (l : List T) (h : l.length ≤ 100 := by simp) : alloc.vec.Vec T := .from l (room _ h)
def slice {T : Type} (l : List T) (h : l.length ≤ 100 := by simp) : Slice T := .from l (room _ h)

/-! ### The input -/

/-- A no-op, a call and a return. The field of the call is empty, as in any object. -/
def code : List Std.U8 := [0x90#u8,0xE8#u8,0#u8,0#u8,0#u8,0#u8,0xC3#u8]
/-- The function's symbol: global, in section 1, with seven bytes. -/
def symbol : List Std.U8 := [1#u8,0#u8,0#u8,0#u8,0x12#u8,0#u8,1#u8,0#u8] ++ List.replicate 8 0#u8 ++ [7#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def input : alloc.vec.Vec Std.U8 := vec (code ++ [0#u8] ++ (List.replicate 24 0#u8 ++ symbol) ++ List.replicate 24 0#u8) (by simp [code,symbol])

def section_ (hash_ : Std.U64) (at_ len : Std.Usize) (rela : Option bald_input_fingerprint.RelaRecords := none) (windows : Std.U64 := 0#u64) : bald_input_fingerprint.SecFp :=
  { sechash := hash_, winhash := windows, eligible := true, pad := true, executable := true, body := ⟨at_,len⟩, rela := rela, alloc := true, relocated := false, check := .Hashed }
def codeSec := section_ 11#u64 0#usize 7#usize (some (.File ⟨56#usize,24#usize⟩)) 12#u64
def symSec := section_ 13#u64 8#usize 48#usize
def windows : List bald_input_patch_spans.union.WindowUnion := [.Explicit (vec []),.Explicit (vec [⟨2#usize,6#usize⟩]),.Explicit (vec []),.Explicit (vec [])]

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
def print : bald_input_fingerprint.Fingerprint :=
  { arch := .X86_64, size_relocations := false, branch_hash := 0#u64, shdr_hash := 0#u64, strtab_hash := 0#u64, masked_symtab_hash := 0#u64,
    symtab_idx := some (2#u32 : Std.U32), sym_sizes := vec [0#u32,7#u32], eh := none, secs := vec [section_ 0#u64 0#usize 0#usize,codeSec,symSec,section_ 14#u64 56#usize 24#usize],
    patch_windows := some (vec windows (by simp [windows])), window_proofs := vec [], rela_target := vec [none,none,none,some (1#u32 : Std.U32)], aggregate_hash := 0#u64, tls_shape := 0#u64, notes := 0#u64 }

/-- What the last link recorded: other hashes, a function of six bytes at 64 and its symbol in entry 1 of the table at 8. -/
def record : bald_input_cache_fingerprint.PatchBlobView (σ := Unit) :=
  { window_proofs := (), aggregate_hash := 0#u64, branch_hash := 0#u64, tls_shape := 0#u64, notes := 0#u64, arch := .X86_64, shdr_hash := 0#u64, strtab_hash := 0#u64,
    incremental := true, has_dynsym := false, symtab_idx := some (2#u32 : Std.U32), masked_symtab_hash := 0#u64, out_symtab_off := 8#u64, out_dynsym_off := 0#u64, dynsym_slots := ⟨[]⟩,
    eh_struct_hash := 0#u64, eh_shndx := none, fdes := vec [], sym_sizes := vec [0#u32,6#u32], sym_size_off := 0#usize, sym_slots := ⟨[((1#u32 : Std.U32),(1#u32 : Std.U32))]⟩,
    flags := slice [0#u8,3#u8,1#u8,1#u8], sizes := vec [0#u32,6#u32,48#u32,24#u32], sizes_off := 0#usize, sechash_off := 0#usize, winhash_off := 0#usize,
    sechash := vec [0#u64,1#u64,1#u64,1#u64], sechash_slot := vec [], winhash := vec [0#u64,0#u64,0#u64,0#u64], window_slot := vec [], rela_snap := vec [],
    jobs := ⟨[((1#u32 : Std.U32),(64#u64,6#u64))]⟩, deletions := ⟨[]⟩, blob := slice [] }

/-- The call's field moves from 1 to 2. -/
def move : PlanFits.P.Move := ⟨1#u32,2#u32,.Pc .B4⟩
/-- The number in the bytes from `at_` on, if they are there. -/
def number (d : Slice Std.U8) (at_ n : Nat) : Option Nat := if at_ + n ≤ d.val.length then some (((d.val.drop at_).take n).foldr (fun b s => b.val + 256 * s) 0) else none

instance : Calls Unit where
  function0 d at_ := ok ((number d at_.val 4).map fun n => ⟨BitVec.ofNat _ n⟩)
  function1 d at_ := ok ((number d at_.val 8).map fun n => ⟨BitVec.ofNat _ n⟩)
  function2 _ := fail .panic
  function3 _ := fail .panic
  function4 _ _ := fail .panic
  function5 _ := fail .panic
  function6 _ _ := fail .panic
  function7 _ := ok false
  function8 _ room _ := ok (.from (List.replicate room.val.length 0x90#u8) (by simp))
  function9 _ _ _ := fail .panic
  function10 _ _ _ := fail .panic
  function11 _ := ok false
  -- Slots of 16 bytes.
  function12 size := ok (if size.val ≤ 16 then some 16#u64 else none)
  function13 _ _ := ok (some 0#usize)
  function14 _ := ok 0#usize
  function15 _ _ := ok (some ⟨none,none⟩)
  function16 _ s := ok (if s = (0#u32 : Std.U32) then .Ignored else .Hashed)
  function17 _ _ := ok (some ⟨0#usize,slice (List.replicate 24 0#u8)⟩)
  function18 _ := ok (some record)
  function19 _ _ := ok (some (slice (List.replicate 24 0#u8)))
  function20 _ _ _ := ok 0#u64
  function21 _ _ _ := ok (some print)
  function22 d := match d with
    | .Read v => ok v.deref
    | _ => fail .panic
  function23 v sec data place dels output := do
    let x ← _root_.bald_input_patch_compare.compare_output (PlanFits.C.ofView v) (PlanFits.C.ofSec sec) data place dels output
    ok (PlanFits.answer x)
  function24 _ _ _ _ := ok (some ⟨vec [move],vec []⟩)
  function25 _ _ := ok none
  function26 a b := ok (compare a.val b.val)
  function27 i := ok (UScalar.cast .U32 i)
  function28 i := ok (UScalar.cast .U32 i)
  function29 _ := fail .panic
  function30 _ _ := fail .panic
  function31 _ := fail .panic
  function32 _ := ok false

/-! ### The old file -/

/-- The entry of the function, which had six bytes. -/
def entry : List Std.U8 := [1#u8,0#u8,0#u8,0#u8,0x12#u8,0#u8,1#u8,0#u8,64#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
/-- The call at 64 has its field at 65 and calls 165: the distance is 100. -/
def output : Slice Std.U8 := slice (List.replicate 32 0#u8 ++ entry ++ List.replicate 8 0#u8 ++ [0xE8#u8,100#u8,0#u8,0#u8,0#u8,0xC3#u8] ++ List.replicate 10 0x90#u8) (by simp [entry])

def cached : CachedPatch := ⟨slice [1#u8],100#usize,0#usize,true⟩
def candidate : PatchCandidate := ⟨toStr "",toStr "",false,0#u64,0#u64,0#u64,⟨⟨1#usize,by simp⟩⟩,0#usize⟩
def made := build_patch_file cached candidate (.Read input) 0#u64 none output

/-- The output parts of a planned file: the place, the source, and the numbers in its mode. -/
def shown (f : PatchFile) : List (Option Nat × Nat × List Nat) := (f.secs.val.filterMap (·.output)).map fun (o : OutputPatch) => (o.out_off.map (·.val),o.src_off.val,match o.mode with
  | .Resize new slot moves _ _ => [new.val,slot.val,moves.val.length]
  | .FieldWrites ws => ws.val.flatMap fun w => [w.output_offset.val,w.value.val]
  | _ => [])
/-! ### The check -/

/-- Repairs as they are given. The plan has none. -/
def written (ws : Slice bald_output_patch_validate.bald_input_cache_patch.FieldWrite) : alloc.vec.Vec bald_output_patch_validate.ValidatedWrite :=
  .from (ws.val.map fun w => ⟨⟨UScalar.cast .Usize w.output_offset,⟨(UScalar.cast .Usize w.output_offset).bv + (UScalar.cast .Usize w.width).bv⟩⟩,
    core.num.U64.to_le_bytes w.value⟩) (by simp)

instance : bald_output_patch_validate.Foreign Unit := ⟨Unit,Unit,Slice Std.U8⟩
instance : bald_output_patch_validate.Calls Unit where
  function0 _ := ok .X64
  function1 bytes := ok bytes
  function2 _ := ok (.Ok (.X86_64,.from [(64#usize,80#usize)] (room _ (by simp))))
  -- The code from 64 to 80 has room.
  function3 _ := ok (.Ok (vec [⟨64#usize,80#usize⟩]))
  function4 _ _ := ok (.Ok ())
  function5 _ := ok (.Ok ())
  function6 _ ws := ok (.Ok (written ws))
  function7 _ ws places := ok (.Ok (written ws),places)
  function8 _ _ _ := ok (.Ok false)
  function9 _ := ok (vec [])
instance : bald_output_patch_windows.Foreign Unit := ⟨Unit⟩
instance : bald_output_patch_windows.ForeignCalls Unit where
  function0 _ _ room _ := ok (.from (List.replicate room.val.length 0x90#u8) (by simp))

/-- The planned file for the check. -/
def file (f : PatchFile) : PlanFiles.File (σ := Unit) :=
  { protected_tails := vec [], route_changes := vec [], member_drifts := none, branches_changed := false, symbol_sizes_changed := false, path := "",
    data := input.deref, input_size := 80#u64, secs := PlanFits.each (fun (x : PatchSec) => ⟨x.output.map PlanFits.V.ofPart,none,none⟩) f.secs, drifted := vec [],
    symsize_commits := vec [], note := ⟨1#usize,by simp⟩, entry_mtime_off := 0#usize, new_chash := 0#u64, new_patch_check := 0#u32,
    additional_checks := vec [], key_renames := vec [], verified_time := none }
def plan (f : PatchFile) : PlanWhole.Plan Unit :=
  { lld := false, metadata := none, originals := vec [], repairs := vec [], code_rewrites := vec [], files := vec [file f], build_id := none }

/-- Lean runs the translated planner and the translated check: the planned parts, and how many operations the check makes of them. -/
def runs : Option (List (Option Nat × Nat × List Nat) × Option Nat) :=
  match made.match with
  | .ok (some f) => some (shown f,match (bald_output_patch_validate.validate_patch_plan output (plan f)).match with
    | .ok (.Ok p) => some p.operations.val.length
    | _ => none)
  | _ => none
#guard runs = some ([(some 64,0,[7,16,1]),(none,0,[48,7])],some 2)

/-! ### Both links -/

def at_ (start : Nat) (bytes : List Std.U8) (stop : Nat) (field : List (Nat × Std.U8) := []) : Piece Std.U8 := ⟨start,bytes,stop,fun k => field.lookup k⟩
/-- The function, whose call has its field at 1 in the old link and at 2 in the new one. It calls 165 in both. -/
def func : PlanWhole.Pair := (at_ 64 [0xE8#u8,0#u8,0#u8,0#u8,0#u8,0xC3#u8] 80 [(1,100#u8),(2,0#u8),(3,0#u8),(4,0#u8)],at_ 64 code 80 [(2,99#u8),(3,0#u8),(4,0#u8),(5,0#u8)])
def size : PlanWhole.Pair := (at_ 48 [6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] 56,at_ 48 [7#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] 56)
def old : Written Std.U8 := ⟨[func.1,size.1],(output.val[·]?),fun _ _ _ => 0x90#u8,0#u8,none⟩
def new : Written Std.U8 := {old with pieces := [func.2,size.2]}
def slack : bald_output_patch_windows.Slack := ⟨.X86_64,false,.from [(64#usize,80#usize)] (room _ (by simp))⟩

theorem apart : Apart old := ⟨by simp [old,func,size,at_],by simp [old]⟩

theorem full : WriteOperation.Holds output.val.length old.image output := by
  refine ⟨rfl,fun j => ?_⟩
  by_cases h : j < 80
  · have all : ∀ j ∈ List.range 80, output.val[j]? = old.image j := by decide +kernel
    exact all j (List.mem_range.mpr h)
  · have none_ : old.pieces.find? (·.Has j) = none := by
      rw [List.find?_eq_none]
      intro p mp
      have low : ∀ p ∈ old.pieces, p.stop ≤ 80 := by decide
      have := low p mp
      simpa using fun x : p.Has j => by unfold Piece.Has at x; omega
    simp only [Written.image,PatchedLink.stamped,old,Written.plain] at none_ ⊢
    rw [none_]

theorem fills : WriteOperation.Fills (σ := Unit) slack new.fill := by
  intro room at_
  refine ⟨_,rfl,by simp,fun i lt => ?_⟩
  simp [lt,new,old]

theorem executable : PlanServes.Executable (σ := Unit) output slack.exec_ranges.val := by
  intro ranges run r mr
  obtain rfl : vec [⟨64#usize,80#usize⟩] = ranges := by simpa [bald_output_patch_validate.slotted_ranges,bald_output_patch_validate.Calls.function3] using run
  obtain rfl : r = ⟨64#usize,80#usize⟩ := by simpa [vec] using mr
  exact ⟨(64#usize,80#usize),by simp [slack],by simp,by simp⟩

theorem nothing (f : PatchFile) : PlanWhole.Nothing output (plan f) := by
  refine ⟨fun v run => ?_,fun v names run => ?_,rfl⟩
  · obtain rfl := core.result.Result.Ok.inj (ok_injective run)
    simp [written,plan,vec,alloc.vec.Vec.deref]
  · obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj (ok_injective run)).1
    simp [written,plan,vec,alloc.vec.Vec.deref]

/-! ### The planner's parts are meant for them -/

variable {f : PatchFile} {pb : PlanParts.Record} {fp : PlanBuild.Print} {bytes : Slice Std.U8} {windows_ : alloc.vec.Vec bald_input_patch_spans.union.WindowUnion}
  {steps : List PlanLoop.Step} {tables symbols frames : List PatchSec}

theorem read (b : PlanBuild.Built cached candidate 0#u64 none (.Read input) output f pb fp bytes windows_ steps tables symbols frames) :
    pb = record ∧ fp = { print with patch_windows := fp.patch_windows } ∧ bytes = input.deref ∧ windows_.val = windows := by
  obtain rfl := Option.some.inj (ok_injective (show ok (some record) = _ from b.record))
  obtain rfl := ok_injective (show ok input.deref = _ from b.read)
  have h := Option.some.inj (ok_injective (show ok (some print) = _ from b.fingerprint))
  refine ⟨rfl,by rw [h],rfl,?_⟩
  have := congrArg (·.patch_windows) h
  obtain rfl := Option.some.inj (show some (vec windows (by simp [windows])) = some windows_ from this)
  rfl

theorem place (s : Std.U32) : PlanStep.job record s = ok (if s = 1#u32 then some (64#u64,6#u64) else none) := by
  by_cases h : s = 1#u32
  · subst h
    simp [PlanStep.job,record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
      bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq]
  · simp [PlanStep.job,record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
      bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,h]

theorem recorded {i : Std.Usize} {check} {o : Previous} (h : PlanStep.Recorded record i check o) : o.check = check ∧
    ([0#u8,3#u8,1#u8,1#u8] : List Std.U8)[i.val]? = some o.flags ∧ ([0#u32,6#u32,48#u32,24#u32] : List Std.U32)[i.val]? = some o.size ∧
    ([0#u64,1#u64,1#u64,1#u64] : List Std.U64)[i.val]? = some o.sechash ∧ ([0#u64,0#u64,0#u64,0#u64] : List Std.U64)[i.val]? = some o.winhash :=
  ⟨h.check,by
    have := h.flags; unfold Slice.index_usize at this
    split at this
    · simp at this
    · rename_i e; rw [ok_injective this] at e; exact e,h.size,PartialLoop.got _ h.hash,PartialLoop.got _ h.windows⟩

/-- Only the code has a piece. -/
def piece (k : Nat) : Option PlanWhole.Pair := if k = 1 then some func else none
def fields (k : Nat) : WindowGaps.Windows := if k = 1 then [(2,6)] else []

/-- What step `k` is about. -/
structure Is (s : PlanLoop.Step) (k : Nat) : Prop where
  i : s.i.val = k
  id : s.id.val = k
  sec : print.secs.val[k]? = some s.sec
  windows : windows[k]? = some s.windows
  check : s.check = if k = 0 then .Ignored else .Hashed

theorem step (b : PlanBuild.Built cached candidate 0#u64 none (.Read input) output f pb fp bytes windows_ steps tables symbols frames) {k : Nat} {s} (at_ : steps[k]? = some s) :
    k < 4 ∧ Is s k ∧ s.Sound record fp input.deref output windows 100#usize true k := by
  obtain ⟨rfl,same,rfl,wins⟩ := read b
  have sound := b.sound k s at_
  rw [wins] at sound
  have sec := sound.sec
  rw [same] at sec
  have lt : k < 4 := (List.getElem?_eq_some_iff.mp sec).1
  have id : UScalar.cast .U32 s.i = s.id := ok_injective sound.named
  have id_ : s.id.val = k := by
    rw [← id,UScalar.cast_val_eq,sound.i]; exact Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))
  refine ⟨lt,⟨sound.i,id_,sec,sound.windows,?_⟩,sound⟩
  have c := ok_injective sound.check
  rw [← c]
  by_cases h : k = 0
  · have : s.id = (0#u32 : Std.U32) := UScalar.eq_of_val_eq (id_.trans h)
    simp [h,this]
  · have : s.id ≠ (0#u32 : Std.U32) := fun e => h (by rw [← id_,e]; rfl)
    simp [h,this]

/-- The code has no other table, so that it gets a part of its own. -/
theorem no_table {s : PlanLoop.Step} {seen kind} (is : Is s 1) (same : fp = { print with patch_windows := fp.patch_windows })
    (asked : PlanStep.Asked record fp input.deref output s.i s.id s.sec s.windows seen kind) : kind = none := by
  have i : s.i = 1#usize := UScalar.eq_of_val_eq is.i
  have id : s.id = (1#u32 : Std.U32) := UScalar.eq_of_val_eq is.id
  exact asked.knows none false false (by rw [same,i]; rfl) (by rw [id]; rfl) (by rfl)

private theorem listed {f : List (Nat × Std.U8)} {k v} (h : f.lookup k = some v) : (k,v) ∈ f := by
  induction f with
  | nil => simp at h
  | cons x f ih =>
    obtain ⟨a,b⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      obtain rfl := Option.some.inj h
      obtain rfl : k = a := by simpa using e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem recalls {s : PlanLoop.Step} (is : Is s 1) {o : Previous} (was : PlanStep.Recorded record s.i s.check o) :
    PlanMeant.Recalls record input.deref output s.i s.id s.sec s.windows o [(2,6)] func.1 func.2 := by
  obtain ⟨_,_,size,_,_⟩ := recorded was
  rw [is.i] at size
  have size : 6#u32 = o.size := Option.some.inj size
  have sec : codeSec = s.sec := Option.some.inj is.sec
  have win : bald_input_patch_spans.union.WindowUnion.Explicit (vec [⟨2#usize,6#usize⟩]) = s.windows := Option.some.inj is.windows
  have id : s.id = (1#u32 : Std.U32) := UScalar.eq_of_val_eq is.id
  rw [← sec,← win,id]
  have differ : ¬ codeSec.body.len.val = o.size.val := by rw [← size]; decide
  refine ⟨rfl,rfl,by decide,by decide +kernel,by decide +kernel,?_,fun off size' e => ?_,by rw [← size]; rfl,fun k lt => ?_,⟨_,rfl,⟨_,rfl,rfl⟩,fun i => ?_⟩,fun k some_ => ?_,
    fun h => absurd h differ,fun h => absurd h differ⟩
  · simp [PlanParts.deleted,record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search]
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ok_injective ((place 1#u32).symm.trans e)))
    exact ⟨rfl,rfl⟩
  · change k < 6 at lt
    interval_cases k <;> decide +kernel
  · refine ⟨([⟨2#usize,6#usize⟩] : List bald_input_patch_spans.PatchWindow)[i.val]?,?_,by rw [← List.getElem?_map]; rfl⟩
    simp [bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied,vec,alloc.vec.Vec.deref]
  · obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp some_
    have := listed h
    refine ⟨(2,6),by simp,?_⟩
    simp at this
    rcases this with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

/-- The file says that its numbers have the lowest byte first. -/
theorem little {big : Bool} (h : PlanSections.Order output big) : big = false := by
  obtain ⟨o,e,h⟩ := h
  obtain rfl : some 0#u8 = o := ok_injective (show ok (some 0#u8) = ok o from e)
  simpa [core.option.PartialEqOption.eq,bald_output_patch_validate.bald_elf_types.ELFDATA2MSB] using h.symm

/-- The call goes to 165 in both links. -/
theorem moves : PlanValues.Moves false func.1 func.2 move := by
  refine ⟨165,⟨[100#u8,0#u8,0#u8,0#u8],rfl,fun i lt => ?_,by decide⟩,⟨[99#u8,0#u8,0#u8,0#u8],rfl,fun i lt => ?_,by decide⟩⟩ <;>
    (change i < 4 at lt; interval_cases i <;> rfl)

/-- What the planner makes of the code, if it makes a resize. -/
theorem resized {s : PlanLoop.Step} (is : Is s 1)
    (sound : s.Sound record fp input.deref output windows 100#usize true 1) {part} (m : part ∈ s.made) {o new slot ms snap copy}
    (out : part.output = some o) (mode : o.mode = .Resize new slot ms snap copy) : slot = 16#u64 ∧ ms = vec [move] := by
  obtain ⟨old,seen,kind,was,asked,good⟩ := sound.good
  have windowed : ¬ PlanVerdict.Windowed old s.sec := by
    obtain ⟨_,_,size,_⟩ := recorded was
    rw [is.i] at size
    intro h
    have h := h.1
    unfold PlanVerdict.Sized at h
    rw [← Option.some.inj is.sec,← Option.some.inj size] at h
    exact absurd h (by decide)
  cases p : s.planned with
  | Nothing => rw [p] at good; rw [good.1] at m; cases m
  | Defer j => rw [p] at good; rw [good.1] at m; cases m
  | Unplaced =>
    rw [p] at good
    obtain ⟨_,made,none_,_⟩ := good
    rw [made] at m; obtain rfl := List.mem_singleton.mp m
    rw [none_] at out; cases out
  | Kept => rw [p] at good; obtain ⟨_,_,_,_,_,_,_,w,_⟩ := good; exact absurd w windowed
  | Grown tail routes =>
    rw [p] at good
    obtain ⟨_,_,_,g,made,_,_,_,run,is_,_⟩ := good
    rw [made] at m; obtain rfl := List.mem_singleton.mp m
    obtain rfl := Option.some.inj (out.symm.trans is_)
    obtain ⟨size',slot',_,_,_,_,plan',_,_,_,_,fits,_,_,_,_,_,planned,_,mode',_⟩ := PlanParts.grown_sound run
    rw [mode'] at mode
    cases mode
    obtain rfl := Option.some.inj (ok_injective (show ok (some ⟨vec [move],vec []⟩) = ok (some plan') from planned))
    refine ⟨?_,rfl⟩
    have := ok_injective (show ok (if (UScalar.cast .U64 size').val ≤ 16 then some 16#u64 else none) = ok (some slot) from fits)
    split at this
    · exact (Option.some.inj this).symm
    · cases this

theorem known (b : PlanBuild.Built cached candidate 0#u64 none (.Read input) output f pb fp bytes windows_ steps tables symbols frames) (k : Nat) (s) (at_ : steps[k]? = some s) :
    PlanInput.Section record input.deref output s (piece k) (fields k) := by
  obtain ⟨lt,is,sound⟩ := step b at_
  by_cases one : k = 1
  · subst one
    have sec : codeSec = s.sec := Option.some.inj is.sec
    have id : s.id = (1#u32 : Std.U32) := UScalar.eq_of_val_eq is.id
    have check : s.check = .Hashed := is.check
    refine ⟨?_,?_,fun _ h => (by cases h),fun h => ?_,fun j h => ?_,fun o was h => ?_,fun h => (by rw [check] at h; cases h),fun h => (by rw [check] at h; cases h),?_,?_⟩
    · rw [← sec]; refine ⟨?_,?_,?_⟩ <;> simp [codeSec,section_,WindowGaps.Ordered]
    · rintro x ⟨⟩ o was; exact recalls is was
    · rw [id] at h; cases ok_injective ((place 1#u32).symm.trans h)
    · obtain ⟨old,seen,kind,_,asked,good⟩ := sound.good
      have p : s.planned = .Defer j := h
      rw [p,no_table is (read b).2.1 asked] at good
      cases good.2.2
    · obtain ⟨_,flags,_⟩ := recorded was
      rw [is.i] at flags
      unfold PlanVerdict.Flag at h
      rw [← Option.some.inj flags] at h
      exact absurd h (by decide)
    · rintro x ⟨⟩ k some_
      obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp some_
      have := listed h
      simp at this
      rcases this with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
    · rintro x ⟨⟩ part m o new slot ms snap copy out mode
      obtain ⟨rfl,rfl⟩ := resized is sound m out mode
      refine ⟨rfl,fun big order t mt => ?_,fun k some_ => ⟨move,by simp [vec],?_⟩⟩
      · obtain rfl : t = move := by simpa [vec] using mt
        rw [little order]; exact moves
      · obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp some_
        have := listed h
        simp at this
        rcases this with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · have none_ : piece k = none := by simp [piece,one]
    have id : s.id ≠ (1#u32 : Std.U32) := fun e => one (by rw [← is.id,e]; rfl)
    rw [none_]
    refine ⟨by simp [fields,one,WindowGaps.Ordered],fun x h => (by cases h),fun ⟨x,h⟩ => ?_,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun _ x h => (by cases h),
      fun x h => (by cases h),fun x h => by cases h⟩
    rw [place,ite_eq_right id] at h
    cases ok_injective h

/-- Without deletions, a size stays. -/
private theorem kept (start size' : Std.U64) (d : Slice (Std.U32 × Std.U32)) (none_ : d.val = []) : bald_input_patch_spans.relaxed_size d start size' = ok size' := by
  unfold bald_input_patch_spans.relaxed_size
  cases h : U64.checked_add start size' with
  | none => simp [lift,core.option.Option.filter]
  | some e =>
    simp [lift,core.option.Option.filter,bald_input_patch_spans.relaxed_size.closure.Insts.CoreOpsFunctionFnOnceTupleShared2U64Bool.call_once,core.slice.Slice.is_empty,none_]

private theorem sizes_kept {home : Std.Usize} {start size' was new old : Std.U64}
    (h : linked_sizes rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher record.deletions home start size' was = ok (new,old)) : new = size' := by
  unfold linked_sizes at h
  obtain ⟨si,_,h⟩ := PlanParts.got h
  obtain ⟨o,eo,h⟩ := PlanParts.got h
  obtain rfl : none = o := by
    simpa [record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search] using eo
  obtain ⟨e,ee,h⟩ := PlanParts.got h
  obtain ⟨d,ed,h⟩ := PlanParts.got h
  have empty : d.val = [] := by
    simp [core.option.Option.map_or] at ed
    subst ed
    obtain rfl := ok_injective (show ok (Std.Array.empty (Std.U32 × Std.U32)).to_slice = ok e from ee)
    simp [Std.Array.empty,Array.to_slice]
  rw [kept _ _ _ empty,bind_ok,kept _ _ _ empty,bind_ok] at h
  exact (Prod.mk.inj (ok_injective h)).1.symm

/-! ### The size of the function's symbol -/

private theorem mod_small {n : Nat} (h : n < 100) : n % UScalar.size .Usize = n := 
  Nat.mod_eq_of_lt (Nat.lt_trans h (by rw [UScalar.size]; exact (100#usize : Std.Usize).hBounds))

private theorem cut_is {a b : Std.Usize} {e : Slice Std.U8} (ha : a.val = 32) (hb : b.val = 56)
    (he : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) input.deref ⟨a,b⟩ = ok e) : e.val = symbol := by
  obtain rfl : a = 32#usize := UScalar.eq_of_val_eq ha
  obtain rfl : b = 56#usize := UScalar.eq_of_val_eq hb
  have : e.val = input.val.slice 32 56 := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at he
    split at he
    · obtain rfl := ok_injective he; simp [alloc.vec.Vec.deref]
    · simp at he
  rw [this]; decide +kernel

/-- The input has seven bytes for symbol 1. -/
private theorem seven {e : Slice Std.U8} {size' : Std.U64} (ev : e.val = symbol) (hz : bald_binary_read.read_u64_le e 16#usize = ok (some size')) : size' = 7#u64 := by
  have := ok_injective (show ok ((number e 16 8).map fun n => (⟨BitVec.ofNat _ n⟩ : Std.U64)) = ok (some size') from hz)
  unfold number at this
  rw [ev] at this
  exact (Option.some.inj (Eq.trans (by decide +kernel) this)).symm

/-- Symbol 1 has entry 1 of the symbol table, and no symbol has another entry. -/
private theorem entries {id : bald_input_types.SymbolId} {info slot exported} (h : PlanSizes.Entries record id info slot exported) :
    exported = none ∧ ∀ j, slot = some j → id = (1#u32 : Std.U32) ∧ j = 1#usize := by
  obtain ⟨one,_,_,two⟩ := h
  refine ⟨?_,fun j e => ?_⟩
  · rcases two with ⟨_,d,_⟩ | ⟨_,h⟩
    · cases d
    · exact h
  · subst e
    by_cases is : id = (1#u32 : Std.U32)
    · subst is
      refine ⟨rfl,?_⟩
      simp [PlanSizes.static_entry,record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
        bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,core.option.Option.map,size_writes.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolTableIdUsize.call_once,
        bald_input_types.SymbolTableId.index] at one
      exact UScalar.eq_of_val_eq (by rw [← one]; simp)
    · exfalso
      simp [PlanSizes.static_entry,record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
        bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,core.option.Option.map,is] at one

theorem size_piece : PlanSymbols.Size size 48#u64 7#u64 :=
  ⟨⟨rfl,rfl,rfl,fun k h => by simp [size,at_] at h,fun _ h => h.elim⟩,rfl,by decide +kernel,by decide⟩

theorem tables_ (same : fp = { print with patch_windows := fp.patch_windows }) : PlanInput.Tables record fp input.deref output (fun _ => size) fun _ => size := by
  refine ⟨fun s i eh sec relas h => (by cases h),fun s i sec si ii at_ => ?_⟩
  obtain rfl : (2#u32 : Std.U32) = s := Option.some.inj si
  have i_ : i = 2#usize := UScalar.eq_of_val_eq (by rw [← ok_injective (show ok (UScalar.cast .Usize 2#u32) = ok i from ii)]; simp)
  subst i_
  have sec_ : symSec = sec := by
    have := PartialLoop.got _ at_
    rw [same] at this
    exact Option.some.inj this
  subst sec_
  intro k id info new old slot exported symbol has table j which some_ entry place_ he hp
  obtain ⟨none_,sole⟩ := entries has
  obtain ⟨table_,is⟩ : table = 8#u64 ∧ slot = some j := by
    rcases which with h | ⟨_,h⟩
    · exact h
    · rw [none_] at h; cases h
  obtain ⟨id_,rfl⟩ := sole j is
  subst table_
  obtain ⟨was,a,b,home,e,start,size',named,_,ha,hb,cut,_,_,_,hz,sizes⟩ := symbol
  have k_ : k.val = 1 := by
    have := ok_injective (show ok (UScalar.cast .U32 k) = ok id from named)
    have small : k.val < 2 := (List.getElem?_eq_some_iff.mp ‹record.sym_sizes.val[k.val]? = some was›).1
    have v := congrArg UScalar.val (this.trans id_)
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))] at v
    exact v
  have a_ : a.val = 32 := by rw [ha,k_]; exact mod_small (by decide)
  have b_ : b.val = 56 := by rw [hb,a_]; exact mod_small (by decide)
  obtain rfl := seven (cut_is a_ b_ cut) hz
  obtain rfl := sizes_kept sizes
  obtain ⟨_,_,_,_,h⟩ := hp
  obtain ⟨at',e_,_,v⟩ : ∃ at', some place_ = some at' ∧ _ ∧ at'.val = (entry.val + 16) % 2^64 := by
    rcases h with ⟨h,_⟩ | ⟨at',h,x,v⟩
    · cases h
    · exact ⟨at',h,x,v⟩
  cases e_
  have : place_ = 48#u64 := UScalar.eq_of_val_eq (by rw [v,he]; rfl)
  rw [this]; exact size_piece

/-- The symbol table is left for later, as it is the one of the record. -/
theorem deferred {s : PlanLoop.Step} (is : Is s 2) (same : fp = { print with patch_windows := fp.patch_windows })
    (sound : s.Sound record fp input.deref output windows 100#usize true 2) : s.defers .Symbols := by
  obtain ⟨old,seen,kind,was,asked,good⟩ := sound.good
  have i : s.i = 2#usize := UScalar.eq_of_val_eq is.i
  have id : s.id = (2#u32 : Std.U32) := UScalar.eq_of_val_eq is.id
  have kind_ : kind = some .Symbols := asked.knows none true false (by rw [same,i]; rfl) (by rw [id]; rfl) (by rfl)
  have sec : symSec = s.sec := Option.some.inj is.sec
  have check : s.check = .Hashed := is.check
  obtain ⟨c,flags,size',hash_,_⟩ := recorded was
  rw [is.i] at flags size' hash_
  have sized : PlanVerdict.Sized old s.sec := by
    unfold PlanVerdict.Sized; rw [← sec,← Option.some.inj size']; rfl
  unfold PlanLoop.Step.defers
  cases p : s.planned with
  | Nothing =>
    exfalso
    rw [p] at good
    cases good.2 with
    | dropped flag => unfold PlanVerdict.Flag at flag; rw [← Option.some.inj flags] at flag; exact absurd flag (by decide)
    | elsewhere e => rw [c,check] at e; rcases e with e | e <;> cases e
    | hash _ _ e => rw [← sec,← Option.some.inj hash_] at e; exact absurd e (by decide)
    | output e => rw [c,check] at e; cases e
  | Defer j => rw [p,kind_] at good; rw [Option.some.inj good.2.2]
  | Unplaced => rw [p] at good; obtain ⟨_,_,_,_,_,no⟩ := good; rw [no sized] at kind_; cases kind_
  | Kept => rw [p] at good; obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,no⟩ := good; rw [no sized] at kind_; cases kind_
  | Grown tail routes => rw [p] at good; obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,no,_⟩ := good; rw [no sized] at kind_; cases kind_

/-- One size is written. -/
theorem one_size {patched blob} (same : fp = { print with patch_windows := fp.patch_windows })
    (h : PlanBuild.Symbols record fp input.deref output patched blob symbols) : PlanInput.sizesOf (fun _ => size) symbols = [size] := by
  obtain ⟨s,i,sec,_,_,_,part,writes,each,si,ii,at_,_,_,rfl,out,_,all,len,resized⟩ := h.part
  obtain rfl : (2#u32 : Std.U32) = s := Option.some.inj si
  have i_ : i = 2#usize := UScalar.eq_of_val_eq (by rw [← ok_injective (show ok (UScalar.cast .Usize 2#u32) = ok i from ii)]; simp)
  subst i_
  have sec_ : symSec = sec := by
    have := PartialLoop.got _ at_
    rw [same] at this
    exact Option.some.inj this
  subst sec_
  have sizes_ : fp.sym_sizes = vec [0#u32,7#u32] := by rw [same]; rfl
  rw [sizes_] at len
  obtain ⟨m0,m1,rfl⟩ : ∃ m0 m1, each = [m0,m1] := List.length_eq_two.mp len
  obtain ⟨_,now,was,_,en,ew,r⟩ := resized 0#usize m0 rfl
  rw [sizes_] at en
  obtain rfl : 0#u32 = now := Option.some.inj en
  obtain rfl : 0#u32 = was := Option.some.inj ew
  obtain rfl : m0 = [] := by
    rcases r with ⟨_,h⟩ | ⟨h,_⟩
    · exact h
    · exact absurd rfl h
  obtain ⟨id,now,was,named,en,ew,r⟩ := resized 1#usize m1 rfl
  rw [sizes_] at en
  obtain rfl : 7#u32 = now := Option.some.inj en
  obtain rfl : 6#u32 = was := Option.some.inj ew
  rcases r with ⟨h,_⟩ | ⟨_,a,b,home,e,info,start,size',new,old,slot,exported,w,v,ha,hb,he,hi,_,_,_,_,_,has,ww,wv,rfl⟩
  · exact absurd h (by decide)
  have id_ : (1#u32 : Std.U32) = id := UScalar.eq_of_val_eq (by rw [← ok_injective (show ok (UScalar.cast .U32 1#usize) = ok id from named)]; simp)
  subst id_
  obtain ⟨rfl,_⟩ := entries has
  obtain rfl : v = none := wv
  obtain ⟨j,rfl⟩ : ∃ j, slot = some j := by
    have one := has.1
    simp [PlanSizes.static_entry,record,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
      bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,core.option.Option.map,size_writes.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6SymbolTableIdUsize.call_once,
      bald_input_types.SymbolTableId.index] at one
    exact ⟨_,one.symm⟩
  obtain ⟨_,entry,f',_,place_,rfl⟩ := ww
  obtain ⟨at',rfl⟩ : ∃ at', f' = some at' := by
    obtain ⟨_,_,_,_,⟨_,_,_,func_,_⟩ | ⟨at',h,_⟩⟩ := place_
    · exfalso
      have a_ : a.val = 32 := by rw [ha]; exact mod_small (by decide)
      have b_ : b.val = 56 := by rw [hb,a_]; exact mod_small (by decide)
      have ev := cut_is a_ b_ he
      unfold Slice.index_usize at hi
      split at hi
      · simp at hi
      · rename_i e'
        obtain rfl := ok_injective hi
        change e.val[4]? = _ at e'
        rw [ev] at e'
        rw [← Option.some.inj e'] at func_
        exact absurd func_ (by decide +kernel)
    · exact ⟨at',h⟩
  simp [PlanInput.sizesOf,out,all]

/-! ### The whole patch -/

theorem called : PlanFits.Called (σ := Unit) := by
  intro v sec data place dels output x run
  change (do
    let x ← _root_.bald_input_patch_compare.compare_output (PlanFits.C.ofView v) (PlanFits.C.ofSec sec) data place dels output
    ok (PlanFits.answer x)) = ok x at run
  obtain ⟨y,e,run⟩ := PlanSections.got run
  obtain rfl := ok_injective run
  rw [e,PlanFits.answered]

/-- The planned file serves the function and the size. -/
theorem planned (host : UScalar.size .Usize = 2 ^ 64) (run : made = ok (some f)) : PlanPatch.Planned output (file f) [func,size] := by
  obtain ⟨pb,fp,bytes,windows_,steps,tables,symbols,frames,b⟩ := PlanBuild.build_sound run
  obtain ⟨rfl,same,rfl,wins⟩ := read b
  have serves := PlanInput.input_serves (size := fun _ => size) (record := fun _ => size) b host called (file f)
    (fun d h => (ok_injective h).symm) (known b) (tables_ same)
  have four : steps.length = 4 := by rw [b.each,same]; rfl
  have two : steps[2]? = some steps[2] := List.getElem?_eq_getElem (by omega)
  have sized : PlanInput.sizesOf (fun _ => size) symbols = [size] := by
    obtain ⟨_,is,sound⟩ := step b two
    rcases b.symbols with ⟨_,_,_,h⟩ | ⟨no,_⟩
    · exact one_size same h
    · exact absurd (deferred is same sound) (no _ (List.getElem_mem _))
  have unwound : frames = [] := by
    rcases b.frames with ⟨_,h⟩ | ⟨_,h⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,no,_⟩ := h.parts; cases no
    · exact h
  rw [four,sized,unwound] at serves
  exact ⟨f.secs.val,serves,by simp [PlanInput.outputs,file,PlanFits.each,List.filterMap_map,List.map_filterMap,Function.comp_def]⟩

/-- **All assumptions of `patch_leaves_full_link` hold for this link**: if the planner and the check return the results that Lean computes above, the patched file is the
one of the full link. -/
theorem applies {out} (host : UScalar.size .Usize = 2 ^ 64) (run : made = ok (some f))
    (accepted : bald_output_patch_validate.validate_patch_plan output (plan f) = ok (.Ok out)) :
    ∃ file, PatchedFile.apply slack output (out.operations.val.map (PlanServes.carry id)) = ok file ∧
      PatchedLink.stamped new.zero new.stamp (file.val[·]?) = new.image :=
  PlanPatch.patch_leaves_full_link (plan := plan f) (meta_ := none) (others := []) [(file f,[func,size])] rfl (fun x m => by obtain rfl := List.mem_singleton.mp m; exact planned host run)
    (by simp [PlanFiles.Both,plan]) (by simp) ⟨rfl,rfl,fun y m => by simp at m; rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩⟩ apart full (nothing f) accepted fills executable id

#print axioms applies

end PlanPatchExample
