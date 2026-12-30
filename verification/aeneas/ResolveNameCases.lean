import PeResolveTarget

/-! A link with one object and a few names, and what each of them leads to. -/
open Aeneas Aeneas.Std Result bald_pe_resolve_target
namespace ResolveNameCases

/-- The tables that the crate looks into are functions and lists here. Nothing that an example reaches uses the other types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := List bald_coff_types.Symbol
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := List Bool
  type13 V := List Std.U8 → Option V
  type14 := Slice Std.U8

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

/-- The bytes of a short name before the first zero. -/
def bytes (s : bald_coff_types.Symbol) : Slice Std.U8 :=
  .from (s.name_raw.val.takeWhile (· != 0#u8)) (by
    have := (List.takeWhile_sublist (p := (· != 0#u8)) (l := s.name_raw.val)).length_le
    have : s.name_raw.val.length = 8 := by simp
    scalar_tac)

/-- Section `n` of the object is at offset `16 n` of output section 1, if it stays. -/
def place (n : Nat) (kept : Bool) : bald_pe_write_plan.Placement :=
  ⟨0#u32,1#u32,⟨BitVec.ofNat 64 (16*n)⟩,if kept then .Retained else .Discarded,false,false⟩

instance calls : Calls Unit where
  function0 x := ok x
  function1 s := ok s.keys.isEmpty
  function2 _ _ := ok none
  function3 _ s := ok (bytes s)
  function4 _ i := ok (if i = 1#u32 then some 2#u32 else none)
  function5 _ := ok (Slice.new _)
  function6 (l : List bald_coff_types.Symbol) i := ok l[i.val]?
  function7 _ _ := ok ()
  function8 _ := ok 0#usize
  function9 (l : List Bool) i := ok (l[i.val]?.map (place i.val))
  function10 _ _ _ := ok ""
  function11 _ _ := ok none
  function12 _ _ _ _ _ := ok none
  function13 _ m n := ok (m n.val)
  function14 f p := f p
  function15 d := ok d
  function16 s := ok s
  function17 _ _ _ := ok false
  function18 _ _ _ _ := ok (.Err ())
  function19 _ _ _ := ok ()
  function20 _ _ _ _ := ok (.Err ())

/-- `w` is a weak name, whose fallback `z` is the number seven. `n` is defined as a number here, but an earlier file has it. `l` is a label in the
first section, and `m` one in the second, which is not in the image. -/
def symbol (c : Std.U8) (value : Std.U32) (part : Std.I32) (storage : Std.U8) : bald_coff_types.Symbol :=
  ⟨Array.make 8#usize [c,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8],0#u32,value,part,0#u16,storage,0#u8⟩
def symbols : List bald_coff_types.Symbol :=
  [symbol 108#u8 4#u32 1#i32 3#u8,symbol 119#u8 0#u32 0#i32 105#u8,symbol 122#u8 7#u32 (-1)#i32 2#u8,symbol 110#u8 9#u32 (-1)#i32 2#u8,
   symbol 109#u8 4#u32 2#i32 3#u8,symbol 106#u8 0#u32 0#i32 2#u8,symbol 97#u8 0#u32 0#i32 2#u8,symbol 113#u8 0#u32 0#i32 2#u8]

abbrev Name := Slice Std.U8
def one (c : Std.U8) : Name := slice [c]
def imported (c : Std.U8) : Name := slice [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8,c]

/-- `n` is at 5000 and `d` at 6000, the import slot of `x` at 7000 and the jump of `j` at 8000. `w` falls back to `d`, `a` is another name for `j`, and `q`
for `__imp_x`. -/
def context : RelocTargetContext where
  objects := Slice.new _
  absolutes := ⟨[(one 122#u8,7#u64)]⟩
  unresolved := ⟨[]⟩
  definitions := fun n => if n = [110#u8] then some ⟨5000#u64,1#u32,none⟩ else if n = [100#u8] then some ⟨6000#u64,1#u32,none⟩ else none
  alternate_names := ⟨[(one 97#u8,one 106#u8),(one 113#u8,imported 120#u8)]⟩
  coff_weak := ⟨[(one 119#u8,one 100#u8)]⟩
  local_rvas := .Placed symbols [true,false] (slice [0#u64,4096#u64]) none
  placements := [true,false]
  comdats := Slice.new _
  import_slot_rvas := ⟨[(one 120#u8,7000#u64)]⟩
  thunk_rvas := ⟨[(one 106#u8,8000#u64)]⟩
  x64_import_slots := none
  null_weak := ⟨[]⟩

def object : bald_coff.CoffObject :=
  ⟨"",(),Slice.new _,⟨0x8664#u16,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16⟩,(),alloc.vec.Vec.new _,0#u32,false,none,symbols,(),Slice.new _,.Regular,0#usize,0#usize,
    0#usize,(),alloc.vec.Vec.new _,false,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    0#usize,(),.Empty,(),(),(),()⟩

/-- Whether it is a number, and the address or the number. -/
def target (i : Std.U32) : Option (Bool × Nat) :=
  match symbols[i.val]? with
  | none => none
  | some s => match (resolve_target object s i context .Forbid).match with
    | .ok (.Ok t) => some (match t.kind with | .Image _ => false | _ => true,t.rva.val)
    | _ => none

/-- The label is at 4096+4, the weak name is the number seven, `n` is where the earlier file has it, and nothing can lead to `m`. -/
def ResolveNull := target 1#u32
def ResolveOuter := target 3#u32
def ResolveKept := (target 0#u32,target 4#u32)
def ResolveThunk := target 6#u32
def ResolveSlot := target 7#u32

/-- No weak name has a fallback of its own here. -/
def nowhere : core.ops.function.Fn Unit Name (Option bald_pe_write_plan.Def) where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok none }, call_mut := fun _ _ => ok (none,()) }
  call _ _ := ok none

/-- What a table of handlers lists for a name. -/
def listed (n : Name) : Option Nat :=
  match (guard.search nowhere n context false ()).match with
  | .ok (some (.Definition d)) => some d.rva.val
  | .ok (some (.Import a)) => some a.val
  | _ => none

/-- `a` leads to the jump of `j`. Only a slot has the name `x`, and that is under `__imp_x`. -/
def ListedNumber := listed (one 97#u8)
def ListedThunk := listed (one 120#u8)
end ResolveNameCases
