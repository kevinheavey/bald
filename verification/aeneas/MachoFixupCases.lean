import MachoFinishDyld

/-! A small library with a slot of each kind. The encodings are stand-ins that keep the rows. -/
open Aeneas Aeneas.Std Result bald_macho_finish_dyld
namespace MachoFixupCases

def slice {α : Type} (xs : List α) : Slice α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def vec {α : Type} (xs : List α) : alloc.vec.Vec α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)
def text (s : String) : Slice Std.U8 := slice (s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩)
def number (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

/-- All names. The number of a name is its place. The last two are defined here, and others may replace the last. -/
def names : List (Slice Std.U8) := ["_other","_shared_elsewhere","_optional","_own","_weak"].map text

/-- The library of each name of another image. -/
def libraries : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal := ⟨vec [1#u32,2#u32,3#u32],vec [(0#u32,1#i64),(1#u32,2#i64),(2#u32,1#i64)]⟩

/-- The place of a row, and what it is for. -/
abbrev Row := Nat × Nat × String

def spell (v : List Std.U8) : String := String.ofList (v.map fun b => Char.ofNat b.val)
def ofRebase (r : bald_macho_opcodes.Rebase) : Row := (r.seg.val,r.seg_off.val,"")
def ofBind (r : bald_macho_opcodes.Bind) : Row := (r.seg.val,r.seg_off.val,s!"{spell r.name.val} {r.dylib_ordinal.val} {r.weak}")
def ofWeak (r : bald_macho_opcodes.WeakBind) : Row := (r.seg.val,r.seg_off.val,spell r.name.val)

/-- Rows as bytes that `rowsOf` finds again: the place in the segment, by eights, and the segment. -/
def put (rows : List Row) : alloc.vec.Vec Std.U8 := vec (rows.flatMap fun r => [⟨BitVec.ofNat 8 r.1⟩,⟨BitVec.ofNat 8 (r.2.1/8)⟩])

instance : Foreign Unit where
  type0 := Unit
  type1 := Nat
  type2 := Unit
  type3 := Unit
  type4 := List (Slice Std.U8)
  type5 := Unit

def own (seg : bald_macho_ids.OutputSegmentId) (off : Nat) : bald_macho_opcodes.Rebase := ⟨seg,⟨BitVec.ofNat 64 off⟩,none⟩

instance : Calls Unit where
  function0 _ _ _ := ok .eq
  function1 _ r _ := match r with | .Ok x => ok (.Ok x) | .Err _ => .fail .panic
  function2 _ _ _ := ok .eq
  function3 _ _ _ _ _ := ok none
  function4 _ _ _ _ := ok .eq
  function5 _ _ := ok ()
  function6 _ f := ok (.Ok (),f)
  function7 _ f := ok (.Ok (),f)
  function8 _ := ok (some .Arm64)
  function9 _ _ := ok (.Err ())
  function10 _ _ := ok (.Err ())
  function11 _ r rs _ := ok (.Ok (),put ((r :: rs.val).map ofRebase))
  function12 _ rs := ok (.Ok (),put (rs.val.map ofBind))
  function13 _ rs _ := ok (.Ok (),put (rs.val.map ofWeak))
  -- The inputs have a pointer of each kind.
  function14 _ input := ok (.Ok ⟨vec [⟨0#u32,⟨2#u8,0x100#u64,1#i64,alloc.slice.Slice.into_vec (text "_other"),0#i64,false,none⟩⟩],vec [own 2#u8 0x108],
    vec [⟨2#u8,0x110#u64,alloc.slice.Slice.into_vec (text "_weak"),0#i64,none⟩]⟩)
  function15 _ _ := ok ⟨vec [],vec []⟩
  function16 := ok ⟨vec [],0#usize⟩
  function17 _ := ok ()
  function18 _ := ok (none,())
  function19 t s := ok ((t.findIdx? fun x => x.val = s.val).map number)
  function20 t n := ok (t.getD n.val (text ""))
  function21 := ok ()
  function22 _ _ _ _ := ok ⟨[]⟩
  -- Keeps the rows as imports, with their places in the order.
  function23 _ binds rebases _ _ _ := ok (.Ok ⟨vec [],vec (binds.val.map fun b => ⟨b.name,b.dylib_ordinal,b.weak⟩),rebases,
    vec (binds.val.map fun b => (b.seg_off,number b.seg.val))⟩)
  function24 _ _ _ _ _ := ok (vec [])
  function25 _ _ := ok ()
  function26 _ := ok true

def set (ns : List Nat) : bald_macho_name_map.NameSet := ⟨vec [⟨BitVec.ofNat 64 (ns.map (2^·)).sum⟩],⟨BitVec.ofNat _ ns.length⟩⟩
def table (es : List (Nat × Std.U64)) : bald_macho_name_map.NameMap Std.U64 :=
  ⟨vec ((List.range 5).map fun n => number (((es.findIdx? (·.1 == n)).map (·+1)).getD 0)),vec (es.map fun e => (number e.1,e.2))⟩
def none_ {V : Type} : bald_macho_name_map.NameMap V := ⟨vec [],vec []⟩

/-- Three slots for other images from 0x4000, one for a variable of a thread, and the two definitions of this image after them. -/
def imports : bald_macho_core.Imports where
  stub := none_
  thumb_tails := none_
  interwork := ⟨[]⟩
  weak_stub := none_
  objc_stub := none_
  got := none_
  names := set [0,1,2]
  tlv := none_
  local_got := table [(3,0x4020#u64),(4,0x4028#u64)]
  local_got_symbol := ⟨[]⟩
  tlv_symbol := ⟨[]⟩

def layout (chained : Bool) : bald_macho_layout.ImageLayout where
  text_out := vec []
  data_out := vec []
  install_name := .ofList []
  sizeofcmds := 0#u32
  arm64e := false
  chained := if chained then some () else none
  text_vmsize := 0x4000#u64
  text_filesize := 0x4000#u64
  data_vmaddr := 0x4000#u64
  data_vmsize := 0x8000#u64
  data_fileoff := 0x4000#u64
  data_segs := vec [⟨.ofList [],0x4000#u64,0x4000#u64,0x4000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩,
    ⟨.ofList [],0x8000#u64,0x4000#u64,0x8000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩]
  linkedit_fileoff := 0xc000#u64

def input (chained pie : Bool) : DyldInput where
  context := ⟨slice [],⟨⟨slice [],vec []⟩⟩,names,⟨vec [],vec []⟩,none_,libraries,set [2],set [1],set [4],slice [],set []⟩
  image := ⟨slice [],layout chained,0#u64,0x4000#u64⟩
  fixups := ⟨imports,slice [0x4020#u64,0x4028#u64],slice [(0#u64,0x4040#u64)],slice [(1#u32,0#u32)],slice [0#u32,1#u32,2#u32],0x4000#u64,0x4030#u64,⟨[]⟩⟩
  mode := ⟨.Dylib,(13#u32,0#u32,0#u32),.Arm64,!pie⟩

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

/-- Lean's compiler can't specialize `plan` for these functions. -/
@[noinline, nospecialize] def run (_ : Foreign Unit) (_ : Calls Unit) (i : DyldInput) : Option (core.result.Result DyldPlan anyhow.Error) := observed (plan .alone i)

def blobs (chained pie : Bool) : Option (FixupBlobs (core.result.Result ChainedInput anyhow.Error)) := (run inferInstance inferInstance (input chained pie)).bind fun
  | .Ok p => some p.fixups
  | .Err _ => none

/-- The rows of one of the older tables, as places. -/
def places (v : alloc.vec.Vec Std.U8) : List (Nat × Nat) :=
  let l := v.val.map (·.val)
  (List.range (l.length/2)).map fun i => (l.getD (2*i) 0,8*l.getD (2*i+1) 0)
def classic (pie : Bool) (pick : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8) : Option (List (Nat × Nat)) :=
  match blobs false pie with
  | some (.Classic r b w) => some (places (pick r b w))
  | _ => none
/-- The names of the other form, with their libraries and whether they are optional. -/
def chains : Option (List (String × Int × Bool)) := match blobs true true with
  | some (.Chained (.Ok x)) => some (x.planned.imports.val.map fun i => (spell i.name.val,i.lib_ordinal.val,i.weak))
  | _ => none

/-- A slot that dyld binds isn't moved as well. -/
def SlotSlides : Option Nat := (classic true fun r _ _ => r).map List.length
/-- The slot of the thread's variable has its number. -/
def SlotThreads : Option Bool := (classic true fun _ b _ => b).map (·.contains (1,0x38))
/-- Others may replace only a weak definition. -/
def SlotWeak : Option Bool := (classic true fun _ _ w => w).map (·.contains (1,0x28))
/-- A name that may be missing stays so. -/
def SlotOptional : Option Bool := chains.map (·.contains ("_optional",0,true))
/-- The segments for data come after that of the code. -/
def SlotSegment : Option Bool := (classic true fun _ b _ => b).map (·.contains (1,0))
/-- The older form looks twice for another image's weak definition. -/
def SlotDefault : Option Bool := (classic true fun _ _ w => w).map (·.contains (1,8))
/-- The form with chains looks in all images at once. -/
def SlotEverywhere : Option Bool := chains.map (·.contains ("_shared_elsewhere",-3,false))
/-- Slots start where layout put them. -/
def SlotStart : Option Bool := (classic true fun _ b _ => b).map (·.contains (1,0x10))
end MachoFixupCases
