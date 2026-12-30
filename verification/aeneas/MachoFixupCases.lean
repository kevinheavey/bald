import MachoFinishDyld

/-! A small library with a slot of each kind, and a small image with chains. -/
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

def spell (v : List Std.U8) : String := String.ofList (v.map fun b => Char.ofNat b.val)

instance : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 := List (Slice Std.U8)
  type4 := Unit
  type5 := Unit

def own (seg : bald_macho_ids.OutputSegmentId) (off : Nat) : bald_macho_opcodes.Rebase := ⟨seg,⟨BitVec.ofNat 64 off⟩,none⟩

def small (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

instance : Calls Unit where
  function0 _ f := ok (.Ok (),f)
  function1 _ := ok ()
  function2 _ := ok ()
  function3 _ f := ok (.Ok (),f)
  function4 _ f := ok (.Ok (),f)
  function5 _ _ _ _ := ok ()
  function6 _ _ _ := ok ()
  function7 _ _ _ _ := ok ()
  function8 _ _ := ok ()
  function9 _ f := ok (.Ok (),f)
  function10 _ f := ok (.Ok (),f)
  -- A stand-in for bald-macho-chained, which says what it was given: the number of segments, and three numbers for each fixup. The second one tells rebases.
  function11 image segs fixups _ _ _ _ := ok (.Ok (vec (small segs.val.length :: fixups.val.flatMap fun f => match f.kind with
    | .Rebase t => [small f.offset.val,1#u8,small (t.val/2^12)]
    | .Bind i _ => [small f.offset.val,0#u8,small i.val])),image,fixups)
  function12 _ := ok (some .Arm64)
  -- The inputs have a pointer of each kind.
  function13 _ _ := ok (.Ok ⟨vec [⟨0#u32,⟨2#u8,0x100#u64,1#i64,alloc.slice.Slice.into_vec (text "_other"),0#i64,false,none⟩⟩],vec [own 2#u8 0x108],
    vec [⟨2#u8,0x110#u64,alloc.slice.Slice.into_vec (text "_weak"),0#i64,none⟩]⟩)
  function14 _ _ := ok ⟨vec [],vec []⟩
  function15 := ok ⟨vec [],0#usize⟩
  function16 _ := ok ()
  function17 _ := ok (none,())
  function18 t s := ok ((t.findIdx? fun x => x.val = s.val).map number)
  function19 t n := ok (t.getD n.val (text ""))
  -- The first slot is a personality's.
  function20 _ _ _ _ := ok ⟨[0x4000#u64]⟩
  function21 _ _ _ _ _ := ok (vec [])
  function22 _ _ := ok ()
  function23 _ := ok true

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

/-- A number in parts of seven bits, and what follows. -/
def part (l : List Nat) : Nat × List Nat :=
  let more := l.takeWhile (128 ≤ ·)
  let own := l.take (more.length+1)
  (own.foldr (fun b n => 128*n+b%128) 0,l.drop own.length)

/-- The places that opcodes name, by segment and offset. -/
def places (slides : Bool) : Nat → List Nat → Nat × Nat → List (Nat × Nat)
  | 0, _, _ | _, [], _ => []
  | fuel+1, b :: l, (seg,off) =>
    let n := b%16
    match b/16, slides with
    | 0, _ => []
    | 2, true | 7, false => places slides fuel (part l).2 (n,(part l).1)
    | 5, true => (List.range n).map (fun i => (seg,off+8*i)) ++ places slides fuel l (seg,off+8*n)
    | 9, false => (seg,off) :: places slides fuel l (seg,off+8)
    | 4, false => places slides fuel ((l.dropWhile (· != 0)).drop 1) (seg,off)
    | 2, false | 6, false => places slides fuel (part l).2 (seg,off)
    | _, _ => places slides fuel l (seg,off)

/-- The rows of the older tables, as places. -/
def classic (pie : Bool) : Option (List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat)) :=
  let read (slides : Bool) (v : alloc.vec.Vec Std.U8) := places slides v.val.length (v.val.map (·.val)) (0,0)
  match blobs false pie with
  | some (.Classic r b w) => some (read true r,read false b,read false w)
  | _ => none
/-- The names of the other form, with their libraries and whether they are optional. -/
def chains : Option (List (String × Int × Bool)) := match blobs true true with
  | some (.Chained (.Ok x)) => some (x.planned.imports.val.map fun i => (spell i.name.val,i.lib_ordinal.val,i.weak))
  | _ => none

/-- A slot that dyld binds isn't moved as well. -/
def SlotSlides : Option Nat := (classic true).map (·.1.length)
/-- The slot of the thread's variable has its number. -/
def SlotThreads : Option Bool := (classic true).map (·.2.1.contains (1,0x38))
/-- Others may replace only a weak definition. -/
def SlotWeak : Option Bool := (classic true).map (·.2.2.contains (1,0x28))
/-- A name that may be missing stays so. -/
def SlotOptional : Option Bool := chains.map (·.contains ("_optional",0,true))
/-- The segments for data come after that of the code. -/
def SlotSegment : Option Bool := (classic true).map (·.2.1.contains (1,0))
/-- The older form looks twice for another image's weak definition. -/
def SlotDefault : Option Bool := (classic true).map (·.2.2.contains (1,8))
/-- The form with chains looks in all images at once. -/
def SlotEverywhere : Option Bool := chains.map (·.contains ("_shared_elsewhere",-3,false))
/-- Slots start where layout put them. -/
def SlotStart : Option Bool := (classic true).map (·.2.1.contains (1,0x10))
/-- Only arm64e has signed pointers. -/
def SlotSigned : Option Nat := match blobs true true with
  | some (.Chained (.Ok x)) => some (x.planned.binds.val.countP (·.auth.isSome))
  | _ => none

/-! ## An image with chains

It is at 0x10000. The part of the file that Bald changes begins with the first segment for data, which has pointers to two names, one of them twice, and one to itself. -/

def spread : bald_macho_layout.ImageLayout := { layout true with
  data_vmaddr := 0x14000#u64
  data_segs := vec [⟨.ofList [],0x14000#u64,0x4000#u64,0x4000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩,
    ⟨.ofList [],0x18000#u64,0x4000#u64,0x8000#u64,0x4000#u64,3#i32,3#i32,0#u32,vec []⟩] }

def wants (off : Nat) (n : String) : bald_macho_opcodes.Bind := ⟨2#u8,⟨BitVec.ofNat 64 off⟩,1#i64,alloc.slice.Slice.into_vec (text n),0#i64,false,none⟩

/-- What the encoder is given: the number of segments, and three numbers for each fixup. And the names of the imports. -/
@[noinline, nospecialize] def chained (_ : Foreign Unit) (_ : Calls Unit) (spread : bald_macho_layout.ImageLayout) :
    Option (List Std.U8 × List String) := observed do
  let image := slice ((List.range 0x20).map fun i => if i = 9 then 0x40#u8 else if i = 10 then 1#u8 else 0#u8)
  let planned ← plan_chained .alone (vec [wants 0 "_a",wants 0x10 "_b",wants 0x18 "_a"]) (vec [own 2#u8 8]) spread 1#u8 0x10000#u64
  match planned with
  | .Err _ => fail .panic
  | .Ok planned => do
    let (told,_) ← build_chained .alone image 0x4000#usize ⟨planned,spread,1#u8,0x10000#u64,0x4000#u64,false⟩
    match told with
    | .Ok told => ok (told.val,planned.imports.val.map fun i => spell i.name.val)
    | .Err _ => fail .panic

def chainedImage : Option (List Std.U8 × List String) := chained inferInstance inferInstance spread

def told (i : Nat) : Option Nat := chainedImage.map fun (l,_) => (l.getD i 0#u8).val

/-- Each pointer has the number of its name. -/
def ChainNumbers : Option (List String) := chainedImage.map fun (l,names) => [3,9,12].map fun p => names.getD (l.getD p 0#u8).val ""
/-- The other pointer counts from the start of the image. -/
def ChainTarget : Option Nat := (told 6).map (·*2^12)
/-- It follows the first one. -/
def ChainNext : Option Nat := told 4
/-- All segments are there. -/
def ChainSegments : Option Nat := told 0
end MachoFixupCases
