import MachoLayout

/-! Layout of six sections in three segments: a page has 32 bytes, and the headers have 64. And `stack` alone. -/
open Aeneas Aeneas.Std Result
open bald_macho_layout
namespace MachoLayoutCases

def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)

def section_ (segment title : String) (flags : Std.U32) (size : Std.U64) (align : Std.U32) (zeros : Bool) : bald_macho_core.OutSec :=
  ⟨segment,title,flags,align,⟨size,0#u64⟩,0#u64,0#u32,zeros,0#u32,0#u32,alloc.vec.Vec.new _⟩

/-- Zeros, code, data, thread-local zeros and data, and a section of a segment that Bald doesn't know. -/
def merged : Slice bald_macho_core.OutSec := few [section_ "__DATA" "__bss" 1#u32 7#u64 1#u32 true,section_ "__TEXT" "__text" 0x80000000#u32 5#u64 2#u32 false,
  section_ "__DATA" "__data" 0#u32 3#u64 4#u32 false,section_ "__DATA" "__thread_bss" 0x12#u32 9#u64 3#u32 true,section_ "__DATA" "__thread_data" 0x11#u32 5#u64 0#u32 false,
  section_ "__MORE" "__more" 0#u32 1#u64 0#u32 false]

/-- Bytes that a section may grow by. -/
def room : core.ops.function.Fn Unit bald_macho_core.OutSec Std.U64 := ⟨⟨⟨fun _ _ => ok 16#u64⟩,fun _ _ => ok (16#u64,())⟩,fun _ _ => ok 16#u64⟩

abbrev Seen := List Nat × List (List Nat) × List (Nat × Nat × Nat) × Nat × List (Nat × Nat × Nat)

def seen (g : Groups) (s : Slice bald_macho_core.OutSec) (size : Std.U64) (spans : alloc.vec.Vec (Std.U64 × Std.U64 × Std.U64)) : Seen :=
  (g.text.val.map fun (k : Std.U32) => k.val,g.data.val.map fun (m : alloc.vec.Vec Std.U32) => m.val.map (·.val),s.val.map fun t => (t.align_pow2.val,t.extent.size.val,t.addr.val),
    size.val,spans.val.map fun x => (x.1.val,x.2.1.val,x.2.2.val))

/-- The order of the sections by segment, the alignment, size and address of each, and the size of `__TEXT` and the spans of the other segments. -/
def layout : Option Seen :=
  match (do
    let s ← adjust merged none (few [("__DATA","__data",1#u32)])
    let s ← align_threads s
    let (r,s) ← reserve room s (few []) ()
    match r with
    | .Err _ => ok none
    | .Ok _ =>
      let v ← order s true
      let g ← groups s (alloc.vec.Vec.deref v) (few ["__MORE"])
      match g with
      | .Err _ => ok none
      | .Ok g =>
        let (r,s) ← place s (alloc.vec.Vec.deref g.text) (alloc.vec.Vec.deref g.data) (0x10000#u64,64#u64) 32#u64
        match r with
        | .Err _ => ok none
        | .Ok (size,spans) => ok (some (seen g s size spans)) : Result (Option Seen)).match with
  | .ok r => r
  | _ => none

def sections : Option (List Nat × List (List Nat)) := layout.map fun x => (x.1,x.2.1)
def aligns : Option (List Nat) := layout.map fun x => x.2.2.1.map (·.1)
def spans : Option (Nat × List (Nat × Nat × Nat)) := layout.map (·.2.2.2)

def AdjustAlign := aligns
def ThreadAlign := aligns
def ReserveAlign := aligns
def OrderAll := sections
def GroupOnce := sections
def GroupOwn := sections
def SpanNext := spans
def SpanSize := spans
def PlaceNext := spans

/-- The addresses in the order of the sections, and the two ends. -/
def stacked : Option (List Nat × Nat × Nat) :=
  match (stack (few [section_ "__DATA" "__data" 0#u32 5#u64 0#u32 false,section_ "__DATA" "__data" 0#u32 3#u64 4#u32 false,section_ "__DATA" "__bss" 1#u32 7#u64 1#u32 true])
    (few [0#u32,1#u32,2#u32]) 0x1001#u64).match with
  | .ok (.Ok (e,f),s) => some (s.val.map (·.addr.val),e.val,f.val)
  | _ => none

def StackBehind := stacked
def StackFilled := stacked

end MachoLayoutCases
