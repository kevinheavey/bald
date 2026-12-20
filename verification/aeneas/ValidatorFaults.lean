import Buckets
import History
import Operands
import Calls
import Sections

/-! Independent execution witnesses. Failure or divergence is distinct
from a Rust function returning a negative answer. -/
open Aeneas Aeneas.Std Result

private def load : history.Segment :=
  ⟨1#u32, 4#u32, 0#u64, 0#u64, 4#u64, 4#u64, 1#u64⟩

private def image (x : Std.U8) : Slice Std.U8 :=
  .from [0#u8, 0#u8, x, 0#u8] (by simp; scalar_tac)

def Validation.found {T : Type} (value : Result (Option T)) : Option Bool :=
  match value.match with
  | .ok opt => some opt.isSome
  | _ => none

private def accepted {T E : Type} (value : Result (core.result.Result T E)) : Option Bool :=
  match value.match with
  | .ok (.Ok _) => some true
  | .ok (.Err _) => some false
  | _ => none

-- The first file byte is not the second file byte.
def X28 := Validation.found (history.relr.tail load 0#u64 1#u64 1#u64)

-- The new reserve is one byte too long.
def X29 : Option Bool :=
  match (history.relr.admit 1#u64 65538#u64 false true).match with
  | .ok b => some b
  | _ => none

def X30 : Option Bool :=
  match (history.relr.checked_tail 0#u64 (image 1#u8) (some (image 0#u8))).match with
  | .ok b => some b
  | _ => none

-- Mismatch between virtual and file coordinates.
def X31 := Validation.found (history.tls.outside load ⟨0#u64, 1#u64, 1#u64⟩)

-- The first byte after the template changed. The prefix still matches.
def X32 := accepted (history.tls.preserved (image 1#u8) (image 0#u8) load ⟨1#u64, 1#u64, 1#u64⟩)

-- A zero-length gap at EOF is valid.
def X33 := Validation.found (history.unwind.gap 0#u64 1#u64 1#u64 1#usize)

private def label (c : Std.U8) : Slice Std.U8 := .from [c] (by simp; scalar_tac)

private def entry (key : Slice Std.U8) (offset : Std.U64) (x : Std.U8) : sections.Section :=
  ⟨key, 1#u32, 2#u64, offset, offset, 4#u64, 1#u64, 0#u64, 0#usize, 0#usize, image x⟩

private def probe : core.ops.range.Range Std.Usize := ⟨2#usize, 3#usize⟩

-- Both section keys match but the retired byte does not.
def X34 : Option Bool :=
  let h := entry (label 104#u8) 0#u64 0#u8
  let f := entry (label 102#u8) 3#u64 0#u8
  let rows : Slice sections.Section := .from [h,f] (by simp; scalar_tac)
  match (sections.unwind.explained h f (image 1#u8) probe (some (rows,image 0#u8))).match with
  | .ok b => some b
  | _ => none

def X35 : Option Bool :=
  let family : Slice Std.U8 := .from [46#u8,100#u8,97#u8,116#u8,97#u8] (by simp; scalar_tac)
  let prior : Slice sections.Section := .from [entry family 0#u64 0#u8] (by simp; scalar_tac)
  accepted (do
    let slot ← sections.data.Slot.find (entry family 0#u64 1#u8) (some prior)
    sections.data.Slot.check slot family (image 1#u8) probe)

-- With no prior jump, the old name is only present at the call site.
def X36 : Option Bool :=
  let old : core.ops.function.FnOnce Unit Std.U64 (Option Std.U8) :=
    ⟨fun _ x => ok (if x = 8#u64 then some 1#u8 else none)⟩
  let now : core.ops.function.FnOnce Unit Std.U64 (Option (Std.U8 × Bool)) :=
    ⟨fun _ x => ok (if x = 13#u64 then some (1#u8,true) else none)⟩
  accepted (calls.forward.checked_jump {partialEqInst := core.cmp.PartialEqU8} old now
    8#u64 false (core.num.I32.to_le_bytes 0#i32) none () ())

open operands

def Validation.address {n : Std.Usize} (kind : Std.U32) (place : Std.U64)
    (a : Std.I64) (bytes : Std.Array Std.U8 n) : Option Nat :=
  match (fields.decode kind place a bytes.to_slice).match with
  | .ok (some x) => some x.val
  | _ => none

-- Subtract the addend to get the origin.
def X133 := Validation.address 2#u32 7#u64 3#i64 (core.num.U32.to_le_bytes 0#u32)

-- ABS32 does not propagate bit 31 into the high half.
def X134 := Validation.address 10#u32 0#u64 0#i64 (core.num.U32.to_le_bytes 2147483648#u32)

-- A PC64 displacement is relative to its place.
def X135 := Validation.address 24#u32 6#u64 0#i64 (core.num.U64.to_le_bytes 1#u64)

-- The new start precedes the cursor. Neither range may be emitted.
def X136 : Option (Option (Nat × Nat × Nat × Nat)) :=
  match (fields.spans 8#usize 4#u64 4#usize 12#usize).match with
  | .ok pair => some (pair.map fun (g,f) => (g.start.val,g.end.val,f.start.val,f.end.val))
  | _ => none

-- One bucket, fixed header and two one-byte symbol names. Keep these
-- inputs separate from the proof of the wire representation.
private def nameAt (i : Std.Usize) : Result (Slice Std.U8) :=
  ok (.from [if i = 1#usize then 97#u8 else 99#u8] (by scalar_tac))

def Validation.sysv (h a c : Std.U32) : Option Bool :=
  let bytes : Slice Std.U8 := .from
    ([1#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8] ++ (core.num.U32.to_le_bytes h).val ++
      [0#u8,0#u8,0#u8,0#u8] ++ (core.num.U32.to_le_bytes a).val ++ (core.num.U32.to_le_bytes c).val)
    (by simp; scalar_tac)
  accepted (buckets.check_sysv (BuiltinFn _ _) bytes 3#usize nameAt)

def Validation.gnu (mask : Std.U64) (h a c : Std.U32) : Option Bool :=
  let bytes : Slice Std.U8 := .from
    ([1#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,6#u8,0#u8,0#u8,0#u8] ++
      (core.num.U64.to_le_bytes mask).val ++ (core.num.U32.to_le_bytes h).val ++
      (core.num.U32.to_le_bytes a).val ++ (core.num.U32.to_le_bytes c).val)
    (by simp; scalar_tac)
  accepted (buckets.check_gnu (BuiltinFn _ _) bytes ⟨1#usize,3#usize⟩ nameAt)

-- Stop after the first row. The second must also be reachable.
def X137 := Validation.sysv 1#u32 0#u32 0#u32

-- Only the shared high probe is present.
def X138 := Validation.gnu 16777216#u64 1#u32 177670#u32 177673#u32
