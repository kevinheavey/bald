import MachoDyld

/-! Opcode streams at the limits of each opcode, and the merge of weak names. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes
open _root_.Aeneas.Std.core.result.Result (Ok Err)
namespace MachoOpcodeCases

abbrev Buffer := alloc.vec.Vec Std.U8

def list {α : Type} (l : List α) (short : l.length ≤ Std.Usize.max := by scalar_tac) : Slice α := .from l short
def vec {α : Type} (l : List α) (short : l.length ≤ Std.Usize.max := by scalar_tac) : alloc.vec.Vec α := .from l short
def empty : Buffer := alloc.vec.Vec.new Std.U8

def written (r : Result Buffer) : Option (List Nat) :=
  match r.match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

/-- What is written, unless the writer refuses. -/
def taken (r : Result (core.result.Result Unit Unencodable × Buffer)) : Option (List Nat) :=
  match r.match with
  | .ok (Ok (),out) => some (out.val.map (·.val))
  | _ => none

/-- The next name to write, and what is written. -/
def named (r : Result (Std.Usize × Buffer)) : Option (Nat × List Nat) :=
  match r.match with
  | .ok (next,out) => some (next.val,out.val.map (·.val))
  | _ => none

def rebase (segment : Std.U8) (offset : Std.U64) : Rebase := ⟨segment,offset,none⟩
def bind (library : Std.I64) : Bind := ⟨1#u8,8#u64,library,vec [97#u8],0#i64,true,none⟩
def weak : WeakBind := ⟨1#u8,8#u64,vec [98#u8],0#i64,none⟩
/-- The names `a`, `b` and `c`. -/
def strong : Slice (Slice Std.U8) := list [list [97#u8],list [98#u8],list [99#u8]]

/-- The shortest run whose length does not fit the opcode. -/
def OpcodeRun := written (put_run empty 16#u64)
/-- The same run, before a pointer in segment 1. -/
def OpcodeNext := taken (put_next_run empty 16#u64 (rebase 1#u8 8#u64))
/-- The first segment that no opcode can name. -/
def OpcodeSegment := taken (put_place empty 32#u8 16#u8 8#u64)
/-- A stream of one byte. -/
def OpcodePad := written (pad (vec [17#u8]))
/-- Two pointers whose offsets follow each other, but in two segments. -/
def OpcodeGap := taken (put_rebases empty (rebase 1#u8 0#u64) (list [rebase 2#u8 8#u64]) 8#u64)
/-- The first special library that no opcode can name. -/
def OpcodeLibrary := taken (put_library empty (-16)#i64)
/-- An addend of zero after another. -/
def OpcodeAddend := taken (put_pointer empty 1#u8 8#u64 1#i64 0#i64)
/-- Two libraries. -/
def OpcodeImports := taken (put_binds empty (list [bind 1#i64,bind 2#i64]))
/-- The definitions before `b`. -/
def OpcodeBefore := named (put_strong_before empty strong 0#usize (list [98#u8]))
/-- A pointer to `b`, which is also defined here. -/
def OpcodeDefined := named (put_weak_name empty (list [weak]) 0#usize strong 1#usize)
/-- The definitions after the last pointer. -/
def OpcodeAfter := taken (put_weak_binds empty (list [weak]) strong)

/-- A finished table. -/
def table {E : Type} (r : Result (core.result.Result Buffer E)) : Option (List Nat) :=
  match r.match with
  | .ok (Ok out) => some (out.val.map (·.val))
  | _ => none

/-- Two pointers, one after the other. -/
def TableStride := table (encode_rebase_for_width (vec [rebase 1#u8 8#u64,rebase 1#u8 0#u64]) .Bits64)
/-- A single binding. -/
def TableOne := table (encode_bind (list [bind 1#i64]))
/-- A definition that replaces others, without any binding. -/
def TableEither := table (encode_weak_bind (vec []) (list [list [97#u8]]))
/-- Two such definitions. -/
def TableSorted := table (encode_weak_bind (vec []) (list [list [97#u8],list [98#u8]]))

end MachoOpcodeCases
