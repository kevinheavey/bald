import WasmLinkTablesItems

/-! Function bodies and constant expressions as trees of instructions, and
the decoder that reads them. `WasmLinkValidSpec` gives each instruction its
type.

This covers WebAssembly 3.0 without structs, arrays and casts, plus threads
and the older exception instructions that LLVM still emits. The decoder
says "unsupported" for instructions beyond that. -/
namespace WasmLink
open CoreLink

open Tables

/-! `Decode` holds the parts of the decoder that proofs about it need. -/

def Decode.byte : Get Nat := do return (← Get.byte).toNat

def Decode.u32 : Get Nat := Codec.u32.get

/-- A count and then that many items. -/
def Decode.vector (item : Get α) : Get (Array α) := do item.many (← u32) #[]

open Decode (byte u32 vector)

inductive BlockType where
  | empty
  | result (type : ValType)
  | type (index : Nat)
  deriving DecidableEq, Repr, Inhabited

def readBlockType : Get BlockType := fun b p => do
  let (x,q) ← byte b p
  if x == 0x40 then return (.empty,q)
  -- One byte with bit 6 set is a negative number, which stands for a type.
  if 0x40 ≤ x && x < 0x80 then
    let (t,q) ← valType.get b p
    return (.result t,q)
  let (i,q) ← getSigned 33 b p
  if i < 0 then .error s!"unknown block type at {p}" else return (.type i.toNat,q)

/-- The immediates of a memory access. `align` is a base two logarithm. -/
structure MemArg where
  align : Nat
  offset : Nat
  memory : Nat
  deriving DecidableEq, Repr, Inhabited

def readMemArg : Get MemArg := do
  let flags ← u32
  Get.check (flags < 128) "alignment is out of range"
  let memory ← if flags/64 == 1 then u32 else pure 0
  return {align := flags%64, offset := ← getUnsigned 64, memory}

/-- Instructions without a nested body. -/
inductive Op where
  /-- An instruction whose type depends on nothing else. -/
  | plain (ins outs : List ValType)
  /-- `t.const` -/
  | const (type : ValType)
  /-- Integer addition, subtraction and multiplication, which constant
  expressions may use. -/
  | arith (type : ValType)
  /-- A memory access. It takes an address below `ins`. An atomic one must
  state the `natural` alignment exactly. -/
  | access (ins outs : List ValType) (natural : Nat) (atomic : Bool) (arg : MemArg)
  | drop
  | select
  | selectAs (types : List ValType)
  | unreachable
  | br (label : Nat)
  | brIf (label : Nat)
  | brTable (labels : List Nat) (default : Nat)
  | ret
  | call (func : Nat)
  | callIndirect (type table : Nat)
  | callRef (type : Nat)
  | returnCall (func : Nat)
  | returnCallIndirect (type table : Nat)
  | returnCallRef (type : Nat)
  | throw (tag : Nat)
  | throwRef
  | rethrow (label : Nat)
  | localGet (i : Nat)
  | localSet (i : Nat)
  | localTee (i : Nat)
  | globalGet (i : Nat)
  | globalSet (i : Nat)
  | tableGet (table : Nat)
  | tableSet (table : Nat)
  | tableSize (table : Nat)
  | tableGrow (table : Nat)
  | tableFill (table : Nat)
  | tableCopy (target source : Nat)
  | tableInit (elem table : Nat)
  | elemDrop (elem : Nat)
  | memorySize (memory : Nat)
  | memoryGrow (memory : Nat)
  | memoryFill (memory : Nat)
  | memoryCopy (target source : Nat)
  | memoryInit (data memory : Nat)
  | dataDrop (data : Nat)
  | refNull (heap : Int)
  | refFunc (func : Nat)
  | refIsNull
  | refAsNonNull
  | brOnNull (label : Nat)
  | brOnNonNull (label : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A `try_table` clause. Without a tag it catches everything. `ref` also
passes the exception itself. -/
structure Catch where
  tag : Option Nat
  ref : Bool
  label : Nat
  deriving DecidableEq, Repr, Inhabited

mutual

/-- A sequence of instructions. Each constructor holds one instruction and
the rest of the sequence. -/
inductive Code where
  | nil
  | op (op : Op) (rest : Code)
  | block (type : BlockType) (body rest : Code)
  | loop (type : BlockType) (body rest : Code)
  /-- `if`. A missing `else` is an empty one. -/
  | cond (type : BlockType) (yes no rest : Code)
  | tryTable (type : BlockType) (catches : List Catch) (body rest : Code)
  /-- The older `try` with `catch` and `catch_all`. -/
  | tryCatch (type : BlockType) (body : Code) (handlers : Handlers) (rest : Code)
  | tryDelegate (type : BlockType) (body : Code) (label : Nat) (rest : Code)

/-- The `catch` clauses of a `try`. No tag means `catch_all`. -/
inductive Handlers where
  | nil
  | on (tag : Option Nat) (body : Code) (rest : Handlers)

end

instance : Inhabited Code := ⟨.nil⟩

open ValType

private def lane (count : Nat) : Get Unit := do
  Get.check ((← byte) < count) "lane index is out of range"

private def zero : Get Unit := do
  Get.check ((← byte) == 0) "reserved byte is not zero"

private def load (t : ValType) (natural : Nat) : Get Op := do
  return .access [] [t] natural false (← readMemArg)

private def store (t : ValType) (natural : Nat) : Get Op := do
  return .access [t] [] natural false (← readMemArg)

private def unary (t : ValType) : Get Op := pure (.plain [t] [t])
private def binary (t : ValType) : Get Op := pure (.plain [t,t] [t])
private def compare (t : ValType) : Get Op := pure (.plain [t,t] [i32])
private def convert (a b : ValType) : Get Op := pure (.plain [a] [b])

/-- Opcodes after the 0xfc prefix. -/
def readMiscOp : Get Op := do
  match ← u32 with
  | 0 | 1 => convert f32 i32
  | 2 | 3 => convert f64 i32
  | 4 | 5 => convert f32 i64
  | 6 | 7 => convert f64 i64
  | 8 => return .memoryInit (← u32) (← u32)
  | 9 => return .dataDrop (← u32)
  | 10 => return .memoryCopy (← u32) (← u32)
  | 11 => return .memoryFill (← u32)
  | 12 => return .tableInit (← u32) (← u32)
  | 13 => return .elemDrop (← u32)
  | 14 => return .tableCopy (← u32) (← u32)
  | 15 => return .tableGrow (← u32)
  | 16 => return .tableSize (← u32)
  | 17 => return .tableFill (← u32)
  | 19 | 20 | 21 | 22 => Get.fail "unsupported: wide arithmetic"
  | n => Get.fail s!"unknown opcode 0xfc {n}"

private def loadLane (count natural : Nat) : Get Op := do
  let arg ← readMemArg
  lane count
  return .access [v128] [v128] natural false arg

private def storeLane (count natural : Nat) : Get Op := do
  let arg ← readMemArg
  lane count
  return .access [v128] [] natural false arg

private def extract (count : Nat) (t : ValType) : Get Op := do
  lane count
  return .plain [v128] [t]

private def replace (count : Nat) (t : ValType) : Get Op := do
  lane count
  return .plain [v128,t] [v128]

/-- Vector opcodes that take and give only vectors, by operand count. -/
private def vectorUnary (n : Nat) : Bool :=
  [77,94,95,96,97,98,103,104,105,106,116,117,122,124,125,126,127,128,129,135,136,137,138,148,
   160,161,167,168,169,170,192,193,199,200,201,202,224,225,227,236,237,239].contains n
  || (248 ≤ n && n ≤ 255) || (257 ≤ n && n ≤ 260)

private def vectorBinary (n : Nat) : Bool :=
  [14,78,79,80,81,101,102,123,130,133,134,149,174,177,181,206,209,213,256].contains n
  || (35 ≤ n && n ≤ 76) || (110 ≤ n && n ≤ 115) || (118 ≤ n && n ≤ 121)
  || (142 ≤ n && n ≤ 147) || (150 ≤ n && n ≤ 153) || (155 ≤ n && n ≤ 159)
  || (182 ≤ n && n ≤ 186) || (188 ≤ n && n ≤ 191) || (214 ≤ n && n ≤ 223)
  || (228 ≤ n && n ≤ 235) || (240 ≤ n && n ≤ 247) || (269 ≤ n && n ≤ 274)

private def vectorTernary (n : Nat) : Bool :=
  n == 82 || (261 ≤ n && n ≤ 268) || n == 275

/-- Opcodes after the 0xfd prefix. -/
def readVectorOp : Get Op := do
  match ← u32 with
  | 0 => load v128 4
  | 1 | 2 | 3 | 4 | 5 | 6 => load v128 3
  | 7 => load v128 0
  | 8 => load v128 1
  | 9 => load v128 2
  | 10 => load v128 3
  | 11 => store v128 4
  | 12 => do
    let _ ← Get.bytes 16
    return .const v128
  | 13 => do
    let _ ← (lane 32).many 16 #[]
    binary v128
  | 15 | 16 | 17 => convert i32 v128
  | 18 => convert i64 v128
  | 19 => convert f32 v128
  | 20 => convert f64 v128
  | 21 | 22 => extract 16 i32
  | 23 => replace 16 i32
  | 24 | 25 => extract 8 i32
  | 26 => replace 8 i32
  | 27 => extract 4 i32
  | 28 => replace 4 i32
  | 29 => extract 2 i64
  | 30 => replace 2 i64
  | 31 => extract 4 f32
  | 32 => replace 4 f32
  | 33 => extract 2 f64
  | 34 => replace 2 f64
  | 84 => loadLane 16 0
  | 85 => loadLane 8 1
  | 86 => loadLane 4 2
  | 87 => loadLane 2 3
  | 88 => storeLane 16 0
  | 89 => storeLane 8 1
  | 90 => storeLane 4 2
  | 91 => storeLane 2 3
  | 92 => load v128 2
  | 93 => load v128 3
  -- any_true, all_true and bitmask
  | 83 | 99 | 100 | 131 | 132 | 163 | 164 | 195 | 196 => convert v128 i32
  -- Shifts
  | 107 | 108 | 109 | 139 | 140 | 141 | 171 | 172 | 173 | 203 | 204 | 205 =>
    return .plain [v128,i32] [v128]
  | n =>
    if vectorUnary n then unary v128
    else if vectorBinary n then binary v128
    else if vectorTernary n then return .plain [v128,v128,v128] [v128]
    else Get.fail s!"unknown opcode 0xfd {n}"

/-- The type and alignment of the seven widths that each kind of atomic
access comes in. -/
private def atomicWidth : Nat → ValType × Nat
  | 0 => (i32,2)
  | 1 => (i64,3)
  | 2 => (i32,0)
  | 3 => (i32,1)
  | 4 => (i64,0)
  | 5 => (i64,1)
  | _ => (i64,2)

/-- Opcodes after the 0xfe prefix. -/
def readAtomicOp : Get Op := do
  let n ← u32
  match n with
  | 0 => return .access [i32] [i32] 2 true (← readMemArg)
  | 1 => return .access [i32,i64] [i32] 2 true (← readMemArg)
  | 2 => return .access [i64,i64] [i32] 3 true (← readMemArg)
  | 3 => do
    zero
    return .plain [] []
  | _ =>
    Get.check (0x10 ≤ n && n ≤ 0x4e) s!"unknown opcode 0xfe {n}"
    let arg ← readMemArg
    let (t,natural) := atomicWidth ((n-0x10)%7)
    let (ins,outs) := match (n-0x10)/7 with
      | 0 => ([],[t])
      | 1 => ([t],[])
      | 8 => ([t,t],[t])
      | _ => ([t],[t])
    return .access ins outs natural true arg

/-- An instruction without a body, given its first byte. -/
def readOp (x : Nat) : Get Op := do
  match x with
  | 0x00 => return .unreachable
  | 0x01 => return .plain [] []
  | 0x08 => return .throw (← u32)
  | 0x09 => return .rethrow (← u32)
  | 0x0a => return .throwRef
  | 0x0c => return .br (← u32)
  | 0x0d => return .brIf (← u32)
  | 0x0e => do
    let labels ← vector u32
    return .brTable labels.toList (← u32)
  | 0x0f => return .ret
  | 0x10 => return .call (← u32)
  | 0x11 => return .callIndirect (← u32) (← u32)
  | 0x12 => return .returnCall (← u32)
  | 0x13 => return .returnCallIndirect (← u32) (← u32)
  | 0x14 => return .callRef (← u32)
  | 0x15 => return .returnCallRef (← u32)
  | 0x1a => return .drop
  | 0x1b => return .select
  | 0x1c => return .selectAs (← vector valType.get).toList
  | 0x20 => return .localGet (← u32)
  | 0x21 => return .localSet (← u32)
  | 0x22 => return .localTee (← u32)
  | 0x23 => return .globalGet (← u32)
  | 0x24 => return .globalSet (← u32)
  | 0x25 => return .tableGet (← u32)
  | 0x26 => return .tableSet (← u32)
  | 0x28 => load i32 2
  | 0x29 => load i64 3
  | 0x2a => load f32 2
  | 0x2b => load f64 3
  | 0x2c | 0x2d => load i32 0
  | 0x2e | 0x2f => load i32 1
  | 0x30 | 0x31 => load i64 0
  | 0x32 | 0x33 => load i64 1
  | 0x34 | 0x35 => load i64 2
  | 0x36 => store i32 2
  | 0x37 => store i64 3
  | 0x38 => store f32 2
  | 0x39 => store f64 3
  | 0x3a => store i32 0
  | 0x3b => store i32 1
  | 0x3c => store i64 0
  | 0x3d => store i64 1
  | 0x3e => store i64 2
  | 0x3f => return .memorySize (← u32)
  | 0x40 => return .memoryGrow (← u32)
  | 0x41 => do
    let _ ← getSigned 32
    return .const i32
  | 0x42 => do
    let _ ← getSigned 64
    return .const i64
  | 0x43 => do
    let _ ← Get.bytes 4
    return .const f32
  | 0x44 => do
    let _ ← Get.bytes 8
    return .const f64
  | 0x45 => convert i32 i32
  | 0x50 => convert i64 i32
  | 0x6a | 0x6b | 0x6c => return .arith i32
  | 0x7c | 0x7d | 0x7e => return .arith i64
  | 0xa7 => convert i64 i32
  | 0xa8 | 0xa9 => convert f32 i32
  | 0xaa | 0xab => convert f64 i32
  | 0xac | 0xad => convert i32 i64
  | 0xae | 0xaf => convert f32 i64
  | 0xb0 | 0xb1 => convert f64 i64
  | 0xb2 | 0xb3 => convert i32 f32
  | 0xb4 | 0xb5 => convert i64 f32
  | 0xb6 => convert f64 f32
  | 0xb7 | 0xb8 => convert i32 f64
  | 0xb9 | 0xba => convert i64 f64
  | 0xbb => convert f32 f64
  | 0xbc => convert f32 i32
  | 0xbd => convert f64 i64
  | 0xbe => convert i32 f32
  | 0xbf => convert i64 f64
  | 0xc0 | 0xc1 => unary i32
  | 0xc2 | 0xc3 | 0xc4 => unary i64
  | 0xd0 => return .refNull (← heap.get)
  | 0xd1 => return .refIsNull
  | 0xd2 => return .refFunc (← u32)
  | 0xd4 => return .refAsNonNull
  | 0xd5 => return .brOnNull (← u32)
  | 0xd6 => return .brOnNonNull (← u32)
  | 0xd3 | 0xfb => Get.fail "unsupported: garbage collection instruction"
  | 0xfc => readMiscOp
  | 0xfd => readVectorOp
  | 0xfe => readAtomicOp
  | _ =>
    if 0x46 ≤ x && x ≤ 0x4f then compare i32
    else if 0x51 ≤ x && x ≤ 0x5a then compare i64
    else if 0x5b ≤ x && x ≤ 0x60 then compare f32
    else if 0x61 ≤ x && x ≤ 0x66 then compare f64
    else if 0x67 ≤ x && x ≤ 0x69 then unary i32
    else if 0x6d ≤ x && x ≤ 0x78 then binary i32
    else if 0x79 ≤ x && x ≤ 0x7b then unary i64
    else if 0x7f ≤ x && x ≤ 0x8a then binary i64
    else if 0x8b ≤ x && x ≤ 0x91 then unary f32
    else if 0x92 ≤ x && x ≤ 0x98 then binary f32
    else if 0x99 ≤ x && x ≤ 0x9f then unary f64
    else if 0xa0 ≤ x && x ≤ 0xa6 then binary f64
    else Get.fail s!"unknown opcode {x}"

def readCatch : Get Catch := do
  match ← byte with
  | 0 => return {tag := some (← u32), ref := false, label := ← u32}
  | 1 => return {tag := some (← u32), ref := true, label := ← u32}
  | 2 => return {tag := none, ref := false, label := ← u32}
  | 3 => return {tag := none, ref := true, label := ← u32}
  | _ => Get.fail "unknown catch clause"

namespace Decode

/-- Finished instructions, last first, each waiting for what follows. -/
abbrev Pieces := List (Code → Code)

def Pieces.close (pieces : Pieces) : Code := pieces.foldl (fun rest f => f rest) .nil

/-- An instruction whose body is being read. -/
inductive Frame where
  | block (type : BlockType)
  | loop (type : BlockType)
  | thenBody (type : BlockType)
  | elseBody (type : BlockType) (yes : Code)
  | tryTable (type : BlockType) (catches : List Catch)
  | tryBody (type : BlockType)
  /-- In the clause for `tag`, after the clauses in `done`, last first. -/
  | handler (type : BlockType) (body : Code) (done : List (Option Nat × Code)) (tag : Option Nat)

def handlers (done : List (Option Nat × Code)) : Handlers :=
  done.foldl (fun rest (tag,body) => .on tag body rest) .nil

def Frame.finish : Frame → Code → Code → Code
  | .block t, body => .block t body
  | .loop t, body => .loop t body
  | .thenBody t, body => .cond t body .nil
  | .elseBody t yes, body => .cond t yes body
  | .tryTable t catches, body => .tryTable t catches body
  | .tryBody t, body => .tryCatch t body .nil
  | .handler t inner done tag, body => .tryCatch t inner (handlers ((tag,body)::done))

/-- Start the next clause of a `try`. -/
def nextHandler (tag : Option Nat) (now : Pieces) : Frame → Option Frame
  | .tryBody t => some (.handler t now.close [] tag)
  | .handler t body done (some old) => some (.handler t body ((some old,now.close)::done) tag)
  | _ => none

/-- Get up to the `end` that closes the sequence. `now` belongs to the
innermost open body and `open_` to the bodies around it. Each instruction
takes a byte, so the size of the input bounds the number of steps. -/
def code : Nat → Pieces → List (Frame × Pieces) → Get Code
  | 0, _, _ => Get.fail "unexpected end of code"
  | fuel+1, now, open_ => fun b p =>
    match byte b p with
    | .error e => .error e
    | .ok (0x0b,q) =>
      match open_ with
      | [] => .ok (now.close,q)
      | (frame,before)::outer => code fuel (frame.finish now.close::before) outer b q
    | .ok (0x02,q) => enter fuel .block now open_ b q
    | .ok (0x03,q) => enter fuel .loop now open_ b q
    | .ok (0x04,q) => enter fuel .thenBody now open_ b q
    | .ok (0x06,q) => enter fuel .tryBody now open_ b q
    | .ok (0x05,q) =>
      match open_ with
      | (.thenBody t,before)::outer => code fuel [] ((.elseBody t now.close,before)::outer) b q
      | _ => .error s!"else without if at {p}"
    | .ok (0x07,q) =>
      match u32 b q with
      | .error e => .error e
      | .ok (tag,q) => clause fuel (some tag) now open_ b q
    | .ok (0x19,q) => clause fuel none now open_ b q
    | .ok (0x18,q) =>
      match open_, u32 b q with
      | _, .error e => .error e
      | (.tryBody t,before)::outer, .ok (label,q) =>
        code fuel (.tryDelegate t now.close label::before) outer b q
      | _, _ => .error s!"delegate without try at {p}"
    | .ok (0x1f,q) =>
      match readBlockType b q with
      | .error e => .error e
      | .ok (t,q) =>
        match vector readCatch b q with
        | .error e => .error e
        | .ok (catches,q) => code fuel [] ((.tryTable t catches.toList,now)::open_) b q
    | .ok (x,q) =>
      match readOp x b q with
      | .error e => .error e
      | .ok (op,q) => code fuel (.op op::now) open_ b q
where
  enter (fuel : Nat) (frame : BlockType → Frame) (now : Pieces) (open_ : List (Frame × Pieces)) :
      Get Code := fun b p =>
    match readBlockType b p with
    | .error e => .error e
    | .ok (t,q) => code fuel [] ((frame t,now)::open_) b q
  clause (fuel : Nat) (tag : Option Nat) (now : Pieces) (open_ : List (Frame × Pieces)) :
      Get Code := fun b p =>
    match open_ with
    | [] => .error s!"catch without try at {p}"
    | (frame,before)::outer =>
      match nextHandler tag now frame with
      | none => .error s!"catch without try at {p}"
      | some frame => code fuel [] ((frame,before)::outer) b p

end Decode

/-- Instructions up to and including the `end` that closes them. -/
def readCode : Get Code := fun b p => Decode.code (b.size+1-p) [] [] b p

/-- An expression must fill its bytes exactly. -/
def decodeExpr (e : Expr) : Result Code := do
  let (code,p) ← readCode e 0
  require (p == e.size) "bytes follow the end of an expression"
  return code

/-- Engines refuse a function with more locals than this. -/
def maxLocals : Nat := 50000

def localsFrom : Nat → Array ValType → Get (Array ValType)
  | 0, found => pure found
  | n+1, found => do
    let count ← u32
    let type ← valType.get
    Get.check (found.size+count ≤ maxLocals) "too many locals"
    localsFrom n (found ++ Array.replicate count type)

/-- The declared locals of a function body and its code. -/
def decodeBody (body : ByteArray) : Result (Array ValType × Code) := do
  let (groups,p) ← u32 body 0
  let (locals,p) ← localsFrom groups #[] body p
  let (code,p) ← readCode body p
  require (p == body.size) "bytes follow the end of a function"
  return (locals,code)

end WasmLink
