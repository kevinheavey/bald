import PeLinkTablesMemory
import PeLinkView

/-! What the loader finds in each table of an image. These readers follow
the PE format alone, so they also apply to files from other linkers. -/
namespace PeLink
open CoreLink

/-- Bytes in a pointer. -/
def Machine.width : Machine → Nat
  | .i386 => 4
  | .x64 | .arm64 => 8

/-- Each name with its slot, counting from the first slot. -/
def slotsAt (w first : Nat) (names : List ImportName) : Array (Nat × ImportName) :=
  ((List.range' first names.length w).zip names).toArray

/-- An entry of a lookup table, or `none` at its end. -/
def Memory.importName (m : Memory) (w a : Nat) : Result (Option ImportName) := do
  let v ← m.number a w
  let flag := 2^(8*w-1)
  if v = 0 then return none
  if flag ≤ v then
    require (v-flag < 65536) s!"bad import ordinal at {a}"
    return some (.ordinal (v-flag))
  let hint ← m.number v 2
  return some (.named (← m.text (v+2)) hint)

/-- A library's row in the import directory. The loader stops at a row
without a name or slots, and reads the slots if there is no lookup table. -/
def Memory.importRow (m : Memory) (w a : Nat) : Result (Option Import) := do
  let lookup ← m.number a 4
  let name ← m.number (a+12) 4
  let first ← m.number (a+16) 4
  if name = 0 ∨ first = 0 then return none
  let library ← m.text name
  let names ← m.list (m.importName w) w (if lookup = 0 then first else lookup)
  return some ⟨library,false,slotsAt w first names⟩

def Memory.imports (m : Memory) (machine : Machine) (a : Nat) : Result (List Import) :=
  m.list (m.importRow machine.width) 20 a

/-- A library that is loaded at the first call. -/
structure DelayImport where
  imports : Import
  /-- Address of the word where the helper keeps the module handle. -/
  handle : Nat
  /-- The code that each slot points to until its first call. -/
  stubs : List Nat
  deriving Repr, Inhabited

/-- An absolute address, relative to the image. -/
def Memory.pointer (m : Memory) (w base a : Nat) : Result Nat := do
  let v ← m.number a w
  require (base ≤ v) s!"pointer at {a} is below the image"
  return v-base

def Memory.delayRow (m : Memory) (w base a : Nat) : Result (Option DelayImport) := do
  let attributes ← m.number a 4
  let name ← m.number (a+4) 4
  if name = 0 then return none
  -- The first version of the format held absolute addresses.
  require (attributes = 1) s!"delay import at {a} is not relative to the image"
  let handle ← m.number (a+8) 4
  let first ← m.number (a+12) 4
  let lookup ← m.number (a+16) 4
  let library ← m.text name
  let names ← m.list (m.importName w) w lookup
  let stubs ← Memory.rows (m.pointer w base) w first names.length
  return some ⟨⟨library,true,slotsAt w first names⟩,handle,stubs⟩

def Memory.delayImports (m : Memory) (machine : Machine) (base a : Nat) : Result (List DelayImport) :=
  m.list (m.delayRow machine.width base) 32 a

/-- What the export directory says. -/
structure Exports where
  /-- The name the DLL gives itself. -/
  library : String
  exports : List Export
  deriving Repr, Inhabited

/-- Neighbors in the given order. -/
def ordered (test : α → α → Bool) : List α → Bool
  | x :: y :: r => test x y && ordered test (y :: r)
  | _ => true

/-- The names of each function, given pairs of a name and a function. -/
def grouped (count : Nat) (rows : List (String × Nat)) : Array (List String) :=
  rows.foldr (fun r g => g.modify r.2 (r.1 :: ·)) (Array.replicate count [])

/-- An address inside the export directory is the name of a function in
another DLL. -/
def Memory.exportTarget (m : Memory) (a size rva : Nat) : Result ExportTarget :=
  if a ≤ rva ∧ rva < a+size then .forward <$> m.text rva else .ok (.address rva)

def Memory.exports (m : Memory) (a size : Nat) : Result Exports := do
  let name ← m.number (a+12) 4
  let base ← m.number (a+16) 4
  let count ← m.number (a+20) 4
  let named ← m.number (a+24) 4
  let functionRows ← m.number (a+28) 4
  let nameRows ← m.number (a+32) 4
  let indexRows ← m.number (a+36) 4
  let library ← m.text name
  let functions ← Memory.rows (m.number · 4) 4 functionRows count
  let names ← Memory.rows (fun p => do m.text (← m.number p 4)) 4 nameRows named
  let indices ← Memory.rows (m.number · 2) 2 indexRows named
  -- The loader finds names by binary search.
  require (ordered (fun x y => decide (x < y)) names) "export names are out of order"
  require (indices.all (· < count)) "export name without a function"
  let groups := grouped count (names.zip indices)
  let exports ← (functions.zipIdx.filter (·.1 ≠ 0)).mapM fun (rva,i) => do
    return ⟨base+i,groups.getD i [],← m.exportTarget a size rva⟩
  return ⟨library,exports⟩

/-- Relocation blocks in `left` bytes, one for each page. -/
def Memory.relocationBlocks (m : Memory) : Nat → Nat → Nat → Result (List (List (Nat × Nat)))
  | 0, _, _ => .error "unterminated base relocations"
  | fuel+1, a, left => do
    if left = 0 then return []
    let page ← m.number a 4
    let size ← m.number (a+4) 4
    require (8 ≤ size && size ≤ left && size%4 = 0) s!"bad base relocation block at {a}"
    let words ← Memory.rows (m.number · 2) 2 (a+8) ((size-8)/2)
    -- IMAGE_REL_BASED_HIGHADJ uses the next word as its operand.
    require (words.all (·/4096 ≠ 4)) s!"unsupported base relocation in block at {a}"
    let fields := (words.filter (·/4096 ≠ 0)).map fun v => (page+v%4096,v/4096)
    return fields :: (← m.relocationBlocks fuel (a+size) (left-size))

/-- Address and IMAGE_REL_BASED_* of each field, without padding. -/
def Memory.relocations (m : Memory) (a size : Nat) : Result (List (Nat × Nat)) :=
  List.flatten <$> m.relocationBlocks (size+1) a size

/-- A function's row. ARM64 states its length in the packed record, or
else at the start of the record that the row points to. -/
def Memory.unwindRow (m : Memory) (machine : Machine) (a : Nat) : Result Unwind := do
  let start ← m.number a 4
  match machine with
  | .x64 =>
    let stop ← m.number (a+4) 4
    let data ← m.number (a+8) 4
    -- An odd address leads to another row instead of a record.
    require (data%4 = 0) s!"indirect unwind row at {a}"
    return ⟨start,stop,data,false⟩
  | .arm64 =>
    let data ← m.number (a+4) 4
    if data%4 = 0 then
      return ⟨start,start+(← m.number data 4)%2^18*4,data,false⟩
    require (data%4 ≠ 3) s!"reserved unwind row at {a}"
    return ⟨start,start+data/4%2048*4,data,true⟩
  | .i386 => .error "i386 has no exception directory"

/-- Bytes in a row of the exception directory. -/
def Machine.unwindStride : Machine → Nat
  | .arm64 => 8
  | .i386 | .x64 => 12

/-- Functions do not overlap, and are in the order that the unwinder's
binary search needs. -/
def unwindOrdered (rows : List Unwind) : Bool :=
  rows.all (fun r => r.start < r.stop) && ordered (fun x y => x.stop ≤ y.start) rows

def Memory.unwind (m : Memory) (machine : Machine) (a size : Nat) : Result (List Unwind) := do
  require (size%machine.unwindStride = 0) "partial row in the exception directory"
  let rows ← Memory.rows (m.unwindRow machine) machine.unwindStride a (size/machine.unwindStride)
  require (unwindOrdered rows) "exception directory is out of order"
  return rows

/-- The slot whose function an import thunk at `a` jumps to. -/
def Memory.thunk (m : Memory) (machine : Machine) (base a : Nat) : Result Nat := do
  match machine with
  | .x64 =>
    -- jmp *slot(%rip)
    require ((← m.number a 2) = 0x25ff) s!"no import thunk at {a}"
    return (a+6+(← m.number (a+2) 4))%2^32
  | .i386 =>
    -- jmp *slot
    require ((← m.number a 2) = 0x25ff) s!"no import thunk at {a}"
    m.pointer 4 base (a+2)
  | .arm64 =>
    let page ← m.number a 4
    let load ← m.number (a+4) 4
    let jump ← m.number (a+8) 4
    -- adrp x16, slot; ldr x16, [x16, :lo12:slot]; br x16
    require (page%32 = 16 && page/2^24%32 = 16 && page/2^31 = 1) s!"no import thunk at {a}"
    require (load%2^10 = 0x210 && load/2^22 = 0x3e5) s!"no import thunk at {a}"
    require (jump = 0xd61f0200) s!"no import thunk at {a}"
    let distance := page/2^29%4+page/2^5%2^19*4
    return (a/4096+distance)%2^21*4096+load/2^10%4096*8

end PeLink
