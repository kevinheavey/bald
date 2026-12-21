import LinkReferenceDynamicRustStd

/-! The external language ABI and the indirections used by GNU and LLVM
personality and exception type encodings on Linux x86-64. -/
namespace LinkReference.Dynamic
namespace Cxx
open LinkObjects Relr.Elf Relr.Elf.Objects

def personality := ascii "__gxx_personality_v0"
def reference := ascii "DW.ref.__gxx_personality_v0"
def stdlib := ascii "libstdc++.so.6"
def abi := ascii "CXXABI_1.3"

def resume : Import :=
  ⟨ascii "_Unwind_Resume",2,ascii "libgcc_s.so.1",some (ascii "GCC_3.0")⟩

def functions : List Import :=
  [⟨personality,2,stdlib,some abi⟩,
   ⟨ascii "__cxa_begin_catch",2,stdlib,some abi⟩,
   ⟨ascii "__cxa_end_catch",2,stdlib,some abi⟩,
   ⟨ascii "__cxa_rethrow",2,stdlib,some abi⟩,
   ⟨ascii "_ZSt24__throw_out_of_range_fmtPKcz",2,stdlib,some (ascii "GLIBCXX_3.4.20")⟩,
   ⟨ascii "_ZSt17__throw_bad_allocv",2,stdlib,some (ascii "GLIBCXX_3.4")⟩,
   resume]

/-- Standard RTTI objects used by the supported exception handlers. -/
def typeVersion := ascii "GLIBCXX_3.4"

def types : List Import :=
  ["_ZTISt12out_of_range","_ZTISt9bad_alloc","_ZTISt9exception"].map fun n =>
    ⟨ascii n,1,stdlib,some typeVersion⟩

def imports := functions ++ types

end Cxx
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

inductive Language where
  | cxx
  | rust (soname : Name)

def Language.rustStd : Language → Bool
  | .cxx => false
  | .rust _ => true

def Language.personality : Language → Name
  | .cxx => Cxx.personality
  | .rust _ => RustStd.personality

def Language.reference : Language → Name
  | .cxx => Cxx.reference
  | .rust _ => ascii "DW.ref.rust_eh_personality"

def Language.data : Language → Name
  | .cxx => ascii ".data.rel.local.DW.ref.__gxx_personality_v0"
  | .rust _ => ascii ".data.DW.ref.rust_eh_personality"

def Language.library : Language → Name
  | .cxx => Cxx.stdlib
  | .rust name => name

def Language.version : Language → Option Relr.Dynamic.Version
  | .cxx => some ⟨Cxx.abi,false,some Cxx.stdlib⟩
  | .rust _ => none

structure Slot where
  id : Nat
  reference : Name
  target : Name
  deriving DecidableEq

structure Handler where
  index : Nat
  slot : Slot

/-- Both the personality and RTTI use a weak hidden pointer. Match
the group signature, both COMDAT members, and its single absolute
relocation to the expected runtime symbol. -/
def readSlot (b : ByteArray) (f : FileInfo) (u : UnitFile) (sym : Objects.Symbol)
    (ref data target : Name) (rust : Bool) : ResultOf Slot := do
  let some slot := u.parts.find? (·.block.id == sym.sect) | throw "missing exception pointer"
  let some sec := f.sections[sym.sect]? | throw "bad exception pointer section"
  let [r] := tablesFor f sec | throw "expected one exception pointer relocation"
  need (sym.name == ref && sym.info == 0x21 && sym.other == 2 && sym.value == 0 &&
    sym.size == 8 && slot.name == data && slot.flags == 0x203 &&
    slot.alignment == 8 && slot.size == 8 && r.size == 24 && r.flags == (if rust then 0x200 else 0x240) &&
    number b sec.start 8 == 0 && number b r.start 8 == 0 && number b (r.start+8) 4 == 1 &&
    number b (r.start+16) 8 == 0 &&
    f.symbols[number b (r.start+12) 4]?.any (fun s => s.sect == 0 && s.binding == 1 && s.name == target) &&
    u.object.groups.contains ⟨key ref,[sym.sect,r.index]⟩) "invalid exception reference"
  return ⟨sym.sect,ref,target⟩

/-- Positive filter indices count backwards from the end of the LSDA.
An unrelocated zero denotes a catch-all, legal only at the end of
every chain using it. Each typed field names its own checked indirection. -/
def handlers (b : ByteArray) (f : FileInfo) (u : UnitFile) (t : Section)
    (last : Nat) (terminal : List Bool) : ResultOf (List Handler) := do
  let mut result := []
  for (j,final) in terminal.indexed do
    let i := j+1
    let off := last-4*i
    let rows := (rowOffsets f t).filter fun p => number b p 8 == off
    if rows.isEmpty then
      need final "nonterminal catch-all"
      continue
    let [p] := rows | throw "duplicate type reference"
    let some s := f.symbols[number b (p+12) 4]? | throw "bad type reference"
    let some ty := Cxx.types.find? (fun ty => s.name == ascii "DW.ref." ++ ty.name)
      | throw "unsupported C++ type"
    need (off%4 == 0 && number b (p+8) 4 == 2 && number b (p+16) 8 == 0)
      "invalid type relocation"
    let slot ← readSlot b f u s s.name (ascii ".data.rel.local." ++ s.name) ty.name false
    result := ⟨i,slot⟩ :: result
  return result.reverse

end Exceptions
end LinkReference.Dynamic
