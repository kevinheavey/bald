import LinkReferenceDynamicRustStd
import LinkReferenceDynamicRtti

/-! The external language ABI and the indirections used by GNU and LLVM
personality and exception type encodings on Linux x86-64. -/
namespace LinkReference.Dynamic
namespace Cxx
open LinkObjects Relr.Elf Relr.Elf.Objects

def personality := ascii "__gxx_personality_v0"
def reference := ascii "DW.ref.__gxx_personality_v0"

def resume : Import :=
  ⟨ascii "_Unwind_Resume",2,ascii "libgcc_s.so.1",some (ascii "GCC_3.0")⟩

def standard := ascii "GLIBCXX_3.4"

def function (name : String) (version : Name) : Import :=
  ⟨ascii name,2,stdlib,some version⟩

def errors := ["11logic_error","13runtime_error","12out_of_range","12length_error","12domain_error",
  "16invalid_argument","11range_error","15underflow_error","14overflow_error"]

def constructor (ty : String) := function ("_ZNSt" ++ ty ++ "C1EPKc") (ascii "GLIBCXX_3.4.21")

def destructor (ty : String) := function ("_ZNSt" ++ ty ++ "D1Ev") standard

/-- Retaining a caught exception and rethrowing it have a different
version from the libstdc++ reference-count operations used by newer headers. -/
def captured :=
  ["_ZSt17current_exceptionv","_ZSt17rethrow_exceptionNSt15__exception_ptr13exception_ptrE"].map
    (function · (ascii "CXXABI_1.3.3")) ++
  ["9_M_addrefEv","10_M_releaseEv"].map fun op =>
    function ("_ZNSt15__exception_ptr13exception_ptr" ++ op) (ascii "CXXABI_1.3.13")

def atExit := function "__cxa_thread_atexit" (ascii "CXXABI_1.3.7")

def functions : List Import :=
  captured ++ (errors.flatMap fun ty => [constructor ty,destructor ty]) ++
  [atExit,⟨personality,2,stdlib,some abi⟩,resume,
   function "_ZSt24__throw_out_of_range_fmtPKcz" (ascii "GLIBCXX_3.4.20")] ++
  ["__cxa_begin_catch","__cxa_end_catch","__cxa_rethrow","__cxa_throw",
   "__cxa_allocate_exception","__cxa_free_exception","__dynamic_cast"].map (function · abi) ++
  ["_ZNKSt11logic_error4whatEv","_ZNKSt13runtime_error4whatEv",
   "_ZSt9terminatev","_ZSt13set_terminatePFvvE","_ZSt17__throw_bad_allocv","_ZSt16__throw_bad_castv",
   "_ZSt18__throw_bad_typeidv","_ZSt21__throw_bad_exceptionv",
   "_ZSt20__throw_out_of_rangePKc","_ZSt20__throw_length_errorPKc",
   "_ZSt20__throw_domain_errorPKc","_ZSt24__throw_invalid_argumentPKc",
   "_ZSt19__throw_range_errorPKc","_ZSt23__throw_underflow_errorPKc",
   "_ZSt22__throw_overflow_errorPKc","_ZSt21__throw_runtime_errorPKc",
   "_ZSt19__throw_logic_errorPKc"].map (function · standard)

/-- Scalar RTTI objects come from the C++ ABI. The standard exception
classes below have version GLIBCXX_3.4 in libstdc++. -/
def scalars : List Name :=
  "abcdefhijlmstvwxy".toList.map fun c => ascii ("_ZTI" ++ String.singleton c)

def classes := (["9exception","9bad_alloc","13bad_exception","8bad_cast","10bad_typeid"] ++
  errors).map fun s => ascii ("_ZTISt" ++ s)

def typeVersion (name : Name) := if scalars.contains name then abi else standard

def types : List Import :=
  (scalars ++ classes).map fun n => ⟨n,1,stdlib,some (typeVersion n)⟩

def imported (name : Name) := types.any (·.name == name)

def imports := functions ++ types ++ Rtti.imports

end Cxx
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

inductive Language where
  | cxx
  | rust (soname : Name)
  deriving DecidableEq

/-- Empty SONAME denotes a definition selected from regular inputs.
The dynamic reader always requires a nonempty libstd SONAME. -/
def Language.staticRust := Language.rust []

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
  offset : Nat
  deriving DecidableEq

structure Handler where
  index : Nat
  slot : Slot

/-- The personality and GNU RTTI references use a weak hidden pointer. Match
the group signature, both COMDAT members, and its single absolute
relocation to the expected runtime symbol. -/
def readSlot (b : ByteArray) (f : FileInfo) (u : UnitFile) (sym : Objects.Symbol)
    (ref data target : Name) (llvm : Bool) : ResultOf Slot := do
  let some slot := u.parts.find? (·.block.id == sym.sect) | throw "missing exception pointer"
  let some sec := f.sections[sym.sect]? | throw "bad exception pointer section"
  let [r] := tablesFor f sec | throw "expected one exception pointer relocation"
  need (sym.name == ref && sym.info == 0x21 && sym.other == 2 && sym.value == 0 &&
    sym.size == 8 && slot.name == data && slot.flags == 0x203 &&
    slot.alignment == 8 && slot.size == 8 && r.size == 24 && r.flags == (if llvm then 0x200 else 0x240) &&
    number b sec.start 8 == 0 && number b r.start 8 == 0 && number b (r.start+8) 4 == 1 &&
    number b (r.start+16) 8 == 0 &&
    f.symbols[number b (r.start+12) 4]?.any (fun s => s.name == target &&
      ((s.sect == 0 && s.binding == 1 && (target == Cxx.personality ||
        target == RustStd.personality || Cxx.imported target)) ||
        (target == RustStd.personality && s.info == 0x12 && s.sect != 0 && s.size > 0 &&
          f.sections[s.sect]?.any (fun code => code.flags == 6 && s.value+s.size ≤ code.size)) ||
        Rtti.localType s)) &&
    u.object.groups.contains ⟨key ref,[sym.sect,r.index]⟩) "invalid exception reference"
  return ⟨sym.sect,ref,target,0⟩

/-- LLVM's type table can point to an aligned word inside a local
writable section. Check both the section-relative displacement and
the absolute relocation at exactly that word. -/
def localType (b : ByteArray) (f : FileInfo) (s : Objects.Symbol)
    (offset : Nat) : ResultOf Slot := do
  let some sec := f.sections[s.sect]? | throw "missing LLVM type pointer"
  let align := number b (number b 40 8+64*s.sect+48) 8
  need (s.info == 3 && s.other == 0 && s.value == 0 && s.size == 0 &&
    sec.kind == 1 && sec.flags == 3 && offset%8 == 0 && offset+8 ≤ sec.size &&
    align ≥ 8 && align % 8 == 0 && number b (sec.start+offset) 8 == 0)
    "invalid LLVM type pointer"
  let [p] := (rowOffsets f sec).filter fun p => number b p 8 == offset
    | throw "expected one LLVM type relocation"
  let some ty := f.symbols[number b (p+12) 4]? | throw "missing LLVM type"
  need (number b (p+8) 4 == 1 && number b (p+16) 8 == 0 && ((ty.binding == 1 &&
    ty.sect == 0 && Cxx.imported ty.name) || Rtti.localType ty)) "invalid LLVM type relocation"
  return ⟨s.sect,[],ty.name,offset⟩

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
    need (off%4 == 0 && number b (p+8) 4 == 2) "invalid type relocation"
    let addend := number b (p+16) 8
    let slot ← if s.info == 3 then localType b f s addend else do
      let ty := s.name.drop 7
      need (s.name == ascii "DW.ref." ++ ty && (Cxx.imported ty || Rtti.user ty))
        "unsupported C++ type"
      need (addend == 0) "invalid type reference addend"
      readSlot b f u s s.name (ascii ".data.rel.local." ++ s.name) ty false
    result := ⟨i,slot⟩ :: result
  return result.reverse

end Exceptions
end LinkReference.Dynamic
