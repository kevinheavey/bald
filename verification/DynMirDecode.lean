import DynRustNested

/-! Decode individual statements with explicit destination and source
registers. Operand numbers are parsed from rustc MIR by Lean. -/
namespace Relr.Dynamic.MirExec
open Rust

inductive Op where
  | empty | «meta» | range | toRange | transfer | mutable
  | advance | tag | unwrap | less | check | subscript
  | narrow | shared | contains | deref | iter | close
  | any | push | read | widen | captureSlice | fake
  | takeMeta | borrowIndex | captureId | equal
  deriving DecidableEq, Repr

abbrev Statement := Op × List Nat
abbrev Blocks := Code (List Statement)

def opcodes : List (String × Op) := [
  ("_# = Vec::<DsoId>::new() -> return",.empty),
  ("_# = PtrMetadata(copy _#)",.meta),
  ("_# = std::ops::Range::<usize> { start: const 0_usize, end: move _# }",.range),
  ("_# = <std::ops::Range<usize> as IntoIterator>::into_iter(move _#) -> return",.toRange),
  ("_# = move _#",.transfer),
  ("_# = &mut _#",.mutable),
  ("_# = <std::ops::Range<usize> as Iterator>::next(copy _#) -> return",.advance),
  ("_# = discriminant(_#)",.tag),
  ("_# = copy ((_# as Some).0: usize)",.unwrap),
  ("_# = Lt(copy _#, copy _#)",.less),
  ("assert(move _#, \"index out of bounds: the length is {} but the index is {}\", move _#, copy _#) -> success",.check),
  ("_# = copy (*_#)[_#]",.subscript),
  ("_# = DsoId::from_usize_unchecked(copy _#) -> return",.narrow),
  ("_# = &_#",.shared),
  ("_# = HashSet::<DsoId, FxBuildHasher>::contains::<DsoId>(copy _#, copy _#) -> return",.contains),
  ("_# = <Vec<DsoId> as Deref>::deref(move _#) -> return",.deref),
  ("_# = core::slice::<impl [DsoId]>::iter(copy _#) -> return",.iter),
  ("_# = {closure@crates/bald-layout-dyn-loader/src/lib.rs:67:61: 67:68} { identities: copy _#, identity: move _# }",.close),
  ("_# = <std::slice::Iter<'_, DsoId> as Iterator>::any::<{closure@crates/bald-layout-dyn-loader/src/lib.rs:67:61: 67:68}>(move _#, move _#) -> return",.any),
  ("_# = Vec::<DsoId>::push(move _#, copy _#) -> return",.push),
  ("_# = copy (*_#)",.read),
  ("_# = DsoId::index(move _#) -> return",.widen),
  ("_# = no_retag copy ((*_#).0: &[bald_input_types::DsoId])",.captureSlice),
  ("_# = &raw const (fake) (*_#)",.fake),
  ("_# = PtrMetadata(move _#)",.takeMeta),
  ("_# = &(*_#)[_#]",.borrowIndex),
  ("_# = no_retag copy ((*_#).1: &bald_input_types::DsoId)",.captureId),
  ("_# = <DsoId as PartialEq>::eq(move _#, copy _#) -> return",.equal)]

def lex (s : String) : String × List Nat := Id.run do
  let mut word := ""
  let mut shape := ""
  let mut ids := []
  let mut after := false
  for c in (s.toList ++ [' ']) do
    if after && c.isDigit then
      word := word.push c
    else
      if !word.isEmpty then
        ids := word.toNat?.getD 0 :: ids
        word := ""
        shape := shape.push '#'
      shape := shape.push c
      after := c == '_'
  return (shape.dropEnd 1 |>.toString,ids.reverse)

def parse (line : String) : Option Statement := do
  let (form,regs) := lex line
  return (← opcodes.lookup form,regs)

def block (lines : List String) : Option (Block (List Statement)) := do
  let last::prev := lines.reverse | none
  let (call,edge) ← Rust.exit? last
  return ⟨← (prev.reverse ++ call.toList).mapM parse,edge⟩

def readCode (src signature : String) : Option Blocks := do
  (← Rust.extract src signature).mapM block

def retain : Blocks := [
  ⟨[(.empty,[4])],.next 1⟩,
  ⟨[(.meta,[7,1]), (.range,[6,7]), (.toRange,[5,6])],.next 2⟩,
  ⟨[(.transfer,[8,5])],.next 3⟩,
  ⟨[(.mutable,[10,8]), (.advance,[9,10])],.next 4⟩,
  ⟨[(.tag,[11,9])],.branch 11 [(0,7),(1,6)] 5⟩,
  ⟨[],.trap⟩,
  ⟨[(.unwrap,[12,9]), (.meta,[14,3]), (.less,[15,12,14]), (.check,[15,14,12])],.next 8⟩,
  ⟨[(.transfer,[0,4])],.done⟩,
  ⟨[(.subscript,[13,3,12]), (.narrow,[16,12])],.next 9⟩,
  ⟨[(.shared,[18,16]), (.contains,[17,2,18])],.next 10⟩,
  ⟨[],.branch 17 [(0,3)] 11⟩,
  ⟨[(.shared,[23,4]), (.deref,[22,23])],.next 12⟩,
  ⟨[(.iter,[21,22])],.next 13⟩,
  ⟨[(.mutable,[20,21]), (.shared,[25,13]), (.close,[24,3,25]), (.any,[19,20,24])],.next 14⟩,
  ⟨[],.branch 19 [(0,15)] 3⟩,
  ⟨[(.mutable,[27,4]), (.push,[26,27,16])],.next 18⟩,
  ⟨[],.trap⟩,
  ⟨[],.trap⟩,
  ⟨[],.next 3⟩]

def prior : Blocks := [
  ⟨[(.read,[5,2]), (.widen,[4,5])],.next 1⟩,
  ⟨[(.captureSlice,[9,1]), (.fake,[6,9]), (.takeMeta,[7,6]), (.less,[8,4,7]), (.check,[8,7,4])],.next 2⟩,
  ⟨[(.captureSlice,[10,1]), (.borrowIndex,[3,10,4]), (.captureId,[11,1]), (.equal,[0,3,11])],.next 3⟩,
  ⟨[],.done⟩]

def validate (src : String) :=
  readCode src RetainOp.body.signature == some retain &&
  readCode src PriorOp.body.signature == some prior

end Relr.Dynamic.MirExec
