import IndexedList
import Lean
import RelrRustEditMir

/-!
A second, instruction-level check for selected normal-return dev MIR.
A certificate is a list of blocks, not a symbolic path summary. The same
instructions both render to rustc text and execute. The checker asks the
kernel for a definitional equality between the rendering and fresh MIR.
No arbitrary strings, code fragments, local names or labels in certificates.

The supported fragment only copies scalar values, immutable references
and owned temporaries. Mutable references denote one of three distinct
vectors (places, other and the write queue). We assume rustc's type and
borrow checking, no allocation failure and the stated library contracts.
-/

namespace Relr.Validate
open History Store RustEdit

/-- Field numbering follows the Rust declaration of Rela. The signed
addend is represented by its two's complement bit pattern. -/
structure Row where
  site : Nat
  symbol : Nat
  kind : Nat
  addend : Nat

def Row.record (r : Row) (relative : Nat) : Record :=
  ⟨r.site, r.addend, r.kind == relative, r.symbol⟩

inductive Op where
  | kind (r : Nat)
  | symbol (r : Nat)
  | site (r : Nat)
  | addend (r : Nat)
  | eq (x y : Nat)
  | zero32 (x : Nat)
  | zero64 (x : Nat)
  | low (x : Nat)
  | no
  | pairCopy (x : Nat)
  | pairMove (x : Nat)
  | negate (x : Nat)
  | discr (x : Nat)
  | payload (x : Nat)
  | packed (atReg r : Nat)
  | unpacked (r : Nat)
  | just (x : Nat)
  | packedAt (x : Nat)
  | packedRow (x : Nat)
  | unpackedRow (x : Nat)
  | places (x : Nat)
  | other (x : Nat)
  | deref (x : Nat)
  | borrow (x : Nat)
  | unsize (x : Nat)
  | copyFlag (x : Nat)
  | iterRef (x : Nat)
  | makePredicate (x : Nat)
  | capture (x : Nat)
  | yes
  | queue (x : Nat)
  | moveBytes (x : Nat)
  | pair (x y : Nat)

/-- Calls are block terminators. Their destination is written only
on the normal edge. -/
inductive Call where
  | gone (f x : Nat)
  | thenSome (x y : Nat)
  | packable (r k : Nat)
  | locate (f x : Nat)
  | branch (x : Nat)
  | residual
  | little (x : Nat)
  | toVec (x : Nat)
  | put (w dest data : Nat)
  | addPlace (v site : Nat)
  | addOther (v r : Nat)
  | packableMove (r k : Nat)
  | iterRows (x : Nat)
  | anyRow (it closure : Nat)
  | thenRows (x y : Nat)
  | isEmpty (x : Nat)
  | pushWrite (v w : Nat)

inductive Exit where
  | ret
  | jump (dst : Nat)
  | switch (x onZero other : Nat)
  | switchCopy (x onZero other : Nat)
  | cases (x onZero onOne other : Nat)
  | unreachable
  | call (dst : Nat) (fn : Call) (next : Nat)
  | callUnwind (dst : Nat) (fn : Call) (next unwind : Nat)
  | drop (x next : Nat)
  | cleanupResume
  | cleanupSwitch (x onZero other : Nat)
  | cleanupDrop (x next : Nat)

structure Block where
  stmts : List (Nat × Op)
  exit : Exit

private def reg (i : Nat) := "_" ++ toString i
private def bb (i : Nat) := "bb" ++ toString i

-- rustc includes the binder's source span both in the predicate signature
-- and in its caller. Derive it once, keeping the full MIR comparison exact.
open Lean Elab Term in
elab "withoutTablePredicate" : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let src ← IO.FS.readFile (dir / "../crates/bald-elf-replace-relr/src/lib.rs")
  let binder := "|record|"
  let [before, _] := src.splitOn (binder ++ " packable(record, relative)")
    | throwError "missing or ambiguous without_table predicate"
  let lines := before.splitOn "\n"
  let row := lines.length
  let col := lines.getLast!.length + 1
  let span := s!"{row}:{col}: {row}:{col + binder.length}"
  return mkStrLit ("{closure@crates/bald-elf-replace-relr/src/lib.rs:" ++ span ++ "}")

def closureId := withoutTablePredicate

def Op.render : Op → String
  | .kind r => "copy ((*" ++ reg r ++ ").2: u32)"
  | .symbol r => "copy ((*" ++ reg r ++ ").1: u32)"
  | .site r => "copy ((*" ++ reg r ++ ").0: u64)"
  | .addend r => "copy ((*" ++ reg r ++ ").3: i64)"
  | .eq x y => "Eq(move " ++ reg x ++ ", copy " ++ reg y ++ ")"
  | .zero32 x => "Eq(move " ++ reg x ++ ", const 0_u32)"
  | .zero64 x => "Eq(move " ++ reg x ++ ", const 0_u64)"
  | .low x => "BitAnd(move " ++ reg x ++ ", const 1_u64)"
  | .no => "const false"
  | .pairCopy x => "(copy " ++ reg x ++ ",)"
  | .pairMove x => "(move " ++ reg x ++ ",)"
  | .negate x => "Not(move " ++ reg x ++ ")"
  | .discr x => "discriminant(" ++ reg x ++ ")"
  | .payload x => "copy ((" ++ reg x ++ " as Continue).0: u64)"
  | .packed x r => "Route::<'_>::Packed { at: copy " ++ reg x ++ ", record: copy " ++ reg r ++ " }"
  | .unpacked r => "Route::<'_>::Unpacked(copy " ++ reg r ++ ")"
  | .just x => "Option::<Route<'_>>::Some(move " ++ reg x ++ ")"
  | .packedAt x => "copy ((" ++ reg x ++ " as Packed).0: u64)"
  | .packedRow x => "copy ((" ++ reg x ++ " as Packed).1: &bald_elf_replace_elf::Rela)"
  | .unpackedRow x => "copy ((" ++ reg x ++ " as Unpacked).0: &bald_elf_replace_elf::Rela)"
  | .places x => "&mut ((*" ++ reg x ++ ").0: std::vec::Vec<u64>)"
  | .other x => "&mut ((*" ++ reg x ++ ").1: std::vec::Vec<bald_elf_replace_elf::Rela>)"
  | .deref x => "copy (*" ++ reg x ++ ")"
  | .borrow x => "&" ++ reg x
  | .unsize x => "move " ++ reg x ++ " as &[u8] (PointerCoercion(Unsize, Implicit))"
  | .copyFlag x => "copy " ++ reg x
  | .iterRef x => "&mut " ++ reg x
  | .makePredicate x => closureId ++ " { relative: move " ++ reg x ++ " }"
  | .capture x => "no_retag copy ((*" ++ reg x ++ ").0: &u32)"
  | .yes => "const true"
  | .queue x => "&mut ((*" ++ reg x ++ ").1: std::vec::Vec<(u64, std::vec::Vec<u8>)>)"
  | .moveBytes x => "move " ++ reg x
  | .pair x y => "(copy " ++ reg x ++ ", move " ++ reg y ++ ")"

def Call.render : Call → String
  | .gone f x => "<impl Fn(u64) -> bool as Fn<(u64,)>>::call(copy " ++ reg f ++ ", move " ++ reg x ++ ")"
  | .thenSome x y => "core::bool::<impl bool>::then_some::<u64>(move " ++ reg x ++ ", copy " ++ reg y ++ ")"
  | .packable r k => "packable(copy " ++ reg r ++ ", copy " ++ reg k ++ ")"
  | .locate f x => "<impl Fn(u64) -> Option<u64> as Fn<(u64,)>>::call(copy " ++ reg f ++ ", move " ++ reg x ++ ")"
  | .branch x => "<Option<u64> as Try>::branch(move " ++ reg x ++ ")"
  | .residual => "<Option<Route<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)"
  | .little x => "core::num::<impl i64>::to_le_bytes(move " ++ reg x ++ ")"
  | .toVec x => "slice::<impl [u8]>::to_vec(move " ++ reg x ++ ")"
  | .put w x y => "Writes::put(copy " ++ reg w ++ ", copy " ++ reg x ++ ", move " ++ reg y ++ ")"
  | .addPlace x y => "Vec::<u64>::push(move " ++ reg x ++ ", move " ++ reg y ++ ")"
  | .addOther x y => "Vec::<Rela>::push(move " ++ reg x ++ ", move " ++ reg y ++ ")"
  | .packableMove r k => "packable(copy " ++ reg r ++ ", move " ++ reg k ++ ")"
  | .iterRows x => "core::slice::<impl [Rela]>::iter(copy " ++ reg x ++ ")"
  | .anyRow x y => "<std::slice::Iter<'_, Rela> as Iterator>::any::<" ++ closureId ++ ">(move " ++ reg x ++ ", move " ++ reg y ++ ")"
  | .thenRows x y => "core::bool::<impl bool>::then_some::<&[Rela]>(move " ++ reg x ++ ", copy " ++ reg y ++ ")"
  | .isEmpty x => "Vec::<u8>::is_empty(move " ++ reg x ++ ")"
  | .pushWrite x y => "Vec::<(u64, Vec<u8>)>::push(move " ++ reg x ++ ", move " ++ reg y ++ ")"

def Exit.render : Exit → String
  | .ret => "return"
  | .jump d => "goto -> " ++ bb d
  | .switchCopy x z o => "switchInt(copy " ++ reg x ++ ") -> [0: " ++ bb z ++ ", otherwise: " ++ bb o ++ "]"
  | .switch x z o => "switchInt(move " ++ reg x ++ ") -> [0: " ++ bb z ++ ", otherwise: " ++ bb o ++ "]"
  | .cases x z i o => "switchInt(move " ++ reg x ++ ") -> [0: " ++ bb z ++ ", 1: " ++ bb i ++ ", otherwise: " ++ bb o ++ "]"
  | .unreachable => "unreachable"
  | .call d f n => reg d ++ " = " ++ f.render ++ " -> [return: " ++ bb n ++ ", unwind continue]"
  | .callUnwind d f n u => reg d ++ " = " ++ f.render ++ " -> [return: " ++ bb n ++ ", unwind: " ++ bb u ++ "]"
  | .drop x n => "drop(" ++ reg x ++ ") -> [return: " ++ bb n ++ ", unwind continue]"
  | .cleanupResume => "resume"
  | .cleanupSwitch x z o => "switchInt(copy " ++ reg x ++ ") -> [0: " ++ bb z ++ ", otherwise: " ++ bb o ++ "]"
  | .cleanupDrop x n => "drop(" ++ reg x ++ ") -> [return: " ++ bb n ++ ", unwind terminate(cleanup)]"

private def cleanup : Exit → String
  | .cleanupResume | .cleanupSwitch .. | .cleanupDrop .. => " (cleanup)"
  | _ => ""

def Block.render (i : Nat) (b : Block) : List String :=
  ("    " ++ bb i ++ cleanup b.exit ++ ": {") ::
  (b.stmts.map fun (d, op) => "        " ++ reg d ++ " = " ++ op.render ++ ";") ++
  ["        " ++ b.exit.render ++ ";", "    }"]

def render (code : List Block) := (code.indexed.flatMap fun (i, b) => b.render i)

inductive Val where
  | num (x : Nat)
  | flag (x : Bool)
  | row (r : Row)
  | rows (rs : List Row)
  | iter (rs : List Row)
  | predicate (k : Nat)
  | selected (xs : Option (List Row))
  | tuple (x : Nat)
  | check (gone : Nat → Bool)
  | lookup (locate : Nat → Option Nat)
  | opt (x : Option Nat)
  | flow (x : Option Nat)
  | route (r : Row) (dest : Option Nat)
  | result (x : Option (Row × Option Nat))
  | plan | places | other | writes | queue
  | write (w : Write)
  | bytes (xs : List Nat)
  | unit
  | undef

structure State where
  regs : Nat → Val
  stage : Mir.Stage

def State.set (q : State) (d : Nat) (v : Val) : State :=
  { q with regs := fun x => if x == d then v else q.regs x }

def Op.eval (v : Nat → Val) : Op → Option Val
  | .kind x => do
    let .row r := v x | none
    return .num r.kind
  | .symbol x => do
    let .row r := v x | none
    return .num r.symbol
  | .site x => do
    let .row r := v x | none
    return .num r.site
  | .addend x => do
    let .row r := v x | none
    return .num r.addend
  | .eq x y => do
    let .num a := v x | none
    let .num b := v y | none
    return .flag (a == b)
  | .zero32 x | .zero64 x => do
    let .num a := v x | none
    return .flag (a == 0)
  | .low x => do
    let .num a := v x | none
    return .num (a &&& 1)
  | .no => some (.flag false)
  | .pairCopy x | .pairMove x => do
    let .num a := v x | none
    return .tuple a
  | .negate x => do
    let .flag a := v x | none
    return .flag (!a)
  | .discr x => match v x with
    | .flow a | .route _ a => some (.num (if a.isSome then 0 else 1))
    | _ => none
  | .payload x => do
    let .flow (some a) := v x | none
    return .num a
  | .packed x y => do
    let .num a := v x | none
    let .row r := v y | none
    return .route r (some a)
  | .unpacked x => do
    let .row r := v x | none
    return .route r none
  | .just x => do
    let .route r a := v x | none
    return .result (some (r, a))
  | .packedAt x => do
    let .route _ (some a) := v x | none
    return .num a
  | .packedRow x => do
    let .route r (some _) := v x | none
    return .row r
  | .unpackedRow x => do
    let .route r none := v x | none
    return .row r
  | .places x => do
    let .plan := v x | none
    return .places
  | .other x => do
    let .plan := v x | none
    return .other
  | .deref x => match v x with
    | .row r => some (.row r)
    | .num k => some (.num k)
    | _ => none
  | .borrow x | .unsize x => match v x with
    | .bytes b => some (.bytes b)
    | .num k => some (.num k)
    | _ => none
  | .copyFlag x => do
    let .flag b := v x | none
    return .flag b
  | .iterRef x => do
    let .iter rs := v x | none
    return .iter rs
  | .makePredicate x => do
    let .num k := v x | none
    return .predicate k
  | .capture x => do
    let .predicate k := v x | none
    return .num k
  | .yes => some (.flag true)
  | .queue x => do
    let .writes := v x | none
    return .queue
  | .moveBytes x => do
    let .bytes b := v x | none
    return .bytes b
  | .pair x y => do
    let .num a := v x | none
    let .bytes b := v y | none
    return .write ⟨a, b⟩

abbrev Pack := Row → Nat → Option Val

def anyRow (predicate : Pack) (k : Nat) : List Row → Option Bool
  | [] => some false
  | r :: rs => do
    let .flag result ← predicate r k | none
    if result then return true else anyRow predicate k rs

def Call.eval (pack : Pack) (rel : Nat) (v : Nat → Val) (s : Mir.Stage) :
    Call → Option (Val × Mir.Stage)
  | .gone f x => do
    let .check g := v f | none
    let .tuple a := v x | none
    return (.flag (g a), s)
  | .thenSome x y => do
    let .flag b := v x | none
    let .num a := v y | none
    return (.opt (if b then some a else none), s)
  | .packable x y | .packableMove x y => do
    let .row r := v x | none
    let .num k := v y | none
    return (← pack r k, s)
  | .locate f x => do
    let .lookup l := v f | none
    let .tuple a := v x | none
    return (.opt (l a), s)
  | .branch x => do
    let .opt a := v x | none
    return (.flow a, s)
  | .residual => some (.result none, s)
  | .little x => do
    let .num n := v x | none
    return (.bytes (octets 8 (n % 2^64)), s)
  | .toVec x => do
    let .bytes b := v x | none
    return (.bytes b, s)
  | .put w x y => do
    let .writes := v w | none
    let .num a := v x | none
    let .bytes b := v y | none
    return (.unit, { s with writes := s.writes ++ putAll [⟨a, b⟩] })
  | .addPlace x y => do
    let .places := v x | none
    let .num a := v y | none
    return (.unit, { s with places := s.places ++ [a] })
  | .addOther x y => do
    let .other := v x | none
    let .row r := v y | none
    return (.unit, { s with other := s.other ++ [r.record rel] })
  | .iterRows x => do
    let .rows rs := v x | none
    return (.iter rs, s)
  | .anyRow x y => do
    let .iter rs := v x | none
    let .predicate k := v y | none
    return (.flag (← Relr.Validate.anyRow pack k rs), s)
  | .thenRows x y => do
    let .flag b := v x | none
    let .rows rs := v y | none
    return (.selected (if b then some rs else none), s)
  | .isEmpty x => do
    let .bytes b := v x | none
    return (.flag b.isEmpty, s)
  | .pushWrite x y => do
    let .queue := v x | none
    let .write w := v y | none
    return (.unit, { s with writes := s.writes ++ [w] })

def step (q : State) (stmt : Nat × Op) : Option State := do
  return q.set stmt.1 (← stmt.2.eval q.regs)

abbrev Continue := Nat → State → Option (Val × Mir.Stage)

def blockStep (code : List Block) (pack : Pack) (rel : Nat) (cont : Continue)
    (pc : Nat) (state : State) : Option (Val × Mir.Stage) := do
    let b ← code[pc]?
    let q ← b.stmts.foldlM step state
    match b.exit with
    | .ret => return (q.regs 0, q.stage)
    | .unreachable | .cleanupResume | .cleanupDrop .. | .cleanupSwitch .. => none
    | .drop x n =>
      let .bytes _ := q.regs x | none
      cont n (q.set x .undef)
    | .jump n => cont n q
    | .switch x z o | .switchCopy x z o =>
      let .flag f := q.regs x | none
      if f then cont o q else cont z q
    | .cases x z i o =>
      let .num n := q.regs x | none
      cont (if n == 0 then z else if n == 1 then i else o) q
    | .call d fn n | .callUnwind d fn n _ =>
      let (v, s) ← fn.eval pack rel q.regs q.stage
      cont n (({ q with stage := s } : State).set d v)

/-- The outer option tracks stuck executions (including unreachable,
unrecognized operands, invalid labels or exhausted fuel). The actual MIR
return value may independently represent an ordinary Rust rejection. -/
def run (code : List Block) (pack : Pack) (rel : Nat) :
    Nat → Continue
  | 0 => fun _ _ => none
  | fuel + 1 => blockStep code pack rel (run code pack rel fuel)

end Relr.Validate
