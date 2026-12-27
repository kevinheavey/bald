import Control_bald_reloc

/-! Normal ULLBC control slice of bald-reloc, x86-64. Use scripts/aeneas-control.sh
with these two selections in a separate manifest (one run per overflow mode).

reloc ?buildFlags build_global_flags
reloc ?classifyFlag build_global_flags::{impl * for *::{closure}<*}::call

Keep the ordered writes, including calls whose results go unused. A branch
consumes one answer and records which operand was tested. Running out of
fuel, an unsupported edge, or even one unused answer rejects the path. -/
namespace LinkReference.Equivalence.DriverGlobalFlagsExtract
open Aeneas.Control Aeneas.Control.Data

inductive Step where
  | write (w : Write)
  | test (arg : Arg) (yes : Bool)
  deriving Repr

def path (g : Boolean.Graph) : Nat → Nat → List Bool → Option (List Step)
  | 0, _, _ => none
  | fuel+1, pc, answers => do
    let row ← g.writes.row? pc
    let tail ← match ← g.edge? pc with
      | .jump n => path g fuel n answers
      | .ret => do
        guard answers.isEmpty
        pure []
      | .branch arg yes no => do
        let b :: rest := answers | none
        pure (.test arg b :: (← path g fuel (if b then yes else no) rest))
      | .other => none
    return row.map Step.write ++ tail

open Control_bald_reloc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- Follow copies and shared borrows. Number call results in order, so e.g.
using an ID twice does not execute the conversion twice. A projection
through a temporary must resolve its base. Only accept the spelling of
slice reborrows that retain their own metadata. -/
inductive Term where
  | source (name : String)
  | out (n : Nat)
  | field (base : Term) (n : Nat)
  | globals (base : Term)
  | num (n : Int)
  | add (mode : Overflow) (x y : Term)
  | eq (x y : Term)
  | make (name : String) (fields : List Term)
  deriving Repr

inductive Event where
  | call (name : String) (args : List Term)
  | test (x : Term) (yes : Bool)
  | ret (x : Term)
  deriving Repr

abbrev Env := List (String × Term)

def readPlace (e : Env) (p : String) : Option Term :=
  match p with
  | "_3.0" => (e.lookup "_3").map (·.field 0)
  | "_3.1" => (e.lookup "_3").map (·.field 1)
  | "(*(*_1)._0)" => (e.lookup "_1").map (·.field 0)
  | _ => e.lookup p

def operand (e : Env) : Arg → Option Term
  | .copy p _ | .move p _ | .read p _ => readPlace e p
  | .int .usize n => some (.num n)
  | _ => none

def borrow (e : Env) (s : String) : Option Term :=
  match s with
  | "&(*_3).globals" => (e.lookup "_3").map .globals
  | "&(*(*_1)._1)" => (e.lookup "_1").map (·.field 1)
  | "&(*(*_1)._1).globals" => (e.lookup "_1").map (fun x => .globals (.field x 1))
  | "&(*(*_1)._2) with_metadata(read (*_1)._2.metadata)" => (e.lookup "_1").map (·.field 2)
  | "&(*(*_1)._3)" => (e.lookup "_1").map (·.field 3)
  | "&(*(*_1)._4)" => (e.lookup "_1").map (·.field 4)
  | _ => (e.find? fun (p,_) => s == "&" ++ p || s == "&(*" ++ p ++ ")" ||
      s == "&(*" ++ p ++ ") with_metadata(read " ++ p ++ ".metadata)").map Prod.snd

def constructorName : String → Option String
  | "()<bald_input_types::GlobalId, &'135 bald_resolve_types::Global<'136>>" => some "()"
  | "()<bald_input_types::GlobalId, &'152 bald_resolve_types::Global<'153>>" => some "()"
  | "bald_reloc::FlagPolicy<'218, '219>" => some "bald_reloc::FlagPolicy"
  | "bald_reloc::WeakPolicy" => some "bald_reloc::WeakPolicy"
  | "bald_reloc::build_global_flags::{closure}<'223, '224, '225, '226, '227, '228, '229, '230, '231, '232, '233, '234, '235, '236, '237, '238>" => some "bald_reloc::build_global_flags::{closure}"
  | _ => none

def rhs (e : Env) : Rhs → Option Term
  | .use x => operand e x
  | .other s => borrow e s
  | .binary .eq x y => return .eq (← operand e x) (← operand e y)
  | .binary (.add mode) x y => return .add mode (← operand e x) (← operand e y)
  | .construct name none args => return .make (← constructorName name) (← args.mapM (operand e))
  | _ => none

def resolve : List Step → Env → Nat → Option (List Event)
  | [], e, _ => return [.ret (← e.lookup "_0")]
  | .test x b :: rest, e, i => return .test (← operand e x) b :: (← resolve rest e i)
  | .write ⟨dst, .call name args⟩ :: rest, e, i =>
    return .call name (← args.mapM (operand e)) ::
      (← resolve rest ((dst,.out i)::e) (i+1))
  | .write w :: rest, e, i => do
    let t ← rhs e w.value
    resolve rest ((w.place,t)::e) i

def project (p : Program) (g : Boolean.Graph) (inputs : List String)
    (answers : List Bool) : Option (List Event) := do
  -- The data table alone would omit assertions, drops and tag writes.
  guard (p.all fun b => b.all fun bb => bb.ops.all fun
    | .assign .. | .call .. => true
    | _ => false)
  resolve (← path g 16 0 answers) (inputs.map fun s => (s,.source s)) 0

def build := project fn_buildFlags bool_fn_buildFlags ["_2","_3","_4","_5","_6","_7.0","_7.1"]
def classify := project fn_classifyFlag bool_fn_classifyFlag ["_1","_2.0"]

def deref := "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"

theorem serial : build [true] = some [
    .call "bald_parallel_write::prefetch_ahead" [],
    .call "rayon_core::current_num_threads" [],
    .test (.eq (.out 1) (.num 1)) true,
    .call deref [.globals (.source "_3")],
    .call "core::slice::{[T]}::iter" [.out 2],
    .call "core::iter::traits::iterator::Iterator::enumerate" [.out 3],
    .call "core::iter::traits::iterator::Iterator::map" [.out 4,
      .make "bald_reloc::build_global_flags::{closure}" [.out 0, .source "_3", .source "_2",
        .source "_4", .make "bald_reloc::FlagPolicy" [.source "_2", .source "_3",
          .make "bald_reloc::WeakPolicy" [.source "_5", .source "_6", .source "_7.0"],
          .source "_7.1"]]],
    .call "core::iter::traits::iterator::Iterator::collect" [.out 5],
    .ret (.out 6)] := by with_unfolding_all rfl

def capture (i : Nat) := Term.field (.source "_1") i
def index := Term.field (.source "_2.0") 0
def global := Term.field (.source "_2.0") 1

def suffix (i : Nat) : List Event := [
  .call "bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked" [index],
  .call "bald_layout_types::{bald_layout_types::GlobalSet}::contains" [capture 3, .out i],
  .call "bald_reloc::global_flags_of" [capture 4, .make "()" [.out i, global], .out (i+1)],
  .ret (.out (i+2))]

theorem disabled : classify [false] = some (.test (capture 0) false :: suffix 0) := by with_unfolding_all rfl

def look (mode : Overflow) (dead : Bool) : List Event := [
  .test (capture 0) true,
  .call "bald_reloc::swept" [capture 1, .add mode index (.num 12)],
  .test (.out 0) dead]

def hints : List Event := [
  .call deref [.globals (capture 1)],
  .call "bald_reloc::prefetch_definition" [capture 2, .out 1, index]]

theorem enabled : ∃ mode, (mode = Overflow.panic ∨ mode = Overflow.wrap) ∧
    classify [true,true] = some (look mode true ++ suffix 1) ∧
    classify [true,false] = some (look mode false ++ hints ++ suffix 3) := by
  first
  | exact ⟨.panic,.inl rfl,by with_unfolding_all rfl,by with_unfolding_all rfl⟩
  | exact ⟨.wrap,.inr rfl,by with_unfolding_all rfl,by with_unfolding_all rfl⟩

#print axioms serial
#print axioms disabled
#print axioms enabled
end LinkReference.Equivalence.DriverGlobalFlagsExtract
