import ControlChunks
import DriverPcItemsCalls

/-! Interpret the normal blocks of a single row in the generated program.
The same branch decoder handles the early continues and the placement
path. A missing result differs from the observed continue. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_bin_serial
namespace DriverPcItems.Mir

def binary (op : Bin) (a b : Val) : Option Val := do
  let .num x := a | none
  let .num y := b | none
  match op with
  | .and => return .num (x &&& y)
  | .ne => return .bit (x != y)
  | .lt => return .bit (x < y)
  | .sub .panic =>
    guard (y ≤ x)
    return .num (x - y)
  | .sub .wrap => return .num ((x + 2^64 - y) % 2^64)
  | _ => none

def assign (q : Readers) (r : Row) (s : Store) : Rhs → Option Val
  | .use a => operand r s a
  | .other k => borrow r s k
  | .binary op a b => do binary op (← operand r s a) (← operand r s b)
  | .construct ty tag args => do make ty tag (← args.mapM (operand r s))
  | .call f args => do invoke q r f (← args.mapM (operand r s))
  | _ => none

def block (q : Readers) (r : Row) (s : Store) : List Write → Option Store
  | [] => some s
  | w :: ws => do
    let v ← assign q r s w.value
    match v with
    | .sinkCall _ => guard ws.isEmpty
    | _ => pure ()
    block q r ((keyOf w.place,v) :: s) ws

def arm (s : Store) : Test → Option String
  | .value k => do
    guard (("move ".toByteArray.data.toList.isPrefixOf k.toByteArray.data.toList))
    let reg := (k.toByteArray.data.toList.drop 5).foldl (fun n b => n * 256 + b.toNat) 1
    let .bit b ← s.lookup reg | none
    return if b then "true" else "false"
  | .variant k => do
    match ← load s k with
    | .noValue => return "core::option::Option::None"
    | .pow _ => return "core::option::Option::Some"
    | .cont _ => return "core::ops::control_flow::ControlFlow::Continue"
    | .placed => return "bald_layout_bin_names::SectionDisposition::Placed"
    | _ => none

def nextPc (s : Store) : Exit → Option Nat
  | .jump n => some n
  | .switch test cases other => do
    let key ← arm s test
    cases.lookup key <|> other
  | _ => none

inductive Observation
  | skip
  | send (p : Payload)
  | stuck (pc : Nat)
  deriving DecidableEq, Repr

def step (q : Readers) (r : Row) (p : Nat → Option (Option Block)) (t : Table) (pc : Nat) (s : Store) :
    Option (Store × Exit) := do
  let some b ← p pc | none
  guard (b.ops.all fun op => match op with
    | .assign .. | .call .. | .drop .. => true
    | _ => false)
  let ws ← t.row? pc
  return (← block q r s ws,b.exit)

def walk (q : Readers) (r : Row) (p : Nat → Option (Option Block)) (t : Table) :
    Nat → Nat → Store → Observation
  | 0, pc, _ => .stuck pc
  | fuel+1, pc, s =>
    if pc == 52 then .skip else
    match step q r p t pc s with
    | none => .stuck pc
    | some ((_,.sinkCall v) :: _,_) => .send v
    | some (u,e) =>
      match nextPc u e with
      | none => .stuck pc
      | some dst => walk q r p t fuel dst u

/-- Cut after next has returned Some. The skip destination is the next
iteration, not a return or an unsuccessful projection. -/
def graph := Observe.read (chunks% fn_classify)

theorem graph_eq (i : Nat) : graph i = fn_classify[i]? :=
  Observe.at_block (chunks% fn_classify) i

def classify (q : Readers) (r : Row) :=
  walk q r graph data_fn_classify 128 57 []

#print axioms graph_eq

end DriverPcItems.Mir
