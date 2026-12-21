import DynScriptOrder
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-! Index exact section selectors without making map iteration order
observable. Mixed patterns still use the ordinary matcher. -/
namespace Relr.Dynamic.Script.Index
open Std

def single : Action → Option String
  | .select ⟨[.exact n],_,_,none⟩ => some n
  | _ => none

theorem accepts_single {a : Action} {n : String} (ok : single a = some n) (x : Merge.Input) :
    accepts x a = (spelling x == n) := by
  unfold single at ok
  split at ok
  · cases ok
    simp [accepts,acceptsName,Pattern.test]
  · contradiction

/-- Cons on the return path to preserve duplicate names, files and order.
The same construction indexes the interpreter inputs and the original
pieces, which still carry all their bytes and relocations. -/
def inputs {α : Type} (name : α → String) : List α → HashMap String (List α)
  | [] => ∅
  | x :: xs =>
    let t := inputs name xs
    let n := name x
    t.insert n (x :: t[n]?.getD [])

theorem bucket {α : Type} (name : α → String) (xs : List α) (n : String) :
    (inputs name xs)[n]?.getD [] = xs.filter (fun x => name x == n) := by
  induction xs with
  | nil => simp [inputs]
  | cons x xs ih =>
    by_cases h : name x = n
    · simp [inputs,h,ih]
    · simp [inputs,HashMap.getElem?_insert,h,ih]

def describeWith (t : HashMap String (List Merge.Input)) (xs : List Merge.Input) (c : Command) :=
  match c.body with
  | [.select ⟨[.exact n],_,_,none⟩] =>
    let members := t[n]?.getD []
    {c with
      flags := members.foldl (fun (f : Nat) (x : Merge.Input) => f ||| x.flags) 0,
      nobits := c.nobits || (!members.isEmpty && members.all (·.kind == 8))}
  | _ => describe xs c

theorem description (xs : List Merge.Input) :
    describeWith (inputs spelling xs) xs = describe xs := by
  funext c
  unfold describeWith
  split
  · rename_i n keys keep body
    have test : claims c = fun x => spelling x == n := by
      funext x
      simp [claims,body,accepts,acceptsName,Pattern.test]
    rw [bucket,describe,test]
  · rfl

structure Rules where
  names : HashSet String := ∅
  other : List Action := []

def rules : List Action → Rules
  | [] => {}
  | a :: as =>
    let r := rules as
    match single a with
    | some n => {r with names := r.names.insert n}
    | none => {r with other := a :: r.other}

def matchesInput (r : Rules) (x : Merge.Input) :=
  r.names.contains (spelling x) || r.other.any (accepts x)

theorem matched (as : List Action) (x : Merge.Input) :
    matchesInput (rules as) x = as.any (accepts x) := by
  induction as with
  | nil => simp [matchesInput,rules]
  | cons a as ih =>
    rw [List.any_cons,← ih,rules]
    split
    · rename_i n ok
      rw [accepts_single ok]
      have same : (n == spelling x) = (spelling x == n) := BEq.comm
      simp [matchesInput,HashSet.contains_insert,same,Bool.or_assoc]
    · simp [matchesInput,Bool.or_left_comm]

def keeping : Action → Bool
  | .select sel => sel.keep
  | _ => false

/-- Build the KEEP predicate once before visiting the input graph. -/
def roots (cs : List Command) := rules ((selectors cs).filter keeping)

theorem roots_eq (cs : List Command) (x : Merge.Input) :
    matchesInput (roots cs) x = kept cs x := by
  rw [roots,matched,List.any_filter,kept]
  congr 1
  funext a
  cases a <;> rfl

def indexed (lld : Bool) (cs : List Command) (xs : List Merge.Input) :=
  let byName := inputs spelling xs
  let r := rules (cs.flatMap Command.body)
  let extra := xs.filter (fun x => !matchesInput r x)
  order lld (cs.map (describeWith byName xs)) (extra.map (orphan (residual cs extra)))

@[csimp] theorem compiled : expand = indexed := by
  funext lld cs xs
  simp only [expand,indexed,description,matched,unclaimed,List.any_flatMap,claims]

end Relr.Dynamic.Script.Index
