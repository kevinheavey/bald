module
public import Aeneas
@[expose] public section

/-! Two library calls outside Aeneas.Std. These adapters are used at Vec
destinations only. They consume the supplied iterator through its first
None or (for Result) the first Err, without assuming any callback succeeds. -/
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator core.iter.traits.collect

namespace DriverIndexedBodiesStd

/-- Default construction and paired extension, as for Std's partition. -/
def unzipStep {I A B L R : Type} (it : Iterator I (A × B))
    (left : Extend L A) (right : Extend R B) (s : I × L × R) :
    Result (ControlFlow (I × L × R) (L × R)) := do
  let (item, i) ← it.next s.1
  match item with
  | none => ok (.done s.2)
  | some (a, b) =>
    let l ← left.extend (IntoIterator.Blanket (IteratorOnce A)) s.2.1 ⟨some a⟩
    let r ← right.extend (IntoIterator.Blanket (IteratorOnce B)) s.2.2 ⟨some b⟩
    ok (.cont (i, l, r))

def unzip {I A B L R Item : Type} (it : Iterator I (A × B))
    (dl : core.default.Default L) (left : Extend L A)
    (dr : core.default.Default R) (right : Extend R B)
    (_ : Iterator I Item) (i : I) : Result (L × R) := do
  let l ← dl.default
  let r ← dr.default
  loop (unzipStep it left right) (i, l, r)

def collectStep {T E J : Type} (it : Iterator J (core.result.Result T E)) (s : J × List T) :
    Result (ControlFlow (J × List T) (core.result.Result (List T) E)) := do
  let (item, i) ← it.next s.1
  match item with
  | none => ok (.done (.Ok s.2.reverse))
  | some (.Err e) => ok (.done (.Err e))
  | some (.Ok x) => ok (.cont (i, x :: s.2))

def listIter (T : Type) : IntoIterator (List T) T (List T) :=
  ⟨{ next := fun xs => ok (xs.head?, xs.tail) }, fun xs => ok xs⟩

/-- The Vec collector reads the whole successful prefix in encounter order.
A Rust error is distinct from a failed Aeneas step. -/
def collectResult {T E V I J : Type} (dst : FromIterator V T)
    (src : IntoIterator I (core.result.Result T E) J) (x : I) :
    Result (core.result.Result V E) := do
  let i ← src.into_iter x
  let r ← loop (collectStep src.iteratorInst) (i, [])
  match r with
  | .Err e => ok (.Err e)
  | .Ok xs =>
    let v ← dst.from_iter (listIter T) xs
    ok (.Ok v)

end DriverIndexedBodiesStd
