import LinkPatchRecords

/-! Derive the per-body comparisons from every row. A missing region,
a non-ordinary kind or a bad extent can be omitted only on a provable
skip. Hash hits use the actual current and cached words. -/
namespace LinkPatch.Stored
open Relr.Store Relr.Elf Selection

def Record.quiet (r : Record) : Bool :=
  let old := r.previous
  let same := r.current.len == old.size.value
  decide (r.current.len < 2^32) &&
    if old.flag &&& 128 != 0 then same
    else match mode old.flag with
      | 8 => false
      | 0 => same && r.current.hash == old.hash.value
      | _ => true

def Record.ready (r : Record) (size limit base len : Nat) :=
  let old := r.previous
  let sec := r.current
  !old.table && sec.target.isNone && sec.len != 0 &&
    decide (len = sec.len ∧ sec.start+sec.len ≤ size ∧ base+sec.len ≤ limit) &&
    valid sec.len 0 sec.windows && sized old.flag && old.flag &&& 1 != 0 &&
    old.flag &&& 128 == 0 && sec.len == old.size.value && sec.window == old.window.value

def Record.placed (r : Record) (size limit : Nat) : Option Nat := do
  let (base,len) ← r.previous.region
  guard (r.ready size limit base len)
  return base

def Record.body (r : Record) (data : File) (base : Nat) : Body :=
  let s := r.current
  let policy := if mode r.previous.flag == 8 then Policy.output
    else Policy.hashed (s.hash == r.previous.hash.value)
  ⟨⟨⟨base,Relr.Store.read data s.start s.len,s.windows⟩,s.executable⟩,policy⟩

def select (r : Record) (data : File) (size limit : Nat) : Option (List Body) := do
  match r.placed size limit with
  | some base => return [r.body data base]
  | none =>
    guard r.quiet
    return []

structure Input where
  record : Record
  data : File
  size : Nat
  base : Nat

def inputs (xs : List Candidate) : List Input :=
  xs.flatMap fun x => x.rows.map fun r =>
    ⟨r,bytes x.object,x.object.size,x.entry.base⟩

def prepare (size : Nat) : List Input → Option (List Body)
  | [] => some []
  | x::xs => do
    let bs ← select x.record x.data x.size size
    let tail ← prepare size xs
    return bs ++ tail

def bodies (size : Nat) (xs : List Candidate) := prepare size (inputs xs)

structure Note where
  offset : Nat
  value : Nat
  deriving Repr, DecidableEq

def updates (base : Nat) (c : Cell) (next : Nat) : List Note :=
  if c.offset == 0 || c.value == next then [] else [⟨base+c.offset,next⟩]

def Input.notes (x : Input) : List Note :=
  let r := x.record
  if r.previous.region.isSome && mode r.previous.flag == 0 &&
      r.current.hash != r.previous.hash.value && r.previous.flag &&& 128 == 0 then
    updates x.base r.previous.hash r.current.hash ++
      updates x.base r.previous.window r.current.window
  else []

def notes (xs : List Candidate) : List Note := (inputs xs).flatMap Input.notes

def audit (cache data : ByteArray) (size : Nat) (before now : List ByteArray)
    (names : List String) (incremental : Bool) (edits : List Body) :
    Except String (List Entry × List Note) := do
  let (es,xs) ← read cache data size before now names incremental
  let some bs := bodies size xs | throw "ineligible cached section"
  need (Selection.same bs edits) "different cached comparisons"
  return (es,notes xs)

end LinkPatch.Stored
