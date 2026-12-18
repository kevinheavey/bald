import ByteCases
import DynMergeRust
import Control_bald_layout_default_names

/-! Evaluate the output name decision tree using its shared byte arrays,
length buckets, switch successors and GNU linkonce alias arms. -/
open Observe Observe.Bytes Aeneas.Control Aeneas.Control.Data
open Relr.Dynamic.Merge Control_bald_layout_default_names

namespace MergeNames

abbrev Constants := List (String × Bytes)

def fields := ["text","rodata","data","bss","tdata","tbss","data_rel_ro","gcc_except_table"]

def constants (t : Table) : Option Constants := do
  let args ← fieldArgs t 0 "_0" "bald_layout_default_names::OutputNames"
  guard (args.length == fields.length)
  fields.zipIdx.mapM fun (key,i) => do
    let .move place .other ← args[i]? | none
    let ref := s!"_{2*i+2}"
    let id := s!"_{17+i}"
    guard (writes t [(0,place,.use (.copy s!"(*{ref})" .other)),(0,ref,.other ("&" ++ id))])
    return (key, ← literal (← at? t 0 id))

def spelling (cs : Constants) (t : Table) (pc : Nat) : Option Bytes := do
  let row ← t.row? pc
  let [bs] := (row.filterMap fun w =>
    match w.value with
    | .other s =>
      if s.startsWith "&(*_" && s.contains ")." then (s.splitOn ").").getLast?.bind (fun k => cs.lookup k)
      else none
    | v => literal v) | none
  return bs

def splitByte (t : Table) : Option Nat := do
  let .binary .eq (.move "_5" .u8) b ← at? t 0 "_0" | none
  byte b

def tag (t : Table) (s : Bytes) : Option Bytes := do
  let base ← arrayAt t 88
  guard (base.isPrefixOf s)
  let dot ← splitByte data_fn_splitOn
  return (s.drop base.length).takeWhile (· != dot)

def lengthTest (t : Table) (pc : Nat) (op : String) (bs : Bytes) : Option String := do
  let .binary .eq (.move a .usize) (.move b .usize) ← at? t pc (← project op) | none
  let .use (.move c .usize) ← at? t pc a | none
  let .use (.copy "_188.metadata" .usize) ← at? t pc c | none
  let .use (.int .usize (.ofNat n)) ← at? t pc b | none
  return Observe.bit (bs.length == n)

def read (cs : Constants) (t : Table) (s : Bytes) (pc : Nat)
    (dest : Option Bytes) (test : Test) : Option String := do
  let .value op := test | match test with
    | .variant "_9" => return if s.length > 1 then "Some" else "*"
    | .variant "_8" => return if dest.isSome then "Some" else "*"
    | .variant "_176" => return if (tag t s).isSome then "Some" else "*"
    | .variant "_183" => return "Some"
    | _ => none
  if pc == 5 then return s!"{← s[1]?}u8"
  if [94,100,112].contains pc then return ← lengthTest t pc op (← tag t s)
  if [95,101,102,105,107,110].contains pc then
    let i ← if op.endsWith "[const 0usize]" then some 0
      else if op.endsWith "[const 1usize]" then some 1 else none
    return s!"{← (← tag t s)[i]?}u8"
  let .call f args ← at? t (pc-1) (← project op) | none
  if f == "core::intrinsics::compare_bytes" then
    let [_,_,.move v .usize] := args | none
    let .use (.int .usize (.ofNat n)) ← at? t (pc-1) v | none
    return s!"{← mismatch (← tag t s) (← arrayAt t (pc-1)) n}i32"
  if f.endsWith "::eq" then
    let d ← match pc with
      | 1 => arrayAt data_fn_group 0
      | 13 => arrayAt data_fn_common 0
      | 57 => arrayAt data_fn_start 0
      | _ => none
    return Observe.bit (s == d)
  let d ← spelling cs t (pc-1)
  if f == "bald_layout_default_names::section_prefix" then return Observe.bit (dotted d s)
  guard (f == "core::slice::{[T]}::starts_with")
  return Observe.bit (d.isPrefixOf s)

def step (cs : Constants) (t : Table) (s : Bytes)
    (pc : Nat) (dest : Option Bytes) : Option (Option Bytes) := do
  if pc == 121 || pc == 126 then return some s
  if pc == 2 || pc == 87 || (at? t pc "_189").isSome then
    return some (← spelling cs t pc)
  match at? t pc "_8" with
  | some (.construct _ (some 1) [_]) => return some (← spelling cs t pc)
  | some (.construct _ (some 0) []) => return none
  | _ => return dest

def evaluate (cs : Constants) (t : Table) (s : Bytes) : Option Bytes :=
  follow fn_name none (step cs t s) (read cs t s) id

def names : List Bytes :=
  let spellings := Rust.stems ++ literals fn_name data_fn_name ++ literals fn_output data_fn_output ++
    [str ".tcommon",str ".preinit_array",str "LARGE_COMMON",str ".ARM.exidxfarcode"]
  let tags := Rust.linkonce.map Prod.fst ++ [[],[0],str "d.rel.ro",str "x",str "w",str "ls"]
  let aliases := tags.flatMap fun s =>
    let stem := str ".gnu.linkonce." ++ s
    [stem,stem ++ str ".value",stem ++ [46],stem ++ [0],stem.dropLast,stem ++ [97]]
  (aliases ++ spellings.flatMap variants ++ (List.range 256).map (fun n => [46,n])).eraseDups

def verify : IO Unit := do
  let some cs := constants data_fn_output | throw (IO.userError "missing canonical names")
  unless writes data_fn_name [(3,"_9",.call "core::slice::{[T]}::get" [.move "_10" .other,.int .usize 1])] do
    throw (IO.userError "wrong dispatch byte")
  require fn_name [(88,"::as_slice"),(89,"::strip_prefix"),(91,"::split"),(92,"::next")]
  for n in names do
    let expected := Rust.canonical n
    let got := evaluate cs data_fn_name n
    unless got == some expected do
      throw (IO.userError s!"canonical {n} expected {expected}, got {repr got}")
  let accepted := fun c t n => evaluate c t (str n) == some (Rust.canonical (str n))
  rejectChanges data_fn_output (fun t => (constants t).any fun c => accepted c data_fn_name ".text.a")
    [(0,"_17",asArray (str ".tx"))]
  rejectChanges data_fn_name (fun t => accepted cs t ".text.a")
    [(6,"_18",.other "&(*_19).tbss")]
  rejectChanges data_fn_name (fun t => accepted cs t ".gnu.linkonce.td.x")
    [(103,"_220",.other "&(*_221).tbss")]
  IO.println s!"Section naming, {names.length} inputs including all second bytes and linkonce aliases"

end MergeNames

def main := MergeNames.verify
