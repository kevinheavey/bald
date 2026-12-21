import Ident

/-! Observe the selected style, exact diagnostic bytes, old target
after rejection, and all bytes appended to an existing module. -/
open Aeneas Aeneas.Std Result ident
namespace Wasm.IdentCases

inductive Style where
  | absent
  | fast
  | legacy
  | uuid
  | literal (data : List Nat)
deriving BEq

inductive Status where
  | accepted
  | unknown (bytes : List Nat)
  | invalid (pair : List Nat)
deriving BEq

def tag : Option BuildId → Style
  | none => .absent
  | some .Fast => .fast
  | some .Sha1 => .legacy
  | some .Uuid => .uuid
  | some (.Hex xs) => .literal (xs.val.map UScalar.val)

def report : core.result.Result Unit StyleError → Status
  | .Ok _ => .accepted
  | .Err (.Unknown s) => .unknown (s.val.map UScalar.val)
  | .Err (.InvalidHex s) => .invalid (s.val.map UScalar.val)

def edit (word : Option Str) : Option (Status × Style) :=
  let run := do
    let q ← ident.empty
    let q ← ident.choose q (some (toStr "none"))
    let q ← ident.choose q word
    ident.apply q (some .Uuid)
  match run.match with
  | .ok (status,target) => some (report status,tag target)
  | _ => none

def seed : alloc.vec.Vec Std.U8 :=
  alloc.slice.Slice.into_vec (Array.make 1#usize [90#u8]).to_slice

def view (x : Result (Option Unit × alloc.vec.Vec Std.U8)) : Option (Bool × List Nat) :=
  match x.match with
  | .ok (flag,v) => some (flag.isSome,v.val.map UScalar.val)
  | _ => none

def header (n : Std.Usize) := view (ident.write_header seed n)
def sampleSection := view (ident.append_section seed (Array.make 2#usize [171#u8,12#u8]).to_slice)

def IdBare := edit none
def IdAlias := edit (some (toStr "tree"))
def IdError := edit (some (toStr "bad"))
def IdDigit := edit (some (toStr "0xFE"))
def IdSingle := edit (some (toStr "0xa"))
def IdPair := edit (some (toStr "0xa1"))
def IdSlice := edit (some (toStr "0x41xx5"))
def IdLength : Option Nat :=
  match (ident.uint_len 128#u32).match with
  | .ok n => some n.val
  | _ => none
def IdMarker : Option (List Nat) :=
  match (ident.uint_bytes 128#u32).match with
  | .ok (a,n) => some ((a.val.take n.val).map UScalar.val)
  | _ => none
def IdName := header 1#usize
def IdPayload := header 128#usize
def IdTail := sampleSection

end Wasm.IdentCases
