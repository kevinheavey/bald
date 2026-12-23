import BinaryRead

/-! Read numbers at the limits of 64 bits, and look items up by keys in and out of order. -/
open Aeneas Aeneas.Std Result bald_binary_read
namespace BinaryReadCases

def number {α β : Type} (value : α → Int) (r : Result (core.result.Result α β × Std.Usize)) : Option Int × Nat :=
  match r.match with
  | .ok (.Ok v,p) => (some (value v),p.val)
  | .ok (.Err _,p) => (none,p.val)
  | _ => (none,0)

/-- `n` bytes 128 and then `b`. -/
def padded (n : Nat) (b : Std.U8) (h : n < 100) : Slice Std.U8 := .from (List.replicate n 128#u8 ++ [b]) (by simp; scalar_tac)

/-- 2^64 -/
def MEM6 := number (fun v : Std.U64 => (v.val : Int)) (leb128.read_uleb128 (padded 9 2#u8 (by decide)) 0#usize)
/-- 2^63 -/
def MEM6.signed := number (fun v : Std.I64 => v.val) (leb128.read_sleb128 (padded 9 1#u8 (by decide)) 0#usize)
/-- -2^62 in nine bytes -/
def SignedFill := number (fun v : Std.I64 => v.val) (leb128.read_sleb128 (padded 8 64#u8 (by decide)) 0#usize)
/-- Three bytes that all announce another one. -/
def MEM6.short : Option (Nat × Nat) :=
  match (leb128.uleb128_2_or_3 (padded 2 128#u8 (by decide)) 0#usize).match with
  | .ok (some (v,n)) => some (v.val,n.val)
  | _ => none

abbrev Items := core.ops.range.Range Std.Usize

def fresh : core.ops.function.Fn Items Unit Items where
  FnMutInst := ⟨⟨fun f _ => ok f⟩,fun f _ => ok (f,f)⟩
  call f _ := ok f

/-- The items are places in a list of keys. -/
def key : core.ops.function.Fn (List Std.Usize) Std.Usize Std.Usize where
  FnMutInst := ⟨⟨fun k i => ok k[i.val]!⟩,fun k i => ok (k[i.val]!,k)⟩
  call k i := ok k[i.val]!

/-- The answers to queries, in order. -/
def answers (keys : List Std.Usize) (count : Std.Usize) (queries : List Std.Usize) : List (Option Nat) :=
  let it := core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize
  let run := do
    let l ← lookup.ForwardLookup.new fresh it core.marker.CopyUsize key ⟨0#usize,count⟩ keys
    queries.foldlM (fun (l,(out : List (Option Nat))) q => do
      let (found,l) ← lookup.ForwardLookup.find fresh it core.marker.CopyUsize key l q
      ok (l,out ++ [found.map fun (x : Std.Usize) => x.val])) (l,[])
  match run.match with
  | .ok (_,out) => out
  | _ => []

/-- The first query of all, for key 0. -/
def LookupFirst := answers [0#usize] 1#usize [0#usize]
/-- A smaller key after a larger one. -/
def LookupBack := answers [3#usize,5#usize] 2#usize [5#usize,3#usize]
/-- A larger key that the cursor passed. -/
def LookupPassed := answers [3#usize,2#usize] 2#usize [2#usize,3#usize]

end BinaryReadCases
