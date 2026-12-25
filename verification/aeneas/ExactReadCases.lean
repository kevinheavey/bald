import InputCacheIo

/-! Read or write three bytes with short calls, interruptions, early ends and errors. -/
open Aeneas Aeneas.Std Result bald_input_cache_io
namespace ExactReadCases

/-- What each call gives: bytes, or the number of an error. -/
abbrev Script := List (List Std.U8 ⊕ Std.U16)

def next (s : Script) (data : alloc.vec.Vec Std.U8) :
    Result ((core.result.Result Std.Usize rustix.backend.io.errno.Errno × alloc.vec.Vec Std.U8) × Script) :=
  match s with
  | [] => ok ((.Ok 0#usize,data),[])
  | .inr e :: s => ok ((.Err e,data),s)
  | .inl bs :: s => do
    let data ← bs.foldlM (fun v b => alloc.vec.Vec.push v b) data
    ok ((.Ok (Slice.len (.from (bs.take 8) (by have := List.length_take_le 8 bs; scalar_tac))),data),s)

def read (s : Script) : Option (Option (List Nat)) :=
  match (read_candidate.read_with (T0 := Script) ⟨⟨fun s v => do let r ← next s v; ok r.1⟩,next⟩ 3#usize s).match with
  | .ok r => some (r.map (·.val.map (·.val)))
  | _ => none

def INIT9 := read [.inl [7#u8],.inl [],.inl [8#u8,9#u8]]
def INIT9.retry := read [.inl [7#u8],.inr 4#u16,.inl [8#u8,9#u8]]
def INIT9.error := read [.inl [7#u8],.inr 5#u16,.inl [8#u8,9#u8]]
def INIT9.long := read [.inl [7#u8],.inl [8#u8,9#u8,10#u8]]

/-- Writes that store so many bytes each; none is an interruption. The one after them fails with what it was asked for. -/
def write (s : List (Option Std.Usize)) : Option (Bool ⊕ List Nat × Nat) :=
  let next (s : List (Option Std.Usize)) (x : Slice Std.U8 × Std.U64) :
      Result (core.result.Result (Option Std.Usize) (List Nat × Nat) × List (Option Std.Usize)) :=
    match s with
    | [] => ok (.Err (x.1.val.map (·.val),x.2.val),[])
    | n :: s => ok (.Ok n,s)
  match (write_whole.write_with (T1 := List (Option Std.Usize)) ⟨⟨fun s x => do let r ← next s x; ok r.1⟩,next⟩
      (.from [7#u8,8#u8,9#u8] (by scalar_tac)) 20#u64 s).match with
  | .ok (.Ok whole) => some (.inl whole)
  | .ok (.Err asked) => some (.inr asked)
  | _ => none

def WriteRest := write [some 2#usize]
def WritePlace := write [some 2#usize]
def WriteEmpty := write [some 0#usize]
def WriteSignal := write [some 2#usize,none,some 1#usize]

end ExactReadCases
