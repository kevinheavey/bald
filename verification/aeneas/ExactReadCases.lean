import InputCacheIo

/-! Read three bytes with short reads, interruptions, early ends and errors. -/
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

end ExactReadCases
