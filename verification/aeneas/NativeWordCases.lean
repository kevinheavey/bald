import NativeArgv

/-! Observations on words that are not UTF-8. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativeWordCases

instance : Foreign Unit where
  type0 := List Std.U8
  function0 bytes := ok bytes.len
  function1 text := ok (Slice.len (text : Slice Std.U8),0#usize)
  function2 bytes := ok (.Ok bytes.val)

def slice (bs : List Std.U8) : Slice Std.U8 := .from (bs.take 32) (by have := List.length_take_le 32 bs; scalar_tac)

/-- The class of a word if the driver knows every option: a directory, a bad value or unknown. -/
def class_ (bs : List Std.U8) : Option Nat :=
  match (classify_option (T0 := Unit) ⟨fun _ _ => ok true⟩ (slice bs) false ()).match with
  | .ok (.LibraryDirectory _) => some 0
  | .ok .UnsupportedValue => some 1
  | .ok .Unknown => some 2
  | _ => none

def X144 := class_ [45#u8,45#u8,255#u8]
def JoinedLibrary := class_ [45#u8,76#u8,255#u8]

end NativeWordCases
