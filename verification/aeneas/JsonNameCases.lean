import Timing

/-! Escape one character for a JSON string. -/
open Aeneas Aeneas.Std Result bald_timing
namespace JsonNameCases

/-- A writer that keeps the bytes. -/
def writer : core.fmt.Write (List Nat) where
  write_str w s := ok (.Ok (),w ++ (Slice.val s).map (·.val))
  write_char w c := ok (.Ok (),w ++ [c.toNat])

def chars : core.iter.traits.collect.IntoIterator (List Char) Char (List Char) where
  iteratorInst := { next := fun cs => ok (cs.head?,cs.tail) }
  into_iter cs := ok cs

def escape (c : Char) : Option String :=
  match (json_escape chars writer [c] []).match with
  | .ok (.Ok _,w) => some (String.ofList (w.map Char.ofNat))
  | _ => none

def OPT5 := escape (Char.ofNat 31)
def OPT5.quote := escape '"'
def OPT5.control := escape (Char.ofNat 31)

end JsonNameCases
