import Spelling

/-! Include both possible dispositions of a long option with an
inline argument, as well as joined entry names containing "=". -/
open Aeneas Aeneas.Std Result spelling
namespace Wasm.SpellCases

def test (arg key value : Str) :=
  match (with_value arg key value).match with
  | .ok x => some x
  | _ => none

def LongOnly := test (toStr "--emit-relocs=x") (toStr "--emit-relocs") (toStr "x")
def OneDash := test (toStr "-end-lib=a=bλ") (toStr "--end-lib") (toStr "a=bλ")
def FullSuffix := test (toStr "-error-unresolved-symbols=") (toStr "--error-unresolved-symbols") (toStr "")
def Ordinary := test (toStr "--export=λ") (toStr "--export") (toStr "λ")

end Wasm.SpellCases
