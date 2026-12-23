import RelinkArgs

/-! Observations in which only `t` is a temporary file, and `u` a temporary one that cannot be read. -/
open Aeneas Aeneas.Std Result bald_relink_args
namespace NatvisCases

def shown (s : Std.Str) : String := String.ofList ((Slice.val s).map fun b => Char.ofNat b.val)

instance : Foreign Unit where
  type0 := String
  function0 a b := ok (a == b)
  function1 path := ok (if shown path = "t" ∨ shown path = "u" then some "s" else none)
  function2 path := ok (if shown path = "u" then none else some (alloc.vec.Vec.new Std.U8))
  function3 _ _ _ := ok "#"
  function4 path := ok (shown path)

/-- The key of one option, and whether `path` then goes without a note. -/
def note (arg : Std.Str) (path : String) : Option (Option String × Bool) :=
  let run : Result (Option String × Bool) := do
    let (key,hashed) ← normalize_natvis arg false (alloc.vec.Vec.new _)
    let left ← was_hashed (alloc.vec.Vec.deref hashed) path
    ok (key,left)
  match run.match with
  | .ok v => some v
  | _ => none

def HashedNote := note (toStr "/NATVIS:t") "t"
def X124 := note (toStr "/NATVIS:u") "u"
def OtherOption := note (toStr "/pdbalt:t") "t"

end NatvisCases
