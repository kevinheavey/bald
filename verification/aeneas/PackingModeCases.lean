import ArgsElfFormats

/-! Two modes in a row, with and without glibc's switch. -/
open Aeneas Aeneas.Std Result bald_args_elf_formats relocation_packing
namespace PackingModeCases

/-- RELR, Android and glibc after two modes, or the length of the mode that is wrong. -/
def after (a b : Str) (lld glibc : Bool) : Option (Option (Bool × Bool × Bool) × Nat) :=
  let run := do
    let (_,p) ← PackingFormat.set .None a lld
    let (_,p) ← p.set b lld
    let r ← p.resolve glibc
    match r with
    | .Ok r => do
      let relr ← r.relr
      let android ← r.android
      let glibc ← r.glibc
      ok (some (relr,android,glibc),0)
    | .Err mode => ok (none,(Slice.val mode).length)
  match run.match with
  | .ok r => some r
  | _ => none

def PackLast := after (toStr "bad") (toStr "unknown") true false
def PackGlibc := after (toStr "android") (toStr "bad") true true
def PackBoth := after (toStr "none") (toStr "android+relr") true false
def PackStrict := after (toStr "relr") (toStr "bad") false false

end PackingModeCases
