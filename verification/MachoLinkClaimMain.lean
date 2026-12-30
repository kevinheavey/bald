import MachoLinkClaim

/-! Check a finished image against what the claim about whole links asks of it:

    MachoLinkClaimMain a.out -arch arm64 -platform_version macos 13.0 13.0 main.o -lSystem

With `--lld` before the image, what libraries pass on is searched in the order of LLD and the Lean linker, and not in that of
Apple's linkers and Bald. -/
namespace MachoLink.Meaning
open CoreLink

/-- Every way to select files, beginning with that of the Lean linker. -/
def ways (passedLast : Bool) : List Rules :=
  [false,true].flatMap fun overrides => [false,true].flatMap fun byPlace => [false,true].flatMap fun aliasFirst => [false,true].map fun aliasStrong =>
    { lax := true, overrides, byPlace, aliasFirst, aliasStrong, passedLast }

def report (passedLast : Bool) (path : String) (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let attempt (rules : Rules) : IO (Result Unit) := do
    let j ← readJob rules args
    return do
      let l ← Link.make j
      let _ ← l.audit (fun x => .ok (l.find x)) b
  match ← attempt { lax := true, passedLast } with
  | .ok () => pure ()
  | .error e =>
    for rules in (ways passedLast).drop 1 do
      if (← attempt rules).toBool then IO.println "right"; return
    throw (IO.userError e)
  IO.println "right"

end MachoLink.Meaning

def main : List String → IO UInt32
  | "--lld" :: out :: args => check false out args
  | out :: args => check true out args
  | [] => do IO.eprintln "usage: MachoLinkClaimMain [--lld] IMAGE LINKER-ARGUMENTS..."; return 2
where
  check (passedLast : Bool) (out : String) (args : List String) : IO UInt32 := do
    try MachoLink.Meaning.report passedLast out args; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
