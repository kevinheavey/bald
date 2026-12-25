import ShortVerdict
import ShortCheck

/-! `ShortVerdictMain PROGRAM[,PROGRAM]... WORD...` says for each program whether it is correct for the words of a linker's command. The search for
a layout can fail, so `unknown` says nothing about the program. If the answer is `correct`, `Short.Verdict.verdict_sound` proves it. -/
open Short

def main : List String → IO UInt32
  | paths :: words => do
    let files ← Check.gather words
    let mut bad := 0
    for path in paths.splitOn "," do
      match Verdict.verdict (files[·]?) words (← IO.FS.readBinFile path) with
      | .ok [] => IO.println s!"correct {path}"
      | .ok failed => IO.println s!"wrong {path}: {", ".intercalate failed}"; bad := 1
      | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; bad := 1
    return bad
  | _ => do IO.eprintln "usage: ShortVerdictMain PROGRAM[,PROGRAM]... WORD..."; return 2
