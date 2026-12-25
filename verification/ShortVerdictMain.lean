import ShortVerdict
import ShortCheck

/-! `ShortVerdictMain PROGRAM[,PROGRAM]... LINKER WORD...` says for each program whether it is correct for the words of a linker's command, which start with its name, such as `ld.bfd`. The search for
a layout can fail, so `no answer` says nothing about the program. If the answer is `correct`, `Short.Verdict.verdict_sound` proves it. The exit
status is 0 if all programs are correct, 1 if one is wrong, and otherwise 2. -/
open Short

def main : List String → IO UInt32
  | paths :: words => try
    let files ← Check.gather (words.drop 1)
    let mut status := 0
    for path in paths.splitOn "," do
      match Verdict.verdict (files[·]?) words (← IO.FS.readBinFile path) with
      | .ok [] => IO.println s!"correct {path}"
      | .ok found =>
        let wrong := found.filter (!·.startsWith "unusual ")
        if wrong.isEmpty then IO.println s!"no answer {path}: {", ".intercalate found}"; if status == 0 then status := 2
        else IO.println s!"wrong {path}: {", ".intercalate wrong}"; status := 1
      | .error e => IO.println s!"no answer {path}: {e.replace "\n" " "}"; if status == 0 then status := 2
    return status
    catch e => IO.println s!"no answer: {e}"; return 2
  | _ => do IO.eprintln "usage: ShortVerdictMain PROGRAM[,PROGRAM]... LINKER WORD..."; return 2
