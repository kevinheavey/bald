import LinkReferenceInvocation
import LinkReferenceScriptOptions

namespace LinkReference.Invocation
open CoreLink

private def disk : Files where
  read path := match path with
    | "args" => some "'m\\ain.o' @inner".toUTF8
    | "inner" => some "a\x0bb\x0cc".toUTF8
    | "selector" => some "--flavor ld.bfd".toUTF8
    | _ => none

private def words (exe : String) (args : List String) :=
  ((expand (.driver exe) args : Snapshot _).run disk).toOption

theorem plain : words "bald" ["@args"] = some ["m\\ain.o","a","b","c"] := by decide +kernel
theorem explicit : words "bald" ["--flavor","ld.lld","@args"] = some ["main.o","a\x0bb\x0cc"] := by decide +kernel
theorem nested : words "ld.lld" ["@selector","@args"] = some ["--flavor","ld.bfd","main.o","a\x0bb\x0cc"] := by decide +kernel
theorem override : words "ld.lld" ["-flavor","LD.BFD","@args"] = some ["m\\ain.o","a","b","c"] := by decide +kernel

example : (select (.driver "/bin/x86_64-linux-gnu-LD.BFD.exe") []).toOption = some (⟨.bfd,false⟩,[]) := by decide +kernel
example : (select (.driver "ld.bfd") ["-flavor","GNU"]).toOption = some (⟨.elf,true⟩,[]) := by decide +kernel
example : (select (.driver "ld.lld-22") []).toOption = some (⟨.elf,true⟩,[]) := by decide +kernel
example : (select (.driver "ld.lld-ld.bfd") []).toOption = some (⟨.elf,false⟩,[]) := by decide +kernel
example : (select (.driver "ld") []).toOption = some (⟨.ld,true⟩,[]) := by decide +kernel
example : (select (.driver "bald") ["--flavor"]).toOption = none := by decide +kernel
example : (select (.driver "bald") ["--flavor","link"]).toOption = none := by decide +kernel
example : (select (.driver "bald") ["--flavor=ld.bfd"]).toOption = some (⟨.native,true⟩,["--flavor=ld.bfd"]) := by decide +kernel
example : CoreLink.Command.Style.lld.split "a\\" = ["a\\"] := by decide +kernel

end LinkReference.Invocation

namespace LinkReference.Command.ScriptOptions

-- The ld.bfd fixture in bald-args/tests/arguments/script_command.rs.
private def mixed := ["before.o","-Ta=b.ld","between.o","--script=é=c.ld","-T","third.ld","--script","fourth.ld","after.o"]

example : Trace defaults ((LinkReference.Invocation.words "ld.bfd" mixed).getD [])
    [.file "before.o",.script "a=b.ld",.file "between.o",.script "é=c.ld",.script "third.ld",.script "fourth.ld",.file "after.o"] := by
  rw [show LinkReference.Invocation.words "ld.bfd" mixed = some mixed by decide +kernel]
  simp only [Option.getD_some,mixed]
  refine .next (.file (by decide +kernel)) trivial ?_
  -- The attached operand is cut at the first '=' for long-option lookup.
  -- Check the two option tables independently.
  have noFlag : (nullary "Ta").isSome = false := by decide +kernel
  have noValue : (valued "Ta").isSome = false := by decide +kernel

  have noLongName : longName ("-T" ++ "a=b.ld") = none := by
    have name : (cut (("-T" ++ "a=b.ld").drop 1).toString).1 = "Ta" := by decide +kernel
    simp only [longName, name, noFlag, noValue]
    decide +kernel

  have noAbbreviation : abbreviates ("-T" ++ "a=b.ld") = false := by decide +kernel
  refine .next (.attached (x := "a=b.ld") (by decide) noLongName noAbbreviation) ?_ ?_
  · rfl
  refine .next (.file (by decide +kernel)) trivial ?_
  refine .next (.equals (x := "é=c.ld")) ?_ ?_
  · rfl
  refine .next .short ?_ ?_
  · rfl
  refine .next .long ?_ ?_
  · rfl
  exact .next (.file (by decide +kernel)) trivial .nil

#guard abbreviates "-T=bad"
#guard abbreviates "-Tte"
#guard (longName "-Ttext=400000").isSome
#guard !(parse defaults ["-T=bad"]).isOk
#guard !(parse defaults ["-Tte"]).isOk
#guard (parse defaults ["--script="]).isOk
#guard (parse defaults ["-T","--script"]).isOk

end LinkReference.Command.ScriptOptions
