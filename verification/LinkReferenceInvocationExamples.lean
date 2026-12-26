import LinkReferenceInvocation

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
example : Command.Style.lld.split "a\\" = ["a\\"] := by decide +kernel

end LinkReference.Invocation
