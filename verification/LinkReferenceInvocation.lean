import CoreLinkCommand

/-! The ELF driver on Unix, before the linker reads options. The first two raw words may replace the
program name. The remaining words can contain response files. See bald-response::take_flavor and
expand_cli, bald-args-spelling::program, ProgramDriver::for_program and ParserDriver::lld_semantics.
Ordinary ELF commands here have no environment defaults, isolated handoff or Windows quoting. -/
namespace LinkReference
open CoreLink

/-- The original claim takes the arguments already handed to GNU mode. A driver invocation instead
takes argv[0] here and the rest of argv, including any selector, as the linker's arguments. -/
inductive Invocation where
  | gnu
  | driver (program : String)
  deriving Inhabited

namespace Invocation

inductive Grammar where
  | native | ld | bfd | elf
  deriving DecidableEq, Repr

structure Profile where
  grammar : Grammar
  lld : Bool
  deriving DecidableEq, Repr

/-- Plain bald follows LLD for archives but binutils for response files. -/
def Profile.style (p : Profile) : Command.Style := if p.grammar == .elf then .lld else .gnu

private def baseName (program : String) : String :=
  let rev := program.toList.reverse.takeWhile (· != '/')
  String.ofList (if (rev.take 4).map Char.toLower == "exe.".toList then rev.drop 4 else rev).reverse

private def named (program : String) : Result Profile := do
  let name := baseName program
  let lower := String.ofList (name.toList.map Char.toLower)
  let ends := fun (s : String) => s.toList.isSuffixOf lower.toList
  let bfd := lower == "ld.bfd" || ends "-ld.bfd"
  for chars in lower.toList.splitOn '-' do
    let part := String.ofList chars
    if ["link","ld64","ld64.lld","darwin","wasm"].contains part then throw "not an ELF driver"
    if part == "ld.lld" || (part == "gnu" && "lld-".toList.isPrefixOf name.toList) then return ⟨.elf,!bfd⟩
  if bfd then return ⟨.bfd,false⟩
  if lower == "ld" || lower == "ld.gold" || ends "-ld" || ends "ld.bfd" then return ⟨.ld,true⟩
  if ["bald-macho","bald-pe","bald-wasm","bald-wasm-lto"].contains name then throw "not an ELF driver"
  return ⟨.native,true⟩

/-- Only the leading, separate selector is consumed. In particular, lld's name for its ELF
driver is 'gnu'. Nothing inside an @file can select a driver. -/
def select : Invocation → List String → Result (Profile × List String)
  | .gnu,args => .ok (⟨.bfd,false⟩,args)
  | .driver program,args => do
    if let flag::tail := args then
      if flag == "--flavor" || flag == "-flavor" then
        let some name := tail.head? | throw s!"{flag} requires a linker name"
        let exe := baseName program
        let value := String.ofList (name.toList.map Char.toLower)
        if ["bald-macho","bald-pe","bald-wasm","bald-wasm-lto"].contains exe then throw "not an ELF driver"
        if value == "ld.bfd" then return (⟨.bfd,false⟩,tail.tail)
        if ["gnu","ld","ld.lld"].contains value then return (⟨.elf,true⟩,tail.tail)
        throw s!"unknown ELF flavor {name}"
    return (← named program,args)

def expand [Disk m] (inv : Invocation) (args : List String) : m (List String) := do
  let (p,rest) ← Disk.lift (inv.select args)
  Command.expand p.style 16 rest

end Invocation
end LinkReference
