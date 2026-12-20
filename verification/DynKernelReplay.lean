import DynKernel
open Relr Relr.Dynamic.Kernel

private def encode : Event → List Nat
  | .file p n o => [1,p,n,o]
  | .unmap p n => [2,p,n]
  | .clear p n => [3,p,n]
  | .anon p n x => [4,p,n,x]

private def check (xs : List Nat) : Except String Unit := do
  let o::v::f::m::a::t::r::limit::b::z::w::x::trace := xs | throw "truncated input"
  let s := Mapping.Segment.mk 1 o v f m
  let e : Env := ⟨r,limit,b,z == 1,w == 1,x == 1⟩
  let (rc,es) := elf_load e s a t
  if trace != es.flatMap encode ++ [rc] then throw s!"Linux {trace}, Lean {repr es} result {rc}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  for _ in [:1344] do
    let some xs := ((← stdin.getLine).trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad kernel observation")
    IO.ofExcept (check xs)
  if (← stdin.getLine) != "" then throw (IO.userError "trailing kernel observation")
  IO.println "Matched Linux elf_map, padzero and elf_load in 1344 success and failure traces"
