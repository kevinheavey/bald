import LinkReferenceDriver

/-! The linker command. It takes the arguments a compiler driver
passes to GNU ld and never checks images made by other linkers. See
LinkReferenceJob for the stages between the inputs and the output. -/
namespace LinkReference.Command

def run (args : List String) : IO Unit := do
  if args.contains "--version" || args.contains "-v" then
    IO.println "Lean reference linker (compatible with GNU ld)"
    if args.contains "--version" || args.length == 1 then return ()
  let (inv,raw) := Invocation.checker args
  let s ← inv.interpret raw
  let m := s.job.loading.missing
  if m.fatal && !m.quiet && !s.job.forced then
    if let some w := s.warnings.head? then throw (IO.userError w)
  unless m.quiet do warn s.warnings
  let b ← s.job.build s.repair
  replaceImage s.job.output b (s.job.kind != .shared && !s.job.finish.relocatable)

end LinkReference.Command

def main (args : List String) : IO UInt32 := do
  try
    LinkReference.Command.run args
    return 0
  catch e =>
    IO.eprintln s!"link-reference: {e}"
    return 1
