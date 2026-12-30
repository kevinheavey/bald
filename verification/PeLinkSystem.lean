import PeLinkGather
import PeLinkAudit
import PeLinkLibrary

/-! A whole link, from the arguments of the command to the contents of the
image and of an import library. The command runs this in IO, and `PeLinkSystemProofs` speaks about the
same code on a fixed set of files. -/
namespace PeLink.Link
open CoreLink

/-- The import library, if there is to be one, with its path. -/
def implib (j : Job) : Result (List (String × ByteArray)) :=
  match j.library? with
  | none => .ok []
  | some path => do
    let b ← label path (Library.write j.target j.name path (j.records j.name path))
    return [(path,b)]

/-- The job, and the files that a command writes with their paths. The image is the first.
`searches` are directories to search after those of the arguments, `bfd` goes through libraries in GNU ld's way, and `visual` stands for Microsoft's linker. -/
def link [Disk m] (style : Style) (searches : List String) (args : List String) (bfd visual : Bool := false) :
    m (Job × List (String × ByteArray)) := do
  let args ← Command.expand (if style == .gnu then .gnu else .windows) 16 args
  let j ← Disk.lift (parse style args bfd visual)
  let g ← gather { j with searches := j.searches ++ searches.toArray }
  let p ← Disk.lift (prepare g.job g.resolved)
  let p ← Disk.lift (extend 64 (sendIdle p))
  let x ← Disk.lift (arrange g.entry p)
  let ⟨(b,_),_⟩ ← Disk.lift x.emit
  return (p.job,(p.job.output,b) :: (← Disk.lift (implib p.job)))

end PeLink.Link
