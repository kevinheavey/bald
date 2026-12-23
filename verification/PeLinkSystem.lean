import PeLinkGather
import PeLinkAudit

/-! A whole link, from the arguments of the command to the contents of the
file. The command runs this in IO, and `PeLinkSystemProofs` speaks about the
same code on a fixed set of files. -/
namespace PeLink.Link
open CoreLink

/-- Where the output goes. -/
def output (j : Job) : String := j.out.getD <| match j.style, (j.inputs[0]? : Option Operand) with
  | .microsoft, some (Operand.file path _) => ((System.FilePath.mk path).withExtension "exe").toString
  | _, _ => "a.exe"

/-- The job and the contents of its output. `searches` are directories to search after those of the arguments. -/
def link [Disk m] (style : Style) (searches : List String) (args : List String) :
    m (Job × ByteArray) := do
  let args ← Command.expand (if style == .gnu then .gnu else .windows) 16 args
  let j ← Disk.lift (parse style args)
  let g ← gather { j with searches := j.searches ++ searches.toArray }
  let p ← Disk.lift (prepare g.job g.resolved)
  let p ← Disk.lift (extend 64 p)
  let x ← Disk.lift (arrange g.entry p)
  let ⟨(b,_),_⟩ ← Disk.lift x.emit
  return (j,b)

end PeLink.Link
