/-! File access for the read stage. The command runs in IO. A Snapshot
runs the same code on a fixed set of files, which makes a whole link a
function that theorems can mention. -/
namespace LinkReference

class Disk (m : Type → Type) extends Monad m where
  present : String → m Bool
  read : String → m ByteArray
  /-- One name for each file, so that an INCLUDE cycle is noticed. -/
  canonical : String → m String
  fail : String → m α

namespace Disk

def lift [Disk m] : Except String α → m α
  | .ok x => pure x
  | .error e => fail e

def text [Disk m] (path : String) : m String := do
  let some s := String.fromUTF8? (← read path) | fail s!"{path} is not UTF-8 text"
  return s

instance : Disk IO where
  present path := return (← System.FilePath.pathExists path) && !(← System.FilePath.isDir path)
  read path := IO.FS.readBinFile path
  canonical path := toString <$> IO.FS.realPath path
  fail e := throw (IO.userError e)

end Disk

/-- The files one link can see, named as the link names them. -/
structure Files where
  read : String → Option ByteArray
  canonical : String → String := id

abbrev Snapshot := ReaderT Files (Except String)

instance : Disk Snapshot where
  present path := return ((← MonadReaderOf.read : Files).read path).isSome
  read path := do
    let some b := (← MonadReaderOf.read : Files).read path | throw s!"cannot read {path}"
    return b
  canonical path := return (← MonadReaderOf.read : Files).canonical path
  fail e := throw e

end LinkReference
