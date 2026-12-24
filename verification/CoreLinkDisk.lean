import CoreLink

/-! File access for the read stage. The command runs in IO. A Snapshot
runs the same code on a fixed set of files, which makes a whole link a
function that theorems can mention. -/
namespace CoreLink

class Disk (m : Type → Type) extends Monad m where
  present : String → m Bool
  read : String → m ByteArray
  /-- One name for each file, so that an INCLUDE cycle is noticed. A missing one keeps its name. -/
  canonical : String → m String
  fail : String → m α

namespace Disk

def lift [Disk m] : Result α → m α
  | .ok x => pure x
  | .error e => fail e

def text [Disk m] (path : String) : m String := do
  let some s := String.fromUTF8? (← read path) | fail s!"{path} is not UTF-8 text"
  return s

instance : Disk IO where
  present path := return (← System.FilePath.pathExists path) && !(← System.FilePath.isDir path)
  read path := IO.FS.readBinFile path
  canonical path := try toString <$> IO.FS.realPath path catch _ => return path
  fail e := throw (IO.userError e)

end Disk

/-- The files one link can see, named as the link names them. -/
structure Files where
  read : String → Option ByteArray
  canonical : String → String := id
  /-- Whether it is known if there is such a file. A record of a link knows only
  the names that the link looked up. -/
  known : String → Bool := fun _ => true

/-- `b` says the same as `a` about every name that `a` knows. -/
def Files.Within (a b : Files) : Prop :=
  ∀ path, a.known path = true → b.known path = true ∧ b.read path = a.read path ∧ b.canonical path = a.canonical path

/-- What an error starts with if the answer to a lookup is not known. -/
def Files.unknown := "unrecorded lookup: "

/-- A computation on a fixed set of files. It fails if it needs a file of which
nothing is known, so what it returns cannot depend on such files. -/
structure Snapshot (α : Type) where
  run : Files → Result α
  steady : ∀ {a b : Files}, a.Within b → ∀ {v}, run a = .ok v → run b = .ok v

namespace Snapshot

private def lookup (path : String) (f : Files → Result α)
    (same : ∀ {a b : Files}, b.read path = a.read path → b.canonical path = a.canonical path → f b = f a) :
    Snapshot α where
  run files := if files.known path then f files else .error (Files.unknown ++ path)
  steady {a b} within v ok := by
    split at ok
    · rename_i known
      obtain ⟨there,read,name⟩ := within path known
      rw [ite_eq_left there,same read name,ok]
    · cases ok

instance : Monad Snapshot where
  pure x := ⟨fun _ => .ok x,fun _ _ ok => ok⟩
  bind x f := {
    run := fun files => x.run files >>= fun v => (f v).run files
    steady := fun within _ ok => by
      obtain ⟨v,first,rest⟩ := bind_ok.mp ok
      exact bind_ok.mpr ⟨v,x.steady within first,(f v).steady within rest⟩}

instance : Disk Snapshot where
  present path := lookup path (fun files => .ok (files.read path).isSome) fun read _ => by rw [read]
  read path := lookup path (fun files => match files.read path with
      | some b => .ok b
      | none => .error s!"cannot read {path}") fun read _ => by rw [read]
  canonical path := lookup path (fun files => .ok (files.canonical path)) fun _ name => by rw [name]
  fail e := ⟨fun _ => .error e,fun _ _ ok => by cases ok⟩

end Snapshot
end CoreLink
