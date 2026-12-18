-- Normal-return specification checked against the Aeneas control projection.
namespace LinkRollback

inductive Event where
  | aside | directory | err | exchange | exists | failed
  | install | installed | link | linked | moved | saved
  | stat | statError | swapped | undo | unlink | vacant
  | vanished
  deriving DecidableEq, Repr

abbrev Trace := List Event

namespace Mir

def swap : List Trace :=
  [[.stat, .exists, .directory, .failed],
   [.stat, .exists, .exchange, .err, .aside, .err, .failed],
   [.stat, .exists, .exchange, .err, .aside, .err, .vanished, .install, .err, .failed],
   [.stat, .exists, .exchange, .err, .aside, .err, .vanished, .install, .installed, .vacant],
   [.stat, .exists, .exchange, .err, .aside, .moved, .install, .err, .undo, .failed],
   [.stat, .exists, .exchange, .err, .aside, .moved, .install, .installed, .saved],
   [.stat, .exists, .exchange, .err, .failed],
   [.stat, .exists, .exchange, .err, .vanished, .install, .err, .failed],
   [.stat, .exists, .exchange, .err, .vanished, .install, .installed, .vacant],
   [.stat, .exists, .exchange, .swapped, .saved],
   [.stat, .statError, .failed],
   [.stat, .statError, .install, .err, .failed],
   [.stat, .statError, .install, .installed, .vacant]]

def restore : List Trace :=
  [[.link, .err, .failed],
   [.link, .linked, .unlink]]

end Mir
end LinkRollback
