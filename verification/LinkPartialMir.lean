-- Normal-return specification checked against the Aeneas control projection.
namespace LinkPartial.Mir

inductive Event where
  | empty | done | remaining | syscall | progress | slice | advance | again
  | noProgress | zero | failure | interrupted | error
  deriving DecidableEq, Repr

def paths : List (List Event) :=
  [[.empty, .done],
   [.remaining, .syscall, .error, .failure],
   [.remaining, .syscall, .interrupted, .again],
   [.remaining, .syscall, .noProgress, .zero, .failure],
   [.remaining, .syscall, .progress, .slice, .advance, .again]]

def ordinary (sameFile sameChange sizeTime : Bool) : Bool :=
  match sameFile, sameChange with
  | false, false => false
  | false, true => false
  | true, false => false
  | true, true => sizeTime

end LinkPartial.Mir
