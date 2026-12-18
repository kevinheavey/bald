-- Placement contract checked against production code in verification/aeneas.
import Std
namespace Relr.Dynamic.Place.Mir

def tbss (tls nobits : Bool) := (if tls then nobits else false)
def gap (nmagic wrote writable live aligned : Bool) (page : Nat) : Nat :=
  (if nmagic then (if wrote then 0 else (if writable then (if live then (if aligned then 0 else page) else 0) else 0)) else 0)
def firstData (tbss nmagic wrote writable live : Bool) :=
  (if tbss then false else (if nmagic then (if wrote then false else (if writable then (if live then true else false) else false)) else false))
def nextRun (relro live prev : Bool) := (if relro then (if live then true else prev) else false)
def exitRun (prev run : Bool) := (if prev then (if run then false else true) else false)
def contiguous (same prev inside : Bool) := (if same then true else (if prev then inside else false))
def extend (run empty contiguous : Bool) := (if run then (if empty then true else (if contiguous then true else false)) else false)
def restore (removed : Bool) := (if removed then true else false)
def file (cursor pad base delta : Nat) := max (cursor + pad) (base + delta)

def skew (low target page : Nat) :=
  let candidate := (low - low % page) + target % page
  (if candidate ≥ low then candidate else candidate + page)

def up (x page : Nat) := skew x 0 page

def segment (v f page : Nat) (pad : Bool) :=
  let m := (if v % page == 0 then v else v + page)
  (if pad then (up v page, up f page) else (m, skew f m page))

def inPlace (sync : Bool) (cursor v page : Nat) : Bool :=
  (if sync then (if cursor ≤ v then (if v < cursor + page * 2 then true else false) else false) else false)

def adjusted (lma cursor : Nat) := max lma cursor
def advance (lma size cursor : Nat) (tbss : Bool) := (if tbss then cursor else lma + size)

end Relr.Dynamic.Place.Mir
