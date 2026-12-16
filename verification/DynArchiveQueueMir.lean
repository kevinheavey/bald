-- Generated from the production archive queue and worker MIR.
import DynArchive

namespace Relr.Dynamic.Archive.Queue.Mir

def merge (hidden upgrade lld : Bool) (regular merged : Nat) := (if hidden then regular else (if upgrade then (if lld then regular else merged) else merged))
def settled (blocked shadow late expr hasDef : Bool) := (if blocked then true else (if shadow then true else (if late then hasDef else (if expr then hasDef else false))))
def keeps (hidden upgrade : Bool) (regular state : Nat) := (if hidden then regular == 0 else (if upgrade then state != 3 else state == 0))
def seed (held expr kept hidden isCommon reopen shadow dso lld conditional : Bool) :=
  (if held then (if expr then (if kept then (if shadow then false else (if dso then (if expr then true else (if lld then true else !conditional)) else true)) else (if hidden then (if isCommon then (if reopen then (if shadow then false else (if dso then (if expr then true else (if lld then true else !conditional)) else true)) else false) else false) else false)) else false) else (if kept then (if shadow then false else (if dso then (if expr then true else (if lld then true else !conditional)) else true)) else (if hidden then (if isCommon then (if reopen then (if shadow then false else (if dso then (if expr then true else (if lld then true else !conditional)) else true)) else false) else false) else false)))
def prior (before lld shared : Bool) := (if before then true else (if lld then false else shared))
def scan (upgrade multi first : Bool) := (if upgrade then false else (if multi then !first else false))
def admits (upgrade multi same wasLld scan : Bool) := (if upgrade then true else (if multi then (if same then true else (if wasLld then !scan else false)) else true))
def tentative (settled live : Bool) := (if settled then false else !live)
def claim (taken allowed : Bool) := (if taken then false else (if allowed then true else false))
def retain (definer position : Nat) := decide (definer > position)
def publish (a b : Nat) := max a b

end Relr.Dynamic.Archive.Queue.Mir
