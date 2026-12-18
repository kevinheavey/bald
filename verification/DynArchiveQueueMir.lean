import Std

namespace Relr.Dynamic.Archive.Queue.Mir

def merge (hidden upgrade lld : Bool) (regular merged : Nat) :=
  if hidden || (upgrade && lld) then regular else merged

def settled (blocked shadow late expr hasDef : Bool) :=
  blocked || shadow || ((late || expr) && hasDef)

def keeps (hidden upgrade : Bool) (regular state : Nat) :=
  if hidden then regular == 0 else if upgrade then state != 3 else state == 0

def seed (held expr kept hidden isCommon reopen shadow dso lld conditional : Bool) :=
  (!held || expr) && (kept || (hidden && isCommon && reopen)) &&
    !shadow && (!dso || expr || lld || !conditional)

def prior (before lld shared : Bool) := before || (!lld && shared)
def scan (upgrade multi first : Bool) := !upgrade && multi && !first
def admits (upgrade multi same wasLld scan : Bool) := upgrade || !multi || same || (wasLld && !scan)
def tentative (settled live : Bool) := !settled && !live
def claim (taken allowed : Bool) := !taken && allowed
def retain (definer position : Nat) := decide (definer > position)
def publish (a b : Nat) := max a b

end Relr.Dynamic.Archive.Queue.Mir
