-- Generated from bald-lto-resolution by dyn_lto.py.
import Std

namespace Relr.Dynamic.Lto.Mir

def LDPR_PREEMPTED_IR : Nat := 5
def LDPR_PREEMPTED_REG : Nat := 4
def LDPR_PREVAILING_DEF : Nat := 2
def LDPR_PREVAILING_DEF_IRONLY : Nat := 3
def LDPR_PREVAILING_DEF_IRONLY_EXP : Nat := 9
def LDPR_RESOLVED_DYN : Nat := 8
def LDPR_RESOLVED_EXEC : Nat := 7
def LDPR_RESOLVED_IR : Nat := 6
def LDPR_UNDEF : Nat := 1

def defined (k : Nat) : Bool :=
  (if k == 0 then true else (if k == 1 then true else (if k == 4 then true else false)))

def lost (defn comdat : Bool) : Nat :=
  (if defn then (if comdat then LDPR_PREEMPTED_REG else 0) else 0)

def exclude (lld common owner fallback : Bool) : Bool :=
  (if lld then (if common then owner else fallback) else fallback)

def reference (k : Nat) : Bool :=
  (if k == 2 then true else (if k == 3 then true else false))

def script (refGate : Nat) (lld : Bool) : Nat :=
  (if lld then refGate else 0)

def overrideRef (ref changed absolute : Bool) : Nat :=
  (if ref then (if changed then LDPR_UNDEF else (if absolute then LDPR_UNDEF else 0)) else 0)

def route (k defn ref : Nat) : Nat :=
  (if k == 2 then ref else (if k == 3 then ref else (if k == 0 then defn else (if k == 1 then defn else (if k == 4 then defn else LDPR_UNDEF)))))

def routeRef (present tag absent ir : Nat) : Nat :=
  (if present == 0 then absent else (if present == 1 then (if tag == 0 then LDPR_RESOLVED_EXEC else (if tag == 1 then LDPR_RESOLVED_DYN else (if tag == 2 then ir else 0))) else 0))

def routeDef (present tag absent ir native : Nat) : Nat :=
  (if present == 0 then absent else (if present == 1 then (if tag == 0 then native else (if tag == 1 then LDPR_RESOLVED_DYN else (if tag == 2 then ir else 0))) else 0))

def noRef (changed native dynamic : Bool) : Nat :=
  (if changed then LDPR_RESOLVED_EXEC else (if native then LDPR_RESOLVED_EXEC else (if dynamic then LDPR_RESOLVED_DYN else LDPR_UNDEF)))

def irRef (foreign : Bool) : Nat :=
  (if foreign then LDPR_RESOLVED_EXEC else LDPR_RESOLVED_IR)

def nativeDef (gcc : Bool) : Nat :=
  (if gcc then LDPR_RESOLVED_EXEC else LDPR_PREEMPTED_REG)

def irDef (won lostIR : Nat) (same : Bool) : Nat :=
  (if same then won else lostIR)

def hidden (vis : Nat) : Bool :=
  (if vis == 1 then true else (if vis == 2 then true else false))

def exportable (excluded hidden scripted : Bool) : Bool :=
  (if excluded then false else (if hidden then false else scripted))

def prevail (rest : Nat) (lld preserve nativeRef visible sharedLater native dynamic listed : Bool) : Nat :=
  (if preserve then (if lld then LDPR_PREVAILING_DEF else (if nativeRef then LDPR_PREVAILING_DEF else (if lld then (if native then LDPR_PREVAILING_DEF else (if lld then (if visible then (if dynamic then LDPR_PREVAILING_DEF else (if listed then LDPR_PREVAILING_DEF else rest)) else rest) else rest)) else (if visible then (if sharedLater then LDPR_PREVAILING_DEF else (if native then LDPR_PREVAILING_DEF else (if lld then (if visible then (if dynamic then LDPR_PREVAILING_DEF else (if listed then LDPR_PREVAILING_DEF else rest)) else rest) else rest))) else (if native then LDPR_PREVAILING_DEF else (if lld then (if visible then (if dynamic then LDPR_PREVAILING_DEF else (if listed then LDPR_PREVAILING_DEF else rest)) else rest) else rest)))))) else (if nativeRef then LDPR_PREVAILING_DEF else (if lld then (if native then LDPR_PREVAILING_DEF else (if lld then (if visible then (if dynamic then LDPR_PREVAILING_DEF else (if listed then LDPR_PREVAILING_DEF else rest)) else rest) else rest)) else (if visible then (if sharedLater then LDPR_PREVAILING_DEF else (if native then LDPR_PREVAILING_DEF else (if lld then (if visible then (if dynamic then LDPR_PREVAILING_DEF else (if listed then LDPR_PREVAILING_DEF else rest)) else rest) else rest))) else (if native then LDPR_PREVAILING_DEF else (if lld then (if visible then (if dynamic then LDPR_PREVAILING_DEF else (if listed then LDPR_PREVAILING_DEF else rest)) else rest) else rest))))))

def exports (lld preserve visible rawDynamic exportAll listed : Bool) : Nat :=
  (if lld then (if visible then (if rawDynamic then LDPR_PREVAILING_DEF_IRONLY_EXP else (if exportAll then LDPR_PREVAILING_DEF_IRONLY_EXP else (if lld then LDPR_PREVAILING_DEF_IRONLY else (if listed then LDPR_PREVAILING_DEF_IRONLY_EXP else LDPR_PREVAILING_DEF_IRONLY)))) else LDPR_PREVAILING_DEF_IRONLY) else (if preserve then LDPR_PREVAILING_DEF_IRONLY_EXP else (if visible then (if rawDynamic then LDPR_PREVAILING_DEF_IRONLY_EXP else (if exportAll then LDPR_PREVAILING_DEF_IRONLY_EXP else (if lld then LDPR_PREVAILING_DEF_IRONLY else (if listed then LDPR_PREVAILING_DEF_IRONLY_EXP else LDPR_PREVAILING_DEF_IRONLY)))) else LDPR_PREVAILING_DEF_IRONLY)))

def otherIR (foreign lld common different versioned : Bool) : Nat :=
  (if foreign then LDPR_PREEMPTED_REG else (if lld then LDPR_PREEMPTED_IR else (if common then (if different then (if versioned then LDPR_RESOLVED_IR else LDPR_PREEMPTED_IR) else LDPR_PREEMPTED_IR) else LDPR_PREEMPTED_IR)))

def noDef (probe gcc dynamic : Bool) : Nat :=
  (if probe then (if gcc then (if dynamic then LDPR_PREEMPTED_REG else (if gcc then LDPR_UNDEF else LDPR_PREEMPTED_IR)) else LDPR_PREEMPTED_REG) else (if gcc then LDPR_UNDEF else LDPR_PREEMPTED_IR))

end Relr.Dynamic.Lto.Mir
