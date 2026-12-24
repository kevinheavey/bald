-- Contract shared with the Aeneas projection of resolve_one.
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
  if k == 0 then true else if k == 1 then true else if k == 4 then true else false

def lost (defn comdat : Bool) : Nat :=
  if defn then (if comdat then LDPR_PREEMPTED_REG else 0) else 0

def exclude (lld common owner fallback : Bool) : Bool :=
  if lld then (if common then owner else fallback) else fallback

def reference (k : Nat) : Bool :=
  if k == 2 then true else if k == 3 then true else false

def script (refGate : Nat) (lld : Bool) : Nat :=
  if lld then refGate else 0

def overrideRef (ref changed absolute : Bool) : Nat :=
  if ref then
    if changed then LDPR_UNDEF else if absolute then LDPR_UNDEF else 0
  else 0

def route (k defn ref : Nat) : Nat :=
  if k == 2 then ref else if k == 3 then ref else
  if k == 0 then defn else if k == 1 then defn else if k == 4 then defn else LDPR_UNDEF

def winner (present tag absent ir native : Nat) : Nat :=
  if present == 0 then absent
  else if present == 1 then
    if tag == 0 then native else if tag == 1 then LDPR_RESOLVED_DYN else if tag == 2 then ir else 0
  else 0

def routeRef (present tag absent ir : Nat) : Nat :=
  winner present tag absent ir LDPR_RESOLVED_EXEC

def routeDef (present tag absent ir native : Nat) : Nat :=
  winner present tag absent ir native

/-- A weak `__real_` reference stays undefined if nothing defines the name. -/
def noRef (strong changed native dynamic : Bool) : Nat :=
  let rest := if native then LDPR_RESOLVED_EXEC else if dynamic then LDPR_RESOLVED_DYN else LDPR_UNDEF
  if strong then (if changed then LDPR_RESOLVED_EXEC else rest) else rest

def irRef (foreign : Bool) : Nat :=
  if foreign then LDPR_RESOLVED_EXEC else LDPR_RESOLVED_IR

def nativeDef (gcc : Bool) : Nat :=
  if gcc then LDPR_RESOLVED_EXEC else LDPR_PREEMPTED_REG

def irDef (won lostIR : Nat) (same : Bool) : Nat :=
  if same then won else lostIR

def hidden (vis : Nat) : Bool :=
  if vis == 1 then true else if vis == 2 then true else false

def exportable (excluded hidden scripted : Bool) : Bool :=
  if excluded then false else if hidden then false else scripted

def prevail (rest : Nat) (lld preserve nativeRef visible sharedLater native dynamic listed : Bool) : Nat :=
  let explicit := if lld then
      if visible then
        if dynamic then LDPR_PREVAILING_DEF else if listed then LDPR_PREVAILING_DEF else rest
      else rest
    else rest
  let regular := if native then LDPR_PREVAILING_DEF else explicit
  let shared := if lld then regular else
    if visible then (if sharedLater then LDPR_PREVAILING_DEF else regular) else regular
  let refs := if nativeRef then LDPR_PREVAILING_DEF else shared
  if preserve then (if lld then LDPR_PREVAILING_DEF else refs) else refs

def exports (lld preserve visible rawDynamic exportAll listed : Bool) : Nat :=
  let yes := LDPR_PREVAILING_DEF_IRONLY_EXP
  let no := LDPR_PREVAILING_DEF_IRONLY
  let byList := if lld then no else if listed then yes else no
  let byName := if visible then (if rawDynamic then yes else if exportAll then yes else byList) else no
  if lld then byName else if preserve then yes else byName

def otherIR (foreign lld common different versioned : Bool) : Nat :=
  let lost := LDPR_PREEMPTED_IR
  if foreign then LDPR_PREEMPTED_REG else if lld then lost else
  if common then
    if different then (if versioned then LDPR_RESOLVED_IR else lost) else lost
  else lost

def noDef (probe gcc dynamic : Bool) : Nat :=
  let rest := if gcc then LDPR_UNDEF else LDPR_PREEMPTED_IR
  if probe then
    if gcc then (if dynamic then LDPR_PREEMPTED_REG else rest) else LDPR_PREEMPTED_REG
  else rest

end Relr.Dynamic.Lto.Mir
