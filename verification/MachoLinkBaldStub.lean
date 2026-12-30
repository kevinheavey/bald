import MachoLinkReadTbd

/-! What Bald's reader of ordinary text stubs does, line by line, and what the Lean linker makes of the same lines. Texts are names here. -/
namespace MachoLink.Bald
open CoreLink Read Yaml

/-! Targets such as `arm64-macos` -/

/-- What an architecture's names can stand in for. -/
def familyOf (cpu : String) : String := if cpu == "arm64e" || cpu == "arm64e.x1" then "arm64" else if cpu == "x86_64h" then "x86_64" else cpu

def exemptName (s : String) : Bool := anyPlatform.contains s

def archOf (w : String) : String := String.ofList (w.toList.takeWhile (· != '-'))
def platformOf (w : String) : String := String.ofList (w.toList.drop ((w.toList.takeWhile (· != '-')).length+1))
def hasCpu (cpu w : String) : Bool := familyOf (archOf w) == familyOf cpu
def isExact (cpu platform : String) (implicit : Bool) (w : String) : Bool :=
  hasCpu cpu w && (platform == "" || !w.toList.contains '-' || platformOf w == platform || implicit && platformOf w == "macos" && platform == "maccatalyst")

/-- Whether a stub for the platform `v` serves a link for `platform`. -/
def isPlatform (cpu platform : String) (implicit : Bool) (v : String) : Bool :=
  let intel := ["i386","x86_64","x86_64h"].contains cpu
  let mac := ["macos","macosx","zippered"].contains v
  if platform == "" then true
  else if platform == "macos" then mac
  else if platform == "maccatalyst" then ["maccatalyst","iosmac","zippered"].contains v || implicit && mac
  else if platform == "ios-simulator" && intel then ["ios","ios-simulator"].contains v
  else if platform == "tvos-simulator" && intel then ["tvos","tvos-simulator"].contains v
  else if platform == "watchos-simulator" && intel then ["watchos","watchos-simulator"].contains v
  else if ["ios","tvos","watchos"].contains platform && intel then false
  else v == platform

/-! The reader -/

namespace Stub

/-- What Bald reads in one step: a key without spaces before it, with a value or with a list of entries to come, or a key of an entry. -/
inductive Event where
  | row (key : String) (value : Node)
  | start (key : String)
  | item (dash column : Nat) (key : String) (value : Node)
  | field (column : Nat) (key : String) (value : Node)

/-- The same as lines of the Lean linker. -/
def Event.lines : Event → List Line
  | row k v => [.row 0 k (some v)]
  | start k => [.row 0 k none]
  | item d c k v => [.dash d,.row c k (some v)]
  | field c k v => [.row c k (some v)]

inductive Kind where
  | plain | weak | thread | classes | types | variables
  deriving DecidableEq

/-- What a key of an entry of exports lists. -/
def kindOf (version : Nat) (key : String) : Option Kind :=
  if key = "symbols" then some .plain
  else if key = "thread-local-symbols" then some .thread
  else if key = "objc-classes" then some .classes
  else if key = "objc-ivars" then some .variables
  else if key = "objc-eh-types" then if 3 ≤ version then some .types else none
  else if key = "weak-symbols" then if version = 4 then some .weak else none
  else if key = "weak-def-symbols" then if version < 4 then some .weak else none
  else none

/-- What a dynamic linker calls something that a stub names. -/
def Kind.names (kind : Kind) (version : Nat) (w : String) : List String :=
  match kind with
  | .classes => ["_OBJC_CLASS_$_"++bare version w,"_OBJC_METACLASS_$_"++bare version w]
  | .types => ["_OBJC_EHTYPE_$_"++bare version w]
  | .variables => ["_OBJC_IVAR_$_"++bare version w]
  | _ => [w]

/-- The link that a stub is read for. `asked` are the names that it wants. -/
structure Aim where
  cpu : String
  platform : String
  asked : String → Bool

/-- A library while Bald reads it. The first fields are what the text says, the others where the reader is. -/
structure State where
  version : Nat
  root : Bool
  implicit : Bool
  targets : Option (List String) := none
  platform : Option String := none
  name : Option String := none
  /-- Versions as the text writes them. -/
  current : Option String := none
  compatibility : Option String := none
  umbrella : Option String := none
  exports : List String := []
  weak : List String := []
  threads : List String := []
  reexports : List String := []
  clients : List String := []
  /-- Whether it says at all which clients it has. -/
  limited : Bool := false
  fixed : Bool := false
  section_ : Option String := none
  opened : Bool := false
  dash : Nat := 0
  column : Nat := 0
  first : Bool := false
  live : Bool := false
  counts : Bool := false

/-- Whether something for these targets is for the link. -/
def State.applies (a : Aim) (s : State) (ws : List String) : Option Bool :=
  if ws.any (isExact a.cpu a.platform s.implicit) then some true
  else if !ws.any (hasCpu a.cpu) then some false
  else s.name.map exemptName

/-- Whether the library is for the link. -/
def State.here (a : Aim) (s : State) : Option Bool := do
  let ws ← s.targets
  if ws.any (isExact a.cpu a.platform s.implicit) && s.platform.all (isPlatform a.cpu a.platform s.implicit) then some true
  else if !ws.any (hasCpu a.cpu) then some false
  else s.name.map exemptName

/-- The texts of a list. -/
def texts : Node → Option (List String)
  | .list xs => xs.mapM fun | .text s => some s | _ => none
  | _ => none

theorem texts_list (ws : List String) : texts (.list (ws.map .text)) = some ws := by
  unfold texts
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons,List.mapM_cons]; simp only at ih; rw [ih]; rfl

/-- The keys that have a list of entries. -/
def sections : List String := ["exports","reexports","undefineds","allowable-clients","reexported-libraries","parent-umbrella","uuids"]

def ignored : List String := ["flags","uuids","undefineds","objc-constraint","swift-version","swift-abi-version"]

/-- The first umbrella of the library itself counts. -/
def State.cover (s : State) (w : String) : State := if s.root && s.umbrella.isNone then { s with umbrella := some w } else s

def State.row (s : State) (k : String) (v : Node) : Option State :=
  let s := { s with section_ := none, opened := false }
  if k = "targets" ∨ k = "archs" then if s.fixed || s.targets.isSome then none else (texts v).map fun ws => { s with targets := some ws }
  else if k ∈ ignored then some s
  else match v with
    | .text w =>
      if k = "tbd-version" then if w = "4" then some s else none
      else if k = "platform" then if s.fixed then none else some { s with platform := some w }
      else if k = "install-name" then if s.fixed || s.name.isSome then none else some { s with name := some w }
      else if k = "current-version" then some { s with current := some w }
      else if k = "compatibility-version" then some { s with compatibility := some w }
      else if k = "parent-umbrella" then if w = "" then none else some (s.cover w)
      else none
    | _ => none

def State.field (a : Aim) (s : State) (sec k : String) (v : Node) : Option State :=
  let first := s.first
  let s := { s with first := false }
  if sec = "uuids" ∨ sec = "undefineds" then some s
  else if k = "targets" ∨ k = "archs" then
    if !first then none
    else do
      let ws ← texts v
      let live ← if s.live then s.applies a ws else some false
      some { s with counts := !ws.isEmpty, live }
  else if sec = "parent-umbrella" then
    match v with
    | .text w => some (if s.root && s.live && s.umbrella.isNone then { s with umbrella := some w } else s)
    | _ => none
  else do
    let ws ← texts v
    if k = "libraries" ∨ k = "re-exports" then some (if s.live then { s with reexports := s.reexports ++ ws } else s)
    else if k = "clients" ∨ k = "allowable-clients" ∨ k = "allowed-clients" then
      some { s with limited := s.limited || s.counts, clients := if s.root && s.counts then s.clients ++ ws else s.clients }
    else do
      let kind ← kindOf s.version k
      if !s.live then some s
      else some { s with
        exports := s.exports ++ (ws.flatMap (kind.names s.version)).filter a.asked
        weak := if kind = .weak then s.weak ++ ws else s.weak
        threads := if kind = .thread then s.threads ++ ws.filter a.asked else s.threads }

def State.step (a : Aim) (s : State) : Event → Option State
  | .row k v => s.row k v
  | .start k => if k ∈ sections then some { s with section_ := some k, opened := false, fixed := true } else none
  | .item d c k v => do
    let sec ← s.section_
    if s.opened && d != s.dash then none
    else do
      let here ← s.here a
      { s with live := here, counts := true, first := true, dash := d, opened := true, column := c }.field a sec k v
  | .field c k v => do
    let sec ← s.section_
    if !s.opened || c != s.column then none else s.field a sec k v

def State.run (a : Aim) (s : State) (es : List Event) : Option State := es.foldlM (State.step a) s

/-- An entry's keys are further to the right than its dash. -/
def Event.fine : Event → Prop
  | item d c .. => d < c
  | _ => True

/-- The first state of a library. -/
def State.new (version : Nat) (root implicit : Bool) : State := { version, root, implicit }

end Stub
end MachoLink.Bald
