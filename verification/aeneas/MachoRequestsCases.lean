import ArgsParseMacho

/-! Dylib versions, formats and single switches of Mach-O command lines. -/
open Aeneas Aeneas.Std Result
open bald_args_parse_macho dylib_versions bald_args_macho bald_args_state bald_args_output_mode
namespace MachoRequestsCases

/-- Only `1` is a version. -/
instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Unit
  type18 := Unit
  function0 := fun s => ok (if s = toStr "1" then .Ok 65536#u32 else .Err ())
  function1 := fun _ => ok ()

/-- A link without options. -/
def none_ : MachoArgs := by
  constructor <;> first
    | exact none
    | exact false
    | exact alloc.vec.Vec.new _
    | exact 0#u8
    | exact 0#u64
    | exact UndefinedTreatment.Error
    | exact Commons.IgnoreDylibs
    | exact PlatformOptions.mk (1#u32,0#u32,0#u32) none none .Default
    | exact bald_balanced_order_types.BalancedOrder.mk .None (alloc.vec.Vec.new _) false false false none
    | exact option_policy.NegatableRefusals.mk (Array.repeat _ false)

def words : core.iter.traits.iterator.Iterator (List Str) Str := { next := fun rest => ok (rest.head?,rest.tail) }

def value {α β : Type} (f : α → β) (r : Result α) : Option β :=
  match r.match with
  | .ok x => some (f x)
  | _ => none

/-- Which fields one option sets, or whether its operand is missing. -/
def request (arg : Str) (rest : List Str) := value (fun (_,v,_) => match v with
    | .Ok f => some (f.compatibility.isSome,f.current.isSome)
    | .Err _ => none) (DylibVersions.take_option words (.Ok ⟨none,none⟩) arg rest)

def CurrentAlias := request (toStr "-dylib_current_version") [toStr "1"]
def MissingKept := request (toStr "-current_version") []

/-- The outcome of one version on an executable: accepted, a missing choice of the link, or a rejected operand. -/
def finish (word : Str) (selected : Bool) := value (fun (r,_) => match r with
    | .Ok _ => 0
    | .Err (.Link _) => 1
    | .Err (.One _) => 2
    | .Err _ => 3)
  (DylibVersions.finish_for (.Ok ⟨none,some ⟨.Current,word⟩⟩) none_ (.Gnu (.Executable false)) selected)

def PlatformFirst := finish (toStr "2") true

def target : Target → Nat
  | .Options => 0
  | .Inputs _ _ => 1
  | .Macho => 2

def DriverProbe := value (fun (t,_) => target t) (Target.for_driver (.Inputs none none) .Native)
def KnownMacho := value (fun (t,_) => target t) (Target.unless_known (some .Macho) none)

/-- One switch: the namespace, extension safety, both dylib stripping requests, folding, and the help request. -/
def switch (arg : Str) (rest : List Str) := value (fun (_,_,m,icf,print) =>
    ((m.flat_namespace,m.app_extension_safe,m.dead_strip,m.dead_strip_dylibs),
      (icf matches .Mode .None),(print matches some .Help),(m.undefined matches .Warning)))
  (bald_args_macho_switches.take words arg rest { none_ with flat_namespace := true, app_extension_safe := true, ld64_syntax := true }
    .SafeThunks none)

def TwoLevel := switch (toStr "-twolevel_namespace") []
def UnsafeExtension := switch (toStr "-no_application_extension") []
def StripDylibs := switch (toStr "-dead_strip_dylibs") []
def KeepCopies := switch (toStr "-no_deduplicate") []
def UndefinedWarning := switch (toStr "-undefined") [toStr "warning"]
def HelpScope := switch (toStr "-help") []

end MachoRequestsCases
