import ArgsParseMacho
import CliByteBoundary

/-! The version options of a Mach-O dylib: which request counts, which error a link reports, and which format it takes its
inputs for. This holds for any reader of version numbers. -/
open Aeneas Aeneas.Std Result
namespace bald_args_parse_macho
open dylib_versions bald_args_macho bald_args_output_mode bald_input_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

def spelled (word : Str) : Option Spelling :=
  if word = toStr "-current_version" then some .Current
  else if word = toStr "-dylib_current_version" then some .DylibCurrent
  else if word = toStr "-compatibility_version" then some .Compatibility
  else if word = toStr "-dylib_compatibility_version" then some .DylibCompatibility
  else none

def isCurrent : Spelling → Bool
  | .Current | .DylibCurrent => true
  | .Compatibility | .DylibCompatibility => false

/-- Either spelling replaces the request for its own field. -/
def put (fields : Fields) (o : Operand) : Fields :=
  if isCurrent o.option then { fields with current := some o } else { fields with compatibility := some o }

/-- An option takes the next word, whatever it is. Without one, the option is remembered and nothing after it counts. -/
theorem taken {I : Type} (words : core.iter.traits.iterator.Iterator I Str) (fields : Fields) (arg : Str) (argv argv' : I)
    (word : Option Str) (next : words.next argv = ok (word,argv')) :
    DylibVersions.take_option words (.Ok fields) arg argv = ok (match spelled arg, word with
      | none, _ => (false,.Ok fields,argv)
      | some option, none => (true,.Err option,argv')
      | some option, some value => (true,.Ok (put fields ⟨option,value⟩),argv')) ∧
    ∀ option, DylibVersions.take_option words (.Err option) arg argv = ok (false,.Err option,argv) ∧
      ∃ shown, DylibVersions.missing_operand (.Err option) = ok (some shown) ∧ spelled shown = some option := by
  constructor
  · unfold DylibVersions.take_option Spelling.parse spelled
    simp only [core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok,decide_eq_true_eq]
    by_cases a : arg = toStr "-current_version"
    · simp only [a,ite_true,bind_ok,bind_tc_ok]; cases word <;> simp [next,put,isCurrent]
    by_cases b : arg = toStr "-dylib_current_version"
    · simp only [a,b,ite_true,ite_false,bind_ok,bind_tc_ok]; cases word <;> simp [next,put,isCurrent,CliNumeric.identical]
    by_cases c : arg = toStr "-compatibility_version"
    · simp only [a,b,c,ite_true,ite_false,bind_ok,bind_tc_ok]; cases word <;> simp [next,put,isCurrent,CliNumeric.identical]
    by_cases d : arg = toStr "-dylib_compatibility_version"
    · simp only [a,b,c,d,ite_true,ite_false,bind_ok,bind_tc_ok]; cases word <;> simp [next,put,isCurrent,CliNumeric.identical]
    · simp [a,b,c,d]
  · intro option
    refine ⟨by simp [DylibVersions.take_option],?_⟩
    cases option <;> refine ⟨_,by simp [DylibVersions.missing_operand,Spelling.name]; rfl,?_⟩ <;>
      simp [spelled,CliNumeric.identical]

/-- After any number of options each field has its last request. -/
theorem latest (given : List Operand) :
    given.foldl put ⟨none,none⟩ =
      ⟨(given.filter (!isCurrent ·.option)).getLast?,(given.filter (isCurrent ·.option)).getLast?⟩ := by
  induction given using List.reverseRecOn with
  | nil => rfl
  | append_singleton given o ih =>
    rw [List.foldl_append,ih,List.filter_append,List.filter_append]
    cases h : isCurrent o.option <;> simp [put,h]

/-- What a version operand is worth. -/
def Reads (read : Str → Option Std.U32) : Prop :=
  ∀ word, ∃ r, bald_args_values.parse_dylib_version word = ok r ∧ read word = match r with | .Ok n => some n | .Err _ => none

/-- The value of one field, or its rejected operand. -/
def valued (read : Str → Option Std.U32) : Option Operand → Except Operand (Option Std.U32)
  | none => .ok none
  | some o => match read o.value with
    | some n => .ok (some n)
    | none => .error o

/-- Why Mach-O refuses a link before it looks at the versions: no platform for a final image, then a treatment of undefined
symbols that needs a flat namespace. -/
def earlier (macho : MachoArgs) (relocatable selected : Bool) : Option Str :=
  if selected && !relocatable && macho.platform.source matches .Default then some (toStr "must specify -platform_version")
  else if macho.flat_namespace then none
  else match macho.undefined with
    | .Error | .DynamicLookup => none
    | .Suppress => some (toStr "'-undefined suppress' only valid with '-flat_namespace'")
    | .Warning => some (toStr "'-undefined warning' only valid with '-flat_namespace'")

def refusal (macho : MachoArgs) (relocatable selected : Bool) (rejected : Refusal) : Refusal :=
  match earlier macho relocatable selected with
  | some message => .Link message
  | none => rejected

/-- The versions of the image, or the first reason to refuse them. They are checked for every
kind of output, although only a dylib records them. -/
def finished (read : Str → Option Std.U32) (requests : DylibVersions) (macho : MachoArgs) (relocatable selected : Bool) :
    core.result.Result Unit Refusal × MachoArgs :=
  match requests with
  | .Err option => (.Err (.Missing option (if selected && !relocatable && macho.platform.source matches .Default then
      some (toStr "must specify -platform_version") else none)),macho)
  | .Ok fields =>
    if fields.compatibility.isNone && fields.current.isNone then (.Ok (),macho)
    else
      match valued read fields.compatibility, valued read fields.current with
      | .ok compatibility, .ok current => (.Ok (),{ macho with compatibility_version := compatibility, current_version := current })
      | .error a, .ok _ => (.Err (refusal macho relocatable selected (.One a)),macho)
      | .ok _, .error b => (.Err (refusal macho relocatable selected (.One b)),macho)
      | .error a, .error b => (.Err (refusal macho relocatable selected (.Both a b)),macho)

theorem valued_exact {read} (reads : Reads read) (request : Option Operand) :
    ∃ r, Operand.resolve request = ok r ∧ valued read request = match r with | .Ok n => .ok n | .Err e => .error e := by
  cases request with
  | none => exact ⟨_,rfl,rfl⟩
  | some o =>
    obtain ⟨r,run,is⟩ := reads o.value
    cases r <;> simp [Operand.resolve,run,valued,is]

theorem platform_exact (macho : MachoArgs) (relocatable : Bool) :
    MachoArgs.platform_error macho relocatable = ok (if !relocatable && macho.platform.source matches .Default then
      some (toStr "must specify -platform_version") else none) := by
  cases relocatable <;> cases h : macho.platform.source <;>
    simp [MachoArgs.platform_error,MachoArgs.has_platform_version,PlatformOptions.given,h,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq,Discriminant.read_discriminant,
      PlatformSource.read_discriminant]

theorem earlier_exact {macho : MachoArgs} {mode : OutputMode} {relocatable : Bool}
    (partial_ : OutputMode.relocatable mode = ok relocatable) (selected : Bool) :
    link_error macho mode selected = ok (earlier macho relocatable selected) := by
  cases selected <;> cases h : macho.platform.source <;> cases relocatable <;> cases u : macho.undefined <;>
    cases f : macho.flat_namespace <;>
    simp [link_error,earlier,partial_,platform_exact,h,u,f,MachoArgs.undefined_treatment_error,UndefinedTreatment.flat_only]

theorem finish_exact {read} (reads : Reads read) (requests : DylibVersions) (macho : MachoArgs) {mode : OutputMode}
    {relocatable : Bool} (partial_ : OutputMode.relocatable mode = ok relocatable) (selected : Bool) :
    DylibVersions.finish_for requests macho mode selected = ok (finished read requests macho relocatable selected) := by
  cases requests with
  | Err option => cases selected <;> simp [DylibVersions.finish_for,finished,partial_,platform_exact]
  | Ok fields =>
    have apply : Fields.apply fields macho mode selected = ok (
        match valued read fields.compatibility, valued read fields.current with
        | .ok compatibility, .ok current =>
          (.Ok (),{ macho with compatibility_version := compatibility, current_version := current })
        | .error a, .ok _ => (.Err (refusal macho relocatable selected (.One a)),macho)
        | .ok _, .error b => (.Err (refusal macho relocatable selected (.One b)),macho)
        | .error a, .error b => (.Err (refusal macho relocatable selected (.Both a b)),macho)) := by
      obtain ⟨a,runA,isA⟩ := valued_exact reads fields.compatibility
      obtain ⟨b,runB,isB⟩ := valued_exact reads fields.current
      unfold Fields.apply
      simp only [isA,isB,bind_ok,bind_tc_ok,runA,runB]
      cases a <;> cases b <;> simp [earlier_exact partial_,refusal,Refusal.after] <;>
        cases earlier macho relocatable selected <;> simp
    obtain ⟨a,b⟩ := fields
    cases a <;> cases b <;> simp [DylibVersions.finish_for,finished] <;> simpa using apply

/-- Whether the command line itself asks for Mach-O. -/
def asksMacho (macho : MachoArgs) : Bool := macho.ld64_syntax || macho.output_option.isSome

/-- The whole check at the end of a command line. A driver that takes any format reads its inputs only if the versions are
refused and nothing chose the format before. It records the format that it finds, also if that is not Mach-O. If it is, the
Mach-O rules decide on the error. -/
def recognized_ (read : Str → Option Std.U32) (requests : DylibVersions) (macho : MachoArgs) (relocatable : Bool)
    (frontend found : Option InputFormat) (native : Bool) :
    core.result.Result Unit Refusal × MachoArgs × Option InputFormat :=
  let first := finished read requests macho relocatable (asksMacho macho)
  match first.1 with
  | .Ok _ => (first.1,first.2,frontend)
  | .Err _ =>
    let probed := if frontend.isNone && native then found else frontend
    if (probed matches some .Macho) && !asksMacho macho then
      let again := finished read requests macho relocatable true
      (again.1,again.2,probed)
    else (first.1,first.2,probed)

theorem refused_keeps {read requests macho relocatable selected e m}
    (h : finished read requests macho relocatable selected = (.Err e,m)) : m = macho := by
  unfold finished at h
  split at h
  · simp at h; exact h.2.symm
  · split at h
    · simp at h
    · split at h <;> simp at h <;> exact h.2.symm

theorem driver_exact (driver : bald_driver_options.Driver) :
    core.cmp.PartialEq.ne.trait_default bald_driver_options.Driver.Insts.CoreCmpPartialEqDriver driver .Native =
      ok (!(driver matches .Native)) := by
  cases driver <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    bald_driver_options.Driver.Insts.CoreCmpPartialEqDriver.eq,Discriminant.read_discriminant,
    bald_driver_options.Driver.read_discriminant]

theorem asks_exact (macho : MachoArgs) : MachoArgs.uses_macho_options macho = ok (asksMacho macho) := by
  cases h : macho.ld64_syntax <;> simp [MachoArgs.uses_macho_options,asksMacho,h,core.option.Option.is_some]

theorem recognized {read} (reads : Reads read) (requests : DylibVersions) (state : bald_args_state.ParseState)
    {relocatable : Bool} (partial_ : OutputMode.relocatable state.common.mode = ok relocatable) (frontend : Option InputFormat) (found : Detector)
    (driver : bald_driver_options.Driver) :
    (do let (target,first) ← Target.unless_known frontend found
        let (target,second) ← Target.for_driver target driver
        let (result,state',target) ← DylibVersions.settle requests state target
        ok (result,state',first (second target))) =
      ok (let r := recognized_ read requests state.macho relocatable frontend found (driver matches .Native)
          (r.1,{ state with macho := r.2.1 },r.2.2)) := by
  have finish (macho : MachoArgs) (selected : Bool) := finish_exact reads requests macho partial_ selected
  unfold recognized_
  rcases first : finished read requests state.macho relocatable (asksMacho state.macho) with ⟨r,m⟩
  cases r with
  | Ok u =>
    rcases frontend with _ | f
    · cases n : (driver matches .Native) <;>
        simp [Target.unless_known,Target.for_driver,driver_exact,n,DylibVersions.settle,asks_exact,finish,first]
    · cases f <;> simp [Target.unless_known,Target.for_driver,DylibVersions.settle,asks_exact,finish,first]
  | Err e =>
    obtain rfl := refused_keeps first
    rcases frontend with _ | f
    · cases n : (driver matches .Native) <;> cases a : asksMacho state.macho <;> rcases found with _ | f <;> try cases f
      all_goals
        rw [a] at first
        first
          | simp [n,Target.unless_known,Target.for_driver,driver_exact,DylibVersions.settle,asks_exact,finish,first,a,
              Target.confirms_macho,Detector.read,core.option.PartialEqOption.eq,
              InputFormat.Insts.CoreCmpPartialEqInputFormat.eq,Discriminant.read_discriminant,InputFormat.read_discriminant]
            done
          | rcases second : finished read requests state.macho relocatable true with ⟨r',m'⟩
            simp [n,second,Target.unless_known,Target.for_driver,driver_exact,DylibVersions.settle,asks_exact,finish,first,a,
              Target.confirms_macho,Detector.read,core.option.PartialEqOption.eq,
              InputFormat.Insts.CoreCmpPartialEqInputFormat.eq,Discriminant.read_discriminant,InputFormat.read_discriminant]
    · cases f <;> cases a : asksMacho state.macho
      all_goals
        rw [a] at first
        first
          | simp [Target.unless_known,Target.for_driver,driver_exact,DylibVersions.settle,asks_exact,finish,first,a,
              Target.confirms_macho,Detector.read,core.option.PartialEqOption.eq,
              InputFormat.Insts.CoreCmpPartialEqInputFormat.eq,Discriminant.read_discriminant,InputFormat.read_discriminant]
            done
          | rcases second : finished read requests state.macho relocatable true with ⟨r',m'⟩
            simp [second,Target.unless_known,Target.for_driver,driver_exact,DylibVersions.settle,asks_exact,finish,first,a,
              Target.confirms_macho,Detector.read,core.option.PartialEqOption.eq,
              InputFormat.Insts.CoreCmpPartialEqInputFormat.eq,Discriminant.read_discriminant,InputFormat.read_discriminant]

end bald_args_parse_macho

-- Outside of the variables above.
namespace bald_args_parse_macho
open dylib_versions bald_args_macho bald_args_output_mode bald_input_format

/-- Only `1` is a version. -/
local instance : Foreign Unit where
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
  function0 word := ok (if word = toStr "1" then .Ok 0x10000#u32 else .Err ())
  function1 _ := ok ()

/-- `-current_version 1` in a command that Mach-O's own options mark. -/
theorem recognized_example (state : bald_args_state.ParseState) (found : Detector) (driver : bald_driver_options.Driver) :
    (do let (target,first) ← Target.unless_known none found
        let (target,second) ← Target.for_driver target driver
        let (result,state',target) ← DylibVersions.settle (.Ok ⟨none,some ⟨.Current,toStr "1"⟩⟩)
          {state with common := {state.common with mode := .Lld ⟨false,false,false⟩}} target
        ok (result,state',first (second target))) =
      ok (.Ok (),{state with
        common := {state.common with mode := .Lld ⟨false,false,false⟩}
        macho := {state.macho with compatibility_version := none, current_version := some 0x10000#u32}},none) := by
  have reads : Reads fun word => if word = toStr "1" then some 0x10000#u32 else none := by
    intro word
    refine ⟨_,rfl,?_⟩
    by_cases h : word = toStr "1" <;> simp [h]
  refine (recognized reads (.Ok ⟨none,some ⟨.Current,toStr "1"⟩⟩) {state with common := {state.common with mode := .Lld ⟨false,false,false⟩}}
    (relocatable := false) (by simp [OutputMode.relocatable,OutputMode.requests]) none found driver).trans ?_
  simp [recognized_,finished,valued]

#print axioms taken
#print axioms latest
#print axioms recognized
#print axioms recognized_example
end bald_args_parse_macho
