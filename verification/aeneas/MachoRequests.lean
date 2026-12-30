import ArgsParseMacho
import CliByteBoundary

/-! Mach-O options that each replace one request. The last option for a request decides it, and no option touches another
request or the words after it. -/
open Aeneas Aeneas.Std Result
namespace bald_args_parse_macho
open bald_args_macho bald_args_state
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

inductive Switch where
  /-- `-flat_namespace` and `-twolevel_namespace` -/
  | flat (on : Bool)
  /-- `-undefined`, also as the parser normalizes it -/
  | undefined (normalized : Bool) (treatment : UndefinedTreatment)
  /-- `-application_extension` and its opposite -/
  | extension (on : Bool)
  | markDeadStrippable
  | deadStripDylibs
  /-- `-no_deduplicate` and `--icf=none` -/
  | keepCopies (spelled : Bool)

def treatment : UndefinedTreatment → Str
  | .Error => toStr "error"
  | .DynamicLookup => toStr "dynamic_lookup"
  | .Suppress => toStr "suppress"
  | .Warning => toStr "warning"

/-- The words of a switch. -/
def Switch.words : Switch → Str × List Str
  | .flat true => (toStr "-flat_namespace",[])
  | .flat false => (toStr "-twolevel_namespace",[])
  | .undefined false t => (toStr "-undefined",[treatment t])
  | .undefined true t => (toStr "--undefined-treatment",[treatment t])
  | .extension true => (toStr "-application_extension",[])
  | .extension false => (toStr "-no_application_extension",[])
  | .markDeadStrippable => (toStr "-mark_dead_strippable_dylib",[])
  | .deadStripDylibs => (toStr "-dead_strip_dylibs",[])
  | .keepCopies false => (toStr "-no_deduplicate",[])
  | .keepCopies true => (toStr "--icf=none",[])

def words : core.iter.traits.iterator.Iterator (List Str) Str where
  next := fun rest => ok (rest.head?,rest.tail)

abbrev State := MachoArgs × IcfRequest

/-- One option, which must leave the words after its own. -/
def apply (after : List Str) (print : Option PrintRequest) (s : State) (switch : Switch) : Result State := do
  let (claimed,rest,macho,icf,print') ← bald_args_macho_switches.take words switch.words.1 (switch.words.2 ++ after) s.1 s.2 print
  match claimed with
  | .Ok true => if rest = after ∧ (print' matches none) = (print matches none) then ok (macho,icf) else fail .panic
  | _ => fail .panic

def Switch.asFlat : Switch → Option Bool | .flat on => some on | _ => none
def Switch.asUndefined : Switch → Option UndefinedTreatment | .undefined _ t => some t | _ => none
def Switch.asExtension : Switch → Option Bool | .extension on => some on | _ => none
def Switch.isMark : Switch → Bool | .markDeadStrippable => true | _ => false
def Switch.isStrip : Switch → Bool | .deadStripDylibs => true | _ => false
def Switch.isKeep : Switch → Bool | .keepCopies _ => true | _ => false

/-- The last value that some switch gives, or the old one. -/
def last {α : Type} (value : Switch → Option α) (switches : List Switch) (old : α) : α :=
  (switches.filterMap value).getLast?.getD old

def settled (s : State) (switches : List Switch) : State :=
  ({ s.1 with
      flat_namespace := last Switch.asFlat switches s.1.flat_namespace
      undefined := last Switch.asUndefined switches s.1.undefined
      app_extension_safe := last Switch.asExtension switches s.1.app_extension_safe
      dead_strippable_dylib := s.1.dead_strippable_dylib || switches.any Switch.isMark
      dead_strip_dylibs := s.1.dead_strip_dylibs || switches.any Switch.isStrip
      deduplicate := if switches.any Switch.isKeep then some false else s.1.deduplicate },
    if switches.any Switch.isKeep then .Mode .None else s.2)

theorem apply_exact (after : List Str) (print : Option PrintRequest) (s : State) (quiet : s.1.warnings.val = []) (switch : Switch) :
    apply after print s switch = ok (settled s [switch]) := by
  obtain ⟨macho,icf⟩ := s
  have retained (words : core.iter.traits.iterator.Iterator (List Str) Str) :
      alloc.vec.Vec.retain (bald_args_macho_switches.take.closure.Insts.CoreOpsFunctionFnMutTupleShared5StringBool words) macho.warnings () =
        ok macho.warnings := by
    simp only at quiet
    simp [alloc.vec.Vec.retain,quiet,alloc.vec.retainList,alloc.vec.Vec.eq_iff]
  rcases switch with (_ | _) | ⟨_ | _,t⟩ | (_ | _) | _ | _ | (_ | _) <;> try cases t
  all_goals
    simp [apply,Switch.words,bald_args_macho_switches.take,CliNumeric.identical,bald_args_values.required_value,words,treatment,
      core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,retained,
      settled,last,Switch.asFlat,Switch.asUndefined,Switch.asExtension,Switch.isMark,Switch.isStrip,Switch.isKeep]

/-- Any run of these options, from any earlier requests without a warning about them. -/
theorem independent (after : List Str) (print : Option PrintRequest) (s : State) (quiet : s.1.warnings.val = [])
    (switches : List Switch) : switches.foldlM (apply after print) s = ok (settled s switches) := by
  induction switches using List.reverseRecOn with
  | nil => simp [settled,last]; rfl
  | append_singleton switches switch ih =>
    rw [List.foldlM_append,ih]
    simp only [List.foldlM_cons,List.foldlM_nil,bind_ok,bind_tc_ok,apply_exact after print (settled s switches) quiet switch]
    have grown {α : Type} (value : Switch → Option α) (old : α) :
        last value (switches ++ [switch]) old = last value [switch] (last value switches old) := by
      cases h : value switch <;> simp [last,List.filterMap_append,h]
    congr 1
    unfold settled
    simp only [grown,List.any_append,Bool.or_assoc]
    cases switches.any Switch.isKeep <;> cases [switch].any Switch.isKeep <;> simp

/-- `-help` asks for the help text once the command is known to be ld64's. Before that another parser may claim it. -/
theorem help_exact {I : Type} (words : core.iter.traits.iterator.Iterator I Str) (argv : I) (macho : MachoArgs) (icf : IcfRequest)
    (print : Option PrintRequest) :
    bald_args_macho_switches.take words (toStr "-help") argv macho icf print =
      ok (.Ok (macho.ld64_syntax || macho.output_option.isSome),argv,macho,icf,
        if macho.ld64_syntax || macho.output_option.isSome then some .Help else print) := by
  cases h : macho.ld64_syntax <;> cases o : macho.output_option <;>
    simp [bald_args_macho_switches.take,MachoArgs.uses_macho_options,h,o,core.option.Option.is_some]

/-- `-flat_namespace -undefined suppress -twolevel_namespace` -/
theorem independent_example (s : State) : ∃ t, [Switch.flat true,.undefined false .Suppress,.flat false].foldlM
    (apply [toStr "main.o"] none) ({s.1 with warnings := .new _},s.2) = ok t ∧ t.1.flat_namespace = false ∧ t.1.undefined = .Suppress :=
  ⟨_,independent _ none _ rfl _,rfl,rfl⟩

#print axioms independent
#print axioms help_exact
#print axioms independent_example
end bald_args_parse_macho
