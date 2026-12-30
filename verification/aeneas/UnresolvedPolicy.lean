import ArgsUnresolved

/-! Which undefined references are errors, after any options that change it. -/
open Aeneas Aeneas.Std Result
namespace bald_args_unresolved
open bald_args_elf (Unresolved OutputKind)
set_option linter.unusedSimpArgs false

inductive Switch where
  /-- `--unresolved-symbols=MODE` -/
  | mode (m : Unresolved)
  /-- `-z defs`, `--no-undefined` -/
  | defs
  /-- `-z undefs` -/
  | undefs
  /-- `--allow-shlib-undefined` and its opposite -/
  | libraries (allow : Bool)

/-- What the user asked for: objects, shared libraries, and whether `-z defs` is in force. -/
structure Asked where
  objects : Preference
  libraries : Preference
  defs : Bool

def Asked.next (a : Asked) : Switch → Asked
  | .mode m =>
    let ignore := m matches .IgnoreAll || m matches .IgnoreInObjectFiles
    { objects := if ignore then .Ignore else if m matches .Default && !a.defs then .Inherit else .Report
      libraries := if m matches .IgnoreAll || m matches .IgnoreInSharedLibs then .Ignore else .Report
      defs := a.defs && !ignore }
  | .defs => { a with objects := .Report, defs := true }
  | .undefs => { a with objects := .Ignore, defs := false }
  | .libraries allow => { a with libraries := if allow then .Ignore else .Report }

def apply (p : UnresolvedPolicy) : Switch → Result UnresolvedPolicy
  | .mode m => p.set_mode m
  | .defs => p.set_defs
  | .undefs => p.set_undefs
  | .libraries allow => p.set_allow_shlib_undefined allow

/-- A policy records what was asked. -/
def Records (p : UnresolvedPolicy) (a : Asked) : Prop :=
  UnresolvedPolicy.impl.objects p = ok a.objects ∧ UnresolvedPolicy.impl.libraries p = ok a.libraries ∧
    UnresolvedPolicy.defs p = ok a.defs

theorem switched (p : UnresolvedPolicy) (a : Asked) (h : Records p a) (s : Switch) :
    ∃ q, apply p s = ok q ∧ Records q (a.next s) := by
  obtain ⟨o,l⟩ := p
  obtain ⟨ao,al,ad⟩ := a
  obtain ⟨ho,hl,hd⟩ := h
  cases o <;> simp only [UnresolvedPolicy.impl.objects,UnresolvedPolicy.impl.libraries,UnresolvedPolicy.defs,ok.injEq] at ho hl hd <;>
    subst ho <;> subst hl <;> subst hd <;> rcases s with m | _ | _ | allow <;> try cases m
  all_goals try cases allow
  all_goals
    simp [apply,Records,Asked.next,UnresolvedPolicy.set_mode,UnresolvedPolicy.set_defs,UnresolvedPolicy.set_undefs,
      UnresolvedPolicy.set_allow_shlib_undefined,UnresolvedPolicy.defs,UnresolvedPolicy.impl.objects,
      UnresolvedPolicy.impl.libraries,Unresolved.ignores_shared_libs]

/-- Any options in any order, from the defaults. -/
theorem history (switches : List Switch) :
    ∃ p, switches.foldlM apply (⟨.Inherit,.Inherit⟩ : UnresolvedPolicy) = ok p ∧
      Records p (switches.foldl Asked.next ⟨.Inherit,.Inherit,false⟩) := by
  induction switches using List.reverseRecOn with
  | nil => exact ⟨_,rfl,rfl,rfl,rfl⟩
  | append_singleton switches s ih =>
    obtain ⟨p,run,records⟩ := ih
    obtain ⟨q,step,records⟩ := switched p _ records s
    refine ⟨q,?_,by simpa using records⟩
    rw [List.foldlM_append,run]
    simp only [List.foldlM_cons,List.foldlM_nil,bind_ok,bind_tc_ok,step]
    rfl

private theorem same (a b : Preference) : Preference.Insts.CoreCmpPartialEqPreference.eq a b =
    ok (a matches .Inherit && b matches .Inherit ||
    a matches .Report && b matches .Report || a matches .Ignore && b matches .Ignore) := by
  cases a <;> cases b <;> simp [Preference.Insts.CoreCmpPartialEqPreference.eq,Discriminant.read_discriminant,Preference.read_discriminant]

private theorem asks (m : Unresolved) : core.cmp.PartialEq.ne.trait_default Unresolved.Insts.CoreCmpPartialEqUnresolved m .Default =
    ok (!(m matches .Default)) := by
  cases m <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Unresolved.Insts.CoreCmpPartialEqUnresolved,
    Unresolved.Insts.CoreCmpPartialEqUnresolved.eq,Discriminant.read_discriminant,Unresolved.read_discriminant]

/-- An option that was never given follows the kind of output. -/
def Preference.reports (p : Preference) (inherited : Bool) : Bool :=
  match p with
  | .Report => true
  | .Ignore => false
  | .Inherit => inherited

/-- The two checks of the link follow the request. By default an executable is checked and a shared library is
not, and GNU ld keeps the default of an earlier `-shared`. A partial link checks nothing. -/
theorem checked (p : UnresolvedPolicy) (a : Asked) (h : Records p a) (kind : OutputKind) (left : Bool) :
    (do let r ← p.resolve left
        let mode ← ResolvedPolicy.mode r
        let libraries ← ResolvedPolicy.libraries r
        let defs ← ResolvedPolicy.no_undefined r
        let objects ← Unresolved.checks_object_undefined mode kind defs
        let shared ← Unresolved.checks_shlib_undefined mode kind (libraries matches .Ignore) (libraries matches .Report)
        ok (objects,shared)) =
      ok (let inherited := !(left || kind matches .Shared)
          let final := !(kind matches .Relocatable)
          (final && a.objects.reports inherited,final && a.libraries.reports inherited)) := by
  obtain ⟨o,l⟩ := p
  obtain ⟨ao,al,ad⟩ := a
  obtain ⟨ho,hl,hd⟩ := h
  cases o <;> simp only [UnresolvedPolicy.impl.objects,UnresolvedPolicy.impl.libraries,UnresolvedPolicy.defs,ok.injEq] at ho hl hd <;>
    subst ho <;> subst hl <;> cases l <;> cases left <;> cases kind <;>
    simp [UnresolvedPolicy.resolve,UnresolvedPolicy.impl.objects,UnresolvedPolicy.impl.libraries,ResolvedPolicy.mode,
      ResolvedPolicy.libraries,ResolvedPolicy.no_undefined,UnresolvedPolicy.defs,Unresolved.checks_object_undefined,
      Unresolved.checks_shlib_undefined,Unresolved.ignores_shared_libs,Unresolved.with_shlib_undefined,
      OutputKind.is_shared,OutputKind.is_relocatable,same,asks,Preference.reports]

/-- `-z defs --allow-shlib-undefined` for a shared library -/
theorem checked_example : ∃ p, [Switch.defs,.libraries true].foldlM apply (⟨.Inherit,.Inherit⟩ : UnresolvedPolicy) = ok p ∧
    (do let r ← p.resolve false
        let mode ← ResolvedPolicy.mode r
        let libraries ← ResolvedPolicy.libraries r
        let defs ← ResolvedPolicy.no_undefined r
        let objects ← Unresolved.checks_object_undefined mode .Shared defs
        let shared ← Unresolved.checks_shlib_undefined mode .Shared (libraries matches .Ignore) (libraries matches .Report)
        ok (objects,shared)) = ok (true,false) := by
  obtain ⟨p,run,records⟩ := history [.defs,.libraries true]
  exact ⟨p,run,checked p _ records .Shared false⟩

#print axioms switched
#print axioms history
#print axioms checked
#print axioms checked_example
end bald_args_unresolved
