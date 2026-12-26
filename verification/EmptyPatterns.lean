import ArgumentStage
import LinkReferenceSystemOrigin

/-! Stream 128. Check the job after response expansion and option parsing. In
particular a version can also come from the output name or an input section. -/
namespace EmptyPatterns
open LinkReference LinkReference.Command
open CoreLink (Files Snapshot Disk)
open SystemLink (Options Input)
open SystemLink.Stages (Settings)

def absent (j : Job) : Bool :=
  j.loading.versionScript.isNone && j.loading.exports.isEmpty && j.loading.lists.isEmpty &&
    !j.given.contains "--default-symver" && j.finish.exports.isNone

def accepts (inv : Invocation) (files : Files) (args : List String) : Bool :=
  match (inv.interpret args : Snapshot State).run files with
  | .ok s => absent s.job
  | .error _ => false

def Empty (o : Options) : Prop := o.versions = {} ∧ o.patterns = []

private theorem passed {α : Type} {files : Files} {c : Prop} [Decidable c] {e : String}
    {f : Unit → Snapshot α} {x : Snapshot α} {y : α}
    (h : (if c then (Disk.fail e : Snapshot Unit) >>= f else x).run files = .ok y) :
    x.run files = .ok y := by
  split at h
  · cases h
  · exact h

theorem settings_empty {files : Files} {j : Job} {m : SystemLink.Machine} {text : Option String}
    {o : Options} (none : absent j) (ok : (System.settings j m text : Snapshot _).run files = .ok o) :
    Empty o := by
  simp only [absent, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff,
    Bool.not_eq_true'] at none
  obtain ⟨⟨⟨⟨version, exports⟩, lists⟩, default_⟩, _⟩ := none
  unfold System.settings at ok
  dsimp only at ok
  split at ok
  all_goals
    obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
    have ok := passed (passed (passed (passed (passed (passed (passed ok))))))
    obtain ⟨⟨versions,patterns⟩,read,ok⟩ := System.snap_ok.mp ok
    have clean : j.loading = {j.loading with versionScript := Option.none, exports := [], lists := []} := by
      rw [← version, ← exports, ← lists]
    rw [clean] at read
    cases read
    have ok := passed (passed ok)
    cases ok
    simp only [Empty, default_, Bool.false_eq_true, ↓reduceIte, List.reverse_nil, and_self]

private theorem pulled_empty {j : Job} {o p : Options} {inputs : List Input}
    (empty : Empty o) (ok : System.pulling j o inputs = .ok p) : Empty p := by
  unfold System.pulling at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  dsimp only at ok
  split at ok
  · cases ok; exact empty
  · split at ok <;> cases ok <;> exact empty

theorem opened_empty {files : Files} {j : Job} {src : ScriptSource.State} {o : Options}
    {inputs : List Input} (none : absent j)
    (ok : (System.opened j : Snapshot _).run files = .ok (src,o,inputs)) : Empty o := by
  have quiet : absent (System.yielding j) := by
    unfold System.yielding
    split <;> exact none
  have exports : j.finish.exports = Option.none :=
    by
      simp only [absent, Bool.and_eq_true, Option.isNone_iff_eq_none] at none
      exact none.2
  unfold System.opened at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,made,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  have ok := passed ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,last,ok⟩ := System.snap_ok.mp ok
  cases ok
  obtain ⟨_,pulled,last⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp last)
  unfold System.exporting at last
  rw [exports] at last
  obtain ⟨_,_,last⟩ := CoreLink.bind_ok.mp last
  cases last
  exact pulled_empty (settings_empty quiet made) pulled

theorem asked_empty {inv : Invocation} {files : Files} {args : List String} {o : Options}
    {f : LinkFinish.Options} (clean : accepts inv files args)
    (asked : Settings.AskedFor inv files args o f) : Empty o := by
  obtain ⟨j,src,initial,inputs,hands,opened,informed,_⟩ := asked
  have none : absent j := by
    obtain ⟨_,_,parsed,_,_,_,_⟩ := hands
    unfold accepts at clean
    rw [parsed] at clean
    exact clean
  have empty := opened_empty none opened
  unfold System.informed at informed
  dsimp only at informed
  split at informed <;> obtain ⟨_,_,same⟩ := CoreLink.bind_ok.mp informed <;> cases same <;> exact empty

theorem matches_all {o : Options} {s : Settings} (empty : Empty o)
    (version : ∀ name, s.version name = (false,none)) (listed : ∀ name, s.listed name = false) :
    s.Patterns o where
  versions name := by rw [version, Settings.versionOf, empty.1]; rfl
  listed name := by rw [listed, SystemLink.listed, empty.2]; rfl

#print axioms asked_empty
#print axioms matches_all
end EmptyPatterns
