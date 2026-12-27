import ArgumentStage
import DirectInputOrderCommand
import DirectInputOrderSlots

/-! Stream 128. Keep the occurrence list alongside the settings of the
same GNU invocation. This stops at openInputs, before selection and placement.
The interface to the untranslated worker is per file, not a list agreement. -/
namespace DirectInputOrder
open LinkReference LinkReference.System LinkReference.Equivalence
open CoreLink (Snapshot Files)
open SystemLink (Input ObjectFile)
open SystemLink.Stages

variable {disk : Files} {ps : List String} {α : Type}

/-- Each direct call to expand_one on a present regular object succeeds
and keeps the spelling passed to it. No constraint on the order of calls. -/
def Workers (disk : Files) (ps : List String) (name : α → String)
    (work : String → ByteArray → Option α) : Prop :=
  ∀ p ∈ ps, ∀ b, disk.read p = some b → ∃ u, work p b = some u ∧ name u = p

def expand (disk : Files) (ps : List String) (work : String → ByteArray → Option α)
    (order : List (Index ps)) : Option (List α) :=
  expandInputs (fun i => (disk.read (ps.get i)).bind (work (ps.get i))) order

/-- The actual openInputs call inside opened, with the same Job and disk
that witness AskedFor. In particular, the reference files are all objects. -/
theorem reference (direct : ∀ p ∈ ps, Direct disk p) {j : Command.Job}
    (hands : HandsFor .gnu disk ps j) {src o inputs}
    (ok : (opened j : Snapshot _).run disk = .ok (src,o,inputs)) :
    src.files = ps.map arg ∧ ∃ r, ∃ fs : List ObjectFile, Reads j r ∧
      (openInputs r src.files : Snapshot _).run disk = .ok (fs.map Input.object) ∧
      fs.map ObjectFile.path = ps := by
  have job : j.inputs = ps.map (ScriptSource.Item.input ∘ arg) ∧ j.chroot = "" := by
    cases hands with
    | intro _ _ read _ _ _ _ => exact interpreted direct read
  unfold opened at ok
  obtain ⟨⟨s,text⟩,read,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨xs,gather,ok⟩ := snap_ok.mp ok
  by_cases empty : xs.isEmpty = true
  · simp only [empty,ite_true] at ok
    obtain ⟨_,bad,_⟩ := snap_ok.mp ok
    cases bad
  simp only [empty,Bool.false_eq_true,ite_false] at ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  have same := source direct job.1 job.2 read
  obtain ⟨r,ys,reads,run,_⟩ := gathered_objects gather
  obtain ⟨fs,rfl,names⟩ := openedPaths direct (same ▸ run : (openInputs r (ps.map arg) : Snapshot _).run disk = .ok ys)
  exact ⟨same,r,fs,reads,run,names⟩

/-- Use both fields of ClaimFor. No assumed success of the settings reader
or of openInputs, and no comparison of sets in place of sequences. -/
theorem settingsAndPaths {read sized} (claim : Settings.ClaimFor .gnu read sized)
    (fits : sized disk ps) (direct : ∀ p ∈ ps, Direct disk p)
    {selection} (asks : AsksSystemFor .gnu disk ps selection)
    {name : α → String} {work : String → ByteArray → Option α}
    (workers : Workers disk ps name work) (order : List (Index ps)) (all : ∀ i, i ∈ order) :
    ∃ s own finish j src o inputs r, ∃ fs : List ObjectFile, ∃ units,
      read disk ps = some s ∧ s.Agrees own finish ∧
      HandsFor .gnu disk ps j ∧ (opened j : Snapshot _).run disk = .ok (src,o,inputs) ∧
      informed j o inputs = .ok own ∧ j.finish = finish ∧ Reads j r ∧
      (openInputs r src.files : Snapshot _).run disk = .ok (fs.map Input.object) ∧
      expand disk ps work order = some units ∧ units.map name = ps ∧
      fs.map ObjectFile.path = units.map name ∧
      ∀ p, (fs.map ObjectFile.path).count p = ps.count p := by
  obtain ⟨s,got⟩ := Option.isSome_iff_exists.mp (claim.complete disk ps selection asks fits)
  obtain ⟨own,finish,asked⟩ := Settings.asked_of_asks asks
  have agree := claim.sound disk ps own finish s fits asked got
  obtain ⟨j,src,o,inputs,hands,ok,info,fin,_⟩ := asked
  obtain ⟨_,r,fs,reads,run,paths⟩ := reference direct hands ok
  obtain ⟨units,done,names⟩ := expansion name (fun i => (disk.read (ps.get i)).bind (work (ps.get i))) order all (by
    intro i
    obtain ⟨b,found,_⟩ := (direct _ (ps.get_mem i)).object
    rw [found]
    exact workers _ (ps.get_mem i) b found)
  exact ⟨s,own,finish,j,src,o,inputs,r,fs,units,got,agree,hands,ok,info,fin,reads,run,done,names,
    paths.trans names.symm,fun p => by rw [paths]⟩

#print axioms reference
#print axioms settingsAndPaths
end DirectInputOrder
