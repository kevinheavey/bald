import RunLookup

/-! The parallel binner packs each file's sections in runs first. Its serial loop then stores the runs, and every section holds
its runs in the order of the link. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_bin_hinted (HintedSections)
open StoreInput StoreLink RunLookup
namespace RunLoop
variable {σ : Type} [Foreign σ] {names : Slice Std.U8 → Prop}
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def run (x : Item) : runs.Run := ⟨x.look,x.flags,x.kind,x.align,x.room⟩

/-- The parallel binner's loop calls `store_run`. -/
def Put (s : OutputSection) (x : Item) (o : Std.U64) (s' : OutputSection) : Prop := runs.store_run s (run x) = ok (.Ok o,s')

/-- A run's flags are those that its section takes, SHF_MERGE and SHF_STRINGS aside. -/
def Trim (lld : Bool) (x : Item) : Prop := x.flags.bv &&& ~~~48#64 = (x.flags.bv &&& (gain lld).bv) &&& ~~~48#64

theorem run_settles {lld : Bool} (s : OutputSection) (x : Item) (trim : Trim lld x) : Settles lld s x (runs.store_run s (run x)) := by
  obtain ⟨_,_,_,t,m,_⟩ := flag_values
  have flagged : Flagged lld s {s with flags := s.flags ||| (x.flags &&& ~~~16#u64), inputs := s.inputs ||| 1#u8} x.flags := by
    refine ⟨?_,rfl⟩
    show (s.flags.bv ||| (x.flags.bv &&& ~~~16#64)) &&& ~~~48#64 = (s.flags.bv &&& ~~~48#64) ||| ((x.flags.bv &&& (gain lld).bv) &&& ~~~48#64)
    rw [← trim,BitVec.and_comm,BitVec.and_or_distrib_left,BitVec.and_comm _ s.flags.bv,BitVec.and_comm _ (x.flags.bv &&& _),BitVec.and_assoc,
      show (~~~16#64 &&& ~~~48#64) = ~~~48#64 by decide]
  have rest := settles flagged
  unfold runs.store_run
  rw [show run x = ⟨x.look,x.flags,x.kind,x.align,x.room⟩ from rfl]
  simp only [t,m,lift,bind_ok,bald_output_section_bits.HostedInputs.any,bald_output_section_bits.HostedInputs.add_ordinary]
  simp only [global_simps]
  change Settles lld s x _
  refine branch (fun _ => branch (fun _ => ⟨_,_,rfl,fun _ h => by cases h⟩) fun _ => ?_) fun _ => ?_
  · exact rest
  · exact rest

theorem run_took {lld : Bool} {s s' : OutputSection} {x : Item} {o : Std.U64} (trim : Trim lld x) (h : Put s x o s') : Took lld s s' x o := by
  obtain ⟨_,_,run_,took⟩ := run_settles s x trim
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using h.symm.trans run_)
  exact took o rfl

/-- `store_run` looks at the flags of the first section of a run. -/
theorem run_kind {s s' : OutputSection} {x : Item} {o : Std.U64} (h : Put s x o s') (some_ : bald_output_section_bits.HostedInputs.any s.inputs = ok true) :
    s.flags &&& 1024#u64 = x.look &&& 1024#u64 := by
  obtain ⟨_,_,_,t,_,_⟩ := flag_values
  by_contra ne
  have apart : ((s.flags ^^^ x.look) &&& 1024#u64 != 0#u64) = true := kinds_apart ne
  unfold Put runs.store_run at h
  simp only [t,lift,bind_ok,run,apart,some_,↓reduceIte,ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at h

/-- GNU mode's loop over the runs of all files, with its cache. -/
inductive GnuRuns : runs.Recent → OutSecs → List Item → List (OutputSectionId × Std.U64) → OutSecs → Prop
  | nil (recent out) : GnuRuns recent out [] [] out
  | cons {recent recent' out mid last x xs i j o s s' ps} : runs.gnu_section recent out x.called x.look x.kind = ok (i,recent',mid) →
      OutputSectionId.index i = ok j → mid.secs.val[j.val]? = some s → Put s x o s' →
      GnuRuns recent' {mid with secs := mid.secs.set j s'} xs ps last → GnuRuns recent out (x :: xs) ((i,o) :: ps) last

/-- LLD mode's loop, with both caches. -/
inductive LldRuns : HintedSections → runs.Recent → OutSecs → List Item → List (OutputSectionId × Std.U64) → OutSecs → Prop
  | nil (hinted recent out) : LldRuns hinted recent out [] [] out
  | cons {hinted hinted' recent recent' out mid last x xs i j o s s' ps} :
      runs.lld_section (hinted,recent) out x.called x.look x.seen = ok (i,hinted',recent',mid) → OutputSectionId.index i = ok j →
      mid.secs.val[j.val]? = some s → Put s x o s' →
      LldRuns hinted' recent' {mid with secs := mid.secs.set j s'} xs ps last → LldRuns hinted recent out (x :: xs) ((i,o) :: ps) last

/-- The loop with the cache does what the loop without it does. -/
theorem gnu_filled (honest : Honest σ names) {recent : runs.Recent} {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)}
    (f : GnuRuns recent out xs ps last) {past : List Place} (st : Stands StoreGnu.gnu out past) (rem : Remembers names recent out)
    (room : out.secs.val.length + xs.length < 2^32) (fit : ∀ x ∈ xs, StoreGnu.gnu.Fit x) (trim : ∀ x ∈ xs, Trim false x) (mine : ∀ x ∈ xs, names x.called) :
    Filled StoreGnu.gnu Put out xs ps last := by
  induction f generalizing past with
  | nil => exact .nil _
  | @cons recent recent' out mid last x xs i j o s s' ps look isJ at_ put _ ih =>
    simp only [List.length_cons] at room
    have fits := fit x (by simp)
    obtain ⟨_,_,_,_,look',run_,found,keep⟩ := gnu_same honest st (by omega) x fits (mine x (by simp)) rem
    rw [look] at look'
    obtain ⟨rfl,rfl,rfl⟩ : _ ∧ _ ∧ _ := by simpa using look'
    obtain ⟨next,size,grows⟩ := next_stands StoreGnu.gnu_rule st (by omega) fits run_ isJ at_ (run_took (trim x (by simp)) put)
    exact .cons run_ isJ at_ put (ih next (keep.grows grows) (by omega) (fun y m => fit y (by simp [m])) (fun y m => trim y (by simp [m])) fun y m => mine y (by simp [m]))

theorem lld_filled (honest : Honest σ names) {hinted : HintedSections} {recent : runs.Recent} {out last : OutSecs} {xs : List Item}
    {ps : List (OutputSectionId × Std.U64)} (f : LldRuns hinted recent out xs ps last) {past : List Place} (st : Stands StoreLld.lld out past)
    (hints : Hints hinted out) (rem : Remembers names recent out) (room : out.secs.val.length + xs.length < 2^32)
    (fit : ∀ x ∈ xs, StoreLld.lld.Fit x) (trim : ∀ x ∈ xs, Trim true x) (mine : ∀ x ∈ xs, names x.called) : Filled StoreLld.lld Put out xs ps last := by
  induction f generalizing past with
  | nil => exact .nil _
  | @cons hinted hinted' recent recent' out mid last x xs i j o s s' ps look isJ at_ put _ ih =>
    simp only [List.length_cons] at room
    have fits := fit x (by simp)
    obtain ⟨_,_,_,_,_,look',run_,found,keep,keep'⟩ := lld_same honest st (by omega) x fits (mine x (by simp)) hints rem
    rw [look] at look'
    obtain ⟨rfl,rfl,rfl,rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa using look'
    obtain ⟨next,size,grows⟩ := next_stands StoreLld.lld_rule st (by omega) fits run_ isJ at_ (run_took (trim x (by simp)) put)
    exact .cons run_ isJ at_ put (ih next (keep.grows grows) (keep'.grows grows) (by omega) (fun y m => fit y (by simp [m]))
      (fun y m => trim y (by simp [m])) fun y m => mine y (by simp [m]))

/-- Every section holds its runs in the order of the link. -/
theorem gnu_runs (honest : Honest σ names) {recent : runs.Recent} {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)}
    (new : runs.Recent.new = ok recent) (f : GnuRuns recent out xs ps last) (start : Start out) (room : xs.length < 2^32)
    (fit : ∀ x ∈ xs, StoreGnu.gnu.Fit x) (trim : ∀ x ∈ xs, Trim false x) (mine : ∀ x ∈ xs, names x.called) : Laid StoreGnu.gnu last (places xs ps) := by
  obtain ⟨recent',new',rem⟩ := new_remembers honest out
  cases (by simpa using new.symm.trans new' : recent = recent')
  exact filled_laid StoreGnu.gnu_rule (gnu_filled honest f (start_stands start) rem (by simpa [start.1] using room) fit trim mine) start room fit
    fun x m _ _ _ => run_took (trim x m)

theorem lld_runs (honest : Honest σ names) {hinted : HintedSections} {recent : runs.Recent} {out last : OutSecs} {xs : List Item}
    {ps : List (OutputSectionId × Std.U64)} (new : runs.Recent.new = ok recent) (newHints : HintedSections.new = ok hinted)
    (f : LldRuns hinted recent out xs ps last) (start : Start out) (room : xs.length < 2^32) (fit : ∀ x ∈ xs, StoreLld.lld.Fit x)
    (trim : ∀ x ∈ xs, Trim true x) (mine : ∀ x ∈ xs, names x.called) : Laid StoreLld.lld last (places xs ps) := by
  obtain ⟨recent',new',rem⟩ := new_remembers honest out
  cases (by simpa using new.symm.trans new' : recent = recent')
  obtain ⟨hinted',newHints',hints⟩ := new_hints out
  cases (by simpa using newHints.symm.trans newHints' : hinted = hinted')
  exact filled_laid StoreLld.lld_rule (lld_filled honest f (start_stands start) hints rem (by simpa [start.1] using room) fit trim mine) start room fit
    fun x m _ _ _ => run_took (trim x m)

#print axioms run_took
#print axioms gnu_runs
#print axioms lld_runs
end RunLoop
