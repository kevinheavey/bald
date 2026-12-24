import ScriptLists
import LinkReferenceScriptSource

/-! The reference opens the files that the commands of a library script name. -/
open LinkReference.ScriptSource LinkReference ScriptLists
open LinkReference.LibraryScript (Token Name Command word commands)
open CoreLink (Files Snapshot Disk)
open Relr.Dynamic
open LinkObjects (ResultOf)
namespace ScriptResolve

theorem bound_run {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β}
    (h : (x >>= f).run files = .ok y) : ∃ v, x.run files = .ok v ∧ (f v).run files = .ok y := CoreLink.bind_ok.mp h

/-- The reference opens the files of one list, one after the other. -/
def Items (files : Files) (k : Nat) (flags : Flags) (script : String) : ScriptSource.State → List Name → ScriptSource.State → List Argument → Prop
  | s,[],t,xs => t = s ∧ xs = []
  | s,n::ns,t,xs => ∃ p m ys zs, (scriptPath s script n.text n.quoted flags.static : Snapshot _).run files = .ok p ∧
      (ScriptSource.resolve k s {flags with searched := true, asNeeded := flags.asNeeded || n.needed} p : Snapshot _).run files = .ok (m,ys) ∧
      Items files k flags script m ns t zs ∧ xs = ys ++ zs

/-- Nothing that decides on later inputs. -/
def Same (s t : ScriptSource.State) : Prop := t.dirs = s.dirs ∧ t.sysroot = s.sysroot ∧ t.inputs = s.inputs ∧ t.startup = s.startup ∧
  t.wanted = s.wanted

theorem Same.refl (s : ScriptSource.State) : Same s s := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem Same.trans {s t u : ScriptSource.State} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.1.trans a.2.2.2.1,b.2.2.2.2.trans a.2.2.2.2⟩

/-- The lists, one after the other. GROUP makes a bracket. A format may stand in front of each. -/
def Opened (files : Files) (k : Nat) (flags : Flags) (script : String) : ScriptSource.State → List (Bool × List Name) →
    ScriptSource.State → List Argument → Prop
  | s,[],t,xs => Same s t ∧ xs = []
  | s,(g,ns)::cs,t,xs => ∃ s0 m ys zs, Same s s0 ∧ Items files k flags script s0 ns m ys ∧ Opened files k flags script m cs t zs ∧
      xs = (if g && !flags.whole then [.group ys] else ys) ++ zs

theorem Opened.later {files : Files} {k : Nat} {flags : Flags} {script : String} {s s1 t : ScriptSource.State} {cs : List (Bool × List Name)}
    {xs : List Argument} (same : Same s s1) (h : Opened files k flags script s1 cs t xs) : Opened files k flags script s cs t xs := by
  cases cs with
  | nil => exact ⟨same.trans h.1,h.2⟩
  | cons c cs =>
    obtain ⟨s0,m,ys,zs,a,rest⟩ := h
    exact ⟨s0,m,ys,zs,same.trans a,rest⟩

theorem items_run {files : Files} {k : Nat} {flags : Flags} {path : String} (ns : List Name) {s t : ScriptSource.State}
    {acc out : Array Argument}
    (h : (forIn ns (s,acc) (fun (x : Name) (st : ScriptSource.State × Array Argument) => do
        let p ← scriptPath st.1 path x.text x.quoted flags.static
        let r ← ScriptSource.resolve k st.1 {flags with searched := true, asNeeded := flags.asNeeded || x.needed} p
        pure (ForInStep.yield (r.1,st.2 ++ r.2.toArray))) : Snapshot _).run files = .ok (t,out)) :
    ∃ ys, Items files k flags path s ns t ys ∧ out = acc ++ ys.toArray := by
  induction ns generalizing s acc with
  | nil =>
    cases h
    exact ⟨[],⟨rfl,rfl⟩,by simp⟩
  | cons n ns ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r,one,more⟩ := bound_run h
    obtain ⟨p,found,one⟩ := bound_run one
    obtain ⟨⟨m,ys⟩,opened,one⟩ := bound_run one
    cases one
    obtain ⟨zs,rest,e⟩ := ih more
    exact ⟨ys ++ zs,⟨p,m,ys,zs,found,opened,rest,rfl⟩,by rw [e]; simp⟩

theorem constraint_step {files : Files} {s t : ScriptSource.State} {names : List String}
    (h : (constraint s "OUTPUT_FORMAT" names : Snapshot _).run files = .ok t) : Same s t := by
  have one {title : String} {t : ScriptSource.State} (h : (Disk.lift (constrain s title) : Snapshot _).run files = .ok t) : Same s t := by
    have h : constrain s title = .ok t := by
      cases e : constrain s title with
      | ok u => rw [e] at h; exact h
      | error u => rw [e] at h; cases h
    unfold constrain at h
    split at h
    · split at h
      · cases h; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      · cases h
    · cases h
  unfold constraint at h
  split at h
  all_goals first
  | (split at h
     · cases h
     · exact one h)
  | (cases h)

/-- What holds before and after each step of a loop. -/
theorem loop_keeps {α σ : Type} {files : Files} {f : α → σ → Snapshot (ForInStep σ)} (I : σ → Prop)
    (step : ∀ a st r, I st → (f a st).run files = .ok r → I r.value) (xs : List α) {st out : σ} (start : I st)
    (run : (forIn xs st f : Snapshot σ).run files = .ok out) : I out := by
  induction xs generalizing st with
  | nil => cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,one,more⟩ := bound_run run
    have next := step _ _ _ start one
    cases r with
    | done => cases more; exact next
    | yield => exact ih next more

theorem constraint_wanted {files : Files} {s t : ScriptSource.State} {kind : String} {names : List String}
    (h : (constraint s kind names : Snapshot _).run files = .ok t) : t.wanted = s.wanted := by
  have one {title : String} {t : ScriptSource.State} (h : (Disk.lift (constrain s title) : Snapshot _).run files = .ok t) : t.wanted = s.wanted := by
    have h : constrain s title = .ok t := by
      cases e : constrain s title with
      | ok u => rw [e] at h; exact h
      | error u => rw [e] at h; cases h
    unfold constrain at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  unfold constraint at h
  split at h
  all_goals first
  | (split at h
     · cases h
     · exact one h)
  | (cases h)

/-- The machine that libraries are searched for stays. -/
theorem wanted_same {files : Files} {k : Nat} {s t : ScriptSource.State} {flags : Flags} {path : String} {xs : List Argument}
    (h : (ScriptSource.resolve k s flags path : Snapshot _).run files = .ok (t,xs)) : t.wanted = s.wanted := by
  induction k generalizing s t flags path xs with
  | zero => cases h
  | succ k ih =>
  unfold ScriptSource.resolve at h
  obtain ⟨a,_,h⟩ := bound_run h
  cases a with
  | none => cases h; rfl
  | some src =>
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨_,_,h⟩ := bound_run h
  split at h
  swap
  · cases h
  obtain ⟨⟨t',o⟩,loop,h⟩ := bound_run h
  cases h
  refine loop_keeps (fun st => st.1.wanted = s.wanted) ?_ _ ?_ loop
  · rintro c ⟨m,o⟩ r same one
    dsimp only at same one
    cases c with
    | files g ns =>
      obtain ⟨⟨m',ys⟩,inner,one⟩ := bound_run one
      cases one
      refine loop_keeps (σ := ScriptSource.State × Array Argument) (fun st => st.1.wanted = s.wanted) ?_ ns (st := (m,#[])) (out := (m',ys)) same inner
      rintro n ⟨u,_⟩ r same one
      obtain ⟨p,_,one⟩ := bound_run one
      obtain ⟨⟨u',_⟩,opened,one⟩ := bound_run one
      cases one
      exact (ih opened).trans same
    | format ns =>
      dsimp only at one
      split at one
      · obtain ⟨_,no,_⟩ := bound_run one; cases no
      · obtain ⟨u,set,one⟩ := bound_run one
        cases one
        exact (constraint_wanted set).trans same
    | arch | target =>
      obtain ⟨u,set,one⟩ := bound_run one
      cases one
      exact (constraint_wanted set).trans same
    | dir => cases one; exact same
    | assert v m =>
      dsimp only at one
      split at one
      · obtain ⟨_,no,_⟩ := bound_run one; cases no
      · cases one; exact same
  · rfl

theorem items_wanted {files : Files} {k : Nat} {flags : Flags} {path : String} (ns : List Name) {s t : ScriptSource.State} {ys : List Argument}
    (h : Items files k flags path s ns t ys) : t.wanted = s.wanted := by
  induction ns generalizing s ys with
  | nil => rw [h.1]
  | cons n ns ih =>
    obtain ⟨_,m,_,_,_,opened,rest,_⟩ := h
    exact (ih rest).trans (wanted_same opened)

/-- The one name of the format of x86-64. -/
theorem fits_x86 {title : String} (h : fitsName .x86 title = true) : title = x86 := by
  simp only [fitsName,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨elf,h⟩ := h
  unfold target at h
  split at h
  all_goals first
  | rfl
  | (exact absurd h (by decide))
  | (exact absurd elf (by decide +kernel))

def plain : Command → Bool
  | .files _ _ | .format _ => true
  | _ => false

/-- The scripts that Bald's small reader covers: they have no commands other than INPUT, GROUP and OUTPUT_FORMAT. -/
def Plain (src : String) : Prop := ∀ ts, libraryWords src = some ts → word "INCLUDE" ∉ ts ∧ ∀ cs, commands ts.length ts = some cs → ∀ c ∈ cs, plain c = true

theorem spliced_same {files : Files} {dirs : List String} {k : Nat} {ts : List Token} (h : word "INCLUDE" ∉ ts)
    {out : List Token × List String} (run : (spliced dirs (k+1) ts : Snapshot _).run files = .ok out) : out = (ts,[]) := by
  have none_ : ts.idxOf? (word "INCLUDE") = none := List.idxOf?_eq_none_iff.mpr h
  unfold spliced at run
  simp only [none_] at run
  cases run
  rfl

/-- **The reference on a library script.** It opens the files of each command, in order. -/
theorem resolved {files : Files} {k : Nat} {s s' : ScriptSource.State} {flags : Flags} {path : String} {xs : List Argument} {src : String}
    (h : (ScriptSource.resolve (k+1) s flags path : Snapshot _).run files = .ok (s',xs)) (native : s.wanted = .x86)
    (text : (libraryScript path : Snapshot _).run files = .ok (some src)) (plain : Plain src) :
    ∃ ts cs, libraryWords src = some ts ∧ commands ts.length ts = some cs ∧ (∀ c ∈ cs, known c = true) ∧ Opened files k flags path s (lists cs) s' xs := by
  unfold ScriptSource.resolve at h
  obtain ⟨t,a,h⟩ := bound_run h
  rw [text] at a
  cases a
  dsimp only at h
  cases e : libraryWords src with
  | none => rw [e] at h; cases h
  | some ts =>
  obtain ⟨single,simple⟩ := plain ts e
  simp only [e] at h
  obtain ⟨_,included,h⟩ := bound_run h
  cases spliced_same single included
  dsimp only at h
  cases e' : commands ts.length ts with
  | none => rw [e'] at h; cases h
  | some cs =>
  have simple := simple cs e'
  simp only [e'] at h
  obtain ⟨⟨t,o⟩,loop,h⟩ := bound_run h
  cases h
  refine ⟨ts,cs,rfl,e',?_⟩
  -- One command.
  have all (cs : List Command) (simple : ∀ c ∈ cs, ScriptResolve.plain c = true) (f : Command → ScriptSource.State × Array Argument →
        Snapshot (ForInStep (ScriptSource.State × Array Argument)))
      (step : ∀ c st r, st.1.wanted = .x86 → ScriptResolve.plain c = true → (f c st).run files = .ok r → known c = true ∧ match c with
        | .files g ns => ∃ m ys, Items files k flags path st.1 ns m ys ∧ r = .yield (m,if g && !flags.whole then st.2.push (.group ys) else st.2 ++ ys.toArray)
        | _ => ∃ m, Same st.1 m ∧ r = .yield (m,st.2))
      {s t : ScriptSource.State} {acc out : Array Argument} (native : s.wanted = .x86)
      (run : (forIn cs (s,acc) f : Snapshot _).run files = .ok (t,out)) :
      (∀ c ∈ cs, known c = true) ∧ ∃ ys, Opened files k flags path s (lists cs) t ys ∧ out = acc ++ ys.toArray := by
    clear * - simple step native run
    induction cs generalizing s acc with
    | nil => cases run; exact ⟨by simp,[],⟨Same.refl _,rfl⟩,by simp⟩
    | cons c cs ih =>
      rw [List.forIn_cons] at run
      obtain ⟨r,one,more⟩ := bound_run run
      obtain ⟨is_known,what⟩ := step c _ r native (simple c (by simp)) one
      have simple' : ∀ c ∈ cs, ScriptResolve.plain c = true := fun c m => simple c (by simp [m])
      cases c with
      | files g ns =>
        obtain ⟨m,ys,items,rfl⟩ := what
        obtain ⟨knowns,zs,opened,e⟩ := ih simple' ((items_wanted ns items).trans native) more
        refine ⟨by simpa [is_known] using knowns,_,⟨s,m,ys,zs,Same.refl _,items,opened,rfl⟩,?_⟩
        rw [e]
        split <;> simp
      | format ns =>
        obtain ⟨m,same,rfl⟩ := what
        obtain ⟨knowns,zs,opened,e⟩ := ih simple' (same.2.2.2.2.trans native) more
        exact ⟨by simpa [is_known] using knowns,zs,opened.later same,e⟩
      | _ => cases is_known
  have found := by
    refine all cs simple _ ?_ (acc := #[]) ?_ loop
    swap
    · exact native
    · rintro c ⟨m,o⟩ r native simple one
      dsimp only at native one ⊢
      cases c with
      | files g ns =>
        obtain ⟨⟨m',ys⟩,inner,one⟩ := bound_run one
        obtain ⟨zs,items,rfl⟩ := items_run ns inner
        cases one
        exact ⟨rfl,m',zs,items,by simp⟩
      | format ns =>
        dsimp only at one
        split at one
        · obtain ⟨_,no,_⟩ := bound_run one; cases no
        · rename_i fit
          obtain ⟨u,set,one⟩ := bound_run one
          cases one
          refine ⟨?_,u,constraint_step set,rfl⟩
          cases ns with
          | nil => simp at fit
          | cons n ns => simpa [known,native] using fits_x86 (by simpa [native] using fit)
      | _ => cases simple
  obtain ⟨knowns,ys,opened,e⟩ := found
  refine ⟨knowns,?_⟩
  rw [e]
  have start : Same s {s with scripts := s.scripts.push path ++ #[]} := ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa using Opened.later start opened

#print axioms resolved
end ScriptResolve
