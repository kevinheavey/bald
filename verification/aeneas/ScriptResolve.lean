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

/-- The lists of files. -/
def lists (cs : List Command) : List (Bool × List Name) := cs.filterMap fun
  | .files g ns => some (g,ns)
  | _ => none

/-- The reference opens the files of one list, one after the other. -/
def Items (files : Files) (k : Nat) (flags : Flags) (script : String) : ScriptSource.State → List Name → ScriptSource.State → List Argument → Prop
  | s,[],t,xs => t = s ∧ xs = []
  | s,n::ns,t,xs => ∃ p m ys zs, (scriptPath s script n.text n.quoted flags.static : Snapshot _).run files = .ok p ∧
      (ScriptSource.resolve k s {flags with searched := true, asNeeded := flags.asNeeded || n.needed} p : Snapshot _).run files = .ok (m,ys) ∧
      Items files k flags script m ns t zs ∧ xs = ys ++ zs

/-- Without `--chroot` a script is read where it was found. Bald has that option in LLD mode alone. -/
theorem below_empty (path : String) : below "" path = path := by
  unfold below
  split
  · exact String.empty_append
  · rfl

/-- Nothing that decides on later inputs has changed, and at most more scripts were read. -/
def Same (s t : ScriptSource.State) : Prop := t.dirs = s.dirs ∧ t.sysroot = s.sysroot ∧ t.inputs = s.inputs ∧ t.startup = s.startup ∧
  t.wanted = s.wanted ∧ t.closed = s.closed ∧ t.chroot = s.chroot ∧
  s.scripts.size ≤ t.scripts.size

theorem Same.refl (s : ScriptSource.State) : Same s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.le_refl _⟩
theorem Same.trans {s t u : ScriptSource.State} (a : Same s t) (b : Same t u) : Same s u := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := b
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,a8.trans b8⟩

/-- Only the search directories can have changed. -/
def Kept (s t : ScriptSource.State) : Prop := Same {s with dirs := t.dirs} t

theorem Kept.refl (s : ScriptSource.State) : Kept s s := Same.refl s
theorem Same.kept {s t : ScriptSource.State} (h : Same s t) : Kept s t := ⟨rfl,h.2⟩
theorem Kept.trans {s t u : ScriptSource.State} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨rfl,(Same.trans (s := {s with dirs := t.dirs}) (t := t) (u := {u with dirs := t.dirs}) a ⟨rfl,b.2⟩).2⟩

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

theorem constraint_step {files : Files} {s t : ScriptSource.State} {kind : String} {names : List String}
    (h : (constraint s kind names : Snapshot _).run files = .ok t) : Same s t := by
  have one {title : String} {t : ScriptSource.State} (h : (Disk.lift (constrain s title) : Snapshot _).run files = .ok t) : Same s t := by
    have h : constrain s title = .ok t := by
      cases e : constrain s title with
      | ok u => rw [e] at h; exact h
      | error u => rw [e] at h; cases h
    unfold constrain at h
    split at h
    · split at h
      · cases h; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩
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

theorem fold_keeps {α σ : Type} {files : Files} {f : σ → α → Snapshot σ} (I : σ → Prop)
    (step : ∀ st a r, I st → (f st a).run files = .ok r → I r) (xs : List α) {st out : σ} (start : I st)
    (run : (xs.foldlM f st : Snapshot σ).run files = .ok out) : I out := by
  induction xs generalizing st with
  | nil => cases run; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨r,one,more⟩ := bound_run run
    exact ih (step _ _ _ start one) more

/-- The commands of a script change at most the search directories, and so do the scripts that it includes. -/
theorem gather_kept {files : Files} {k : Nat} (cs : List Command) {s t : ScriptSource.State} {out : List Command}
    (h : (gather k s cs : Snapshot _).run files = .ok (t,out)) : Kept s t := by
  induction k generalizing cs s t out with
  | zero => cases h
  | succ k deep =>
  unfold gather at h
  refine fold_keeps (fun st => Kept s st.1) ?_ cs (Kept.refl s) h
  rintro ⟨m,acc⟩ c r same one
  dsimp only at same one
  refine Kept.trans same ?_
  cases c with
  | dir => cases one; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩
  | «include» n =>
    dsimp only at one
    split at one
    · obtain ⟨_,no,_⟩ := bound_run one
      cases no
    obtain ⟨p,_,one⟩ := bound_run one
    obtain ⟨text,_,one⟩ := bound_run one
    split at one
    swap
    · cases one
    split at one
    swap
    · cases one
    obtain ⟨⟨m',more'⟩,inner,one⟩ := bound_run one
    cases one
    exact Kept.trans (t := {m with scripts := m.scripts.push (below m.chroot p)}) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩ (deep _ inner)
  | _ => cases one; exact Kept.refl _

/-- Only the search directories can change on the way to the files. -/
theorem kept {files : Files} {k : Nat} {s t : ScriptSource.State} {flags : Flags} {path : String} {xs : List Argument}
    (h : (ScriptSource.resolve k s flags path : Snapshot _).run files = .ok (t,xs)) : Kept s t := by
  induction k generalizing s t flags path xs with
  | zero => cases h
  | succ k ih =>
  unfold ScriptSource.resolve at h
  obtain ⟨a,_,h⟩ := bound_run h
  cases a with
  | none => cases h; exact Kept.refl _
  | some src =>
  dsimp only at h
  split at h
  · obtain ⟨_,no,_⟩ := bound_run h
    cases no
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  obtain ⟨⟨start,cs⟩,gathered,h⟩ := bound_run h
  have first : Kept s start := Kept.trans (t := {s with scripts := s.scripts.push (below s.chroot path)}) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩ (gather_kept _ gathered)
  obtain ⟨⟨t',o⟩,loop,h⟩ := bound_run h
  cases h
  refine loop_keeps (fun st => Kept s st.1) ?_ _ first loop
  rintro c ⟨m,o⟩ r same one
  dsimp only at same one
  cases c with
  | files g ns =>
    obtain ⟨⟨m',ys⟩,inner,one⟩ := bound_run one
    cases one
    refine loop_keeps (σ := ScriptSource.State × Array Argument) (fun st => Kept s st.1) ?_ ns (st := (m,#[])) (out := (m',ys)) same inner
    rintro n ⟨u,_⟩ r same one
    obtain ⟨p,_,one⟩ := bound_run one
    obtain ⟨⟨u',_⟩,opened,one⟩ := bound_run one
    cases one
    exact Kept.trans same (ih opened)
  | format | arch | target =>
    dsimp only at one
    split at one
    · obtain ⟨_,no,_⟩ := bound_run one; cases no
    · obtain ⟨u,set,one⟩ := bound_run one
      cases one
      exact Kept.trans same (constraint_step set).kept
  | dir | «include» => cases one; exact same
  | assert v m =>
    dsimp only at one
    split at one
    · obtain ⟨_,no,_⟩ := bound_run one; cases no
    · cases one; exact same

/-- The machine that libraries are searched for stays. -/
theorem wanted_same {files : Files} {k : Nat} {s t : ScriptSource.State} {flags : Flags} {path : String} {xs : List Argument}
    (h : (ScriptSource.resolve k s flags path : Snapshot _).run files = .ok (t,xs)) : t.wanted = s.wanted := (kept h).2.2.2.2.1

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

/-- The one name of the architecture x86-64 that OUTPUT_ARCH takes. -/
theorem fits_x64 {files : Files} {s t : ScriptSource.State} {n : String} (key : target n = some SystemLink.Machine.x86.key)
    (h : (constraint s "OUTPUT_ARCH" [n] : Snapshot _).run files = .ok t) : n = x64 := by
  have elf : ¬ n.startsWith "elf" = true := by
    intro elf
    change ((if n.startsWith "elf" = true then do
        Disk.fail "invalid OUTPUT_ARCH"
        Disk.lift (constrain s n)
      else Disk.lift (constrain s n)) : Snapshot _).run files = _ at h
    rw [ite_eq_left elf] at h
    cases h
  unfold target at key
  split at key
  all_goals first
  | rfl
  | (exact absurd key (by decide))
  | (exact absurd (by decide +kernel) elf)

/-- **The reference on a library script.** It opens the files of each command, in order. -/
theorem resolved {files : Files} {k : Nat} {s s' : ScriptSource.State} {flags : Flags} {path : String} {xs : List Argument} {src : String}
    (h : (ScriptSource.resolve (k+1) s flags path : Snapshot _).run files = .ok (s',xs)) (native : s.wanted = .x86) (plain : s.chroot = "")
    (text : (libraryScript path : Snapshot _).run files = .ok (some src)) :
    s.scripts.size < scriptFiles ∧ ∃ ts cs m out, libraryWords src = some ts ∧ commands ts.length ts = some cs ∧
      (gather 64 {s with scripts := s.scripts.push path} cs : Snapshot _).run files = .ok (m,out) ∧ (∀ c ∈ out, known c = true) ∧
      Opened files k flags path m (lists out) s' xs := by
  unfold ScriptSource.resolve at h
  obtain ⟨t,a,h⟩ := bound_run h
  have there : below s.chroot path = path := by rw [plain,below_empty]
  rw [there,text] at a
  cases a
  dsimp only at h
  split at h
  · obtain ⟨_,no,_⟩ := bound_run h
    cases no
  rename_i seats
  cases e : libraryWords src with
  | none => rw [e] at h; cases h
  | some ts =>
  simp only [e] at h
  cases e' : commands ts.length ts with
  | none => rw [e'] at h; cases h
  | some cs =>
  simp only [e'] at h
  obtain ⟨⟨start,out⟩,gathered,h⟩ := bound_run h
  rw [there] at gathered
  have native : start.wanted = .x86 := (gather_kept _ gathered).2.2.2.2.1.trans native
  obtain ⟨⟨t,o⟩,loop,h⟩ := bound_run h
  cases h
  refine ⟨Nat.lt_of_not_le seats,ts,cs,start,out,rfl,e',gathered,?_⟩
  -- One command.
  have all (cs : List Command) (f : Command → ScriptSource.State × Array Argument →
        Snapshot (ForInStep (ScriptSource.State × Array Argument)))
      (step : ∀ c st r, st.1.wanted = .x86 → (f c st).run files = .ok r → known c = true ∧ match c with
        | .files g ns => ∃ m ys, Items files k flags path st.1 ns m ys ∧ r = .yield (m,if g && !flags.whole then st.2.push (.group ys) else st.2 ++ ys.toArray)
        | _ => ∃ m, Same st.1 m ∧ r = .yield (m,st.2))
      {s t : ScriptSource.State} {acc out : Array Argument} (native : s.wanted = .x86)
      (run : (forIn cs (s,acc) f : Snapshot _).run files = .ok (t,out)) :
      (∀ c ∈ cs, known c = true) ∧ ∃ ys, Opened files k flags path s (lists cs) t ys ∧ out = acc ++ ys.toArray := by
    clear * - step native run
    induction cs generalizing s acc with
    | nil => cases run; exact ⟨by simp,[],⟨Same.refl _,rfl⟩,by simp⟩
    | cons c cs ih =>
      rw [List.forIn_cons] at run
      obtain ⟨r,one,more⟩ := bound_run run
      obtain ⟨is_known,what⟩ := step c _ r native one
      cases c with
      | files g ns =>
        obtain ⟨m,ys,items,rfl⟩ := what
        obtain ⟨knowns,zs,opened,e⟩ := ih ((items_wanted ns items).trans native) more
        refine ⟨by simpa [is_known] using knowns,_,⟨s,m,ys,zs,Same.refl _,items,opened,rfl⟩,?_⟩
        rw [e]
        split <;> simp
      | _ =>
        obtain ⟨m,same,rfl⟩ := what
        obtain ⟨knowns,zs,opened,e⟩ := ih (same.2.2.2.2.1.trans native) more
        exact ⟨List.forall_mem_cons.mpr ⟨is_known,knowns⟩,zs,opened.later same,e⟩
  have found := by
    refine all out _ ?_ (acc := #[]) ?_ loop
    swap
    · exact native
    · rintro c ⟨m,o⟩ r native one
      dsimp only at native one ⊢
      cases c with
      | files g ns =>
        obtain ⟨⟨m',ys⟩,inner,one⟩ := bound_run one
        obtain ⟨zs,items,rfl⟩ := items_run ns inner
        rw [there] at items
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
      | arch n =>
        dsimp only at one
        split at one
        · obtain ⟨_,no,_⟩ := bound_run one; cases no
        · rename_i fit
          obtain ⟨u,set,one⟩ := bound_run one
          cases one
          exact ⟨by simpa [known] using fits_x64 (by simpa [native] using fit) set,u,constraint_step set,rfl⟩
      | target n =>
        dsimp only at one
        split at one
        · obtain ⟨_,no,_⟩ := bound_run one; cases no
        · rename_i fit
          obtain ⟨u,set,one⟩ := bound_run one
          cases one
          exact ⟨by simpa [known] using fits_x86 (by simpa [native] using fit),u,constraint_step set,rfl⟩
      | dir | «include» => cases one; exact ⟨rfl,m,Same.refl _,rfl⟩
      | assert v message =>
        dsimp only at one
        split at one
        · obtain ⟨_,no,_⟩ := bound_run one; cases no
        · rename_i holds
          cases one
          exact ⟨by simpa [known] using holds,m,Same.refl _,rfl⟩
  obtain ⟨knowns,ys,opened,e⟩ := found
  refine ⟨knowns,?_⟩
  rw [e]
  simpa using opened

#print axioms resolved
end ScriptResolve
