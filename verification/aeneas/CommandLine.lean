import CommandRead

/-! A whole command line: Bald's parser accepts every covered line that the
reference accepts, and the two agree at its end. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions CommandRead
namespace CommandLine
variable {σ : Type} [Foreign σ]

theorem noted_carries {s : State} {b : Bald σ} (h : Carries s b) (n : String) : Carries (noted s n) b :=
  ⟨⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,h.inputs.matched,
    h.inputs.depth,h.inputs.items⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader⟩

/-- Lines of files, options from the tables, and the words that those take. -/
inductive Covered : List String → Prop
  | nil : Covered []
  | file {w ws} : isFile w = true → Covered ws → Covered (w::ws)
  | scope {w o ws} : scopes.lookup w = some o → Covered ws → Covered (w::ws)
  | kept {w o ws} : sections.lookup w = some o → Covered ws → Covered (w::ws)
  | removal {w o ws} : removals.lookup w = some o → Covered ws → Covered (w::ws)
  | kind {w m ws} : kinds.lookup w = some m → Covered ws → Covered (w::ws)
  | value {w o x ws} : operands.lookup w = some o → Covered ws → Covered (w::x::ws)
  | keyword {w k ws} : (w,k) ∈ keywords → Covered ws → Covered ("-z"::w::ws)
  /-- The default for x86-64 on Linux, which a compiler still names. -/
  | machine {ws} : Covered ws → Covered ("-m"::"elf_x86_64"::ws)

/-- What Bald's loop does with such words: `push_file` for a file, and `step`,
which takes the words after an option from the same iterator, for the rest. -/
inductive Run : List Str → Bald σ → Bald σ → Prop
  | done {b} : Run [] b b
  | file {a args b i b'} : (∀ into : core.convert.Into Str (alloc.borrow.Cow Str String),
        into.into a = ok (.Borrowed a) → bald_args_state.InputState.push_file into b.input a = ok i) →
      Run args {b with input := i} b' → Run (a::args) b b'
  | option {a args b args' m b'} : Took a args b args' m → Run args' m b' → Run (a::args) b b'
  /-- That `z_option` of `bald-args-parse-b` only looks the word up in `Switch::parse` is an assumption. -/
  | keyword {a x args b switch on z b'} : Text a "-z" → bald_args_z_switches.Switch.parse x false = ok (some (switch,on)) →
      switch.set b.link.z on = ok z → Run args {b with link := {b.link with z}} b' → Run (a::x::args) b b'
  /-- That `emulation` changes only state that is not in `Bald` is an assumption. -/
  | machine {a x args b b'} : Text a "-m" → Text x "elf_x86_64" → Run args b b' → Run (a::x::args) b b'

theorem _root_.CommandOptions.Spare.less {b : Bald σ} {k n : Nat} (h : Spare b k) (le : n ≤ k) : Spare b n := by
  refine ⟨⟨?_,?_,?_,fun d gnu => ?_⟩,?_,?_⟩
  · have := h.inputs.inputs; omega
  · have := h.inputs.stack; omega
  · have := h.inputs.ordinal; omega
  · have := h.inputs.depth d gnu; omega
  · have := h.dirs; omega
  · have := h.forced; omega

/-- `change` keeps all but the inputs. -/
theorem changed_rest {o} {s t : State} (e : changed o s = .ok t) :
    t.job.kind = s.job.kind ∧ t.job.output = s.job.output ∧ t.job.options = s.job.options ∧
    t.job.explicitEntry = s.job.explicitEntry ∧ t.job.dirs = s.job.dirs ∧ t.job.gc = s.job.gc ∧
    t.job.frameHeader = s.job.frameHeader ∧ t.job.finish = s.job.finish ∧ t.job.loading = s.job.loading := by
  have add (s : State) (a) : (s.addInput a).job = {s.job with inputs := (added s.job.inputs s.groups a).1} := by
    rw [addInput_eq]
  obtain _ | _ | b | b | _ | _ | _ | _ := o
  all_goals
    simp only [changed] at e
    repeat' split at e
    all_goals first | exact (invalid_not e).elim | (cases e; simp [add])

theorem changed_carries {s t : State} {b : Bald σ} (h : Carries s b) {o} (e : changed o s = .ok t) {i stack}
    (inputs : Inputs t i stack) (dirs : i.lib_dirs = b.input.lib_dirs) :
    Carries t {b with input := i, stack := stack} := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := changed_rest e
  refine ⟨inputs,h.elf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e1]; exact h.kind
  · rw [e2]; exact h.output
  · have := h.entry
    unfold Start at this ⊢
    rw [e4,e3]; exact this
  · rw [e5]; simp only [dirs]; exact h.dirs
  · rw [e3]; exact h.forced
  · rw [e6]; exact h.gc
  · rw [e7]; exact h.header
  · rw [e8]; exact h.finish
  · rw [e9]; exact h.switches
  · rw [e9]; exact h.loader

theorem kind_only {w : String} {m} (h : (w,m) ∈ kinds) : scopes.lookup w = none ∧ sections.lookup w = none ∧
    operands.lookup w = none ∧ removals.lookup w = none ∧ modes.lookup w = some m ∧ m ≠ .Shared true ∧ ∀ c, m ≠ .Relocatable c := by
  simp only [kinds,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,nofun,nofun⟩

theorem value_only {w : String} {o} (h : (w,o) ∈ operands) : scopes.lookup w = none ∧ sections.lookup w = none ∧
    modes.lookup w = none ∧ removals.lookup w = none := by
  simp only [operands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem section_only {w : String} {o} (h : (w,o) ∈ sections) : scopes.lookup w = none := by
  simp only [sections,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals rfl

theorem removal_only {w : String} {o} (h : (w,o) ∈ removals) :
    scopes.lookup w = none ∧ sections.lookup w = none := by
  simp only [removals,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  all_goals exact ⟨rfl,rfl⟩

/-- Both programs leave out the same after one more option. -/
theorem removed_carries {s : State} {b : Bald σ} (h : Carries s b) (o : Removal) :
    Carries (gone s o) {b with common := removed b.common o, link := kept_names b.link o} := by
  have f := h.finish
  cases o <;>
    exact ⟨⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
      h.inputs.matched,h.inputs.depth,h.inputs.items⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,
      by simp only [gone,State.finishing,State.link,f]; rfl,h.switches,h.loader⟩

theorem then_ok {α β : Type} {x : LinkObjects.ResultOf α} {f : α → LinkObjects.ResultOf β} {t : β}
    (h : x >>= f = .ok t) : ∃ y, x = .ok y ∧ f y = .ok t := by
  cases x with
  | error m => cases h
  | ok y => exact ⟨y,rfl,h⟩

/-- Bald takes every covered line that the reference takes, and both then hold
the same inputs and options. -/
theorem runs {ws : List String} (covered : Covered ws) : ∀ {args : List Str} {s t : State} {b : Bald σ},
    List.Forall₂ Text args ws → parse s ws = .ok t → Carries s b → Spare b ws.length →
    ∃ b', Run args b b' ∧ Carries t b' ∧ t.groups = [] := by
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have picks {a w} (h : Text a w) : pick scopes a = scopes.lookup w ∧ pick sections a = sections.lookup w ∧
      pick modes a = modes.lookup w ∧ pick operands a = operands.lookup w ∧
      pick removals a = removals.lookup w :=
    ⟨pick_text (fun r m => (short_words.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.2.2 r m).trans max) h⟩
  have apart {b : Bald σ} {s : State} (h : Inputs s b.input b.stack) (t : State) (inputs : t.job.inputs = s.job.inputs)
      (rest : t.groups = s.groups ∧ t.flags = s.flags ∧ t.saved = s.saved ∧ t.lib = s.lib) : Inputs t b.input b.stack := by
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := h
    obtain ⟨groups,flags,saved,lib⟩ := rest
    exact ⟨a1,flags ▸ a2,a3,saved ▸ a4,a5,lib ▸ a6,lib ▸ a7,by rw [groups,lib]; exact a8,
      by rw [inputs,groups,lib]; exact a9⟩
  induction covered with
  | nil =>
    rintro args s t b ⟨⟩ e h r
    simp only [parse] at e
    split at e
    · exact (invalid_not e).elim
    · rename_i empty
      cases e
      exact ⟨b,.done,h,by simpa using empty⟩
  | @file w _ file _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    rw [read_file _ file] at e
    obtain ⟨x,v,made,pushed,inputs,room⟩ := push_ok' h.inputs r.inputs true (.file text file)
    have same : Carries (s.add w) {b with input := {b.input with inputs := v}} := by
      refine ⟨inputs,h.elf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [State.add,addInput_eq]
      exacts [h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader]
    obtain ⟨b',run,rest⟩ := ih texts e same ⟨room,(r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced⟩
    refine ⟨b',.file (fun into conv => ?_) run,rest⟩
    simp [bald_args_state.InputState.push_file,conv,made,pushed]
  | scope look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_scope (lookup_mem look)
    rw [read] at e
    obtain ⟨u,change_,e⟩ := then_ok e
    have h := noted_carries h n
    obtain ⟨i,stack,eq,inputs,room,dirs⟩ := change h.inputs r.inputs change_
    obtain ⟨b',run,rest⟩ := ih texts e (changed_carries h change_ inputs dirs)
      ⟨room,by simp only [dirs]; exact (r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced⟩
    exact ⟨b',.option (took_scope ((picks text).1.trans look) eq) run,rest⟩
  | @kept w o _ look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_section (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    have same : Carries (kept (noted s n) o) {b with layout := section_ b.layout o} := by
      rcases o with on | on | on | (_ | _ | _)
      · exact ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,rfl,h.header,h.finish,h.switches,h.loader⟩
      · exact ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,rfl,h.finish,h.switches,h.loader⟩
      · have f := h.finish
        refine ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,?_,h.switches,h.loader⟩
        simp only [kept,State.finishing,State.link,f]
        cases on <;> rfl
      all_goals exact ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader⟩
    obtain ⟨b',run,rest⟩ := ih texts e same ⟨less.inputs,less.dirs,less.forced⟩
    exact ⟨b',.option (took_section ((picks text).1.trans (section_only (lookup_mem look)))
      ((picks text).2.1.trans look)) run,rest⟩
  | @removal w o _ look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_removal (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    obtain ⟨p1,p2⟩ := removal_only (lookup_mem look)
    obtain ⟨q1,q2,_,_,q5⟩ := picks text
    obtain ⟨g,mode,_⟩ := h.kind
    obtain ⟨b',run,rest⟩ := ih texts e (removed_carries h o) ⟨less.inputs,less.dirs,less.forced⟩
    exact ⟨b',.option (took_removal (q1.trans p1) (q2.trans p2) (q5.trans look) mode h.elf.1) run,rest⟩
  | kind look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_kind (lookup_mem look)
    rw [read] at e
    obtain ⟨p1,p2,p3,p5,p4,plain⟩ := kind_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5⟩ := picks text
    have no := q4.trans p3
    have later : Later _ := ⟨q1.trans p1,q2.trans p2,q5.trans p5,free_none no⟩
    obtain ⟨m,took,same,spare⟩ := took_mode (ws := _) (noted_carries h n) (r.less (Nat.le_succ _)) later
      (q3.trans p4) plain
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',.option took run,rest⟩
  | value look _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨p1,p2,p3,p5⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5⟩ := picks text
    obtain ⟨m,took,same,spare⟩ := took_value (ws := _) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1)
      (q2.trans p2) (q3.trans p3) (q5.trans p5) (q4.trans look) value want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',.option took run,rest⟩
  | keyword known _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_keyword known] at e
    have less := r.less (Nat.le_add_right _ 2)
    obtain ⟨z,set_,same,packs⟩ := set_switch known h.switches
    obtain ⟨b',run,rest⟩ := ih (b := {b with link := {b.link with z}}) texts e
      ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,⟨h.elf.1,h.elf.2.1,packs ▸ h.elf.2.2⟩,h.kind,h.output,h.entry,h.dirs,
        h.forced,h.gc,h.header,h.finish,same,told_loader h.loader⟩ ⟨less.inputs,less.dirs,less.forced⟩
    exact ⟨b',.keyword text (keyword_found value known) set_ run,rest⟩
  | machine _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_machine] at e
    obtain ⟨b',run,rest⟩ := ih (b := b) texts e
      ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader⟩
      (r.less (Nat.le_add_right _ 2))
    exact ⟨b',.machine text value run,rest⟩

#print axioms runs
end CommandLine
