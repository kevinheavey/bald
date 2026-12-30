import PeLinkStages

/-! What Bald's settings for the headers of a PE file say, in the words of the claim. See clanker-docs/pe-link-claim.md.

`Headings` has what the command, a definition file and the objects ask of the headers, in plain types. `line` says what a command line gives, and
`ends` what the job of a link says in the end. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-- What Bald's parser holds about the headers. A size or an address that was not given has the parser's default. -/
structure Headings where
  /-- IMAGE_FILE_MACHINE_*. -/
  machine : Option Nat := none
  subsystem : Option Nat := none
  /-- The oldest Windows that the program runs on. -/
  version : Nat × Nat := (6,0)
  image : Nat × Nat := (0,0)
  base : Option Nat := none
  /-- Reserve, then commit. -/
  stack : Nat × Nat := (0x100000,0x1000)
  heap : Nat × Nat := (0x100000,0x1000)
  sectionAlign : Nat := 4096
  fileAlign : Nat := 512
  fixed : Bool := false
  large : Option Bool := none
  /-- Whether Windows may move the image, unless the command leaves that to `fixed`. -/
  moves : Option Bool := none
  entropy : Bool := true
  noExecute : Bool := true
  aware : Option Bool := none
  bind : Bool := true
  isolation : Bool := true
  /-- The image says that it has no exception handlers. -/
  unhandled : Bool := false
  deriving Repr, Inhabited, DecidableEq

namespace Headings

/-- A flag of the headers. -/
def bit (on : Bool) (n : Nat) : Nat := if on then n else 0

/-- IMAGE_DLLCHARACTERISTICS_* that these ask for in lld-link. -/
def protections (h : Headings) : Nat :=
  bit (h.moves.getD true) 0x40 + bit h.entropy 0x20 + bit h.noExecute 0x100 + bit (h.aware.getD true) 0x8000 + bit (!h.bind) 0x800 +
    bit (!h.isolation) 0x200 + bit h.unhandled 0x400

/-- **They ask for what the options of a command do,** as far as lld-link has read it. -/
structure Stands (h : Headings) (j : Job) : Prop where
  style : (j.style,j.bfd) = (.microsoft,false)
  machine : h.machine = j.machine.map Machine.code
  subsystem : h.subsystem = j.subsystem
  version : h.version = j.version
  image : h.image = j.image
  base : h.base.getD 0 = j.base
  /-- Zero is not a base that a command can ask for. -/
  given : h.base ≠ some 0
  stack : h.stack = j.stack
  heap : h.heap = j.heap
  sectionAlign : h.sectionAlign = j.sectionAlign
  fileAlign : h.fileAlign = j.fileAlign
  fixed : h.fixed = j.fixed
  large : h.large = j.large
  protections : h.protections = j.protections

theorem start : Stands {} Style.microsoft.job := by constructor <;> first | rfl | decide

private theorem flags : ∀ a b c d e f g on : Bool,
    let p (a b c d e f g : Bool) := bit a 0x40 + bit b 0x20 + bit c 0x100 + bit d 0x8000 + bit (!e) 0x800 + bit (!f) 0x200 + bit g 0x400
    let set (n : Nat) := if on then p a b c d e f g ||| n else p a b c d e f g - (p a b c d e f g &&& n)
    p on b c d e f g = set 0x40 ∧ p a on c d e f g = set 0x20 ∧ p a b on d e f g = set 0x100 ∧ p a b c on e f g = set 0x8000 ∧
      p a b c d (!on) f g = set 0x800 ∧ p a b c d e (!on) g = set 0x200 ∧ p a b c d e f on = set 0x400 := by decide +kernel

/-- A switch changes one of the protections. -/
theorem switched {h : Headings} {j : Job} (s : h.Stands j) (on : Bool) :
    ({h with moves := some on} : Headings).Stands (j.withFlag 0x40 on) ∧ ({h with entropy := on} : Headings).Stands (j.withFlag 0x20 on) ∧
    ({h with noExecute := on} : Headings).Stands (j.withFlag 0x100 on) ∧ ({h with aware := some on} : Headings).Stands (j.withFlag 0x8000 on) ∧
    ({h with bind := on} : Headings).Stands (j.withFlag 0x800 !on) ∧ ({h with isolation := on} : Headings).Stands (j.withFlag 0x200 !on) ∧
    ({h with unhandled := on} : Headings).Stands (j.withFlag 0x400 on) := by
  have f := flags (h.moves.getD true) h.entropy h.noExecute (h.aware.getD true) h.bind h.isolation h.unhandled on
  have f' := flags (h.moves.getD true) h.entropy h.noExecute (h.aware.getD true) h.bind h.isolation h.unhandled !on
  have p := s.protections
  unfold Headings.protections at p
  dsimp only at f f'
  rw [p] at f f'
  simp only [Bool.not_not] at f'
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    refine ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,?_⟩ <;>
    simp only [Headings.protections,Job.withFlag,Option.getD_some]
  · exact f.1
  · exact f.2.1
  · exact f.2.2.1
  · exact f.2.2.2.1
  · exact f'.2.2.2.2.1
  · exact f'.2.2.2.2.2.1
  · exact f.2.2.2.2.2.2

/-! ### One option after another -/

/-- What `/name:value` makes of them, with the name in lower case. None if the value is wrong. -/
def take (h : Headings) (name : String) (value : Option String) : Option Headings :=
  match name, value with
  | "machine", some v => match v.toLower with
    | "x64" | "amd64" => some {h with machine := some 0x8664}
    | "x86" | "i386" => some {h with machine := some 0x14c}
    | "arm64" => some {h with machine := some 0xaa64}
    | _ => none
  | "subsystem", some v => (({Style.microsoft.job with} : Job).setSubsystem v ',').toOption.map fun j =>
      {h with subsystem := j.subsystem, version := j.version}
  | "version", some v => (release v).toOption.map fun n => {h with image := n}
  | "base", some v => ((Link.number v).toOption.filter (· < 2^64)).map fun n => {h with base := some n}
  | "stack", some v => (readSizes (0,0x1000) v).toOption.map fun n => {h with stack := n}
  | "heap", some v => (readSizes (0,0x1000) v).toOption.map fun n => {h with heap := n}
  | "align", some v => ((Link.number v).toOption.filter (· < 2^32)).map fun n => {h with sectionAlign := n}
  | "filealign", some v => ((Link.number v).toOption.filter (· < 2^32)).map fun n => {h with fileAlign := n}
  | "noseh", none => some {h with unhandled := true}
  | "fixed", v => (choice v).map fun on => {h with fixed := on}
  | "largeaddressaware", v => (choice v).map fun on => {h with large := some on}
  | "dynamicbase", v => (choice v).map fun on => {h with moves := some on}
  | "highentropyva", v => (choice v).map fun on => {h with entropy := on}
  | "nxcompat", v => (choice v).map fun on => {h with noExecute := on}
  | "tsaware", v => (choice v).map fun on => {h with aware := some on}
  | "allowbind", v => (choice v).map fun on => {h with bind := on}
  | "allowisolation", v => (choice v).map fun on => {h with isolation := on}
  | _, _ => none

/-- Nothing about the headers differs. -/
def Alike (j k : Job) : Prop :=
  (k.style,k.bfd,k.filed) = (j.style,j.bfd,j.filed) ∧ k.machine = j.machine ∧ k.subsystem = j.subsystem ∧ k.version = j.version ∧ k.image = j.image ∧ k.base = j.base ∧ k.stack = j.stack ∧
    k.heap = j.heap ∧ k.sectionAlign = j.sectionAlign ∧ k.fileAlign = j.fileAlign ∧ k.fixed = j.fixed ∧ k.large = j.large ∧
    k.protections = j.protections

theorem Stands.alike {h : Headings} {j k : Job} (s : h.Stands j) (a : Alike j k) : h.Stands k := by
  obtain ⟨t,a,b,c,d,e,f,g,i,l,m,n,o⟩ := a
  exact ⟨(congrArg (fun t => (t.1,t.2.1)) t).trans s.style,by rw [a]; exact s.machine,b ▸ s.subsystem,c ▸ s.version,d ▸ s.image,e ▸ s.base,s.given,f ▸ s.stack,g ▸ s.heap,i ▸ s.sectionAlign,
    l ▸ s.fileAlign,m ▸ s.fixed,n ▸ s.large,o ▸ s.protections⟩

theorem Alike.rfl {j : Job} : Alike j j := ⟨.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _⟩

theorem Alike.trans {i j k : Job} (a : Alike i j) (b : Alike j k) : Alike i k := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩ := b
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,b8.trans a8,b9.trans a9,b10.trans a10,
    b11.trans a11,b12.trans a12,b13.trans a13⟩

private theorem fold {α : Type} {f : Job → α → Result Job} (one : ∀ j x k, f j x = .ok k → Alike j k) :
    ∀ {xs : List α} {j k : Job}, xs.foldlM f j = .ok k → Alike j k
  | [], j, k, h => by cases h; exact Alike.rfl
  | x :: xs, j, k, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨i,a,h⟩ := bind_ok.mp h
    exact (one _ _ _ a).trans (fold one h)

/-- Any option but those in `names` leaves the headers alone. -/
theorem other {j k : Job} {arg name : String} {value : Option String} {spelt : String → String} (is : splitOption arg = (name,value)) (no : headerNames.contains name = false)
    (h : microsoft j arg spelt = some (.ok k)) : Alike j k := by
  unfold microsoft at h
  rw [is] at h
  simp only [no,Bool.false_eq_true,ite_false] at h
  split at h
  all_goals first
    | (injection h with h; injection h with h; subst h; exact Alike.rfl)
    | (injection h with h; injection h with h; subst h; unfold Job.addDelayed; split <;> exact Alike.rfl)
    | (injection h with h; obtain ⟨_,_,h⟩ := bind_ok.mp h; injection h with h; subst h; exact Alike.rfl)
    | skip
  · injection h with h
    refine fold (fun j x k h => ?_) h
    split at h <;> first | (injection h with h; subst h; exact Alike.rfl) | skip
    split at h <;> first | (injection h with h; subst h; exact Alike.rfl) | cases h
  · injection h with h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    split at h
    · split at h <;> first | (injection h with h; subst h; exact Alike.rfl) | cases h
    · injection h with h; subst h; exact Alike.rfl
  · injection h with h
    split at h
    · injection h with h; subst h; exact Alike.rfl
    · cases h
  · split at h
    · injection h with h; injection h with h; subst h; exact Alike.rfl
    · cases h

private theorem label {r : Result α} {f : α → β} {b : β} (h : (do let x ← r; pure (f x) : Result β) = .ok b) : ∃ x, r = .ok x ∧ f x = b := by
  obtain ⟨x,a,h⟩ := bind_ok.mp h
  injection h with h
  exact ⟨x,a,h⟩

private theorem power_number {what v : String} {low high n : Nat} (h : Job.power what v low high = .ok n) : Link.number v = .ok n ∧ n ≤ high := by
  unfold Job.power at h
  obtain ⟨m,a,h⟩ := bind_ok.mp h
  obtain ⟨_,ok,h⟩ := bind_ok.mp h
  injection h with h
  subst h
  refine ⟨a,?_⟩
  exact Decidable.byContradiction fun no => by simp [require,no] at ok

/-- What the commit size was before does not matter if an option gives none. -/
private theorem sizes_commit {a b c : Nat} {v : String} {n : Nat × Nat} (h : readSizes (a,c) v = .ok n) : readSizes (b,c) v = .ok n := by
  unfold readSizes at h ⊢
  split at h <;> exact h

/-- What `/subsystem` sets does not depend on the rest of the job, but for the version if it gives none. -/
private theorem subsystem_exact {j k : Job} {v : String} (h : j.setSubsystem v ',' = .ok k) :
    ∃ n ver, (∀ i : Job, i.version = j.version → i.bfd = j.bfd → i.setSubsystem v ',' = .ok {i with subsystem := some n, version := ver}) ∧
      k = {j with subsystem := some n, version := ver} := by
  unfold Job.setSubsystem at h ⊢
  cases parts : fields v ',' with
  | nil => simp only [parts] at h; cases h
  | cons name rest =>
    simp only [parts] at h ⊢
    generalize e : (if j.bfd then subsystems.lookup name <|> (inBase 10 name.toList).filter fun n => subsystems.any (·.2 == n)
      else subsystems.lookup name.toLower) = found at h
    cases found with
    | none => cases h
    | some n =>
      dsimp only at h
      split at h
      · cases h; exact ⟨n,j.version,fun i same b => by simp only [b,e]; rw [← same]; rfl,rfl⟩
      · obtain ⟨ver,a,rfl⟩ := label h
        exact ⟨n,ver,fun i _ b => by simp only [b,e,a]; rfl,rfl⟩
      · cases h

/-- **An option about the headers does to Bald's settings what it does to those of the Lean linker.** -/
theorem taken {h : Headings} {j k : Job} {name : String} {value : Option String} (yes : headerNames.contains name = true)
    (s : h.Stands j) (run : headerOption (j.restart name) name value = some (.ok k)) :
    ∃ h', h.take name value = some h' ∧ h'.Stands k := by
  have sw := fun on => switched s on
  have micro : j.style = .microsoft := congrArg Prod.fst s.style
  simp only [headerNames,List.contains_eq_mem,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at yes
  rcases yes with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      simp only [take]
      split at run <;> first | (cases run; done) | skip
      all_goals
        rename_i e
        cases run
        simp only [e,Option.some.injEq,exists_eq_left']
        exact ⟨s.style,rfl,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      obtain ⟨n,ver,a,b⟩ := subsystem_exact run
      subst b
      simp only [take,a Style.microsoft.job (by simp [Job.restart,micro]) (congrArg Prod.snd s.style).symm,Except.toOption,Option.map_some,Option.some.injEq,
        exists_eq_left']
      exact ⟨s.style,s.machine,rfl,rfl,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      obtain ⟨n,a,rfl⟩ := label run
      simp only [take,a,Except.toOption,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨s.style,s.machine,s.subsystem,s.version,rfl,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      unfold Job.setBase at run
      obtain ⟨m,read,run⟩ := bind_ok.mp run
      obtain ⟨n,a,rfl⟩ := label run
      unfold Job.checkBase at a
      obtain ⟨_,ok,a⟩ := bind_ok.mp a
      injection a with a
      subst a
      have : 0 < m := by
        apply Nat.pos_of_ne_zero; intro z
        simp [require,z] at ok
      have small : m < 2^64 := Decidable.byContradiction fun big => by simp [require,show ¬m < 2^47 by omega] at ok
      simp only [take,read,Except.toOption,Option.filter_some,small,decide_true,ite_true,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,rfl,by simp; omega,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      obtain ⟨n,a,rfl⟩ := label run
      have a : readSizes (0,0x1000) v = .ok n := sizes_commit (by simpa [Job.restart,micro,Style.job] using a)
      simp only [take,a,Except.toOption,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,rfl,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      obtain ⟨n,a,rfl⟩ := label run
      have a : readSizes (0,0x1000) v = .ok n := sizes_commit (by simpa [Job.restart,micro,Style.job] using a)
      simp only [take,a,Except.toOption,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,rfl,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      obtain ⟨n,a,rfl⟩ := label run
      obtain ⟨read,most⟩ := power_number a
      simp only [take,read,Except.toOption,Option.filter_some,show n < 2^32 by omega,decide_true,ite_true,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,rfl,s.fileAlign,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => cases run
    | some v =>
      injection run with run
      obtain ⟨n,a,rfl⟩ := label run
      obtain ⟨read,most⟩ := power_number a
      simp only [take,read,Except.toOption,Option.filter_some,show n < 2^32 by omega,decide_true,ite_true,Option.map_some,Option.some.injEq,exists_eq_left']
      exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,rfl,s.fixed,s.large,s.protections⟩
  · cases value with
    | none => injection run with run; injection run with run; subst run; exact ⟨_,rfl,(sw true).2.2.2.2.2.2⟩
    | some v => cases run
  all_goals
    simp only [take]
    simp only [headerOption,Job.restart] at run
    cases c : choice value with
    | none => simp [c,switches,List.lookup] at run
    | some on =>
      simp [c,switches,List.lookup] at run
      subst run
      simp only [Option.map_some,Option.some.injEq,exists_eq_left']
      first
        | exact (sw on).1 | exact (sw on).2.1 | exact (sw on).2.2.1 | exact (sw on).2.2.2.1 | exact (sw on).2.2.2.2.1 | exact (sw on).2.2.2.2.2.1
        | exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,rfl,s.large,s.protections⟩
        | exact ⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,rfl,s.protections⟩
/-- What a word of the command line makes of them. -/
def word (h : Headings) (arg : String) : Option Headings :=
  if arg.startsWith "/" || arg.startsWith "-" then
    let (name,value) := splitOption arg
    if headerNames.contains name then h.take name value else some h
  else some h

private theorem restarted {j : Job} {name : String} (no : headerNames.contains name = false) : j.restart name = j := by
  unfold Job.restart
  split <;> first | rfl | simp [headerNames] at no

private theorem fold_line {f : Job → String → Result Job}
    (one : ∀ {h : Headings} {j arg k}, f j arg = .ok k → h.Stands j → ∃ h', h.word arg = some h' ∧ h'.Stands k) :
    ∀ {args : List String} {h : Headings} {j k : Job}, args.foldlM f j = .ok k → h.Stands j → ∃ h', args.foldlM word h = some h' ∧ h'.Stands k
  | [], h, j, k, run, s => by cases run; exact ⟨h,rfl,s⟩
  | arg :: args, h, j, k, run, s => by
    rw [List.foldlM_cons] at run
    obtain ⟨i,a,run⟩ := bind_ok.mp run
    obtain ⟨h1,b,s⟩ := one a s
    obtain ⟨h2,c,s⟩ := fold_line one run s
    exact ⟨h2,by rw [List.foldlM_cons,b]; exact c,s⟩

private theorem one_word {h : Headings} {j : Job} {arg : String} {k : Job} (step : (do
      let file := {j with inputs := j.inputs.push (.file arg false)}
      if arg.startsWith "/" || arg.startsWith "-" then
        match microsoft (j.restart (splitOption arg).1) arg with
        | some r => r
        | none =>
          if arg.startsWith "/" && (splitOption arg).1.contains '/' then return file
          throw s!"unsupported option {arg}"
      else return file : Result Job) = .ok k) (s : h.Stands j) : ∃ h', h.word arg = some h' ∧ h'.Stands k := by
  have same : ∀ {k : Job}, k = {j with inputs := j.inputs.push (.file arg false)} → h.Stands k := fun e => by
    subst e; exact s.alike ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold word
  cases marked : arg.startsWith "/" || arg.startsWith "-" with
  | false =>
    simp only [marked,Bool.false_eq_true,ite_false] at step ⊢
    cases step
    exact ⟨h,rfl,same rfl⟩
  | true =>
    simp only [marked,ite_true] at step ⊢
    cases is : splitOption arg with
    | mk name value =>
      simp only [is] at step ⊢
      cases mine : headerNames.contains name with
      | true =>
        simp only [ite_true]
        have only : microsoft (j.restart name) arg = headerOption (j.restart name) name value := by
          unfold microsoft; rw [is]; simp only [mine,ite_true]
        rw [only] at step
        cases r : headerOption (j.restart name) name value with
        | some r' => rw [r] at step; dsimp only at step; subst step; exact taken mine s r
        | none =>
          rw [r] at step
          dsimp only at step
          have slash : name.contains '/' = false := by
            simp only [headerNames,List.contains_eq_mem,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at mine
            rcases mine with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          simp only [slash,Bool.and_false,Bool.false_eq_true,ite_false] at step
          cases step
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [restarted mine] at step
        cases r : microsoft j arg with
        | some r' => rw [r] at step; dsimp only at step; subst step; exact ⟨h,rfl,s.alike (other is mine r)⟩
        | none =>
          rw [r] at step
          dsimp only at step
          split at step
          · cases step; exact ⟨h,rfl,same rfl⟩
          · cases step

/-- **What the headers get from a whole command line** for lld-link or Microsoft's linker is what its options say one after another. -/
theorem line {visual : Bool} {args : List String} {j : Job} (run : parseMicrosoft {Style.microsoft.job with visual} args = .ok j) :
    ∃ h, args.foldlM word ({} : Headings) = some h ∧ h.Stands j := by
  unfold parseMicrosoft at run
  dsimp only at run
  obtain ⟨k,a,run⟩ := bind_ok.mp run
  have began : ({} : Headings).Stands {({Style.microsoft.job with visual} : Job) with
      collect := ({Style.microsoft.job with visual} : Job).collect && !args.any fun arg =>
        (arg.startsWith "/" || arg.startsWith "-") && match splitOption arg with
          | ("debug",v) => (v.map String.toLower) != some "none"
          | _ => false} := start.alike ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨h,b,s⟩ := fold_line one_word a began
  refine ⟨h,b,?_⟩
  split at run <;> cases run
  · exact s.alike ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact s

/-! ### Objects and definition files -/

/-- What objects ask for in `.drectve`: a version of Windows, and parts of the stack size. -/
def directed (h : Headings) (version : Option (Nat × Nat)) (reserve commit : Option Nat) : Headings :=
  {h with version := version.getD h.version, stack := (reserve.getD h.stack.1,commit.getD h.stack.2)}

/-- What a definition file says. -/
structure Filed where
  base : Option Nat := none
  /-- Reserve, and perhaps commit. -/
  stack : Option (Nat × Option Nat) := none
  heap : Option (Nat × Option Nat) := none
  version : Option (Nat × Nat) := none

/-- `new` unless it is zero. -/
def nonzero (old new : Nat) : Nat := if new = 0 then old else new

def resize (old : Nat × Nat) (new : Option (Nat × Option Nat)) : Nat × Nat :=
  match new with
  | none => old
  | some (r,c) => (nonzero old.1 r,nonzero old.2 (c.getD 0))

/-- LLD takes each number of the file unless it is zero. -/
def filed (h : Headings) (f : Filed) : Headings :=
  {h with
    base := match f.base with | some n => if n = 0 then h.base else some n | none => h.base
    stack := resize h.stack f.stack, heap := resize h.heap f.heap
    image := match f.version with | some v => (nonzero h.image.1 v.1,nonzero h.image.2 v.2) | none => h.image}

/-- The parts of the stack size that a definition file has given. Objects no longer change them. -/
def marks (f : Filed) (before : Bool × Bool) : Bool × Bool :=
  match f.stack with
  | some (r,c) => (r != 0,c.any (· != 0))
  | none => before

private theorem kept {old new : Nat} : (if new == 0 then old else new) = nonzero old new := by
  unfold nonzero; by_cases z : new = 0 <;> simp [z]

/-- **A definition file does to Bald's settings what it does to those of the Lean linker.** -/
theorem defined {h : Headings} {j k : Job} {d : Definition} (s : h.Stands j) (run : define j d = .ok k) :
    (h.filed ⟨d.base,d.stack,d.heap,d.version⟩).Stands k ∧ k.filed = marks ⟨d.base,d.stack,d.heap,d.version⟩ j.filed := by
  have lld : j.bfd = false := congrArg Prod.snd s.style
  have micro : j.style = .microsoft := congrArg Prod.fst s.style
  unfold define at run
  simp only [lld,Bool.false_eq_true,ite_false] at run
  obtain ⟨b,base,run⟩ := bind_ok.mp run
  cases run
  unfold Job.rebase at base
  have based : b = ((h.filed ⟨d.base,d.stack,d.heap,d.version⟩).base.getD 0) ∧ (h.filed ⟨d.base,d.stack,d.heap,d.version⟩).base ≠ some 0 := by
    simp only [Headings.filed]
    cases e : d.base with
    | none => rw [e] at base; cases base; exact ⟨s.base.symm,s.given⟩
    | some n =>
      rw [e] at base
      dsimp only at base ⊢
      by_cases z : n = 0
      · simp only [z,beq_self_eq_true,ite_true] at base ⊢; cases base; exact ⟨s.base.symm,s.given⟩
      · simp only [beq_iff_eq,z,ite_false] at base ⊢
        unfold Job.checkBase at base
        obtain ⟨_,_,base⟩ := bind_ok.mp base
        cases base
        exact ⟨rfl,by simpa using z⟩
  refine ⟨⟨Prod.ext micro rfl,s.machine,s.subsystem,s.version,?_,based.1.symm,based.2,?_,?_,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩,?_⟩
  · simp only [Headings.filed,s.image]
    cases d.version <;> simp only [kept]
  · simp only [Headings.filed,s.stack]
    rcases d.stack with _ | ⟨_,_⟩ <;> simp only [kept,resize]
  · simp only [Headings.filed,s.heap]
    rcases d.heap with _ | ⟨_,_⟩ <;> simp only [kept,resize]
  · simp only [marks]
    cases d.stack <;> rfl

/-- What the objects have said so far. -/
structure Said where
  subsystem : Option Nat := none
  version : Option (Nat × Nat) := none
  reserve : Option Nat := none
  commit : Option Nat := none
  deriving Repr, DecidableEq

/-- What one word of `.drectve` says. LLD takes no other option about the headers there. -/
def Said.word (a : Said) (arg : String) : Option Said :=
  match splitOption arg with
  | ("subsystem",some v) => match fields v ',' with
    | [name] => (subsystems.lookup name.toLower).map fun n => {a with subsystem := some n}
    | [name,ver] => do return {a with subsystem := some (← subsystems.lookup name.toLower), version := some (← (release ver).toOption)}
    | _ => none
  | ("stack",some v) => match fields v ',' with
    | [r] => (Link.number r).toOption.map fun r => {a with reserve := some r}
    | [r,c] => do return {a with reserve := some (← (Link.number r).toOption), commit := some (← (Link.number c).toOption)}
    | _ => none
  | (name,_) => if headerNames.contains name then none else some a

/-- The settings of a command with what the objects say, before those of the definition file. -/
def under (h : Headings) (a : Said) : Headings :=
  directed {h with subsystem := a.subsystem <|> h.subsystem} a.version a.reserve a.commit

/-- The parts that the file gave stay, whatever the others are. -/
private theorem resized {f : Filed} {p s : Nat × Nat} (is : resize p f.stack = s) (q : Nat × Nat) :
    resize q f.stack = (if (marks f (false,false)).1 then s.1 else q.1,if (marks f (false,false)).2 then s.2 else q.2) := by
  subst is
  unfold marks
  generalize f.stack = x
  rcases x with _ | ⟨r,_ | c⟩
  · rfl
  · by_cases z : r = 0 <;> simp [resize,nonzero,z]
  · by_cases z : r = 0 <;> by_cases w : c = 0 <;> simp [resize,nonzero,z,w]

private theorem said {h : Headings} {f : Filed} {a a' : Said} {j k : Job} {arg : String} (s : ((h.under a).filed f).Stands j)
    (m : j.filed = marks f (false,false)) (run : directive j arg = .ok k) (word : a.word arg = some a') :
    ((h.under a').filed f).Stands k ∧ k.filed = marks f (false,false) := by
  have lld : j.bfd = false := congrArg Prod.snd s.style
  have micro : j.style = .microsoft := congrArg Prod.fst s.style
  have parts := fun q => resized (f := f) s.stack q
  rw [← m] at parts
  have own := parts (h.under a).stack
  have stack : resize (h.under a).stack f.stack = j.stack := s.stack
  have same := (own.symm.trans stack).trans (show j.stack = (if j.filed.1 then j.stack.1 else j.stack.1,if j.filed.2 then j.stack.2 else j.stack.2) by simp)
  unfold directive at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  unfold Said.word at word
  cases is : splitOption arg with
  | mk name value =>
  rw [is] at run word
  dsimp only at run word
  split at run
  · rename_i e
    cases run
    obtain rfl : name = "include" := eq_of_beq e
    simp [headerNames] at word
    subst word
    exact ⟨s,m⟩
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  split at run
  · rename_i e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [lld,Bool.false_eq_true,ite_false] at run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run
    simp [headerNames] at word
    subst word
    exact ⟨⟨Prod.ext micro rfl,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,s.fixed,s.large,s.protections⟩,m⟩
  split at run
  case h_2 => cases run
  rename_i r is'
  obtain ⟨i,step,run⟩ := bind_ok.mp run
  subst step
  cases run
  -- What the option does to the job is known, and the rest of the job stays.
  have done {q : Nat × Nat} (st : i.style = j.style ∧ i.bfd = j.bfd) (sub : (a'.subsystem <|> h.subsystem) = i.subsystem)
      (ver : a'.version.getD h.version = i.version) (im : i.image = j.image) (ba : i.base = j.base) (he : i.heap = j.heap)
      (al : i.sectionAlign = j.sectionAlign) (fa : i.fileAlign = j.fileAlign) (fi : i.fixed = j.fixed) (la : i.large = j.large)
      (pr : i.protections = j.protections) (sk : (h.under a').stack = q)
      (now : (if j.filed.1 then j.stack.1 else q.1,if j.filed.2 then j.stack.2 else q.2) =
        (if j.filed.1 then j.stack.1 else i.stack.1,if j.filed.2 then j.stack.2 else i.stack.2)) :
      ((h.under a').filed f).Stands {i with
        out := j.out, entry := j.entry <|> i.entry
        stack := (if j.filed.1 then j.stack.1 else i.stack.1,if j.filed.2 then j.stack.2 else i.stack.2)
        machine := j.machine, inputs := j.inputs, searches := j.searches } := by
    refine ⟨?_,s.machine,sub,ver,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · show (i.style,i.bfd) = _; rw [st.1,st.2]; exact s.style
    · show _ = i.image; rw [im]; exact s.image
    · show _ = i.base; rw [ba]; exact s.base
    · exact s.given
    · show resize (h.under a').stack f.stack = _; rw [parts,sk]; exact now
    · show _ = i.heap; rw [he]; exact s.heap
    · show _ = i.sectionAlign; rw [al]; exact s.sectionAlign
    · show _ = i.fileAlign; rw [fa]; exact s.fileAlign
    · show _ = i.fixed; rw [fi]; exact s.fixed
    · show _ = i.large; rw [la]; exact s.large
    · show _ = i.protections; rw [pr]; exact s.protections
  by_cases one : name = "subsystem"
  · subst one
    have only : microsoft j arg id = headerOption j "subsystem" value := by unfold microsoft; rw [is]; rfl
    rw [only] at is'
    cases value with
    | none => cases is'
    | some v =>
      injection is' with is'
      simp only at word
      unfold Job.setSubsystem at is'
      simp only [lld,Bool.false_eq_true,ite_false] at is'
      cases p : fields v ',' with
      | nil => rw [p] at word; cases word
      | cons x rest =>
        simp only [p] at is' word
        cases known : subsystems.lookup x.toLower with
        | none => rw [known] at is'; cases is'
        | some n =>
          simp only [known] at is'
          rcases rest with _ | ⟨y,_ | ⟨_,_⟩⟩
          · dsimp only at word
            rw [known] at word
            cases is'; cases word
            exact ⟨done ⟨rfl,lld.symm⟩ rfl s.version rfl rfl rfl rfl rfl rfl rfl rfl rfl same,m⟩
          · dsimp only at is' word
            obtain ⟨ver,read,rfl⟩ := label is'
            rw [known] at word
            simp [read,Except.toOption] at word
            subst word
            exact ⟨done ⟨rfl,lld.symm⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl same,m⟩
          · cases is'
  by_cases two : name = "stack"
  · subst two
    have only : microsoft j arg id = headerOption j "stack" value := by unfold microsoft; rw [is]; rfl
    rw [only] at is'
    cases value with
    | none => cases is'
    | some v =>
      injection is' with is'
      obtain ⟨n,read,rfl⟩ := label is'
      simp only at word
      unfold readSizes at read
      split at read
      · rename_i p
        rw [p] at word
        obtain ⟨r,num,rfl⟩ := label read
        simp [num,Except.toOption] at word
        subst word
        refine ⟨done ⟨rfl,rfl⟩ s.subsystem s.version rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_,m⟩
        have := congrArg Prod.snd own
        rw [stack] at this
        simp only [under,directed] at this ⊢
        rw [← this]
        cases j.filed.2 <;> rfl
      · rename_i p
        rw [p] at word
        obtain ⟨r,num,read⟩ := bind_ok.mp read
        obtain ⟨c,num',rfl⟩ := label read
        simp [num,num',Except.toOption] at word
        subst word
        exact ⟨done ⟨rfl,rfl⟩ s.subsystem s.version rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,m⟩
      · cases read
  have rest : headerNames.contains name = false ∧ a' = a := by
    split at word
    · rename_i e; exact absurd (Prod.mk.inj e).1 one
    · rename_i e; exact absurd (Prod.mk.inj e).1 two
    · rename_i e
      obtain ⟨rfl,_⟩ := Prod.mk.inj e
      split at word
      · cases word
      · rename_i no; cases word; exact ⟨by simpa using no,rfl⟩
  obtain ⟨no,rfl⟩ := rest
  obtain ⟨t,_,su,ve,im,ba,st,he,al,fa,fi,la,pr⟩ := other is no is'
  refine ⟨done ⟨congrArg Prod.fst t,congrArg (fun t => t.2.1) t⟩ (s.subsystem.trans su.symm) (s.version.trans ve.symm) im ba he al fa fi la pr rfl ?_,
    (congrArg (fun t => t.2.2) t).trans m⟩
  rw [st]; exact same

/-- **The objects do to Bald's settings what they do to those of the Lean linker,** whatever they leave to the definition file. -/
theorem all_said {h : Headings} {f : Filed} : ∀ {args : List String} {a a' : Said} {j k : Job}, ((h.under a).filed f).Stands j →
    j.filed = marks f (false,false) → args.foldlM directive j = .ok k → args.foldlM Said.word a = some a' → ((h.under a').filed f).Stands k
  | [], a, a', j, k, s, m, run, word => by cases run; cases word; exact s
  | arg :: args, a, a', j, k, s, m, run, word => by
    rw [List.foldlM_cons] at run word
    obtain ⟨i,one,run⟩ := bind_ok.mp run
    obtain ⟨b,w,word⟩ := Option.bind_eq_some_iff.mp word
    obtain ⟨s,m⟩ := said s m one w
    exact all_said s m run word


/-! ### What becomes of them -/

/-- Where an image wants to be if nothing says it. -/
def usual (m : Machine) (library : Bool) : Nat :=
  match m.width == 8, library with
  | true, true => 0x180000000
  | true, false => 0x140000000
  | false, true => 0x10000000
  | false, false => 0x400000

/-- The protections of the image. One with a fixed base does not move, only 64-bit addresses have much entropy, and Windows
only loads ARM64 images that can move. -/
def final (h : Headings) (m : Machine) : Nat :=
  let moves := m == .arm64 || !h.fixed && h.moves.getD true
  protections {h with moves := some moves, entropy := h.entropy && m.width == 8}

/-- With a fixed base, no option can make the image move. -/
def still (h : Headings) : Headings := {h with moves := some (!h.fixed && h.moves.getD true)}

/-- **What the job of a link says about the headers in the end,** for a program or DLL for `m`. -/
structure Ends (h : Headings) (m : Machine) (library : Bool) (j : Job) : Prop where
  machine : j.machine = some m
  subsystem : h.subsystem = j.subsystem
  version : h.version = j.version
  base : j.base = h.base.getD (usual m library)
  stack : h.stack = j.stack
  heap : h.heap = j.heap
  sectionAlign : h.sectionAlign = j.sectionAlign
  fileAlign : h.fileAlign = j.fileAlign
  fixed : h.fixed = j.fixed
  large : h.large = j.large
  protections : j.protections = h.final m
  /-- The numbers have room in the headers. -/
  fits : h.base.getD 0 < 2^(8*m.width) ∧ max h.stack.1 h.stack.2 < 2^(8*m.width-1) ∧ max h.heap.1 h.heap.2 < 2^(8*m.width-1)
  /-- Nothing says that an image for ARM64 stays where it is. -/
  arm : m = .arm64 → h.fixed = false ∧ h.moves.getD true = true

/-- `finish` leaves everything but the move of a fixed image. -/
theorem finished {h : Headings} {j k : Job} (s : h.Stands j) (run : finish j = .ok k) : h.still.Stands k ∧ k.filed = j.filed := by
  have e : k = if j.fixed then j.withFlag 0x40 false else j := by
    unfold finish at run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases run; rfl
  have off := (switched s false).1
  unfold still
  rw [s.fixed]
  subst e
  cases f : j.fixed with
  | true => exact ⟨⟨off.style,off.machine,off.subsystem,off.version,off.image,off.base,off.given,off.stack,off.heap,off.sectionAlign,off.fileAlign,f.symm,off.large,off.protections⟩,rfl⟩
  | false =>
    exact ⟨⟨s.style,s.machine,s.subsystem,s.version,s.image,s.base,s.given,s.stack,s.heap,s.sectionAlign,s.fileAlign,f.symm,s.large,s.protections⟩,rfl⟩

private theorem settles : ∀ a b c d e f g wide arm : Bool, (arm = true → wide = true) →
    let p (a b : Bool) := bit a 0x40 + bit b 0x20 + bit c 0x100 + bit d 0x8000 + bit (!e) 0x800 + bit (!f) 0x200 + bit g 0x400
    let one := if wide then p a b else p a b - (p a b &&& 0x20)
    (if arm then one ||| 0x40 else one) = p (arm || a) (b && wide) ∧ (p a b).testBit 6 = a := by decide +kernel

private theorem settle_same {j j' : Job} {m : Machine} (h : j.settle m = .ok j') :
    j' = {j with machine := some m, base := if j.base != 0 then j.base else usual m j.library, exports := j'.exports
                 protections := if m.width == 8 then j.protections else j.protections - (j.protections &&& 0x20)} ∧
      j.base < 2^(8*m.width) ∧ max j.stack.1 j.stack.2 < 2^(8*m.width-1) ∧ max j.heap.1 j.heap.2 < 2^(8*m.width-1) := by
  unfold Job.settle at h
  obtain ⟨_,sizes,h⟩ := bind_ok.mp h
  obtain ⟨_,base,h⟩ := bind_ok.mp h
  injection h with h
  subst h
  have sure {p : Prop} [Decidable p] {t : String} {u : Unit} (h : require p t = .ok u) : p := Decidable.byContradiction fun no => by simp [require,no] at h
  have sizes := sure (p := (_ && _) = true) (by simpa using sizes)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at sizes
  refine ⟨?_,sure base,sizes⟩
  unfold usual
  generalize (m.width == 8) = wide
  cases wide <;> dsimp only [Bool.false_eq_true,ite_false,ite_true,Job.withFlag] <;> congr 1 <;> split <;> first | rfl | (cases j.library <;> rfl)

/-- The base that the job has then. -/
theorem settled_base {h : Headings} {j j' : Job} {m : Machine} (s : h.Stands j) (run : j.settle m = .ok j') :
    j'.base = h.base.getD (usual m j.library) := by
  rw [(settle_same run).1,← s.base]
  cases e : h.base with
  | none => simp
  | some n =>
    have : n ≠ 0 := fun z => s.given (by rw [e,z])
    simp [this]

theorem ends {h : Headings} {j j1 j2 j3 : Job} {m : Machine} {library : Bool} (s : h.still.Stands j) (one : j.settle m = .ok j1)
    (two : j2 = {j1 with base := h.base.getD (usual m library)}) {exports : Bool} (three : movable j2 exports = .ok j3) : h.Ends m library j3 := by
  obtain ⟨e,small⟩ := settle_same one
  rw [e] at two
  have lld : j.bfd = false := congrArg Prod.snd s.style
  have micro : j.style = .microsoft := congrArg Prod.fst s.style
  have p := s.protections
  have rule := settles (!h.fixed && h.moves.getD true) h.entropy h.noExecute (h.aware.getD true) h.bind h.isolation h.unhandled (m.width == 8)
    (m == .arm64) fun a => by
      have a : m = .arm64 := by simpa using a
      rw [a]; rfl
  unfold Headings.protections still at p
  dsimp only [Option.getD_some] at rule p
  rw [p] at rule
  have wide64 : (m == .arm64) = true → (m.width == 8) = true := fun a => by rw [show m = .arm64 by simpa using a]; rfl
  have bounds := small
  rw [← s.stack,← s.heap,← s.base] at bounds
  have done (k : Job) (is : k = if m == .arm64 then j2.withFlag 0x40 true else j2) (arm : m = .arm64 → h.fixed = false ∧ h.moves.getD true = true) :
      h.Ends m library k := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,bounds,arm⟩ <;> rw [is]
    all_goals cases a : m == .arm64 <;> simp only [Bool.false_eq_true,ite_true,ite_false,Job.withFlag,two]
    all_goals first
      | exact s.subsystem | exact s.version | exact s.stack | exact s.heap | exact s.sectionAlign | exact s.fileAlign | exact s.fixed | exact s.large
      | skip
    · have := rule.1; rw [a] at this
      simp only [Bool.false_eq_true,ite_false] at this
      rw [this]; simp [final,Headings.protections,a]
    · have := rule.1; rw [a] at this
      simp only [ite_true] at this
      rw [this]; simp [final,Headings.protections,a]
  unfold movable at three
  have gnu : j2.bfd = false := by rw [two]; exact lld
  have target : j2.target = m := by rw [two]; rfl
  simp only [gnu,Bool.false_and,Bool.false_eq_true,ite_false,target] at three
  by_cases arm : m = .arm64
  · subst arm
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at three
    obtain ⟨_,no,three⟩ := bind_ok.mp three
    obtain ⟨_,yes,three⟩ := bind_ok.mp three
    cases three
    have f : j2.fixed = h.fixed := by rw [two]; exact s.fixed.symm
    have q : j2.protections = j.protections := by rw [two]; rfl
    have t : j2.style = .microsoft := by rw [two]; exact micro
    rw [f] at no
    rw [q,t,rule.2] at yes
    refine done _ rfl fun _ => ?_
    cases a : h.fixed <;> cases b : h.moves.getD true <;> simp [a,b,require] at no yes ⊢
  · simp only [bne_iff_ne,ne_eq,arm,not_false_eq_true,ite_true] at three
    cases three
    exact done _ (by simp [arm]) fun a => absurd a arm

/-- The checker of the claim takes `/dll` out of the options, and gives the image its base in the end. -/
theorem placed {h : Headings} {j j1 : Job} {m : Machine} {library based : Bool} (s : h.Stands j) (run : j.settle m = .ok j1) (plain : j.library = false)
    (b : based = h.base.isSome) :
    (if library && !based then {j1 with base := if m = .i386 then 0x10000000 else 0x180000000} else j1) = {j1 with base := h.base.getD (usual m library)} := by
  have at_ := settled_base s run
  rw [plain] at at_
  subst b
  cases e : h.base <;> cases library <;> simp [e] at at_ ⊢
  · rw [← at_]
  · cases m <;> rfl
  · rw [← at_]
  · rw [← at_]

/-! ### The claim -/

/-- Where Bald puts an image. An x64 program that only uses the lower 2 GiB starts there. -/
def place (h : Headings) (m : Machine) (library : Bool) : Nat :=
  h.base.getD (if library then usual m true else if m = .i386 ∨ m = .x64 ∧ h.large = some false then 0x400000 else 0x140000000)

/-- The bits for Windows that Bald writes for `h`. `alone` stands for the bit that says that there are no exception handlers. -/
def mask (h : Headings) (m : Machine) (library alone : Bool) : Nat :=
  bit (h.moves.getD !h.fixed) 0x40 + bit (h.entropy && m.width == 8) 0x20 + bit h.noExecute 0x100 + bit (!library && h.aware.getD true) 0x8000 +
    bit (!h.bind) 0x800 + bit (!h.isolation) 0x200 + bit alone 0x400

private theorem masks : ∀ moves entropy no aware bind isolation unhandled alone library kept : Bool, (kept = true → alone = unhandled) →
    let p := bit moves 0x40 + bit entropy 0x20 + bit no 0x100 + bit (!library && aware) 0x8000 + bit (!bind) 0x800 + bit (!isolation) 0x200 + bit alone 0x400
    let q := bit moves 0x40 + bit entropy 0x20 + bit no 0x100 + bit aware 0x8000 + bit (!bind) 0x800 + bit (!isolation) 0x200 + bit unhandled 0x400
    let f := fun p : Nat => p-(if !kept then p &&& 0x400 else 0)-(if p &&& 0x40 = 0 then p &&& 0x20 else 0)-(if library then p &&& 0x8000 else 0)
    f p = f q := by decide +kernel

/-- **Bald's headers say what the claim asks,** if they are written from `h`. `/fixed` with `/dynamicbase` is refused. -/
theorem Ends.asked {l : PeLink.Meaning.Link} {h : Headings} (e : h.Ends l.options.machine l.options.library l.options.job)
    (based : l.options.based = h.base.isSome) (micro : l.options.job.style = .microsoft) (calm : h.fixed = true → h.moves ≠ some true) :
    l.Base (h.place l.options.machine l.options.library) ∧ (∀ n, h.subsystem = some n → l.Subsystem n) ∧ l.Stack h.stack ∧
      h.heap = l.options.job.heap ∧ l.Version h.version ∧ h.fixed = l.options.job.fixed ∧
      h.large.getD (l.options.machine.width == 8) = l.options.job.large.getD (l.options.machine.width == 8) ∧
      ∀ alone, (l.options.machine = .i386 → alone = h.unhandled) →
        l.protections (h.mask l.options.machine l.options.library alone) = l.protections l.options.job.protections := by
  refine ⟨?_,fun n is => .inl (by rw [← e.subsystem,is]),.inl e.stack,e.heap,?_,e.fixed,by rw [e.large],fun alone only => ?_⟩
  · unfold PeLink.Meaning.Link.Base
    rw [e.base,based,← e.large]
    unfold place
    cases h.base with
    | some b => exact .inl rfl
    | none =>
      cases l.options.library with
      | true => exact .inl rfl
      | false =>
        simp only [Option.getD_none,Bool.false_eq_true,ite_false]
        by_cases low : l.options.machine = .i386 ∨ l.options.machine = .x64 ∧ h.large = some false
        · rw [ite_eq_left low]
          rcases low with m | ⟨_,small⟩
          · left; rw [m]; rfl
          · right; left; exact ⟨trivial,rfl,small,rfl⟩
        · rw [ite_eq_right low]
          left
          cases m : l.options.machine <;> first | rfl | (exact absurd (.inl m) low)
  · unfold PeLink.Meaning.Link.Version
    rw [← e.version]
    exact ⟨.inl rfl,.inl rfl⟩
  · rw [e.protections]
    have moves : (h.moves.getD !h.fixed) = (l.options.machine == .arm64 || !h.fixed && h.moves.getD true) := by
      by_cases a : l.options.machine = .arm64
      · obtain ⟨f,on⟩ := e.arm a
        cases g : h.moves <;> simp_all
      · cases f : h.fixed <;> cases g : h.moves with
        | none => simp [a]
        | some b => cases b <;> simp_all
    have := masks (h.moves.getD !h.fixed) (h.entropy && l.options.machine.width == 8) h.noExecute (h.aware.getD true) h.bind h.isolation h.unhandled alone
      l.options.library (!(l.options.machine != .i386 || l.options.job.safe)) (fun k => only (by
        cases m : l.options.machine <;> simp [m] at k ⊢))
    dsimp only at this
    unfold PeLink.Meaning.Link.protections
    simp only [micro,Bool.not_not,show ((Style.microsoft == Style.gnu) = false) from rfl,Bool.or_false] at this ⊢
    unfold mask final Headings.protections
    rw [← moves]
    exact this

end Headings
end PeLink.Meaning
