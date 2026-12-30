import UnwindRecords
import LinkReferenceEquivalence
import LinkReferenceCommandProofs
import LinkReferenceSystemOrigin
import LinkReferenceSystemLimits
import SystemLinkLazyTwice
import LinkReferenceDriver
import SystemLinkScanProofs

/-! The end-to-end claim about x86-64 links without a script: static programs with and without a C library, dynamic ones,
PIEs and shared objects. What a correct file is stands in SystemLinkMeaning, in the same words for all kinds and all linkers.

The stages up to the choice of sections define what a command asks for (`System.program`). Nothing here depends on the
layout of the reference or on how it writes a file. The claim is proved here for the reference, which checks its own
file against the statement before it returns it. -/
namespace LinkReference.Equivalence
open CoreLink (Disk Files Snapshot)
open Command SystemLink SystemLink.Meaning

/-- A command that the claim is about, and the job that it describes: one that the stages for all kinds of output take, with options that
both linkers know and the rules of the invocation. With --icf each linker chooses which functions share their code. -/
inductive HandsFor (inv : Invocation) (files : Files) (args : List String) : Job → Prop
  | intro {words s} : (inv.expand args : Snapshot _).run files = .ok words → plugins words →
      (inv.interpret args : Snapshot State).run files = .ok s → (∀ o ∈ s.job.given, o ∉ unshared) → s.job.finish.icf = none →
      inv.Matches args s.job →
      (s.job.kind ≠ .executable ∨ (System.takes s.job : Snapshot Bool).run files = .ok true) → HandsFor inv files args s.job

/-- The program that a command asks for, on x86-64 and with the default layout. -/
inductive AsksSystemFor (inv : Invocation) (files : Files) (args : List String) : Selection → Prop
  | intro {j src o inputs p} : HandsFor inv files args j → (System.opened j : Snapshot _).run files = .ok (src,o,inputs) →
      (System.program j : Snapshot Selection).run files = .ok p → Covers p.options = true →
      System.beyond inputs p = none →
      AsksSystemFor inv files args p

/-- Inputs that contradict each other: two strong definitions of a name that are not the same number, or a use of a name that nothing defines. -/
inductive ClashesFor (inv : Invocation) (files : Files) (args : List String) : Prop
  /-- The files are the ones that a link with `--allow-multiple-definition` would choose. -/
  | twice {j src o inputs c} : HandsFor inv files args j → (System.opened j : Snapshot _).run files = .ok (src,o,inputs) →
      Covers o = true → o.lazy = false → o.multiple = false →
      Request.choose {SystemLink.request o with multiple := true} (supplied o inputs) = .ok c → c.Clash false → ClashesFor inv files args
  | lazyTwice {j src o inputs} : HandsFor inv files args j → (System.opened j : Snapshot _).run files = .ok (src,o,inputs) →
      Covers o = true → o.lazy = true → o.multiple = false →
      Lazy.Twice (SystemLink.request o) (supplied o inputs) → ClashesFor inv files args
  | missing {p a r} : AsksSystemFor inv files args p → a ∈ p.atoms → r ∈ a.data.relocs → p.options.machine.marker r.code = false →
      p.plan.lacks (p.link.key a.file r.symbol) = true → ClashesFor inv files args

/-- The last stage adds symbols and debug information behind the program, moves the section headers and fills in the build ID. -/
def Shows (p : Selection) (b : ByteArray) : Prop := ∃ own, LinkFinish.Extends own b ∧ Tells p own

/-- A relocation of a section that is not loaded uses the symbol of a mergeable section for a place outside of it. The size counts without compression.
An addend is the number in its 64 bits here, so one before the section is a large one. -/
def Strays (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop :=
  ∃ r ∈ f.sections, r.relocations = true ∧ ∃ s, f.sections[r.info]? = some s ∧ s.flags &&& 2 = 0 ∧
    ∃ rs, (r.kind = 4 ∧ rs = (List.range (r.size/24)).map (fun i => StaticRelocations.row b (r.start+24*i)) ∨ StaticRelocations.records b f r = .ok rs) ∧
    ∃ x ∈ rs, ∃ t, f.symbols[x.symbol]? = some t ∧ t.kind = 3 ∧ ∃ m, f.sections[t.sect]? = some m ∧ m.flags &&& 0x10 ≠ 0 ∧
    ∃ w, (if packed (filled b m (label b f m)) then LinkFinish.expand (filled b m (label b f m)) else .ok (filled b m (label b f m))) = .ok w ∧
      w.size < x.addend

/-- Bald refuses some programs that the reference links. This says which. -/
inductive Excused (p : Selection) : Prop
  /-- The reference ignores faults in tables that it does not need. -/
  | damaged {f} : f ∈ p.link.source.files → f.bytes.size ≠ 0 → Unfit f.bytes → Excused p
  /-- A field of less than 32 bits refers to another section, or says how far a fixed address is. Linkers order sections differently, so one can reach
  it and another not. The value of a fixed address itself depends on no layout. -/
  | narrow {a r rule} : a ∈ p.atoms → r ∈ a.data.relocs → p.options.machine.rule r.code = some rule → 0 < rule.width → rule.width < 4 →
      (∀ off, p.link.place (p.link.key a.file r.symbol) ≠ .inside a.file a.data.index off) →
      (rule.value = .address → p.link.place (p.link.key a.file r.symbol) ≠ .missing ∧ ∀ v, p.link.place (p.link.key a.file r.symbol) ≠ .absolute v) →
      Excused p
  /-- Code and unwind records reach 2 GiB, and each merged string can need padding of its own. -/
  | large : 2^30 ≤ (p.atoms.toList.map fun a => a.data.size * (if Case.mergeable a.data then a.data.align else 1) + a.data.align).sum → Excused p
  /-- A mergeable section that cannot be merged: a writable one, or strings of which the last has no end. Only LLD refuses these, and Bald as LLD. -/
  | mergeable {a} : p.options.lazy = true → a ∈ p.atoms → Case.mergeable a.data = true → a.data.writes = true ∨
      a.data.flags &&& 0x20 ≠ 0 ∧ a.data.size ≠ 0 ∧ Case.stringSize a.data.data (a.data.size-1) (max a.data.stride 1) = none → Excused p
  /-- A place outside of a mergeable section, by the symbol of the section. GNU ld says so too, but goes on and uses the end of the section. With another
  symbol, the entry is the one at the symbol. -/
  | outside {a r b off} : a ∈ p.atoms → r ∈ a.data.relocs → b ∈ p.atoms → Case.mergeable b.data = true →
      p.link.place (p.link.key a.file r.symbol) = .inside b.file b.data.index off →
      p.link.source.files[a.file]!.symbols[r.symbol]!.kind = 3 →
      (off + r.addend < 0 ∨ b.data.size < off + r.addend) → Excused p
  /-- The same between two sections that are not loaded, such as `.debug_info` and `.debug_str`. -/
  | stray {f b} : f ∈ p.link.source.files → Relr.Elf.Objects.readInfoAs 8 1 f.bytes = .ok b → Strays f.bytes b → Excused p
  /-- Bald counts sections, relocations, names and what it makes for them in 32 bits. -/
  | many : 2^31 ≤ p.atoms.size + (p.atoms.toList.map (·.data.relocs.size)).sum + p.link.source.globals.size → Excused p
  /-- The copies of all variables of libraries would not fit into memory. -/
  | copies : 2^63 ≤ (p.link.source.libraries.toList.map fun l => (l.symbols.toList.map fun s => s.size+s.align).sum).sum → Excused p
  /-- Two unwind records for the same code. A search table can only lead to one. GNU ld refuses that too, and LLD keeps one of them. -/
  | twice {ds} : p.options.frameHeader = true → Stages.described p (fun _ => true) = .ok ds → Stages.separate ds = false → Excused p

def referenceFor (inv : Invocation) : Linker := fun files args =>
  ((inv.link args : Snapshot ByteArray).run files).toOption

theorem referenceFor_gnu : referenceFor .gnu = reference := rfl

/-- Bald is equivalent to the reference on x86-64 links with the system stages, if they meet the condition `on`. -/
structure SystemEquivalentIfFor (inv : Invocation) (on : Files → List String → Prop) (bald : Linker) : Prop where
  /-- Bald links what the reference links, with the exceptions above. -/
  accepts : ∀ files args p, on files args → AsksSystemFor inv files args p →
    (referenceFor inv files args).isSome → (bald files args).isSome ∨ Excused p
  /-- Bald refuses inputs that contradict each other. -/
  refuses : ∀ files args, on files args → ClashesFor inv files args → bald files args = none
  /-- Both outputs are the program that the command describes. -/
  agrees : ∀ files args p a b, on files args → AsksSystemFor inv files args p →
    referenceFor inv files args = some a → bald files args = some b → Shows p a ∧ Shows p b

/-- Specializations for the original post-selector GNU commands. -/
abbrev Hands := HandsFor .gnu
abbrev AsksSystem := AsksSystemFor .gnu
abbrev Clashes := ClashesFor .gnu
abbrev SystemEquivalentIf := SystemEquivalentIfFor .gnu

/-- A driver receives its real launch name and its raw argument list. -/
abbrev EquivalenceFor (inv : Invocation) (bald : Linker) : Prop := SystemEquivalentIfFor inv (fun _ _ => True) bald

/-- **The claim**, about every x86-64 link without a script. -/
abbrev Equivalence (bald : Linker) : Prop := SystemEquivalentIf (fun _ _ => True) bald

variable {inv : Invocation}

private theorem steps (inv : Invocation) (files : Files) (args : List String) :
    (inv.link args : Snapshot ByteArray).run files =
      ((inv.interpret args : Snapshot State).run files >>= fun s =>
        (s.job.retained : Snapshot Job).run files >>= fun j => (j.prepare : Snapshot Planned).run files >>= fun p =>
          (Disk.lift (p.build fixedBytes) : Snapshot LinkFinish.Outcome).run files >>= fun x => .ok x.file) := rfl

private theorem prepare_selects {o : Options} {inputs : List SystemLink.Input} {fate last : Fate} {index : Std.HashMap String Nat}
    {atoms : List Atom} {x : SystemLink.Image} (settled : settleNames o inputs = .ok (fate,index))
    (trimmed : trim inputs fate index = .ok (last,atoms)) (ok : SystemLink.prepare o inputs = .ok x) :
    x.plan.options = last.options ∧ x.plan.link = last.link ∧ x.plan.atoms = atoms.toArray := by
  unfold SystemLink.prepare at ok
  obtain ⟨_,again,ok⟩ := CoreLink.bind_ok.mp ok
  cases settled.symm.trans again
  obtain ⟨_,again,ok⟩ := CoreLink.bind_ok.mp ok
  cases trimmed.symm.trans again
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨p,scanned,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨y,built,ok⟩ := CoreLink.bind_ok.mp ok
  have same : y = x := by
    dsimp only at ok
    split at ok
    · split at ok <;> cases ok
      rfl
    · cases ok; rfl
  subst same
  rw [Image.build_plan built]
  exact Plan.scan_same scanned

private theorem prepare_scanned {o : Options} {inputs : List SystemLink.Input} {x : SystemLink.Image}
    (ok : SystemLink.prepare o inputs = .ok x) : x.plan.Scanned := by
  unfold SystemLink.prepare at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨p,scanned,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨y,built,ok⟩ := CoreLink.bind_ok.mp ok
  have same : y = x := by
    dsimp only at ok
    split at ok
    · split at ok <;> cases ok
      rfl
    · cases ok; rfl
  subst same
  rw [Image.build_plan built]
  exact (Plan.scan_ok scanned).1

/-- The layout starts from this selection. -/
theorem plan_selects {j : Command.Job} {files : Files} {p : Selection} {x : SystemLink.Image} {stage : LinkFinish.Stage} {notes : Notes}
    (whole : j.finish.icf = none) (selected : (System.program j : Snapshot Selection).run files = .ok p)
    (planned : (System.plan j : Snapshot _).run files = .ok (x,stage,notes)) : Selection.ofPlan x.plan notes.named = p := by
  unfold System.program at selected
  unfold System.plan at planned
  obtain ⟨⟨src,o,inputs⟩,opened,selected⟩ := System.snap_ok.mp selected
  obtain ⟨_,_,planned⟩ := System.snap_ok.mp planned
  obtain ⟨⟨_,_,_⟩,again,planned⟩ := System.snap_ok.mp planned
  cases opened.symm.trans again
  have selected := System.lift_ok.mp selected
  have planned := System.lift_ok.mp planned
  simp only [whole] at planned
  obtain ⟨⟨_,_⟩,same,planned⟩ := CoreLink.bind_ok.mp planned
  cases same
  obtain ⟨own,informed,selected⟩ := CoreLink.bind_ok.mp selected
  obtain ⟨_,again,planned⟩ := CoreLink.bind_ok.mp planned
  cases informed.symm.trans again
  obtain ⟨⟨fate,index⟩,settled,selected⟩ := CoreLink.bind_ok.mp selected
  obtain ⟨⟨last,atoms⟩,trimmed,selected⟩ := CoreLink.bind_ok.mp selected
  cases selected
  obtain ⟨y,made,planned⟩ := CoreLink.bind_ok.mp planned
  obtain ⟨_,_,planned⟩ := CoreLink.bind_ok.mp planned
  obtain ⟨a,b,c⟩ := prepare_selects settled trimmed made
  have : y = x ∧ notes.named = System.named inputs y.plan.link := by
    dsimp only at planned
    split at planned
    all_goals
      obtain ⟨_,_,planned⟩ := CoreLink.bind_ok.mp planned
      cases planned; exact ⟨rfl,rfl⟩
  obtain ⟨rfl,named⟩ := this
  rw [named,b]
  unfold Selection.ofPlan
  rw [a,b,c]

private theorem routed {j : Job} {files : Files} {p : Planned}
    (route : j.kind ≠ .executable ∨ (System.takes j : Snapshot Bool).run files = .ok true)
    (ok : (j.prepare : Snapshot Planned).run files = .ok p) :
    ∃ x stage notes, (System.plan j : Snapshot _).run files = .ok (x,stage,notes) ∧ p = ⟨.system x,stage,notes⟩ := by
  have finish : ∀ {q : Planned}, (Job.prepare.system j : Snapshot Planned).run files = .ok q →
      ∃ x stage notes, (System.plan j : Snapshot _).run files = .ok (x,stage,notes) ∧ q = ⟨.system x,stage,notes⟩ := by
    intro q ok
    unfold Job.prepare.system at ok
    obtain ⟨⟨x,stage,notes⟩,planned,ok⟩ := System.snap_ok.mp ok
    cases ok
    exact ⟨x,stage,notes,planned,rfl⟩
  unfold Job.prepare at ok
  split at ok
  · rename_i kind
    have takes := route.resolve_left (· kind)
    obtain ⟨yes,answered,ok⟩ := System.snap_ok.mp ok
    cases takes.symm.trans answered
    exact finish ok
  all_goals exact finish ok

/-- A successful run of the reference, step by step. -/
private theorem reference_steps {files : Files} {args : List String} {j : Job} {b : ByteArray} (hands : HandsFor inv files args j)
    (ok : referenceFor inv files args = some b) :
    ∃ x stage notes own, (System.plan j : Snapshot _).run files = .ok (x,stage,notes) ∧
      SystemLink.Meaning.emit x notes.named = .ok own ∧ LinkFinish.Extends own b := by
  obtain ⟨_,_,read,shared,_,_,route⟩ := hands
  have ok : (inv.link args : Snapshot ByteArray).run files = .ok b := by
    unfold referenceFor at ok
    cases h : (inv.link args : Snapshot ByteArray).run files with
    | error => rw [h] at ok; cases ok
    | ok c => rw [h] at ok; cases ok; rfl
  rw [steps] at ok
  obtain ⟨_,again,ok⟩ := CoreLink.bind_ok.mp ok
  cases read.symm.trans again
  obtain ⟨_,again,ok⟩ := CoreLink.bind_ok.mp ok
  cases (retained_same files fun mem => shared _ mem (by decide +kernel)).symm.trans again
  obtain ⟨p,planned,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨y,built,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  obtain ⟨x,stage,notes,plan,rfl⟩ := routed route planned
  have built := System.lift_ok.mp built
  unfold Planned.build at built
  obtain ⟨own,fresh,ran⟩ := LinkEdit.bind_read built
  exact ⟨x,stage,notes,own,plan,fresh,LinkFinish.Stage.run_extends ran⟩

private theorem HandsFor.whole {files : Files} {args : List String} {j : Job} (h : HandsFor inv files args j) : j.finish.icf = none := by
  obtain ⟨_,_,_,_,whole,_,_⟩ := h; exact whole

theorem reference_shows {files : Files} {args : List String} {p : Selection} {b : ByteArray} (asks : AsksSystemFor inv files args p)
    (ok : referenceFor inv files args = some b) : Shows p b := by
  obtain ⟨hands,_,selected,covers,_⟩ := asks
  obtain ⟨x,stage,notes,own,planned,made,extends_⟩ := reference_steps hands ok
  have same := plan_selects hands.whole selected planned
  exact ⟨own,extends_,same ▸ (emit_means (by rw [show x.plan.options = p.options from congrArg Selection.options same]; exact covers) made).2⟩

private theorem prepared {j : Job} {files : Files} {x : SystemLink.Image} {stage : LinkFinish.Stage} {notes : Notes}
    (whole : j.finish.icf = none) (planned : (System.plan j : Snapshot _).run files = .ok (x,stage,notes)) :
    ∃ src o inputs own, (System.opened j : Snapshot _).run files = .ok (src,o,inputs) ∧ System.informed j o inputs = .ok own ∧
      SystemLink.prepare own inputs = .ok x := by
  unfold System.plan at planned
  obtain ⟨_,_,planned⟩ := System.snap_ok.mp planned
  obtain ⟨⟨src,o,inputs⟩,opened,planned⟩ := System.snap_ok.mp planned
  have planned := System.lift_ok.mp planned
  simp only [whole] at planned
  obtain ⟨⟨_,_⟩,same,planned⟩ := CoreLink.bind_ok.mp planned
  cases same
  obtain ⟨own,informed,planned⟩ := CoreLink.bind_ok.mp planned
  obtain ⟨y,made,planned⟩ := CoreLink.bind_ok.mp planned
  obtain ⟨_,_,planned⟩ := CoreLink.bind_ok.mp planned
  have : y = x := by
    dsimp only at planned
    split at planned
    all_goals
      obtain ⟨_,_,planned⟩ := CoreLink.bind_ok.mp planned
      cases planned; rfl
  subst this
  exact ⟨src,o,inputs,own,opened,informed,made⟩

private theorem resolved_of_link {files : Files} {args : List String} {j : Job} {b : ByteArray} {src o inputs}
    (hands : HandsFor inv files args j) (out : referenceFor inv files args = some b)
    (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs)) :
    ∃ r, resolve o (supplied o inputs) = .ok r := by
  obtain ⟨x,stage,notes,_,planned,_,_⟩ := reference_steps hands out
  obtain ⟨_,_,_,own,again,informed,made⟩ := prepared hands.whole planned
  cases opened.symm.trans again
  -- Only the stack and the list for LLD depend on the inputs.
  obtain ⟨asks,_,rfl⟩ : ∃ (asks : Bool) (more : List (String × Bool)), own = {o with execStack := asks, inputs := more} := by
    unfold System.informed at informed
    dsimp only at informed
    split at informed <;> (obtain ⟨_,_,same⟩ := CoreLink.bind_ok.mp informed; cases same; exact ⟨_,_,rfl⟩)
  unfold SystemLink.prepare settleNames at made
  obtain ⟨_,settled,_⟩ := CoreLink.bind_ok.mp made
  obtain ⟨_,resolved,_⟩ := CoreLink.bind_ok.mp settled
  exact ⟨_,resolved⟩

theorem reference_clashes_for {files : Files} {args : List String} (clash : ClashesFor inv files args) : referenceFor inv files args = none := by
  cases out : referenceFor inv files args with
  | none => rfl
  | some b =>
    exfalso
    cases clash with
    | @twice j src o inputs c hands opened covers eager strict chosen twice =>
      obtain ⟨_,resolved⟩ := resolved_of_link hands out opened
      obtain ⟨m,resolved,why⟩ := resolve_attempt resolved
      simp only [eager,Bool.false_eq_true,ite_false] at why
      rcases why with rfl | harmless
      case inr => exact Request.harmless_single harmless chosen twice
      unfold attempt at resolved
      simp only [eager,Bool.false_eq_true,ite_false] at resolved
      unfold Resolved.run at resolved
      obtain ⟨d,once,_⟩ := CoreLink.bind_ok.mp resolved
      have once : (SystemLink.request o).choose (supplied o inputs) = .ok d := once
      simp only [Covers,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at covers
      have same : c = d.allowing := by
        have := Request.choose_allowing once
        simp only [SystemLink.request,eager] at chosen this
        exact Except.ok.inj (chosen.symm.trans this)
      subst same
      exact Request.choose_single once strict (Request.assigned_none _ covers.2) covers.1 twice.twice
    | @lazyTwice j src o inputs hands opened covers lazy_ strict twice =>
      obtain ⟨_,resolved⟩ := resolved_of_link hands out opened
      obtain ⟨m,resolved,why⟩ := resolve_attempt resolved
      rw [ite_eq_left lazy_] at why
      rcases why with rfl | harmless
      case inr => exact Lazy.harmless_single harmless twice
      unfold attempt at resolved
      rw [ite_eq_left lazy_] at resolved
      simp only [Covers,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at covers
      exact Lazy.run_single resolved strict (Request.assigned_none _ covers.2) covers.1 twice
    | @missing p a r asks mem listed real lacks =>
      obtain ⟨hands,_,selected,covers,_⟩ := asks
      obtain ⟨x,stage,notes,_,planned,_,_⟩ := reference_steps hands out
      have same := plan_selects hands.whole selected planned
      obtain ⟨_,_,_,_,_,_,made⟩ := prepared hands.whole planned
      have scanned := prepare_scanned made
      subst same
      obtain ⟨rule,_,serves⟩ := scanned.serves a mem r listed real
      have := serves.supplied
      exact absurd (show x.plan.lacks (x.plan.link.key a.file r.symbol) = true from lacks) (by simp [this])

theorem reference_system_for (inv : Invocation) : EquivalenceFor inv (referenceFor inv) where
  accepts _ _ _ _ _ ok := .inl ok
  refuses _ _ _ := reference_clashes_for
  agrees _ _ _ _ _ _ asks left right := ⟨reference_shows asks left,reference_shows asks right⟩

theorem reference_clashes {files : Files} {args : List String} (clash : Clashes files args) : reference files args = none :=
  reference_clashes_for clash

theorem reference_system : SystemEquivalentIf (fun _ _ => True) reference := reference_system_for .gnu

theorem reference_equivalence : Equivalence reference := reference_system

#print axioms reference_system_for
#print axioms reference_equivalence
end LinkReference.Equivalence
