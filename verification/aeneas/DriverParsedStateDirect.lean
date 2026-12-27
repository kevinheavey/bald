import DriverParsedStateCommand
import DriverParsedStatePrefix

/-! Derive the quiet fragment from the translated default constructor,
GNU prefix and file loop. No successful parser result is an input. -/
namespace DriverParsedState
open Aeneas Aeneas.Std Result bald_args
open CommandWords CommandOptions CommandInputs CommandTaken
open BaldStageCommand (First ready parts ReadAll settings)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ : Type} [Foreign σ] {s : State σ} {w : bald_args_plain.words.Before (σ := σ)}
  {line : Slice Str} {strip : Bool} {paths : List String}

private theorem directFile {p : String} (first : p.toList.head?.any Char.isAlphanum = true) :
    isFile p = true := by
  have no : p.startsWith "-" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨rest,eq⟩
    rw [← eq] at first
    change false = true at first
    contradiction
  simp [isFile,no]

private theorem suffix {args : List Str} (texts : List.Forall₂ Text args paths)
    (first : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true)
    {b : Bald σ} {ref} (inputs : Inputs ref b.input b.stack)
    (room : Room b.input b.stack args.length) :
    ∃ i, Reads args b {b with input := i} := by
  induction texts generalizing b ref with
  | nil => exact ⟨_,reads_none⟩
  | @cons a p tail ps text texts ih =>
    have file := directFile (first _ List.mem_cons_self)
    obtain ⟨_,v,made,pushed,after,enough⟩ := push_ok' inputs room true (.file text file)
    let next := {b with input := {b.input with inputs := v}}
    obtain ⟨i,more⟩ := ih (fun x h => first x (List.mem_cons_of_mem _ h)) (b := next) after enough
    refine ⟨i,reads_one (word_file (i := next.input) (file_word text file) ?_) more⟩
    simp [next,bald_args_state.InputState.push_file,
      show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,made,pushed]

private theorem splitWords {args : List Str} {flags : List String}
    (small : ∀ f ∈ flags, f.toByteArray.size ≤ 64)
    (texts : List.Forall₂ Text args (flags ++ paths)) :
    ∃ tail, args = flags.map lit ++ tail ∧ List.Forall₂ Text tail paths := by
  induction flags generalizing args with
  | nil => exact ⟨args,rfl,texts⟩
  | cons f fs ih =>
    cases texts with
    | cons head rest =>
      obtain ⟨tail,eq,words⟩ := ih (fun x h => small x (List.mem_cons_of_mem _ h)) rest
      exact ⟨tail,by rw [head.unique (text_lit (small f List.mem_cons_self)),eq]; rfl,words⟩

private theorem peel {α β : Type} {m : Result α} {f : α → Result β} {v}
    (h : (m >>= f) = ok v) : ∃ x, m = ok x ∧ f x = ok v := by
  cases m <;> simp_all

/-- Fields which the command comparison need not fully specify. For
example a raw package string cannot be recovered from its parsed value. -/
private theorem fresh (first : First s w) :
    (∃ names, s.elf_link.reports = reports names) ∧
    s.elf_dynamic.exports = alloc.vec.Vec.new _ ∧ s.elf_layout.args.package_metadata = none ∧
    s.common.information.output_format = none ∧ s.common.args.no_warnings = false ∧
    s.common.args.fatal_warnings = false ∧
    s.elf_layout.args.control.short_segment_starts.val = [none,none,none] := by
  have d := first.parts
  obtain ⟨_,names⟩ := d.names
  obtain ⟨layout,lo,_,_,_,_,_,_,_,_,_,pkg,_,_,starts,_⟩ := CommandStart.layout names
  obtain ⟨dyn,dy,_,_,_,_,_,_,_,_,_,_,_,exports,_⟩ := CommandStart.dynamic (σ := σ)
  have l : s.elf_layout = layout := by simpa using d.layout.symm.trans lo
  have e : s.elf_dynamic = dyn := by simpa using d.dynamic.symm.trans dy
  obtain ⟨c,c0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nw,ft,_⟩ := CommandStart.common
  have common : s.common = c := by simpa using d.common.symm.trans c0
  refine ⟨?_,by rw [e]; apply alloc.vec.Vec.ext; exact exports,by rwa [l],?_,
    by rwa [common],by rwa [common],by rwa [l]⟩
  · have h := d.link
    change bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default = ok s.elf_link at h
    unfold bald_args_state.ElfLinkState.Insts.CoreDefaultDefault.default at h
    iterate 3 obtain ⟨_,_,h⟩ := peel h
    simp only [bald_args_exports.Reports.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default,bind_ok,ok.injEq] at h
    rw [← h]
    exact ⟨_,rfl⟩
  · have h := d.common
    change bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok s.common at h
    unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at h
    iterate 6 obtain ⟨_,_,h⟩ := peel h
    simp only [bald_args_gnu_defaults.Information.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at h
    rw [← h]

theorem directRead (first : First s w) (texts : List.Forall₂ Text line.val (argv strip paths))
    (letters : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true)
    (small : paths.length ≤ U32.max) :
    ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧ Quiet t := by
  let flags := ["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"]
  have short : ∀ f ∈ flags, f.toByteArray.size ≤ 64 := by
    unfold flags
    cases strip <;> simp <;> decide +kernel
  obtain ⟨args,eq,files⟩ := splitWords short texts
  obtain ⟨b,pre,⟨ref,inputs⟩,room,asked,exps,package_,fmt,nowarn,fatal,starts,mode⟩ :=
    prefixed first strip args (by rw [files.length_eq]; exact small)
  obtain ⟨i,run⟩ := suffix files letters (b := b) inputs room
  have all : Reads line.val (ready s w) {b with input := i} := by rw [eq]; exact pre _ run
  obtain ⟨n,len,loop⟩ := reads_loop all line 0#usize rfl (Nat.zero_le _)
  obtain ⟨k,t,ran,full,same⟩ := BaldStageCommand.read_all (line := line) (b := {b with input := i})
    first.quiet ⟨n,len,by
      unfold bald_args_plain.words.read bald_args_plain.words.read_line
      exact after_ok loop rfl⟩
  obtain ⟨⟨names,r⟩,ex,p,f,nw,ft,st⟩ := fresh first
  refine ⟨k,t,ran,full,⟨names,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · change (parts t).link.reports = _
    rw [same]; exact asked.trans r
  · change (parts t).common.args.no_warnings = _
    rw [same]; exact nowarn.trans nw
  · change (parts t).common.args.fatal_warnings = _
    rw [same]; exact fatal.trans ft
  · change (parts t).layout.args.control.short_segment_starts.val = _
    rw [same]; exact (congrArg (·.val) starts).trans st
  · change (parts t).dynamic.exports = _
    rw [same]; exact exps.trans ex
  · change (parts t).common.information.output_format = _
    rw [same]; exact fmt.trans f
  · change (parts t).layout.args.package_metadata = _
    rw [same]; exact package_.trans p
  · change bald_args_output_mode.OutputMode.lld (parts t).common.mode = _
    rw [same]; simp [mode,bald_args_output_mode.OutputMode.lld]

/-- The actual quiet call consumes all the words and returns a state.
An independently derived ReadAll witness (for example from the command
theorem) describes precisely its pre-settlement parts. -/
theorem direct (calls : FrontCalls σ) (ops : Ops) (loaded : UInt8)
    (first : First s w) (texts : List.Forall₂ Text line.val (argv strip paths))
    (letters : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true)
    (small : paths.length ≤ U32.max) :
    ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
      parse calls ops loaded (argv strip paths) line s w = ok (.continued (trace loaded) (resumed t)) ∧
      ∀ b, ReadAll line s w b →
        CommandAsked.asked (parts (resumed t)) = CommandAsked.asked b ∧
        settings (parts (resumed t)) (argv strip paths) = settings b (argv strip paths) ∧
        ∀ ref, Carries ref b → Carries ref (parts (resumed t)) := by
  obtain ⟨n,t,ran,full,h⟩ := directRead first texts letters small
  refine ⟨n,t,ran,full,continued calls ops loaded letters ran texts.length_eq full h,?_⟩
  intro b read
  rw [← (sameRead read ran).1]
  exact ⟨rfl,rfl,fun _ => carried⟩

open LinkReference.Equivalence.DriverGnuDomain (Domain path)

/-- Apply directly to the GNU domain. In particular the script fields
outside ReadAll, the rejection flags and static/GC settings in the
driver's words::start result can all be read at Continue. -/
theorem domain (calls : FrontCalls σ) (ops : Ops) (loaded : UInt8)
    {disk args} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ Text line.val args) :
    ∃ u, parse calls ops loaded args line s w = ok (.continued (trace loaded) u) ∧
      u.common.cross_driver_options = false ∧
      ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
        u = resumed t ∧ u.script = t.script ∧
        u.elf_link.z.multiple_definitions = t.elf_link.z.multiple_definitions ∧
        u.common.args.no_warnings = t.common.args.no_warnings ∧
        u.elf_layout.static_mode = t.elf_layout.static_mode ∧
        u.elf_layout.args.gc_sections = t.elf_layout.args.gc_sections ∧
        CommandAsked.asked (parts u) = CommandAsked.asked (parts t) ∧
        settings (parts u) args = settings (parts t) args ∧
        ∀ ref, Carries ref (parts t) → Carries ref (parts u) := by
  obtain ⟨strip,ps,rfl,_,few,files⟩ := h
  have letters : ∀ p ∈ ps, p.toList.head?.any Char.isAlphanum = true := by
    intro p hp
    have valid := (files p hp).1
    simp only [path,Bool.and_eq_true] at valid
    exact valid.1.2
  obtain ⟨n,t,run,len,done_,_⟩ := direct calls ops loaded (strip := strip) first texts letters
    (few.trans (by rw [U32.max_eq]; decide +kernel))
  exact ⟨_,done_,rfl,n,t,run,len,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => carried⟩

#print axioms domain
#print axioms directRead
#print axioms direct
end DriverParsedState
