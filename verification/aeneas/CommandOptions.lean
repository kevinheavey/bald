import CommandState
import IteratorStream

/-! The other options of an ordinary link, one word at a time: the output and
its kind, the entry, search directories, forced names and kept sections. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs
open LinkReference.ScriptSource (Flags Argument Item)
namespace CommandOptions
variable {σ : Type} [Foreign σ]

/-- Neither LLVM's grammar nor PE. -/
def gnu : bald_args_plain.Grammar := ⟨false,false⟩

/-- Bald's `step` accepts the word `a`, whatever iterator holds the next words
`ws`, and leaves `ws'`. -/
def Took (a : Str) (ws : List Str) (b : Bald σ) (ws' : List Str) (b' : Bald σ) : Prop :=
  ∀ {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (j : I), IteratorStream.Reads it.next j ws →
    ∃ j', IteratorStream.Reads it.next j' ws' ∧
      bald_args_plain.step it gnu a j b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization =
        ok (.Ok .Handled,b'.input,b'.common,j',b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho,b'.optimization)

theorem took_scope {a : Str} {ws : List Str} {b : Bald σ} {o i stack} (p : pick scopes a = some o)
    (c : bald_args_state.scope.InputState.change_scope b.input b.stack o = ok (.Ok (),i,stack)) :
    Took a ws b ws {b with input := i, stack := stack} := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,p,bind_ok,c]
  rfl

def section_ (l : bald_args_state.ElfLayoutState (σ := σ)) : Section → bald_args_state.ElfLayoutState (σ := σ)
  | .collect on => {l with args := {l.args with gc_sections := on}}
  | .index on => {l with args := {l.args with eh_frame_hdr := on}, eh_frame_hdr_explicit := true}
  | .identity on => {l with build_id := if on then .Selected (.Hash .Sha1) else .Disabled}

theorem select_sections_eq (l : bald_args_state.ElfLayoutState (σ := σ)) (a : Str) :
    bald_args_plain.select_sections l a =
      ok ((pick sections a).isSome,((pick sections a).map (section_ l)).getD l) := by
  simp only [bald_args_plain.select_sections,core.str.traits.PartialEqStr.eq,bind_ok,
    sections,pick,decide_eq_true_eq,toStr_str]
  by_cases h1 : a = str "--gc-sections"
  · simp only [ite_eq_left h1]; rfl
  by_cases h2 : a = str "--no-gc-sections"
  · simp only [ite_eq_right h1,ite_eq_left h2]; rfl
  by_cases h3 : a = str "--eh-frame-hdr"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,decide_eq_true h3]; rfl
  by_cases h4 : a = str "--no-eh-frame-hdr"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4,decide_eq_false h3]; rfl
  by_cases h5 : a = str "--build-id"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_left h5,
      bald_args_build_id.Selection.apply,bind_ok]; rfl
  by_cases h6 : a = str "--no-build-id"
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_left h6,
      bald_args_build_id.Selection.apply,bind_ok]; rfl
  · simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6]; rfl

theorem took_section {a : Str} {ws : List Str} {b : Bald σ} {o} (n : pick scopes a = none)
    (p : pick sections a = some o) : Took a ws b ws {b with layout := section_ b.layout o} := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,n,select_sections_eq,p,bind_ok]
  rfl

def removed (c : bald_args_state.CommonState) : Removal → bald_args_state.CommonState
  | .all => {c with args := {c.args with strip_all := true}}
  | .debug => {c with args := {c.args with strip_debug := true, strip_all := false}}
  | .locals => {c with args := {c.args with discard_locals := true}}
  | .temporaries => {c with args := {c.args with temporaries := .None, discard_locals := false}}
  | .nothing => {c with args := {c.args with temporaries := .All, discard_locals := false}}

/-- In GNU ld a strip option also cancels `--retain-symbols-file`. -/
def kept_names (l : bald_args_state.ElfLinkState) : Removal → bald_args_state.ElfLinkState
  | .all | .debug => {l with args := {l.args with retain_symbols := none}}
  | .locals | .temporaries | .nothing => l

theorem leave_none {a : Str} (n : pick removals a = none) (c : bald_args_state.CommonState)
    (l : bald_args_state.ElfLinkState) (ld64 : Bool) :
    bald_args_plain.leave_out c l a ld64 = ok (false,c,l) := by
  simp only [removals,pick] at n
  repeat' split at n
  all_goals first
    | (cases n; done)
    | simp only [bald_args_plain.leave_out,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq,toStr_str,
        ↓reduceIte, *]

theorem leave_some {a : Str} {o} (p : pick removals a = some o) {c : bald_args_state.CommonState}
    {l : bald_args_state.ElfLinkState} {g} (mode : c.mode = .Gnu g) :
    bald_args_plain.leave_out c l a false = ok (true,removed c o,kept_names l o) := by
  have keep (args) : bald_args_values.retain_mode false {c with args := args} l =
      ok ({c with args := args},{l with args := {l.args with retain_symbols := none}}) := by
    simp [bald_args_values.retain_mode,mode,bald_args_output_mode.OutputMode.lld]
  clear mode
  simp only [removals,pick] at p
  repeat' split at p
  all_goals
    first
      | (cases p; done)
      | (cases p
         rename_i word
         replace word := eq_true word
         simp only [bald_args_plain.leave_out,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq,toStr_str,
           ↓reduceIte,Bool.and_false, *]
         rfl)

theorem took_removal {a : Str} {ws : List Str} {b : Bald σ} {o g} (n1 : pick scopes a = none)
    (n2 : pick sections a = none) (p : pick removals a = some o) (mode : b.common.mode = .Gnu g)
    (ld64 : b.macho.ld64_syntax = false) :
    Took a ws b ws {b with common := removed b.common o, link := kept_names b.link o} := by
  intro I it j reads
  refine ⟨j,reads,?_⟩
  simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,bind_ok,ld64,leave_some p mode]
  rfl

/-- `step` itself reads the value of these words. -/
def Free (a : Str) : Prop :=
  a ≠ str "-u" ∧ a ≠ str "--undefined" ∧ a ≠ str "-dynamic-linker" ∧ a ≠ str "--dynamic-linker" ∧ a ≠ str "-I"

/-- The words that none of these tables has. -/
structure Later (a : Str) : Prop where
  scope : pick scopes a = none
  section_ : pick sections a = none
  removal : pick removals a = none
  forced : Free a
  setting : pick settings a = none
  named : pick names a = none

theorem choose_ok {s t : State} {k} (gnu : s.job.options.flavor = some .gnu) (e : s.choose k = .ok t) :
    s.job.finish.relocatable = false ∧ t = {s.kind k with shared := s.shared || k == .shared} := by
  unfold State.choose at e
  split at e
  · exact (invalid_not e).elim
  · rename_i no
    cases e
    exact ⟨by simpa [gnu] using no,rfl⟩

theorem select_ok {g : bald_args_output_mode.Gnu} {k : Kind} (h : Kinds k g) (whole : partly (.Gnu g) = false) :
    bald_args_output_mode.Gnu.select g .Executable = ok (.Ok (),.Executable (CommandOptions.shared (.Gnu g))) ∧
    bald_args_output_mode.Gnu.select g .Pie = ok (.Ok (),.Pie (CommandOptions.shared (.Gnu g))) ∧
    bald_args_output_mode.Gnu.select g .Shared = ok (.Ok (),.Shared) := by
  cases h with
  | relocatable => cases whole
  | _ => simp [CommandOptions.shared,bald_args_output_mode.Gnu.select,bald_args_output_mode.Gnu.was_shared,bald_args_output_mode.Gnu.kind]

theorem took_mode {a : Str} {ws : List Str} {b : Bald σ} {s : State} {k free : Nat} (h : Carries s b) (r : Spare b k free)
    (later : Later a) {m : bald_args_spelling.link_mode.LinkMode} (p : pick modes a = some m)
    (plain : m ≠ .Shared true ∧ m ≠ .Relocatable true) {t : State} (e : chosen m s = .ok t) :
    ∃ b', Took a ws b ws b' ∧ Carries t b' ∧ Spare b' k free := by
  obtain ⟨input,stack,common,layout,link,dynamic,macho,optimization⟩ := b
  obtain ⟨inputs,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader,more⟩ := h
  obtain ⟨room,r1,r2,r3,r5⟩ := r
  have quiet (l) : Inputs {s with flags.static := true, leading := l} {input with link_static := true} stack :=
    ⟨inputs.argv,by simp [inputs.settings],inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,
      inputs.depth,inputs.items⟩
  have loud : Inputs {s with flags.static := false} {input with link_static := false} stack :=
    ⟨inputs.argv,by simp [inputs.settings],inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,
      inputs.depth,inputs.items⟩
  have room' (t) : Room {input with link_static := t} stack k := ⟨room.inputs,room.stack,room.ordinal,room.depth⟩
  obtain ⟨args,threads,icf,m0,hash,orders,trace,repro,version,print,grammar,apart,cross,goldOrMold,gold,ppc,info,map,printed⟩ := common
  simp only at ld64 out mode output entry finish
  subst mode
  have start {b' : Bald σ} (run : ∀ {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (j : I),
      bald_args_plain.step it gnu a j input stack ⟨args,threads,icf,.Gnu g,hash,orders,trace,repro,version,print,
        grammar,apart,cross,goldOrMold,gold,ppc,info,map,printed⟩ layout link dynamic macho optimization =
        ok (.Ok .Handled,b'.input,b'.common,j,b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho,b'.optimization)) :
      Took a ws ⟨input,stack,⟨args,threads,icf,.Gnu g,hash,orders,trace,repro,version,print,
        grammar,apart,cross,goldOrMold,gold,ppc,info,map,printed⟩,layout,link,dynamic,macho,optimization⟩ ws b' := fun it j reads => ⟨j,reads,run it j⟩
  let common (g) : bald_args_state.CommonState := ⟨args,threads,icf,.Gnu g,hash,orders,trace,repro,version,print,
    grammar,apart,cross,goldOrMold,gold,ppc,info,map,printed⟩
  obtain ⟨w,whole⟩ : ∃ w, bald_args_output_mode.OutputMode.relocatable (.Gnu g) = ok w := by
    cases g <;> simp [bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.requests,
      bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,bald_args_elf.OutputKind.is_pie,
      bald_args_elf.OutputKind.is_relocatable]
  have before : s.job.finish.relocatable = partly (.Gnu g) := by rw [finish]; rfl
  have finishes {g'} (one : partly (.Gnu g) = false) (two : partly (.Gnu g') = false) {c layout' macho'}
      (e1 : c = common g') (e2 : layout' = layout) :
      s.job.finish = finishing ⟨input,stack,c,layout',link,dynamic,macho',optimization⟩ := by
    subst e1 e2
    rw [finish]
    simp only [finishing,common,one,two]
  have same (q) (c : Bool) : Inputs {s.kind q with shared := c} input stack :=
    ⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
      inputs.items⟩
  have first : (layout.static_mode || decide (input.inputs.length = 0)) = (s.leading || s.fresh) := by
    have := inputs.items.fresh
    rw [State.fresh,this]
    exact congrArg (· || _) more.leading
  cases m with
  | Static =>
    cases e
    refine ⟨⟨{input with link_static := true},stack,common g,
      {layout with static_mode := layout.static_mode || decide (input.inputs.length = 0)},link,dynamic,
      {macho with static_executable := !w},optimization⟩,start fun it j => ?_,
      ⟨quiet _,⟨ld64,out,packs⟩,⟨g,rfl,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader,aged% more first⟩,⟨room' _,r1,r2,r3,r5⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,whole,alloc.vec.Vec.is_empty,core.result.Result.Insts.CoreOpsTry.branch]
  | Archive =>
    cases e
    refine ⟨⟨{input with link_static := true},stack,common g,
      {layout with static_mode := layout.static_mode || decide (input.inputs.length = 0)},link,dynamic,macho,optimization⟩,
      start fun it j => ?_,
      ⟨quiet _,⟨ld64,out,packs⟩,⟨g,rfl,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader,aged% more first⟩,⟨room' _,r1,r2,r3,r5⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
      bald_args_output_mode.OutputMode.lld,alloc.vec.Vec.is_empty]
    cases macho; simp_all
  | Dynamic =>
    cases e
    refine ⟨⟨{input with link_static := false},stack,common g,layout,link,dynamic,macho,optimization⟩,start fun it j => ?_,
      ⟨loud,⟨ld64,out,packs⟩,⟨g,rfl,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader,kept% more⟩,⟨room' _,r1,r2,r3,r5⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch]
    cases macho; simp_all
  | Pie =>
    obtain ⟨one,rfl⟩ := choose_ok more.flavor e
    obtain ⟨ex,pie,shared⟩ := select_ok kind (before.symm.trans one)
    refine ⟨⟨input,stack,common (.Pie (CommandOptions.shared (.Gnu g))),layout,link,dynamic,
      {macho with pie := true},optimization⟩,start fun it j => ?_,
      ⟨same _ _,⟨ld64,out,packs⟩,⟨_,rfl,.pie _⟩,output,entry,dirs,forced,gc,header,finishes (before.symm.trans one) rfl rfl rfl,switches,loader,turned% more ((Bool.or_false _).trans more.left) (fun _ => more.settled.1 (before.symm.trans one))⟩,⟨room,r1,r2,r3,r5⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,pie,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
      bald_args_output_mode.OutputMode.select]
  | Executable =>
    obtain ⟨one,rfl⟩ := choose_ok more.flavor e
    obtain ⟨ex,pie,shared⟩ := select_ok kind (before.symm.trans one)
    refine ⟨⟨input,stack,common (.Executable (CommandOptions.shared (.Gnu g))),layout,link,dynamic,macho,optimization⟩,start fun it j => ?_,
      ⟨same _ _,⟨ld64,out,packs⟩,⟨_,rfl,.executable _⟩,output,entry,dirs,forced,gc,header,finishes (before.symm.trans one) rfl rfl rfl,switches,loader,turned% more ((Bool.or_false _).trans more.left) (fun _ => more.settled.1 (before.symm.trans one))⟩,⟨room,r1,r2,r3,r5⟩⟩
    simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
      core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
    simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,ex,
      core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
      bald_args_output_mode.OutputMode.select]
    cases macho; simp_all
  | Shared dll =>
    cases dll
    · obtain ⟨one,rfl⟩ := choose_ok more.flavor e
      obtain ⟨ex,pie,shared⟩ := select_ok kind (before.symm.trans one)
      refine ⟨⟨input,stack,common .Shared,layout,link,dynamic,macho,optimization⟩,start fun it j => ?_,
        ⟨same _ _,⟨ld64,out,packs⟩,⟨_,rfl,.shared⟩,output,entry,dirs,forced,gc,header,finishes (before.symm.trans one) rfl rfl rfl,switches,loader,turned% more (Bool.or_true _) (fun _ => more.settled.1 (before.symm.trans one))⟩,⟨room,r1,r2,r3,r5⟩⟩
      simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
        core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
      simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,shared,
        core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
        bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
        bald_args_output_mode.OutputMode.select]
      cases macho; simp_all
    · exact (plain.1 rfl).elim
  | Relocatable c =>
    cases c
    · obtain ⟨g',step,rfl,kind,last'⟩ : ∃ g', bald_args_output_mode.Gnu.select g .Relocatable = ok (.Ok (),g') ∧
          t = {s.finishing ({· with relocatable := true}) with flags.static := true} ∧
          (partly (.Gnu g') = true ∧ Kinds s.job.kind g') ∧ CommandOptions.shared (.Gnu g') = CommandOptions.shared (.Gnu g) := by
        simp only [chosen,State.partly] at e
        split at e
        · exact (invalid_not e).elim
        · rename_i no
          cases e
          have no : s.job.kind = .executable := by simpa [more.flavor] using no
          rw [no] at kind ⊢
          cases kind with
          | executable c | relocatable c =>
            exact ⟨.Relocatable c,by simp [bald_args_output_mode.Gnu.select,bald_args_output_mode.Gnu.was_shared,
              bald_args_output_mode.Gnu.kind],rfl,⟨rfl,.relocatable _⟩,rfl⟩
      obtain ⟨last,kind⟩ := kind
      obtain ⟨layout',made,magic,is⟩ : ∃ layout', (if goldOrMold then ok layout else
          bald_args_values.magic_mode true true layout false) = ok layout' ∧
          ∃ magic, layout' = {layout with args := {layout.args with magic}} := by
        cases goldOrMold
        · refine ⟨{layout with args := {layout.args with magic := .OMagic}},?_,_,rfl⟩
          cases h : layout.args.magic <;> simp [bald_args_values.magic_mode,bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq,h]
        · exact ⟨_,rfl,_,rfl⟩
      have still : layout'.static_mode = layout.static_mode := by rw [is]
      refine ⟨⟨{input with link_static := true},stack,common g',layout',link,dynamic,
        {macho with static_executable := false},optimization⟩,start fun it j => ?_,
        ⟨⟨(quiet s.leading).argv,(quiet s.leading).settings,(quiet s.leading).plain,(quiet s.leading).saved,(quiet s.leading).coff,(quiet s.leading).lib,(quiet s.leading).matched,(quiet s.leading).depth,(quiet s.leading).items⟩,
          ⟨ld64,out,packs⟩,⟨g',rfl,kind⟩,output,entry,dirs,forced,by rw [is]; exact gc,by rw [is]; exact header,?_,switches,
          by rw [is]; exact loader,by rw [is]; exact turned% more (more.left.trans last'.symm) (fun no => Bool.noConfusion (last.symm.trans no))⟩,⟨room' _,r1,r2,r3,by rw [is]; exact r5⟩⟩
      · clear is
        simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
          core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
        cases goldOrMold
        · simp only [Bool.false_eq_true,↓reduceIte] at made
          simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,step,
            core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
            bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
            bald_args_output_mode.OutputMode.select,bald_args_output_mode.OutputMode.lld,made,← still]
        · obtain rfl : layout = layout' := by simpa using made
          simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,p,common,step,
            core.option.Try.branch,bald_args_plain.link_mode.apply,bald_args_plain.link_mode.settle,
            bald_args_macho.MachoArgs.uses_macho_options,core.option.Option.is_some,alloc.vec.Vec.is_empty,ld64,out,core.result.Result.Insts.CoreOpsTry.branch,
            bald_args_output_mode.OutputMode.select,bald_args_output_mode.OutputMode.lld]
      · simp only [State.finishing,State.link]
        rw [finish,is]
        simp only [finishing,common,last]
    · exact (plain.2 rfl).elim

open bald_args_state.operand (Operand)

def operand (x : Str) : Want → Option Operand
  | .output => some (.Output x true)
  | .entry => some (.Entry x)
  | .directory => some (.Directory x)
  | .library => some (.Library x)
  | .forced | .loader | .shortLoader => none

theorem take_eq {I : Type} (it : core.iter.traits.iterator.Iterator I Str) {j j' : I} {a x : Str} {w : Want} {o}
    (p : pick operands a = some w) (e : operand x w = some o)
    (later : Free a) (n : it.next j = ok (some x,j')) :
    Operand.take it a j false false false = ok (some o,j') := by
  simp only [operands,pick,later.1,later.2.1,later.2.2.1,later.2.2.2.1,later.2.2.2.2,↓reduceIte] at p
  simp only [Operand.take,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_eq_true_eq,n,
    Bool.false_eq_true,↓reduceIte,ite_self]
  repeat' split at p
  all_goals first | (cases p; cases e) | cases p
  all_goals (repeat' split) <;> first | rfl | contradiction

theorem output_path {i : bald_native_argv.Parse} (h : i.active = false) (x : Str) :
    bald_native_argv.Parse.output i x = ok (.Ok x.val,i) := by
  simp [bald_native_argv.Parse.output,bald_native_argv.Parse.operand,
    bald_native_argv.Parse.word_bytes,h,core.option.Option.map,core.option.OptionResult.transpose,core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.unwrap_or_else,
    bald_native_argv.Parse.output.closure.Insts.CoreOpsFunctionFnOnceTuplePathBuf.call_once,
    std.path.PathBuf.Insts.CoreConvertFromShared0T.from,Str.Insts.CoreConvertAsRefOsStr.as_ref]

theorem symbol_bytes {w : String} {n : LinkObjects.SymbolName} (h : symbol w = .ok n) {x : Str} (t : Text x w) :
    x.val.map (·.val) = n.bytes := by
  unfold symbol at h
  simp only at h
  split at h
  · cases h
    simp only [show w.toUTF8 = w.toByteArray from rfl,t.bytes,List.map_map]
    apply List.map_congr_left
    intro y _
    simp only [Function.comp,Nat.toUInt8,UInt8.toNat_ofNat']
    scalar_tac
  · cases h

theorem route_value {I : Type} (it : core.iter.traits.iterator.Iterator I Str) {j j' : I} {a x : Str} {w : Want} {o}
    {g : bald_args_output_mode.Gnu} (n : pick modes a = none)
    (p : pick operands a = some w) (e : operand x w = some o)
    (later : Free a) (step : it.next j = ok (some x,j')) :
    bald_args_plain.link_mode.route it (.Gnu g) a j false false false =
      ok (some (.Value o),.Gnu g,j') := by
  simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,n,core.option.Try.branch,
    core.option.FromResidual.from_residual,bald_args_output_mode.OutputMode.lld,take_eq it p e later step]

theorem reads_next {I : Type} {next : I → Result (Option Str × I)} {j : I} {x : Str} {xs : List Str}
    (h : IteratorStream.Reads next j (x::xs)) :
    ∃ j', next j = ok (some x,j') ∧ IteratorStream.Reads next j' xs := by
  cases h with
  | cons step rest => exact ⟨_,step,rest⟩

theorem not_forced {a : Str} {w : Want} (p : pick operands a = some w) (e : w ≠ .forced) (f : w ≠ .loader) (g : w ≠ .shortLoader) :
    Free a := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rintro rfl <;> simp only [operands,pick,↓reduceIte,ite_self] at p <;>
    (repeat' split at p) <;> cases p <;> first | exact e rfl | exact f rfl | exact g rfl

theorem pick_mem {α : Type} {rows : List (String × α)} {a : Str} {x : α} (p : pick rows a = some x) :
    ∃ w, (w,x) ∈ rows ∧ a = str w := by
  induction rows with
  | nil => cases p
  | cons r rows ih =>
    simp only [pick] at p
    split at p
    · rename_i e
      cases p
      exact ⟨_,List.mem_cons_self,e⟩
    · obtain ⟨w,m,e⟩ := ih p
      exact ⟨w,List.mem_cons_of_mem _ m,e⟩

theorem free_none {a : Str} (p : pick operands a = none) : Free a := by
  have all {rows : List (String × Want)} (p : pick rows a = none) : ∀ r ∈ rows, a ≠ str r.1 := by
    induction rows with
    | nil => nofun
    | cons r rows ih =>
      simp only [pick] at p
      split at p
      · cases p
      · rename_i no
        exact List.forall_mem_cons.mpr ⟨no,ih p⟩
  have := all p
  simp only [operands,List.forall_mem_cons] at this
  exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2.1,this.2.2.2.2.1⟩

theorem took_loader {a x : Str} {w : String} {ws : List Str} {b : Bald σ} (n1 : pick scopes a = none)
    (n2 : pick sections a = none) (n4 : pick removals a = none)
    (p : pick operands a = some .loader) (text : Text x w) :
    Took a (x::ws) b ws {b with layout := {b.layout with
      args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true, dynamic_linker_long := true}}} := by
  intro I it j reads
  obtain ⟨j',step,rest⟩ := reads_next reads
  refine ⟨j',rest,?_⟩
  have made : alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w := text
  have one : a ≠ str "-u" := by
    rintro rfl; simp only [operands,pick,↓reduceIte] at p; cases p
  have two : a ≠ str "--undefined" := by
    rintro rfl; simp only [operands,pick,↓reduceIte,ite_self] at p; cases p
  have word : a = str "-dynamic-linker" ∨ a = str "--dynamic-linker" := by
    obtain ⟨w,m,rfl⟩ := pick_mem p
    simp only [operands,List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_false,and_true,List.not_mem_nil,or_false,
      false_or] at m
    rcases m with rfl | rfl <;> simp
  have is : (decide (a = str "-dynamic-linker") = true) = True ∨ (decide (a = str "-dynamic-linker") = true) = False ∧
      (decide (a = str "--dynamic-linker") = true) = True := by
    by_cases first : a = str "-dynamic-linker"
    · exact .inl (by simp [first])
    · exact .inr ⟨by simp [first],by simp [word.resolve_left first]⟩
  simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,core.str.traits.PartialEqStr.eq,
    toStr_str,bind_ok,step,core.convert.IntoFrom.into,one,two,decide_false,Bool.false_eq_true,↓reduceIte,
    Option.isSome_none,Option.map_none,Option.getD_none]
  have done : (alloc.string.String.Insts.CoreConvertFromShared0Str.from x >>= fun w =>
      ok (core.result.Result.Ok (E := bald_args_plain.Refusal) bald_args_plain.Step.Handled,b.input,b.common,j',b.stack,
        ({b.layout with args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true, dynamic_linker_long := true}} :
          bald_args_state.ElfLayoutState (σ := σ)),b.link,b.dynamic,b.macho,b.optimization)) = ok (.Ok .Handled,b.input,b.common,j',b.stack,
        {b.layout with args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true, dynamic_linker_long := true}},
        b.link,b.dynamic,b.macho,b.optimization) := by rw [made]; exact bind_ok _ _
  refine Eq.trans ?_ done
  rcases is with is | ⟨no,is⟩
  · simp only [is,↓reduceIte,bind_ok]
    rfl
  · simp only [no,is,↓reduceIte,bind_ok]
    rfl

theorem took_short {a x : Str} {w : String} {ws : List Str} {b : Bald σ} (n1 : pick scopes a = none)
    (n2 : pick sections a = none) (n4 : pick removals a = none)
    (p : pick operands a = some .shortLoader) (text : Text x w) :
    Took a (x::ws) b ws {b with layout := {b.layout with
      args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true}}} := by
  intro I it j reads
  obtain ⟨j',step,rest⟩ := reads_next reads
  refine ⟨j',rest,?_⟩
  have made : alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w := text
  obtain rfl : a = str "-I" := by
    obtain ⟨w,m,rfl⟩ := pick_mem p
    simp only [operands,List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_false,and_true,List.not_mem_nil,or_false,
      false_or] at m
    rw [m]
  have no : ∀ w ∈ ["-u","--undefined","-dynamic-linker","--dynamic-linker"], str "-I" ≠ str w := by
    have small : ∀ w ∈ ["-u","--undefined","-dynamic-linker","--dynamic-linker"], w.toByteArray.size ≤ 64 ∧ lit "-I" ≠ lit w := by decide +kernel
    intro w m
    rw [str_lit (w := "-I") (by decide +kernel),str_lit (small w m).1]
    exact (small w m).2
  simp only [List.forall_mem_cons] at no
  obtain ⟨one,two,three,four,_⟩ := no
  simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,core.str.traits.PartialEqStr.eq,
    toStr_str,bind_ok,step,core.convert.IntoFrom.into,one,two,three,four,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,
    Option.isSome_none,Option.map_none,Option.getD_none]
  have done : (alloc.string.String.Insts.CoreConvertFromShared0Str.from x >>= fun w =>
      ok (core.result.Result.Ok (E := bald_args_plain.Refusal) bald_args_plain.Step.Handled,b.input,b.common,j',b.stack,
        ({b.layout with args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true}} : bald_args_state.ElfLayoutState (σ := σ)),b.link,b.dynamic,b.macho,b.optimization)) =
      ok (.Ok .Handled,b.input,b.common,j',b.stack,{b.layout with args := {b.layout.args with dynamic_linker := w, dynamic_linker_given := true}},b.link,b.dynamic,b.macho,b.optimization) := by
    rw [made]; exact bind_ok _ _
  refine Eq.trans ?_ done
  rfl

theorem took_value {a x : Str} {w : String} {ws : List Str} {b : Bald σ} {s t : State} {k m : Nat} (h : Carries s b)
    (r : Spare b (k+1) m) (n1 : pick scopes a = none) (n2 : pick sections a = none) (n3 : pick modes a = none)
    (n4 : pick removals a = none) (n6 : pick settings a = none) (n7 : pick names a = none) {want : Want} (p : pick operands a = some want) (text : Text x w) (e : wanted want s w = .ok t) :
    ∃ b', Took a (x::ws) b ws b' ∧ Carries t b' ∧ Spare b' k m := by
  obtain ⟨input,stack,common,layout,link,dynamic,macho,optimization⟩ := b
  obtain ⟨inputs,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,loader,more⟩ := h
  obtain ⟨room,r1,r2,r3,r5⟩ := r
  simp only at ld64 out mode output entry dirs forced gc header finish r1 r2 r3 inputs room
  have r4 := And.intro (fun n m => (Nat.le_succ (n+k)).trans (r5.1 n m)) r5.2
  have less : Room input stack k := by
    refine ⟨?_,?_,?_,fun d gnu => ?_⟩
    · have := room.inputs; omega
    · have := room.stack; omega
    · have := room.ordinal; omega
    · have := room.depth d gnu; omega
  have same : ({common with mode := .Gnu g} : bald_args_state.CommonState) = common := by rw [← mode]
  have route {I : Type} (it : core.iter.traits.iterator.Iterator I Str) {j j' : I} {o} (e : operand x want = some o)
      (later : Free a) (step : it.next j = ok (some x,j')) :=
    route_value it (g := g) n3 p e later step
  cases want with
  | output =>
    cases e
    have later := not_forced p nofun nofun nofun
    refine ⟨⟨input,stack,{common with args := {common.args with output := x.val, output_explicit := true}},layout,link,
      dynamic,macho,optimization⟩,fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,⟨x,text,rfl⟩,entry,dirs,forced,gc,header,finish,switches,loader,kept% more⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega,r4⟩⟩
    obtain ⟨j',step,rest⟩ := reads_next reads
    refine ⟨j',rest,?_⟩
    simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2.1,later.2.2.2.2,parse_setting,n6,parse_named,n7,ld64,out,gnu,mode,
      route it rfl later step,output_path inputs.argv,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch]
  | entry =>
    have later := not_forced p nofun nofun nofun
    cases y : symbol w with
    | error m => simp only [wanted,y] at e; cases e
    | ok start =>
    simp only [wanted,y] at e
    cases e
    refine ⟨⟨input,stack,{common with args := {common.args with entry := .CommandLine w}},layout,link,
      dynamic,macho,optimization⟩,fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,⟨w,rfl,y⟩,dirs,forced,gc,header,finish,switches,loader,kept% more⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega,r4⟩⟩
    obtain ⟨j',step,rest⟩ := reads_next reads
    refine ⟨j',rest,?_⟩
    simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2.1,later.2.2.2.2,parse_setting,n6,parse_named,n7,ld64,out,gnu,mode,
      route it rfl later step,core.str.Str.is_empty,bald_args_output_mode.OutputMode.lld,
      bald_args_common.EntryPoint.set_cli,bald_args_common.EntryPoint.set_explicit,core.convert.IntoFrom.into,
      show alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w from text]
  | directory =>
    cases e
    have later := not_forced p nofun nofun nofun
    obtain ⟨v,pushed,val⟩ := push_ok input.lib_dirs x.val (by omega)
    refine ⟨⟨{input with lib_dirs := v},stack,common,layout,link,dynamic,macho,optimization⟩,fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,?_,forced,gc,header,finish,switches,loader,kept% more⟩,
      ⟨⟨less.inputs,less.stack,less.ordinal,less.depth⟩,?_,by simp only; omega,by simp only; omega,r4⟩⟩
    · obtain ⟨j',step,rest⟩ := reads_next reads
      refine ⟨j',rest,?_⟩
      simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2.1,later.2.2.2.2,parse_setting,n6,parse_named,n7,ld64,out,gnu,mode,
        route it rfl later step,output_path inputs.argv,core.result.Result.map_err,pushed,
        core.result.Result.Insts.CoreOpsTry.branch,same]
    · simp only [val]
      exact List.rel_append dirs (.cons ⟨x,text,rfl⟩ .nil)
    · simp only [val,List.length_append,List.length_singleton]
      omega
  | library =>
    cases e
    have later := not_forced p nofun nofun nofun
    obtain ⟨y,v,made,pushed,is,room⟩ := push_ok' inputs room false (.library w)
    refine ⟨⟨{input with inputs := v},stack,common,layout,link,dynamic,macho,optimization⟩,fun it j reads => ?_,?_,
      ⟨room,by simp only; omega,by simp only; omega,by simp only; omega,r4⟩⟩
    · obtain ⟨j',step,rest⟩ := reads_next reads
      refine ⟨j',rest,?_⟩
      simp [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,toStr_str,later.1,later.2.1,later.2.2.1,later.2.2.2.1,later.2.2.2.2,parse_setting,n6,parse_named,n7,ld64,out,gnu,mode,
        route it rfl later step,core.convert.IntoFrom.into,bald_args_state.InputState.push,made,pushed,same,
        show alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w from text]
    · refine ⟨is,⟨ld64,out,packs⟩,⟨g,mode,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,by rw [State.add,addInput_eq]; exact kept% more⟩ <;>
        rw [State.add,addInput_eq] <;> assumption
  | forced =>
    cases y : symbol w with
    | error m => simp only [wanted,y] at e; cases e
    | ok n =>
    simp only [wanted,y] at e
    cases e
    obtain ⟨z,copied,same'⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 x (fun _ _ => rfl))
    obtain ⟨v,pushed,val⟩ := push_ok dynamic.args.undefined z (by omega)
    have word : a = str "-u" ∨ a = str "--undefined" := by
      obtain ⟨w,m,rfl⟩ := pick_mem p
      simp only [operands,List.mem_cons,Prod.mk.injEq,reduceCtorEq,and_false,and_true,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> simp
    refine ⟨⟨input,stack,common,layout,link,{dynamic with args := {dynamic.args with undefined := v}},macho,optimization⟩,
      fun it j reads => ?_,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,?_,gc,header,finish,switches,loader,kept% more⟩,
      ⟨less,by simp only; omega,?_,by simp only; omega,r4⟩⟩
    · obtain ⟨j',step,rest⟩ := reads_next reads
      refine ⟨j',rest,?_⟩
      have made : bald_script_name.Name.Insts.CoreConvertFromShared0Str.from x = ok z := by
        unfold bald_script_name.Name.Insts.CoreConvertFromShared0Str.from
        refine (bind_ok (x : Slice Std.U8) _).trans ?_
        simp only [copied,bind_ok]
      simp only [bald_args_plain.step,parse_scope,n1,select_sections_eq,n2,leave_none n4,core.str.traits.PartialEqStr.eq,toStr_str,
        bind_ok,step,core.convert.IntoFrom.into,Option.isSome_none,Option.map_none,Option.getD_none]
      have is : decide (a = str "-u") = true ∨ decide (a = str "-u") = false ∧ decide (a = str "--undefined") = true := by
        by_cases first : a = str "-u"
        · exact .inl (by simp [first])
        · exact .inr ⟨by simp [first],by simp [word.resolve_left first]⟩
      have done : (bald_script_name.Name.Insts.CoreConvertFromShared0Str.from x >>= fun n =>
          alloc.vec.Vec.push dynamic.args.undefined n >>= fun v =>
          ok (core.result.Result.Ok (E := bald_args_plain.Refusal) bald_args_plain.Step.Handled,input,common,j',stack,layout,link,
            ({dynamic with args := {dynamic.args with undefined := v}} : bald_args_state.ElfDynamicState (σ := σ)),macho,optimization)) =
          ok (.Ok .Handled,input,common,j',stack,layout,link,
            {dynamic with args := {dynamic.args with undefined := v}},macho,optimization) := by
        rw [made]
        refine (bind_ok _ _).trans ?_
        rw [pushed]
        exact bind_ok _ _
      refine Eq.trans ?_ done
      rcases is with is | ⟨no,is⟩
      · simp only [is,↓reduceIte,bind_ok]
        rfl
      · simp only [no,is,Bool.false_eq_true,↓reduceIte,bind_ok]
        rfl
    · simp only [val]
      refine List.rel_append forced (.cons ?_ .nil)
      have : z.val = x.val := by rw [same']; rfl
      simpa only [Symbol,this] using symbol_bytes y text
    · simp only [val,List.length_append,List.length_singleton]
      omega
  | loader =>
    cases e
    exact ⟨_,took_loader n1 n2 n4 p text,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,
        ⟨rfl,rfl,by simp only [State.loading,State.link,↓reduceIte]; rintro _ ⟨⟩; rfl⟩,kept% more⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega,r4⟩⟩
  | shortLoader =>
    cases e
    exact ⟨_,took_short n1 n2 n4 p text,
      ⟨⟨inputs.argv,inputs.settings,inputs.plain,inputs.saved,inputs.coff,inputs.lib,inputs.matched,inputs.depth,
        inputs.items⟩,⟨ld64,out,packs⟩,⟨g,mode,kind⟩,output,entry,dirs,forced,gc,header,finish,switches,
        ⟨rfl,loader.2.1,by simp only [State.loading,State.link,↓reduceIte]; rintro _ ⟨⟩; rfl⟩,kept% more⟩,
      ⟨less,by simp only; omega,by simp only; omega,by simp only; omega,r4⟩⟩

/-- A word that no table has changes nothing. -/
theorem step_none {a : Str} {b : Bald σ} {s : State} (h : Carries s b) (later : Later a) (n : pick modes a = none)
    (p : pick operands a = none) {I : Type} (it : core.iter.traits.iterator.Iterator I Str) (j : I) :
    bald_args_plain.step it gnu a j b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization =
      ok (.Ok .Unrecognized,b.input,b.common,j,b.stack,b.layout,b.link,b.dynamic,b.macho,b.optimization) := by
  obtain ⟨g,mode,_⟩ := h.kind
  obtain ⟨ld64,out,_⟩ := h.elf
  have far : ∀ r ∈ operands, a ≠ str r.1 := by
    revert p
    induction operands with
    | nil => nofun
    | cons r rows ih =>
      intro p
      simp only [pick] at p
      split at p
      · cases p
      · rename_i no
        exact List.forall_mem_cons.mpr ⟨no,ih p⟩
  simp only [operands,List.forall_mem_cons] at far
  have own (llvm lld ld64) (e : llvm = false) : bald_args_state.operand.Operand.take it a j llvm lld ld64 = ok (none,j) := by
    simp only [bald_args_state.operand.Operand.take,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,far,e,decide_false,
      Bool.false_eq_true,↓reduceIte,ite_self]
  simp only [bald_args_plain.step,parse_scope,later.scope,select_sections_eq,later.section_,leave_none later.removal,bind_ok,
    core.str.traits.PartialEqStr.eq,toStr_str,later.forced.1,later.forced.2.1,later.forced.2.2.1,later.forced.2.2.2.1,later.forced.2.2.2.2,
    parse_setting,later.setting,parse_named,later.named,ld64,out,gnu]
  simp [bald_args_plain.link_mode.route,bald_args_plain.link_mode.dispatch,parse_mode,n,mode,core.option.Try.branch,
    core.option.FromResidual.from_residual,bald_args_output_mode.OutputMode.lld,own]
  rw [← mode]

#print axioms took_scope
#print axioms step_none
#print axioms took_section
#print axioms took_removal
#print axioms took_mode
#print axioms took_loader
#print axioms took_short
#print axioms took_value
end CommandOptions
