import CommandHanded

/-! The last steps of the parser for GNU ld, from the state after the last word to `build_elf_args`. `finish::require_entry` adds the entry
point to the undefined names, and `finish::common_args` makes the options that all formats share. With them, `LinkArgs` agree with the
options of the Lean linker, and nothing about these two steps is assumed. -/
open Aeneas Aeneas.Std Result
open bald_args CommandOptions CommandAsked CommandHanded CommandSettle
open bald_args_plain.finish (listed listed_loop listed_loop.body require_entry common_args)
open LinkReference.Command (State)
namespace CommandFinish
variable {σ : Type} [Foreign σ]

theorem same_bytes (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  exact (List.map_injective_iff.mpr fun _ _ => UScalar.eq_of_val_eq).eq_iff

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem copied {v : Slice Std.U8} {w : alloc.vec.Vec Std.U8} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 v = ok w) : w.val = v.val := by
  obtain ⟨w',run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 v (fun _ _ => rfl))
  rw [value run h]
  have is : w'.slice = v := by simpa using is.symm
  exact congrArg Slice.val is

set_option linter.unusedSimpArgs false in
/-- `listed` finds a name among those from `i` on. -/
theorem listed_from (names : Slice bald_script_name.Name) (word : Slice Std.U8) (n : Nat) : ∀ i : Usize, names.val.length - i.val = n →
    listed_loop names word i = ok ((names.val.drop i.val).any fun x => decide (x.val = word.val)) := by
  induction n with
  | zero =>
    intro i left
    unfold listed_loop
    rw [loop.eq_def]
    have out : ¬i < Slice.len names := by scalar_tac
    simp only [listed_loop.body,out,ite_false,bind_ok]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro i left
    unfold listed_loop
    rw [loop.eq_def]
    have inside : i.val < names.val.length := by omega
    have into : i < Slice.len names := by scalar_tac
    have get : Slice.index_usize names i = ok names.val[i.val] := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem inside]
      rfl
    -- A translation without overflow checks adds with `wrapping_add`.
    obtain ⟨j,step,wraps,next⟩ := Straight.plusSize i 1#usize (by scalar_tac)
    rw [List.drop_eq_getElem_cons inside]
    generalize names.val[i.val] = x at get ⊢
    simp only [listed_loop.body,into,ite_true,get,bald_script_name.Name.as_bytes,same_bytes,bind_ok,List.any_cons]
    simp only [deref_val]
    by_cases e : x.val = word.val
    · simp only [e,decide_true,ite_true,bind_ok,Bool.true_or]
    · simp only [e,decide_false,Bool.false_eq_true,ite_false,step,wraps,lift,bind_ok,Bool.false_or]
      have rest := ih j (by simp_all; omega)
      unfold listed_loop at rest
      simp only [listed_loop.body,bald_script_name.Name.as_bytes,same_bytes,lift,bind_ok,deref_val] at rest
      rw [rest,next]
      rfl

theorem listed_exact (names : Slice bald_script_name.Name) (word : Slice Std.U8) :
    listed names word = ok (names.val.any fun x => decide (x.val = word.val)) := by
  have := listed_from names word _ 0#usize rfl
  simpa using this

/-- The word of the entry point: the one that the command or a script gives, or `_start`. -/
def Called (e : bald_args_common.EntryPoint) (word : List Std.U8) : Prop :=
  ∃ s, bald_args_common.EntryPoint.as_bytes e = ok s ∧ s.val = word

/-- Whether the command or a script names the entry point. -/
def requested : bald_args_common.EntryPoint → Bool
  | .CommandLine _ | .Script _ => true
  | _ => false

/-- Whether a link needs the entry point. `address` says that `-e` gives a number, and `replaced` that a script without ENTRY replaces GNU
ld's own. -/
def needs (c : bald_args_common.EntryPoint) (mode : bald_args_output_mode.State) (address replaced : Bool) : Bool :=
  !address && !partly mode && (requested c || !isShared mode && !replaced)

theorem modes {m : bald_args_output_mode.State} (gnu : ∃ g, m = .Gnu g) :
    bald_args_output_mode.OutputMode.relocatable m = ok (partly m) ∧ bald_args_output_mode.OutputMode.shared m = ok (isShared m) := by
  obtain ⟨g,rfl⟩ := gnu
  rcases g with _ | _ | _ | _ <;> simp [bald_args_output_mode.OutputMode.relocatable,bald_args_output_mode.OutputMode.shared,
    bald_args_output_mode.OutputMode.requests,bald_args_output_mode.Gnu.kind,bald_args_elf.OutputKind.is_shared,
    bald_args_elf.OutputKind.is_relocatable,bald_args_elf.OutputKind.is_pie,partly,isShared]

/-- The state with other undefined names. -/
def with_ (d : bald_args_state.ElfDynamicState (σ := σ)) (v : alloc.vec.Vec bald_script_name.Name) : bald_args_state.ElfDynamicState (σ := σ) :=
  {d with args := {d.args with undefined := v}}

/-- What both branches of `require_entry` do. -/
def added (e : bald_args_common.EntryPoint) (d : bald_args_state.ElfDynamicState (σ := σ)) : Result (bald_args_state.ElfDynamicState (σ := σ)) :=
  bald_args_common.EntryPoint.as_bytes e >>= fun word => core.slice.Slice.is_empty word >>= fun b => if b then ok d else
    listed (alloc.vec.Vec.deref d.args.undefined) word >>= fun b => if b then ok d else
      bald_script_name.Name.Insts.CoreConvertFromShared0SliceU8.from word >>= fun n =>
        alloc.vec.Vec.push d.args.undefined n >>= fun v => ok (with_ d v)

theorem added_exact {e : bald_args_common.EntryPoint} {d d' : bald_args_state.ElfDynamicState (σ := σ)} (run : added e d = ok d') :
    ∃ more : List bald_script_name.Name, d' = with_ d d'.args.undefined ∧
      d'.args.undefined.val = d.args.undefined.val ++ more ∧ (∀ v ∈ more, Called e v.val) ∧
      ∃ word, Called e word ∧ (word ≠ [] → ∃ v ∈ d'.args.undefined.val, v.val = word) := by
  unfold added at run
  obtain ⟨word,called,run⟩ := bound run
  obtain ⟨b,empty,run⟩ := bound run
  split at run
  · rename_i yes
    obtain rfl := value run rfl
    refine ⟨[],rfl,by simp,by simp,word.val,⟨word,called,rfl⟩,fun some_ => absurd ?_ some_⟩
    subst yes
    simpa [core.slice.Slice.is_empty] using empty
  · obtain ⟨q,found,run⟩ := bound run
    have found := value ((listed_exact _ _).symm.trans found) rfl
    rw [deref_val] at found
    split at run
    · rename_i here
      rw [here] at found
      obtain rfl := value run rfl
      refine ⟨[],rfl,by simp,by simp,word.val,⟨word,called,rfl⟩,fun _ => ?_⟩
      obtain ⟨v,m,e⟩ := List.any_eq_true.mp found
      exact ⟨v,m,of_decide_eq_true e⟩
    · obtain ⟨n,copy,run⟩ := bound run
      obtain ⟨v,push,run⟩ := bound run
      obtain rfl := value run rfl
      have same : n.val = word.val := by
        obtain ⟨u,made,_⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 word (fun _ _ => rfl))
        have one : bald_script_name.Name.Insts.CoreConvertFromShared0SliceU8.from word = ok u := by
          unfold bald_script_name.Name.Insts.CoreConvertFromShared0SliceU8.from
          rw [made]
          exact bind_ok _ _
        obtain rfl := value one copy
        exact copied made
      have all := CommandSettle.pushed push
      exact ⟨[n],rfl,all,fun v m => by obtain rfl := List.mem_singleton.mp m; exact ⟨word,called,same.symm⟩,word.val,⟨word,called,rfl⟩,fun _ => ⟨n,by rw [show (with_ d v).args.undefined = v from rfl,all]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),same⟩⟩

theorem require_exact {c : bald_args_state.CommonState} (d : bald_args_state.ElfDynamicState (σ := σ)) (address replaced : Bool)
    (gnu : ∃ g, c.mode = .Gnu g) :
    require_entry c d address replaced = if needs c.args.entry c.mode address replaced then added c.args.entry d else ok d := by
  obtain ⟨m1,m2⟩ := modes gnu
  have wanted : bald_args_common.EntryPoint.requested c.args.entry = ok (requested c.args.entry) := by cases c.args.entry <;> rfl
  unfold require_entry
  simp only [m1,m2,wanted,bind_ok,needs]
  rcases Bool.eq_false_or_eq_true (partly c.mode) with p | p <;> rcases Bool.eq_false_or_eq_true (requested c.args.entry) with q | q <;>
    rcases Bool.eq_false_or_eq_true (isShared c.mode) with s | s <;> cases address <;> cases replaced <;>
    simp only [p,q,s,Bool.not_true,Bool.not_false,Bool.and_true,Bool.or_true,Bool.and_false,Bool.or_false,ite_true,ite_false,
      Bool.false_eq_true]
  all_goals rfl

/-- **The entry point joins the undefined names exactly if the link needs it, and only if it isn't there yet.** All else stays. -/
theorem entry_added {c : bald_args_state.CommonState} {d d' : bald_args_state.ElfDynamicState (σ := σ)} {address replaced : Bool}
    (gnu : ∃ g, c.mode = .Gnu g) (run : require_entry c d address replaced = ok d') :
    ∃ more : List bald_script_name.Name, d' = with_ d d'.args.undefined ∧
      d'.args.undefined.val = d.args.undefined.val ++ more ∧
      (∀ v ∈ more, Called c.args.entry v.val ∧ needs c.args.entry c.mode address replaced = true) ∧
      (needs c.args.entry c.mode address replaced = true →
        ∃ word, Called c.args.entry word ∧ (word ≠ [] → ∃ v ∈ d'.args.undefined.val, v.val = word)) := by
  rw [require_exact d address replaced gnu] at run
  split at run
  · rename_i yes
    obtain ⟨more,h1,h2,h3,h4⟩ := added_exact run
    exact ⟨more,h1,h2,fun v m => ⟨h3 v m,yes⟩,fun _ => h4⟩
  · rename_i no
    obtain rfl := value run rfl
    exact ⟨[],rfl,by simp,by simp,fun yes => absurd yes no⟩

/-! ## The whole way -/

/-- What `finish_parse` does between the last word and these steps: it settles the requests that the words left (`CommandSettle.settled`),
turns names of files into paths, and changes no option of `told`. `Kept` and `Passed` say what stays. `c` and `d` are the parts of the parser's state that `require_entry` and
`common_args` get, `s`, `kind` and `left` what `build_elf_args` gets, and `a` the options for all formats. `CommandEnd.finished`
proves this for a command without a script. -/
structure Finished (b : Bald σ) (c : bald_args_state.CommonState) (d : bald_args_state.ElfDynamicState (σ := σ))
    (s : bald_args_build_elf.ElfBuildStates (σ := σ)) (a : bald_args_common.CommonArgs) (kind : bald_args_elf.OutputKind)
    (left data : Bool) : Prop where
  lld : s.lld = false
  kept : Kept b s.elf_layout.args s.elf_link.args d.args
  z : s.elf_link.z = b.link.z
  reports : s.elf_link.unresolved_diagnostics = b.link.unresolved_diagnostics
  build : (s.build_id.bind fun id => identity (.Selected id)) = identity b.layout.build_id
  undefined : d.args.undefined = b.dynamic.args.undefined
  values : d.args.defsyms.val = b.dynamic.args.defsyms.val ++ b.dynamic.exports.val.flatMap numbers'
  explicit : d.dynamic_list_explicit = lists b
  data : data = b.dynamic.args.dynamic_data
  enters : ∃ address replaced, require_entry c d address replaced = ok s.elf_dynamic
  makes : ∃ files names icf threads, common_args c.args c.mode s.elf_link.z files names icf threads = ok a
  mode : c.mode = b.common.mode
  kind : ∃ macho, bald_args_output_mode.OutputMode.resolve c.mode macho = ok (.Ok kind)
  left : left = (shared c.mode && !isShared c.mode)
  soname : c.args.soname = b.common.args.soname
  entry : c.args.entry = b.common.args.entry
  init : c.args.init = b.common.args.init
  paths : c.args.rpath = b.common.args.rpath
  base : c.args.image_base = b.common.args.image_base
  fatal : c.args.fatal_warnings = b.common.args.fatal_warnings
  hidden : c.args.no_warnings = b.common.args.no_warnings

theorem allowed (m : bald_args_common.MultipleDefinitions) :
    bald_args_common.MultipleDefinitions.allowed m = ok !(m matches .Reject) := by
  cases m <;> simp [bald_args_common.MultipleDefinitions.allowed,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    bald_args_common.MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions.eq,Discriminant.read_discriminant,
    bald_args_common.MultipleDefinitions.read_discriminant]

theorem start_name {e : bald_args_common.EntryPoint} {word : List Std.U8} (plain : (∃ x, e = .CommandLine x) ∨ e = .DriverDefault)
    (h : Called e word) : CoreLink.ofLetters (word.map (·.val)) = (match e with
      | .CommandLine x => some (CoreLink.named x)
      | _ => none).getD "_start" := by
  obtain ⟨s,made,rfl⟩ := h
  rcases plain with ⟨x,rfl⟩ | rfl
  · simp only [bald_args_common.EntryPoint.as_bytes,alloc.string.String.as_bytes,alloc.string.String.Insts.CoreBorrowBorrowStr.borrow] at made
    split at made
    · obtain rfl := value made rfl
      simp only [Option.getD_some,CoreLink.named,CoreLink.spell]
      congr 1
      simp
      exact fun _ _ => rfl
    · change (fail _ : Result (Slice Std.U8)) = ok s at made
      simp at made
  · simp only [bald_args_common.EntryPoint.as_bytes,bald_args_common.DEFAULT_ENTRY,core.str.Str.as_bytes] at made
    obtain rfl := value made rfl
    decide +kernel

/-- What `CommandHanded` needs follows, with the names that `require_entry` adds. -/
theorem Finished.passed {t : State} {b : Bald σ} (h : Carries t b) {c d s a kind left data}
    (f : Finished (σ := σ) b c d s a kind left data) :
    ∃ more, Passed b s a kind left data more ∧ ∀ v ∈ more, CoreLink.ofLetters (v.val.map (·.val)) = (asked b).entry.getD "_start" ∧
      ((asked b).kind = .shared → (asked b).entry.isSome = true) := by
  obtain ⟨g,mode,_⟩ := h.kind
  have gnu : ∃ g, c.mode = .Gnu g := ⟨g,f.mode.trans mode⟩
  have plain : (∃ x, b.common.args.entry = .CommandLine x) ∨ b.common.args.entry = .DriverDefault := by
    have := h.entry
    unfold Start at this
    split at this
    · obtain ⟨x,e,_⟩ := this; exact .inl ⟨x,e⟩
    · exact .inr this
  obtain ⟨address,replaced,run⟩ := f.enters
  obtain ⟨more,same,all,names,_⟩ := entry_added gnu run
  obtain ⟨files,paths,icf,threads,made⟩ := f.makes
  obtain ⟨m1,m2⟩ := modes gnu
  have made : a = {c.args with
      inputs := files.1, lib_dirs := files.2, output_name := paths.1, time_trace := paths.2, icf, threads
      strip_all := a.strip_all, shared := isShared c.mode, relocatable := partly c.mode
      allow_multiple_def := !(s.elf_link.z.multiple_definitions matches .Reject)} := by
    simp only [common_args,m1,m2,allowed,bind_ok] at made
    obtain ⟨_,_,made⟩ := bound made
    obtain rfl := value made rfl
    rfl
  refine ⟨more,{
    lld := f.lld, z := f.z, reports := f.reports, build := f.build, data := f.data
    kind := by rw [← f.mode]; exact f.kind
    left := by rw [← f.mode]; exact f.left
    kept := ?_, undefined := ?_, values := ?_, explicit := ?_
    soname := by rw [made]; exact f.soname
    entry := by rw [made]; exact f.entry
    init := by rw [made]; exact f.init
    paths := by rw [made]; exact f.paths
    base := by rw [made]; exact f.base
    fatal := by rw [made]; exact f.fatal
    hidden := by rw [made]; exact f.hidden
    multiple := (congrArg (·.allow_multiple_def) made).trans (by rw [f.z]; rfl) },fun v m => ⟨?_,fun lib => ?_⟩⟩
  · have moved : s.elf_dynamic.args = {d.args with undefined := s.elf_dynamic.args.undefined} := congrArg (·.args) same
    rw [moved]
    exact { f.kept with }
  · rw [all,f.undefined]
  · rw [same]; exact f.values
  · rw [same]; exact f.explicit
  · rw [start_name (by rw [f.entry]; exact plain) (names v m).1,f.entry]
    rfl
  · have needed := (names v m).2
    rw [f.entry,f.mode] at needed
    have is : isShared b.common.mode = true := by
      simp only [asked,mode] at lib
      rw [mode]
      clear * - lib
      rcases g with _ | _ | _ | _ <;> first | rfl | cases lib
    have asks : requested b.common.args.entry = true := by
      simp only [needs,is,Bool.not_true,Bool.false_and,Bool.or_false,Bool.and_eq_true] at needed
      exact needed.2
    rcases plain with ⟨x,e⟩ | e
    · simp [asked,e]
    · simp [e,requested] at asks

/-- **After a command that `Carries` covers, `LinkArgs` agree with the options of the Lean linker.** This takes the state after the last word
through the entry point, the shared options and `build_elf_args`. -/
theorem finished_agrees {t : State} {b : Bald σ} (h : Carries t b) (paged : t.job.loading.magic = .demand) (whole : partly b.common.mode = false)
    {c d s a kind left data} (f : Finished (σ := σ) b c d s a kind left data) {own : SystemLink.Options} {finish : LinkFinish.Options}
    (agrees : (asked b).Agrees own finish) (start : own.needsEntry = false → own.entry = none) (debug hash dirs) (static needed : Bool) :
    ∃ elf now, bald_args_build_elf.build_elf_args s (kind,left) debug hash dirs static needed = ok (.Ok elf) ∧
      told ⟨a,elf⟩ data = ok now ∧ now.Agrees own finish := by
  obtain ⟨more,passed,entry⟩ := f.passed h
  obtain ⟨elf,built,handed⟩ := handed (s := s) (by rw [f.z]; exact h.elf.2.2) kind left debug hash dirs static needed
  obtain ⟨now,tells,agree⟩ := told_agrees h paged whole passed handed agrees start entry
  exact ⟨elf,now,built,tells,agree⟩

#print axioms entry_added
#print axioms allowed
#print axioms finished_agrees
end CommandFinish
