import LayoutBuildOptions
import ParseRun

/-! The record that layout makes for the dynamic section: where its flags come from, and that the names stay those that were chosen. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_layout_build_options bald_layout_dyn_sections ParseRun
namespace LayoutRecord
variable {σ : Type} [Foreign σ] [Calls σ]

macro "go" run:ident : tactic => `(tactic| obtain ⟨_,_,$run:ident⟩ := bind_ok.mp $run:ident)

/-- Only success goes on. -/
theorem kept {T : Type} {r : core.result.Result T anyhow.Error} {v : T} (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok w => cases Result.ok_injective h; rfl
  | Err e => cases Result.ok_injective h

/-- A step that failed makes the whole fail. -/
theorem lost {T : Type} {r : core.result.Result Never anyhow.Error} {x : core.result.Result T anyhow.Error}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame anyhow.Error) r = ok x) : ∃ e, x = .Err e := by
  cases r with
  | Ok n => cases n
  | Err e =>
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    exact ⟨_,(Result.ok_injective h).symm⟩

/-- The names that the dynamic section will point to. -/
structure Names (a b : bald_layout_types.DynamicMetadata) : Prop where
  needed : b.needed_off = a.needed_off
  soname : b.soname_off = a.soname_off
  runpath : b.runpath_off = a.runpath_off
  legacy : b.legacy_rpath = a.legacy_rpath
  audit : b.audit_off = a.audit_off
  depaudit : b.depaudit_off = a.depaudit_off
  filters : b.filter_offs = a.filter_offs
  auxiliaries : b.auxiliary_offs = a.auxiliary_offs

/-- The symbol for the load address comes with a name of its own, and moves no other. -/
theorem biased {metadata after : bald_layout_types.DynamicMetadata} {needed : Bool} (run : with_load_bias metadata needed = ok (.Ok after)) : Names metadata after := by
  unfold with_load_bias at run
  split at run
  · obtain ⟨⟨r,m⟩,made,run⟩ := bind_ok.mp run
    go run
    split at run
    on_goal 2 =>
      obtain ⟨_,no⟩ := lost run
      cases no
    cases Result.ok_injective run
    unfold bald_layout_dyn_strings.strings.allocate_load_bias at made
    repeat go made
    split at made
    on_goal 2 =>
      go made
      cases Result.ok_injective made
      obtain ⟨_,no⟩ := lost ‹_›
      cases no
    repeat go made
    split at made <;> repeat go made
    all_goals cases Result.ok_injective made; constructor <;> rfl
  · cases Result.ok_injective run
    constructor <;> rfl

/-- With a table of packed relocations, only those that can't be packed stay in the other one. -/
theorem counted {relative unpackable packable packed left : Std.U64} {c : Bool} (first : relative - unpackable = ok packable)
    (choice : (if c = true then ok packable else ok 0#u64) = ok packed) (rest : relative - packed = ok left) : left = relative ∨ left = unpackable := by
  have a := UScalar.sub_equiv relative unpackable
  have b := UScalar.sub_equiv relative packed
  rw [first] at a
  rw [rest] at b
  have a : relative.val = packable.val+unpackable.val := a.2.1
  have b : relative.val = left.val+packed.val := b.2.1
  cases c <;> cases Result.ok_injective choice
  · exact .inl (UScalar.eq_of_val_eq (by scalar_tac))
  · exact .inr (UScalar.eq_of_val_eq (by scalar_tac))
theorem counted' {relative unpackable packable packed left : Std.U64} {c : Bool} (first : lift (Std.U64.wrapping_sub relative unpackable) = ok packable)
    (choice : (if c = true then ok packable else ok 0#u64) = ok packed) (rest : lift (Std.U64.wrapping_sub relative packed) = ok left) :
    left = relative ∨ left = unpackable := by
  cases Result.ok_injective first
  cases Result.ok_injective rest
  cases c <;> cases Result.ok_injective choice
  · exact .inl (UScalar.eq_of_val_eq (by rw [U64.wrapping_sub_val_eq]; scalar_tac))
  · exact .inr (UScalar.eq_of_val_eq (by rw [U64.wrapping_sub_val_eq,U64.wrapping_sub_val_eq]; scalar_tac))

/-- One bit, or none. -/
theorem one_bit {b : Bool} {on text : Std.U64} (h : on * bald_elf_types.DF_TEXTREL = ok text) (is : lift (core.convert.num.FromU64Bool.from b) = ok on) :
    text.val = 0 ∨ text.val = 4 := by
  cases Result.ok_injective is
  unfold bald_elf_types.DF_TEXTREL at h
  cases b <;> cases Result.ok_injective h
  · exact .inl rfl
  · exact .inr rfl
theorem one_bit' {b : Bool} {on text : Std.U64} (h : lift (Std.U64.wrapping_mul on bald_elf_types.DF_TEXTREL) = ok text)
    (is : lift (core.convert.num.FromU64Bool.from b) = ok on) : text.val = 0 ∨ text.val = 4 := by
  cases Result.ok_injective is
  unfold bald_elf_types.DF_TEXTREL at h
  cases b <;> cases Result.ok_injective h
  · exact .inl rfl
  · exact .inr rfl

theorem about {A B : Type} {m : Result A} {w : A} (P : B → A → Prop) (b : B) (h : m = ok w) (all : ∀ x, m = ok x → P b x) : P b w := all _ h

theorem flagged {got shared pie lld symbolic asked alone now} {arch a : bald_elf_types.Arch} {flags text old modern : Std.U64} {w}
    (run : bald_layout_dyn_init.configure_dynamic_flags got (shared,pie,lld,a) now symbolic old modern = ok w) (same : a = arch)
    (at_once : (if asked = true then ok true else ok alone) = ok now) (word : lift (flags ||| text) = ok old) :
    bald_layout_dyn_init.configure_dynamic_flags got (shared,pie,lld,arch) (asked || alone) symbolic (flags ||| text) modern = ok w := by
  cases same
  cases Result.ok_injective word
  have : now = (asked || alone) := by cases asked <;> exact (Result.ok_injective at_once).symm
  exact this ▸ run

set_option maxHeartbeats 1000000 in
/-- **What layout records.** Its flags are those of `configure_dynamic_flags` for the bits that the command asked for. The loader also binds at once if the relocations of the PLT
are all for indirect functions, which happens only without a PLT. `text` is the bit for relocations in read-only sections. -/
theorem recorded {metadata outsecs outsecs' resolution got got' iplt plan opts} {info : bald_layout_types.DynInfo} {n : Std.U64}
    (run : configure_dynamic_sections metadata outsecs resolution got iplt plan opts = ok (.Ok (info,n),outsecs',got')) :
    ∃ alone text, (alone = true → plan.ifunc.in_jmprel = true ∧ ∀ entries, info.layout.plt ≠ .Entries entries) ∧ (text.val = 0 ∨ text.val = 4) ∧
      bald_layout_dyn_init.configure_dynamic_flags got' (opts.shared,opts.pie,opts.policy.lld_exports,opts.arch) (opts.policy.now || alone) opts.symbolic
        (opts.policy.dt_flags ||| text) opts.policy.dt_flags_1 = ok (info.layout.dt_flags,info.layout.dt_flags_1) ∧
      info.layout.gnu_flags_1 = opts.policy.gnu_flags_1 ∧ Names metadata info.metadata ∧
      (info.layout.relacount = plan.counts.relative ∨ info.layout.relacount = plan.counts.relative_unpackable) := by
  unfold configure_dynamic_sections at run
  obtain ⟨_,first,run⟩ := bind_ok.mp run
  iterate 3
    repeat go run
    split at run
    on_goal 2 =>
      exfalso
      go run
      cases Result.ok_injective run
      obtain ⟨_,no⟩ := lost ‹_›
      cases no
  repeat go run
  have alone_ := ‹(if plan.ifunc.in_jmprel = true then _ else ok (opts.arch,false)) = ok _›
  have same := about (fun (sections : Option bald_layout_types.PltSections) w => w.1 = opts.arch ∧
      (w.2 = true → plan.ifunc.in_jmprel = true ∧ core.option.Option.is_none sections = true)) _ alone_ (by
    clear * -
    intro w alone_
    split at alone_
    · next yes =>
      dsimp only at alone_
      split at alone_
      · split at alone_
        · next none_ =>
          obtain ⟨b,_,alone_⟩ := bind_ok.mp alone_
          obtain ⟨w,pick,alone_⟩ := bind_ok.mp alone_
          rw [← Result.ok_injective alone_]
          refine ⟨?_,fun _ => ⟨yes,none_⟩⟩
          split at pick
          · rw [← Result.ok_injective pick]
          · split at pick <;> next h => rw [← Result.ok_injective pick,h]
        · rw [← Result.ok_injective alone_]
          exact ⟨rfl,nofun⟩
      · rw [← Result.ok_injective alone_]
        exact ⟨rfl,nofun⟩
    · rw [← Result.ok_injective alone_]
      exact ⟨rfl,nofun⟩)
  have key := flagged ‹bald_layout_dyn_init.configure_dynamic_flags _ _ _ _ _ _ = ok _› same.1 ‹(if opts.policy.now = true then ok true else ok _) = ok _›
    ‹lift (opts.policy.dt_flags ||| _) = ok _›
  have onlyIf := same.2
  have names := biased (first.trans (congrArg ok (kept ‹core.result.Result.Insts.CoreOpsTry.branch (T := bald_layout_types.DynamicMetadata) _ = ok (.Continue _)›)))
  first
    | have left_ := counted ‹plan.counts.relative - plan.counts.relative_unpackable = ok _› ‹(if _ = true then ok _ else ok 0#u64) = ok _› ‹plan.counts.relative - _ = ok _›
    | have left_ := counted' ‹lift (Std.U64.wrapping_sub plan.counts.relative plan.counts.relative_unpackable) = ok _› ‹(if _ = true then ok _ else ok 0#u64) = ok _›
        ‹lift (Std.U64.wrapping_sub plan.counts.relative _) = ok _›
  first
    | have word := one_bit ‹_ * bald_elf_types.DF_TEXTREL = ok _› ‹lift (core.convert.num.FromU64Bool.from _) = ok _›
    | have word := one_bit' ‹lift (Std.U64.wrapping_mul _ bald_elf_types.DF_TEXTREL) = ok _› ‹lift (core.convert.num.FromU64Bool.from _) = ok _›
  dsimp only at run
  split at run <;> repeat go run
  all_goals
    split at run
    · split at run <;> cases Result.ok_injective run <;> exact ⟨_,_,fun yes => ⟨(onlyIf yes).1,nofun⟩,word,key,rfl,names,left_⟩
    · next there =>
      cases Result.ok_injective run
      refine ⟨_,_,fun yes => ?_,word,key,rfl,names,left_⟩
      have no := (onlyIf yes).2
      rw [there] at no
      cases no
#print axioms recorded
end LayoutRecord
