import LayoutRecord
import ToldFlags
import ClaimedTags

/-! From the options of the command to the flags that the claim asks for: `configure_dynamic_sections` puts them into the record of layout, and
`tags` writes them. The two functions are in different translations, so `Same` says that the writer gets the record that layout made. -/
open Aeneas Aeneas.Std Result bald_layout_build_options bald_layout_dyn_sections ParseRun
open SystemLink.Stages (Wanted)
namespace RecordFlags
universe u v
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The words of flags in two records. -/
structure Same (a : bald_layout_types.DynInfo) (b : bald_output_dyn_tags.bald_layout_types.DynInfo) : Prop where
  flags : b.layout.dt_flags = a.layout.dt_flags
  flags1 : b.layout.dt_flags_1 = a.layout.dt_flags_1
  gnu : b.layout.gnu_flags_1 = a.layout.gnu_flags_1

/-- The options say what the command asks for. -/
structure Asks (o : bald_layout_dyn_options.DynamicOutputOptions) (w : Wanted) : Prop where
  shared : w.shared = o.shared
  pie : w.pie = o.pie
  now : w.now = o.policy.now
  symbolic : w.shared = true → w.symbolic = o.symbolic
  flags1 : w.flags1 = o.policy.dt_flags_1.val
  /-- DF_1_NOW and DF_1_PIE come from other options. -/
  others : o.policy.dt_flags_1.val.testBit 0 = false ∧ o.policy.dt_flags_1.val.testBit 27 = false
  /-- `-z origin` is the only option for this word. -/
  origin : o.policy.dt_flags.val = if w.origin then 1 else 0
  lone : o.policy.gnu_flags_1.val = if w.lone then 1 else 0

/-- What `ClaimedTags.Tells` says about flags. -/
structure Flags (d : bald_output_dyn_tags.bald_layout_types.DynInfo) (w : Wanted) : Prop where
  now : w.now = (decide (d.layout.dt_flags.val &&& 8 ≠ 0) || d.layout.dt_flags_1.val &&& 1 == 1)
  symbolic : w.shared = true → w.symbolic = decide (d.layout.dt_flags.val &&& 2 ≠ 0)
  origin : d.layout.dt_flags.val &&& 1 = 1 → w.origin = true
  flags1 : ∀ k ∈ (if w.shared then [0x8,0x20,0x40] else []) ++ [0x2,0x4,0x10,0x80,0x100,0x400,0x800,0x1000000],
    (d.layout.dt_flags_1.val &&& k == k) = (w.flags1 &&& k == k)
  pie : w.shared = false → (d.layout.dt_flags_1.val &&& 0x08000000 != 0) = w.pie
  lone : d.layout.gnu_flags_1.val = if w.lone then 1 else 0

/-- A program from GNU ld drops three bits, about which the claim doesn't ask. -/
theorem kept_bit (shared lld : Bool) (modern : Std.U64) (i : Nat) (small : i < 64) (free : shared = true ∨ (0x68 : Nat).testBit i = false) :
    (ToldFlags.kept shared lld modern).val.testBit i = modern.val.testBit i := by
  unfold ToldFlags.kept
  split
  · rfl
  · next no =>
    have free : (0x68 : Nat).testBit i = false := free.resolve_left fun yes => no (by simp [yes])
    change (modern.bv &&& ~~~(0x68#64)).toNat.testBit i = modern.bv.toNat.testBit i
    simp only [← BitVec.getLsbD.eq_1,BitVec.getLsbD_and,BitVec.getLsbD_not,small,decide_true,Bool.true_and]
    have : (0x68#64).getLsbD i = false := by rw [BitVec.getLsbD]; exact free
    rw [this]; simp

/-- **The flags are those that the command asks for.** `text` is the bit of DT_FLAGS for relocations in read-only sections. A link that has a table for indirect
functions but no PLT would also be bound at once. In Bald, `IfuncRouting.new` allows that only with `--pack-dyn-relocs=android`. -/
theorem told {metadata outsecs outsecs' resolution got got' iplt plan opts} {info : bald_layout_types.DynInfo} {n : Std.U64} {w : Wanted}
    {d : bald_output_dyn_tags.bald_layout_types.DynInfo}
    (run : configure_dynamic_sections (σ := σ) metadata outsecs resolution got iplt plan opts = ok (.Ok (info,n),outsecs',got'))
    (asks : Asks opts w) (same : Same info d) (lazy : plan.ifunc.in_jmprel = true → ∃ entries, info.layout.plt = .Entries entries) : Flags d w := by
  obtain ⟨alone,text,only_,word,flags,gnu,_⟩ := LayoutRecord.recorded run
  obtain rfl : alone = false := by
    cases alone with
    | false => rfl
    | true =>
      obtain ⟨here,none_⟩ := only_ rfl
      obtain ⟨entries,is⟩ := lazy here
      exact absurd is (none_ entries)
  obtain ⟨now,symbolic,origin,_,bits,pie⟩ := ToldFlags.flags_told flags
  have old (i : Nat) : (opts.policy.dt_flags ||| text).val.testBit i = (w.origin && decide (0 = i) || text.val.testBit i) := by
    rw [ToldFlags.or_bit,asks.origin]
    cases w.origin
    · simp
    · rw [ite_eq_left rfl,show (1 : Nat) = 2^0 from rfl,Nat.testBit_two_pow]; rfl
  have quiet (i : Nat) (not_ : i ≠ 2) : text.val.testBit i = false := by
    rcases word with e | e <;> rw [e]
    · simp
    · rw [show (4 : Nat) = 2^2 from rfl,Nat.testBit_two_pow]; simpa using Ne.symm not_
  rw [← same.flags,← same.flags1] at now
  rw [← same.flags] at symbolic origin
  rw [← same.flags1] at bits pie
  have libraries (i : Nat) (mem : i ∈ (if w.shared then [3,5,6] else []) ++ [1,2,4,7,8,10,11,24]) :
      (d.layout.dt_flags_1.val &&& 2^i == 2^i) = (w.flags1 &&& 2^i == 2^i) := by
    have about_ : i ≠ 0 ∧ i ≠ 27 ∧ i < 64 ∧ (opts.shared = true ∨ (0x68 : Nat).testBit i = false) := by
      rw [← asks.shared]
      cases library : w.shared with
      | false => rw [library] at mem; revert i; decide
      | true => rw [library] at mem; revert i; decide
    rw [bits i about_.1 about_.2.1,kept_bit _ _ _ _ about_.2.2.1 about_.2.2.2,asks.flags1,ToldFlags.whole]
  exact {
    now := by
      rw [now,old,quiet 3 (by decide),kept_bit _ _ _ 0 (by decide) (.inr (by decide)),asks.others.1,asks.now]; simp
    symbolic := fun library => by rw [symbolic,old,quiet 1 (by decide),asks.symbolic library]; simp
    origin := fun one => by
      rw [one,old,quiet 0 (by decide)] at origin; simpa using origin.symm
    flags1 := fun k mem => by
      have : ∀ shared : Bool, ∀ k ∈ (if shared then [0x8,0x20,0x40] else []) ++ [0x2,0x4,0x10,0x80,0x100,0x400,0x800,0x1000000],
          ∃ i ∈ (if shared then [3,5,6] else []) ++ [1,2,4,7,8,10,11,24], k = 2^i := by decide
      obtain ⟨i,mi,rfl⟩ := this _ k mem
      exact libraries i mi
    pie := fun program => by
      rw [pie,kept_bit _ _ _ 27 (by decide) (.inr (by decide)),asks.others.2,asks.pie,← asks.shared,program]; simp
    lone := by rw [same.gnu,gnu,asks.lone] }

/-- `-Bsymbolic` -/
def whole : bald_args_elf.Bsymbolic → Bool
  | .All => true
  | _ => false

/-- What the command asks for, as the options of the link say it. LLD marks a library as symbolic even if a list says which names stay open. -/
structure Commands (o : bald_layout_options.Options) (w : Wanted) : Prop where
  shared : w.shared = o.image.shared
  pie : w.pie = o.image.pie
  now : w.now = o.dynamic.now
  symbolic : w.shared = true → w.symbolic = (whole o.symbols.bsymbolic && (o.symbols.dynamic_list.isNone || o.dynamic.lld_exports))
  flags1 : w.flags1 = o.dynamic.dt_flags_1.val
  others : o.dynamic.dt_flags_1.val.testBit 0 = false ∧ o.dynamic.dt_flags_1.val.testBit 27 = false
  origin : o.dynamic.dt_flags.val = if w.origin then 1 else 0
  lone : o.dynamic.gnu_flags_1.val = if w.lone then 1 else 0

theorem symbolic_bit {shared lld alone all : Bool} {same : Result Bool} {b : Bool}
    (h : (if shared = true then do
        let b4 ← same
        if b4 = true then if alone = true then ok true else ok lld else ok false
      else if lld = true then do
        let b4 ← same
        if b4 = true then if alone = true then ok true else ok lld else ok false
      else ok false) = ok b) (library : shared = true) (is : same = ok all) : b = (all && (alone || lld)) := by
  subst library is
  cases all <;> cases alone <;> cases lld <;> simpa using h.symm

/-- `bind_ok` for a result in another universe. -/
theorem first {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {r : β} : Std.bind m k = ok r ↔ ∃ x, m = ok x ∧ k x = ok r := by
  cases m <;> simp

/-- **Layout gets the options of the link.** -/
theorem passed {opts : bald_layout_options.Options} {scan} {o : bald_layout_dyn_options.DynamicOptions} {w : Wanted}
    (run : dynamic_options (σ := σ) opts scan = ok o) (commands : Commands opts w) : Asks o.output w := by
  have equal : bald_args_elf.Bsymbolic.Insts.CoreCmpPartialEqBsymbolic.eq opts.symbols.bsymbolic .All = ok (whole opts.symbols.bsymbolic) := by
    unfold bald_args_elf.Bsymbolic.Insts.CoreCmpPartialEqBsymbolic.eq
    cases opts.symbols.bsymbolic <;> simp [whole,Discriminant.read_discriminant,bald_args_elf.Bsymbolic.read_discriminant]
  have alone : core.option.Option.is_none opts.symbols.dynamic_list = opts.symbols.dynamic_list.isNone := by cases opts.symbols.dynamic_list <;> rfl
  unfold dynamic_options at run
  simp only [first,Result.ok.injEq] at run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,named,_,_,_,_,_,_,_,_,_,_,rfl⟩ := run
  have bit := fun library => symbolic_bit named library equal
  exact ⟨commands.shared,commands.pie,commands.now,fun library => by
    rw [commands.symbolic library,← alone]; exact (bit (commands.shared.symm.trans library)).symm,commands.flags1,commands.others,commands.origin,commands.lone⟩

/-- **From the options of the link to the flags in the file.** -/
theorem commanded {scan} {opts : bald_layout_options.Options} {o : bald_layout_dyn_options.DynamicOptions} {metadata outsecs outsecs' resolution got got' iplt plan}
    {info : bald_layout_types.DynInfo} {n : Std.U64} {w : Wanted} {d : bald_output_dyn_tags.bald_layout_types.DynInfo}
    (options : dynamic_options (σ := σ) opts scan = ok o)
    (run : configure_dynamic_sections (σ := σ) metadata outsecs resolution got iplt plan o.output = ok (.Ok (info,n),outsecs',got'))
    (commands : Commands opts w) (same : Same info d) (lazy : plan.ifunc.in_jmprel = true → ∃ entries, info.layout.plt = .Entries entries) : Flags d w :=
  told run (passed options commands) same lazy

#print axioms told
#print axioms passed
#print axioms commanded
end RecordFlags
