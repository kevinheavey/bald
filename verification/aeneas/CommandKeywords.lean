import CommandNumbers

/-! The words after `-z`: what Bald's `bald_args_z_words::set` makes of each covered one. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandRead CommandNumbers
open bald_args_z_switches (Switch)
open bald_args_z_words.feature (Feature)
namespace CommandKeywords
variable {σ : Type} [Foreign σ]

/-- Set bits of DT_FLAGS_1. -/
def bits (n : Std.U64) (f : bald_args_elf.ZFlags) : bald_args_elf.ZFlags := {f with dt_flags_1 := f.dt_flags_1 ||| n}

/-- Set or clear the bit of DT_GNU_FLAGS_1. -/
def alone : Bool → bald_args_elf.ZFlags → bald_args_elf.ZFlags
  | true => fun f => {f with gnu_flags_1 := f.gnu_flags_1 ||| 1#u64}
  | false => fun f => {f with gnu_flags_1 := f.gnu_flags_1 &&& ~~~ 1#u64}

/-- The words of `flag`. -/
def marks : List (String × (bald_args_elf.ZFlags → bald_args_elf.ZFlags)) :=
  [("execstack-if-needed",fun f => {f with execstack_if_needed := true}),("nognustack",fun f => {f with nognustack := true}),
   ("global",bits bald_elf_types.DF_1_GLOBAL),("globalaudit",bits 16777216#u64),
   ("unique",fun f => {f with gnu_flags_1 := f.gnu_flags_1 ||| 1#u64}),
   ("nounique",fun f => {f with gnu_flags_1 := f.gnu_flags_1 &&& ~~~ 1#u64}),
   ("initfirst",bits bald_elf_types.DF_1_INITFIRST),("interpose",bits bald_elf_types.DF_1_INTERPOSE),
   ("loadfltr",bits bald_elf_types.DF_1_LOADFLTR),("nodefaultlib",bits bald_elf_types.DF_1_NODEFLIB),
   ("nodelete",bits bald_elf_types.DF_1_NODELETE),("nodlopen",bits bald_elf_types.DF_1_NOOPEN),
   ("nodump",bits bald_elf_types.DF_1_NODUMP),
   ("origin",fun f => {bits bald_elf_types.DF_1_ORIGIN f with dt_flags := f.dt_flags ||| bald_elf_types.DF_ORIGIN})]

/-- What `flag` returns for the row that it finds. -/
def flagged (p : Option (bald_args_elf.ZFlags → bald_args_elf.ZFlags)) (f : bald_args_elf.ZFlags) : Bool × bald_args_elf.ZFlags :=
  match p with
  | some m => (true,m f)
  | none => (false,f)

private theorem row {c : Prop} [Decidable c] {f : bald_args_elf.ZFlags} {m p} {x y : Result (Bool × bald_args_elf.ZFlags)}
    (one : x = ok (true,m f)) (rest : y = ok (flagged p f)) :
    (if c then x else y) = ok (flagged (if c then some m else p) f) := by
  split <;> assumption

theorem flag_eq (a : Str) (f : bald_args_elf.ZFlags) : bald_args_z_loader.flag a f = ok (flagged (pick marks a) f) := by
  simp only [bald_args_z_loader.flag,core.str.traits.PartialEqStr.eq,lift,bind_ok,marks,pick,decide_eq_true_eq,toStr_str]
  iterate 14 refine row rfl ?_
  rfl

theorem short_marks : (∀ r ∈ marks, r.1.toByteArray.size ≤ U32.max) ∧ (∀ r ∈ switches, r.1.toByteArray.size ≤ U32.max) ∧
    ∀ r ∈ features, r.1.toByteArray.size ≤ U32.max := by
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have one : ∀ r ∈ marks, r.1.toByteArray.size ≤ 64 := by simp only [marks,List.forall_mem_cons]; decide +kernel
  have two : ∀ r ∈ switches, r.1.toByteArray.size ≤ 64 := by simp only [switches,List.forall_mem_cons]; decide +kernel
  have three : ∀ r ∈ features, r.1.toByteArray.size ≤ 64 := by simp only [features,List.forall_mem_cons]; decide +kernel
  exact ⟨fun r m => (one r m).trans max,fun r m => (two r m).trans max,fun r m => (three r m).trans max⟩

/-- What the tables of Bald say about a row of `keywords`. -/
def Knows (w : String) : Word → Prop
  | .switch s on => switches.lookup w = some (some (s,on))
  | .mark n => switches.lookup w = none ∧ ∃ c, marks.lookup w = some (bits c) ∧ c.val = n
  | .noDelete => switches.lookup w = none ∧ marks.lookup w = some (bits bald_elf_types.DF_1_NODELETE)
  | .noOpen => switches.lookup w = none ∧ marks.lookup w = some (bits bald_elf_types.DF_1_NOOPEN)
  | .origin => switches.lookup w = none ∧ w = "origin"
  | .defs => switches.lookup w = none ∧ marks.lookup w = none ∧ features.lookup w = none ∧ w = "defs"
  | .undefs => switches.lookup w = none ∧ marks.lookup w = none ∧ features.lookup w = none ∧ w = "undefs"
  | .muldefs => switches.lookup w = none ∧ marks.lookup w = none ∧ features.lookup w = none ∧ w = "muldefs"
  | .feature f => switches.lookup w = none ∧ marks.lookup w = none ∧ features.lookup w = some f
  | .page _ | .stack _ => False
  | .lone on => switches.lookup w = none ∧ marks.lookup w = some (alone on)
  | .ignored _ => w = "copyreloc" ∨ w = "force-ibt"

/-- The words that Bald ignores. -/
def passed : List String := ["nognustack","copyreloc","force-ibt"]

/-- The bits of `bald-elf-types`. -/
local macro "value" : term => `(by simp [bald_elf_types.DF_1_GLOBAL,bald_elf_types.DF_1_LOADFLTR,
  bald_elf_types.DF_1_INITFIRST,bald_elf_types.DF_1_INTERPOSE,bald_elf_types.DF_1_NODEFLIB,bald_elf_types.DF_1_NODUMP])

theorem knows : ∀ r ∈ keywords, (r.2.skipped || !passed.contains r.1) = true ∧ Knows r.1 r.2 := by
  simp only [keywords,List.forall_mem_cons,Knows]
  refine ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,
    ⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,
    ⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,
    ⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl,rfl,rfl,trivial⟩,⟨by decide,rfl,rfl,rfl,trivial⟩,
    ⟨by decide,rfl,rfl,rfl,trivial⟩,⟨by decide,rfl,trivial⟩,⟨by decide,rfl,rfl⟩,⟨by decide,rfl,rfl⟩,
    ⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,
    ⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,
    ⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,
    ⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,
    ⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,
    ⟨by decide,rfl,rfl,rfl⟩,⟨by decide,rfl,rfl⟩,⟨by decide,rfl,rfl⟩,⟨by decide,rfl,rfl,rfl⟩,⟨rfl,.inl trivial⟩,⟨rfl,.inr trivial⟩,nofun⟩

/-- `Switch::set` never fails, and leaves the packing of relocations to its own option. -/
theorem set_ok (s : Switch) (z : bald_args_state.ZOptions) (on : Bool) : ∃ z', Switch.set s z on = ok z' ∧
    z'.packing_format = z.packing_format := by
  cases s <;> exact ⟨_,rfl,rfl⟩

/-- Two numbers with the same bits. -/
local macro "bools" : tactic => `(tactic| (apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_or]; grind))

section flags
variable {x : Std.U64} {l : LinkReference.Command.Loading} (h : x.val = marked l)
include h

theorem mark_bits {c : Std.U64} : (x ||| c).val = marked {l with flags := l.flags ||| c.val} := by
  simp only [Std.UScalar.val_or,h,marked]
  bools

theorem origin_bits : (x ||| bald_elf_types.DF_1_ORIGIN).val =
    marked {l with output := {l.output with loader := {l.output.loader with origin := true}}} := by
  simp only [Std.UScalar.val_or,h,marked,show bald_elf_types.DF_1_ORIGIN.val = 0x80 by simp [bald_elf_types.DF_1_ORIGIN]]
  bools

theorem delete_bits : (x ||| bald_elf_types.DF_1_NODELETE).val =
    marked {l with output := {l.output with loader := {l.output.loader with noDelete := true}}} := by
  simp only [Std.UScalar.val_or,h,marked,show bald_elf_types.DF_1_NODELETE.val = 0x8 by simp [bald_elf_types.DF_1_NODELETE]]
  bools

theorem open_bits : (x ||| bald_elf_types.DF_1_NOOPEN).val =
    marked {l with output := {l.output with loader := {l.output.loader with noOpen := true}}} := by
  simp only [Std.UScalar.val_or,h,marked,show bald_elf_types.DF_1_NOOPEN.val = 0x40 by simp [bald_elf_types.DF_1_NOOPEN]]
  bools

end flags

/-- What `bald_args_z_words::set` does with a word, given what its tables say. -/
theorem set_steps {w : String} {a : Str} (t : Text a w) (other : passed.contains w = false) (link : bald_args_state.ElfLinkState) :
    bald_args_z_words.known a link =
      match (switches.lookup w).join with
      | some (s,on) => do let z ← Switch.set s link.z on; ok (true,{link with z})
      | none => match marks.lookup w with
        | some m => ok (true,{link with z := {link.z with flags := m link.z.flags}})
        | none => match features.lookup w with
          | some f => do let link ← Feature.set f link; ok (true,link)
          | none => if a = str "defs" then do
              let u ← bald_args_unresolved.UnresolvedPolicy.set_defs link.z.unresolved
              ok (true,{link with z := {link.z with unresolved := u}})
            else if a = str "undefs" then do
              let u ← bald_args_unresolved.UnresolvedPolicy.set_undefs link.z.unresolved
              ok (true,{link with z := {link.z with unresolved := u}})
            else if a = str "muldefs" then do
              let d ← bald_args_common.MultipleDefinitions.allow_from_z link.z.multiple_definitions false
              ok (true,{link with z := {link.z with multiple_definitions := d}})
            else (do
              let (b,z) ← bald_args_z_words.size a link.z
              ok (b,{link with z})) := by
  have p1 := pick_text short_marks.1 t
  have p2 := pick_text short_marks.2.1 t
  have p3 := pick_text short_marks.2.2 t
  have no : ∀ n ∈ passed, a ≠ str n := by
    rintro n m rfl
    have small : n.toByteArray.size ≤ U32.max := by
      have : ∀ n ∈ passed, n.toByteArray.size ≤ 64 := by decide +kernel
      exact (this n m).trans (by rw [U32.max_eq]; omega)
    have : ok w = ok n := t.symm.trans (text_str small)
    obtain rfl : w = n := by simpa using this
    simp [m] at other
  have no0 := no "nognustack" (by simp [passed])
  have no1 := no "copyreloc" (by simp [passed])
  have no2 := no "force-ibt" (by simp [passed])
  simp only [bald_args_z_words.known,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,no0,no1,no2,decide_false,
    Bool.false_eq_true,↓reduceIte,parse_switch,p2,flag_eq,p1,parse_feature,p3,decide_eq_true_eq]
  cases (switches.lookup w).join with
  | some r => rfl
  | none =>
    cases marks.lookup w with
    | some m => rfl
    | none => cases features.lookup w <;> rfl

set_option maxHeartbeats 1000000 in
/-- Bald takes a covered keyword that no target owns, and both programs then hold the same settings. -/
theorem set_plain {w k} (m : (w,k) ∈ keywords) (plain : ∀ f, k ≠ .feature f) (seen : k.skipped = false) {a : Str} (t : Text a w) {s : State} {b : Bald σ}
    (h : Carries s b) (here : ∀ on, k = .switch .ExecutableStack on → s.job.stacked = true) :
    ∃ z, bald_args_z_words.known a b.link = ok (true,{b.link with z}) ∧
      Carries (told k s) {b with link := {b.link with z}} := by
  obtain ⟨other,knows⟩ := knows _ m
  simp only [seen,Bool.false_or,Bool.not_eq_true'] at other
  have found := set_steps t other b.link
  have old := h.more
  clear m
  obtain ⟨now,relro,copies,stack⟩ := h.switches
  cases k with
  | switch s' on =>
    rw [found,show switches.lookup w = some (some (s',on)) from knows]
    cases s'
    case CopyRelocs =>
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      · exact carried% h ⟨now,relro,rfl,stack⟩ (kept% old)
    case Now =>
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      · exact carried% h ⟨rfl,relro,copies,stack⟩ (kept% old)
    case Relro =>
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      · exact carried% h ⟨now,rfl,copies,stack⟩ (kept% old)
    case ExecutableStack =>
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      refine carried% h ⟨now,relro,copies,by simp [told,State.loading,State.link]⟩ ?_
      more old
      exact fun _ => here on rfl
    case RelativeRelocs =>
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      refine carried% h ⟨now,relro,copies,stack⟩ ?_
      more old
      cases on <;> rfl
    case DynamicUndefinedWeak =>
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      refine carried% h ⟨now,relro,copies,stack⟩ ?_
      more old
      cases on <;> rfl
    all_goals
      apply Exists.intro; constructor
      · simp only [Option.join_some,Switch.set,bind_ok]
        rfl
      · exact carried% h ⟨now,relro,copies,stack⟩ (kept% old)
  | defs =>
    obtain ⟨k1,k2,k3,rfl⟩ := knows
    obtain ⟨u,made,same⟩ := defined old.undefined
    apply Exists.intro; constructor
    · rw [found]
      simp only [k1,k2,k3,t.eq (text_str (by rw [U32.max_eq]; decide +kernel)),Option.join_none,↓reduceIte,made,bind_ok]
      rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact same
  | undefs =>
    obtain ⟨k1,k2,k3,rfl⟩ := knows
    have a1 : str "undefs" ≠ str "defs" := by
      rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel
    apply Exists.intro; constructor
    · rw [found]
      simp only [k1,k2,k3,t.eq (text_str (by rw [U32.max_eq]; decide +kernel)),Option.join_none,a1,↓reduceIte,
        bald_args_unresolved.UnresolvedPolicy.set_undefs,bind_ok]
      rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact ⟨⟨rfl,rfl⟩,old.undefined.2⟩
  | muldefs =>
    obtain ⟨k1,k2,k3,rfl⟩ := knows
    have a1 : str "muldefs" ≠ str "defs" ∧ str "muldefs" ≠ str "undefs" := by
      rw [str_lit (by decide +kernel),str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel
    apply Exists.intro; constructor
    · rw [found]
      simp only [k1,k2,k3,t.eq (text_str (by rw [U32.max_eq]; decide +kernel)),Option.join_none,a1.1,a1.2,↓reduceIte, bald_args_common.MultipleDefinitions.allow_from_z,Bool.false_eq_true,bind_ok]
      rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    rfl
  | origin =>
    obtain ⟨k1,rfl⟩ := knows
    have k2 : marks.lookup "origin" = some (fun f => {bits bald_elf_types.DF_1_ORIGIN f with
        dt_flags := f.dt_flags ||| bald_elf_types.DF_ORIGIN}) := rfl
    apply Exists.intro; constructor
    · rw [found,k1,k2]; rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    · exact origin_bits old.marks
    · have := old.origin
      simp only [told,State.loader,State.output',State.loading,State.link,↓reduceIte,Std.UScalar.val_or,this]
      split <;> simp [bald_elf_types.DF_ORIGIN]
  | noDelete =>
    obtain ⟨k1,k2⟩ := knows
    apply Exists.intro; constructor
    · rw [found,k1,k2]; rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact delete_bits old.marks
  | noOpen =>
    obtain ⟨k1,k2⟩ := knows
    apply Exists.intro; constructor
    · rw [found,k1,k2]; rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact open_bits old.marks
  | feature f => exact (plain f rfl).elim
  | page _ | stack _ => exact knows.elim
  | lone on =>
    obtain ⟨k1,k2⟩ := knows
    have gnu : (s.job.options.flavor == some .lld) = false := by rw [old.flavor]; rfl
    have bit : b.link.z.flags.gnu_flags_1 = 0#u64 ∨ b.link.z.flags.gnu_flags_1 = 1#u64 := by
      have := old.lone
      split at this
      · exact .inr (UScalar.eq_of_val_eq (by simpa using this))
      · exact .inl (UScalar.eq_of_val_eq (by simpa using this))
    have told_ : told (.lone on) s = s.loading ({· with lone := on}) := by simp [told,gnu]
    rw [told_]
    cases on
    all_goals
      apply Exists.intro; constructor
      · rw [found,k1,k2]; rfl
      refine carried% h ⟨now,relro,copies,stack⟩ ?_
      more old
      rcases bit with e | e <;> simp only [alone,e] <;> rfl
  | ignored _ => simp [Word.skipped] at seen
  | mark n =>
    obtain ⟨k1,c,k2,rfl⟩ := knows
    apply Exists.intro; constructor
    · rw [found,k1,k2]; rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact mark_bits old.marks

section features
local notation "other" => Feature.set.closure.Insts.CoreOpsFunctionFnMutTupleShared2TargetOptionBool

/-- Bald's list of options for some targets gets one name more at most. -/
theorem asked (v : alloc.vec.Vec bald_args_targets.TargetOption) (n : bald_args_targets.TargetOption)
    (room : v.val.length < U32.max) : ∃ u u', alloc.vec.Vec.retain other v n = ok u ∧ alloc.vec.Vec.push u n = ok u' ∧
      u'.val.length ≤ v.val.length + 1 := by
  let p : bald_args_targets.TargetOption → Bool := fun x =>
    !decide (Discriminant.read_discriminant x = Discriminant.read_discriminant n)
  have each : ∀ x, (other).call_mut n x = ok (p x,n) := fun x => by
    simp [p,Feature.set.closure.Insts.CoreOpsFunctionFnMutTupleShared2TargetOptionBool.call_mut,
      core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_args_targets.TargetOption.Insts.CoreCmpPartialEqTargetOption.eq]
  have shorter := List.length_filter_le p v.val
  have big : U32.max ≤ Usize.max := by scalar_tac
  have made : ∃ u, alloc.vec.Vec.retain other v n = ok u ∧ u.val.length ≤ v.val.length := by
    unfold alloc.vec.Vec.retain
    rw [alloc.vec.retainList_filter _ n _ each]
    simp only [bind_ok,show (v.val.filter p).length ≤ Usize.max by omega,↓reduceDIte]
    exact ⟨_,rfl,by rw [alloc.vec.Vec.from_val]; exact shorter⟩
  obtain ⟨u,made,le⟩ := made
  obtain ⟨u',pushed,is⟩ := CommandInputs.push_ok u n (by omega)
  exact ⟨u,u',made,pushed,by rw [is]; simp; omega⟩

/-- What a feature sets apart from the list of options for some targets. -/
def effect : Feature → bald_args_state.ZOptions → bald_args_state.ZOptions
  | .Landing, z => {z with flags := {z.flags with cet := {z.flags.cet with ibt := true, ibt_plt := true}}}
  | .LandingPlt, z => {z with flags := {z.flags with cet := {z.flags.cet with ibt_plt := true}}}
  | .ShadowStack, z => {z with flags := {z.flags with cet := {z.flags.cet with shstk := true}}}
  | .Separate kind, z => {z with separate_code := some kind}
  | .ReportRelative, z => {z with flags := {z.flags with report_relative := true}}
  | .PlainPlt, z => {z with mark_plt := false}
  | .Retpoline, z => {z with flags := {z.flags with cet := {z.flags.cet with retpoline_plt := true}}}
  | .KeepEndbr, z => {z with flags := {z.flags with cet := {z.flags.cet with rewrite_endbr := false}}}
  | .RepeatedLocals, z => {z with flags := {z.flags with unique_locals := false}}
  | .Unsealed, z => {z with flags := {z.flags with memory_seal := some false}}
  | .LocalProtected, z => z
  | .HiddenMarkers, z => {z with flags := {z.flags with symbols := {z.flags.symbols with start_stop_visibility := some 2#u8}}}

theorem set_effect (f : Feature) (link : bald_args_state.ElfLinkState)
    (room : link.args.target_options.val.length < U32.max) : ∃ v, Feature.set f link =
      ok {link with args := {link.args with target_options := v}, z := effect f link.z} ∧
      v.val.length ≤ link.args.target_options.val.length + 1 := by
  have named : ∀ n, Feature.target f = ok (some n) → ∃ v, Feature.set f link =
      ok {link with args := {link.args with target_options := v}, z := effect f link.z} ∧
      v.val.length ≤ link.args.target_options.val.length + 1 := by
    intro n is
    obtain ⟨u,v,made,pushed,le⟩ := asked link.args.target_options n room
    refine ⟨v,?_,le⟩
    cases f <;> simp only [Feature.set,is,bind_ok,made,pushed,effect]
  have bare : Feature.target f = ok none → ∃ v, Feature.set f link =
      ok {link with args := {link.args with target_options := v}, z := effect f link.z} ∧
      v.val.length ≤ link.args.target_options.val.length + 1 := by
    intro is
    refine ⟨link.args.target_options,?_,Nat.le_succ _⟩
    cases f <;> simp only [Feature.set,is,bind_ok,effect]
  cases f <;> first | exact named _ rfl | exact bare rfl

/-- The bits for `-z ibt` and `-z shstk`. -/
theorem property_bits : ∀ x y : Bool,
    ((if x then 1 else 0) ||| if y then 2 else 0) ||| 1 = (1 ||| if y then 2 else 0 : Nat) ∧
    ((if x then 1 else 0) ||| if y then 2 else 0) ||| 2 = ((if x then 1 else 0) ||| 2 : Nat) := by decide

theorem feature_carries (f : Feature) {s : State} {b : Bald σ} (h : Carries s b) (v) :
    Carries (told (.feature f) s)
      {b with link := {b.link with args := {b.link.args with target_options := v}, z := effect f b.link.z}} := by
  have old := h.more
  obtain ⟨now,relro,copies,stack⟩ := h.switches
  have bits := property_bits b.link.z.flags.cet.ibt b.link.z.flags.cet.shstk
  cases f
  case Landing =>
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    have := old.properties
    simp only [told,State.loading,State.link,effect,this,bits.1,↓reduceIte]
    rfl
  case Retpoline =>
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    rfl
  case ShadowStack =>
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    have := old.properties
    simp only [told,State.loading,State.link,effect,this,bits.2,↓reduceIte]
    rfl
  all_goals exact carried% h ⟨now,relro,copies,stack⟩ (kept% old)
end features

/-- A word with a number is in none of the tables. -/
theorem sized {w x : String} (h : w = "max-page-size" ∨ w = "stack-size") :
    switches.lookup (w ++ "=" ++ x) = none ∧ marks.lookup (w ++ "=" ++ x) = none ∧ features.lookup (w ++ "=" ++ x) = none ∧
      ∀ y ∈ passed ++ ["defs","undefs","muldefs"], w ++ "=" ++ x ≠ y := by
  have cutting : cut (w ++ "=" ++ x) = (w,some x) := cut_joined x (by rcases h with rfl|rfl <;> decide +kernel)
  have no {β} {l : List (String × β)} (all : l.all (fun r => (cut r.1).1 ≠ "max-page-size" ∧ (cut r.1).1 ≠ "stack-size") = true) : l.lookup (w ++ "=" ++ x) = none := by
    rw [List.lookup_eq_none_iff]
    intro r m
    have := List.all_eq_true.mp all r m
    rw [bne_iff_ne]
    intro e
    rw [← e,cutting] at this
    rcases h with rfl | rfl <;> simp at this
  refine ⟨no (by decide +kernel),no (by decide +kernel),no (by decide +kernel),fun y m e => ?_⟩
  have := List.all_eq_true.mp (show (passed ++ ["defs","undefs","muldefs"]).all (fun r => (cut r).2.isNone) = true by decide +kernel) y m
  rw [← e,cutting] at this
  cases this

theorem set_sized {w x : String} (h : w = "max-page-size" ∨ w = "stack-size") {a : Str} (t : Text a (w ++ "=" ++ x))
    {link : bald_args_state.ElfLinkState} {z} (made : bald_args_z_words.size a link.z = ok (true,z)) :
    bald_args_z_words.known a link = ok (true,{link with z}) := by
  obtain ⟨k1,k2,k3,no⟩ := sized (x := x) h
  have apart {y : String} (m : y ∈ passed ++ ["defs","undefs","muldefs"]) : a ≠ str y := by
    rintro rfl
    have small : y.toByteArray.size ≤ U32.max := by
      have : ∀ y ∈ passed ++ ["defs","undefs","muldefs"], y.toByteArray.size ≤ 64 := by decide +kernel
      exact (this y m).trans (by rw [U32.max_eq]; omega)
    have same : ok (w ++ "=" ++ x) = ok y := t.symm.trans (text_str small)
    exact no y m (by simpa using same)
  rw [set_steps t (by simpa using fun m => no _ (List.mem_append_left _ m) rfl),k1,k2,k3]
  simp only [Option.join_none,apart (y := "defs") (by simp),apart (y := "undefs") (by simp),apart (y := "muldefs") (by simp),
    ↓reduceIte,made,bind_ok]
  rfl

theorem even {n : Nat} (h : 2^n.log2 = n) : n.isPowerOfTwo := ⟨n.log2,h.symm⟩

theorem set_page {x : String} {n : Nat} (read : numeral x = .ok n) (even_ : 2^n.log2 = n) {a : Str}
    (t : Text a ("max-page-size=" ++ x)) (link : bald_args_state.ElfLinkState) : ∃ v : Std.U64, v.val = n ∧
      bald_args_z_words.known a link = ok (true,{link with z := {link.z with max_page_size := some v}}) := by
  obtain ⟨u,cutting,tu⟩ := stripped (by rw [U32.max_eq]; decide +kernel) t
  obtain ⟨v,number,is⟩ := number_ok tu read
  refine ⟨v,is,set_sized (w := "max-page-size") (.inl rfl) t ?_⟩
  have good : core.num.U64.is_power_of_two v = ok true := by
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,is]
    simpa using even even_
  simp only [bald_args_z_words.size,toStr_str,cutting,bind_ok,number,good,↓reduceIte]

theorem set_stack {x : String} {n : Nat} (read : numeral x = .ok n) (top : n < 2^63) {a : Str}
    (t : Text a ("stack-size=" ++ x)) (link : bald_args_state.ElfLinkState) : ∃ v : Std.U64, v.val = n ∧
      bald_args_z_words.known a link = ok (true,
        {link with z := {link.z with flags := {link.z.flags with stack_size := some v}}}) := by
  obtain ⟨u,cutting,tu⟩ := stripped (by rw [U32.max_eq]; decide +kernel) t
  obtain ⟨v,number,is⟩ := number_ok tu read
  refine ⟨v,is,set_sized (w := "stack-size") (.inr rfl) t ?_⟩
  have other : (str "max-page-size=").val.isPrefixOf a.val = false := by
    rw [Bool.eq_false_iff]
    intro front
    obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp front
    have one := congrArg List.head? (congrArg (List.map fun x : Std.U8 => x.val.toUInt8) e)
    have two := t.bytes
    rw [String.toByteArray_append,ByteArray.data_append,Array.toList_append] at two
    rw [← two,List.map_append,← (text_str (w := "max-page-size=") (by rw [U32.max_eq]; decide +kernel)).bytes] at one
    rw [List.head?_append,List.head?_append,
      show "max-page-size=".toByteArray.data.toList.head? = some 109 by decide +kernel,
      show "stack-size=".toByteArray.data.toList.head? = some 115 by decide +kernel] at one
    simp at one
  have small : ¬ v > 9223372036854775807#u64 := by
    simp only [gt_iff_lt,UScalar.lt_equiv,is]; simp; omega
  have no : core.str.Str.strip_prefix core.str.pattern.PatternStr a (str "max-page-size=") = ok none := by
    rw [strip_eq,other]; rfl
  simp only [bald_args_z_words.size,toStr_str,no,cutting,bind_ok,number,small,↓reduceIte]

/-- Bald takes a covered keyword, and both programs then hold the same settings. -/
theorem known_keyword {w k} (m : Keyword w k) {a : Str} (t : Text a w) {s : State} {b : Bald σ} (h : Carries s b)
    (here : ∀ on, k = .switch .ExecutableStack on → s.job.stacked = true) {j free : Nat} (r : Spare b (j+1) free) :
    ∃ link, bald_args_z_words.known a b.link = ok (true,link) ∧ Carries (told k s) {b with link} ∧ Spare {b with link} j free := by
  have less := r.less (Nat.le_succ j)
  have old := h.more
  have feature {f : Feature} {w : String} {a : Str} (t : Text a w) (other : passed.contains w = false) (k1 : (switches.lookup w) = none)
      (k2 : marks.lookup w = none) (k3 : features.lookup w = some f) : ∃ link, bald_args_z_words.known a b.link = ok (true,link) ∧
      Carries (told (.feature f) s) {b with link} ∧ Spare {b with link} j free := by
    have room : b.link.args.target_options.val.length + (j+1) ≤ U32.max := r.names.1 _ (by simp [lengths])
    obtain ⟨v,made,le⟩ := set_effect f b.link (by omega)
    refine ⟨_,?_,feature_carries f h v,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · rw [set_steps t other,k1,k2,k3]
      simp only [Option.join_none,made,bind_ok]
    · refine ⟨fun n is => ?_,less.names.2⟩
      simp only [lengths,List.mem_cons,List.not_mem_nil,or_false] at is
      have all := less.names.1
      simp only [lengths,List.forall_mem_cons] at all
      rcases is with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals omega
  cases m with
  | page read low top even =>
    obtain ⟨v,is,made⟩ := set_page read even t b.link
    refine ⟨_,made,?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    refine carried% h h.switches ?_
    more old
    exact is.symm
  | stack read top =>
    obtain ⟨v,is,made⟩ := set_stack read top t b.link
    refine ⟨_,made,?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    refine carried% h h.switches ?_
    more old
    exact is.symm
  | hidden => exact feature (f := .HiddenMarkers) t (by decide +kernel) rfl rfl rfl
  | listed m =>
  cases skip : k.skipped with
  | true =>
    cases k <;> cases skip
    rename_i forced
    have knows : w = "copyreloc" ∨ w = "force-ibt" := (knows _ m).2
    have room : b.link.ignored_z.val.length + (j+1) ≤ U32.max := r.names.1 _ (by simp [lengths])
    obtain ⟨v,pushed,is⟩ := CommandInputs.push_ok b.link.ignored_z w (by omega)
    refine ⟨{b.link with ignored_z := v},?_,?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
      have small : w.toByteArray.size ≤ U32.max := by
        refine le_trans ?_ max
        rcases knows with rfl | rfl <;> decide +kernel
      have other : str w ≠ str "nognustack" ∧ (str w = str "copyreloc" ∨ str w = str "force-ibt") := by
        rcases knows with rfl | rfl
        · exact ⟨by rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel,.inl rfl⟩
        · exact ⟨by rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel,.inr rfl⟩
      have made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str (str w) = ok w := text_str small
      rw [t.eq (text_str small)]
      simp only [bald_args_z_words.known,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,other.1,decide_false,Bool.false_eq_true,↓reduceIte]
      rcases other.2 with e | e
      · simp only [← e,decide_true,↓reduceIte,bind_ok,made,pushed]
      · by_cases e' : str w = str "copyreloc"
        · simp only [← e',decide_true,↓reduceIte,bind_ok,made,pushed]
        · simp only [← e,e',decide_true,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok,made,pushed]
    · have gnu : (s.job.options.flavor == some .lld) = false := by rw [old.flavor]; rfl
      simp only [told,gnu,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      exact carried% h h.switches (kept% old)
    · refine ⟨fun n is' => ?_,less.names.2⟩
      simp only [lengths,List.mem_cons,List.not_mem_nil,or_false] at is'
      have all := less.names.1
      simp only [lengths,List.forall_mem_cons] at all
      have size := congrArg List.length is
      rw [List.length_append,List.length_singleton] at size
      rcases is' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals omega
  | false =>
  by_cases plain : ∀ f, k ≠ .feature f
  · obtain ⟨z,made,same⟩ := set_plain m plain skip t h here
    exact ⟨_,made,same,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
  · simp only [ne_eq,not_forall,not_not] at plain
    obtain ⟨f,rfl⟩ := plain
    obtain ⟨other,k1,k2,k3⟩ := knows _ m
    exact feature t (by simpa [Word.skipped] using other) k1 k2 k3

/-- Bald takes a covered keyword, and both programs then hold the same settings. The words about text relocations also
drop what an earlier `--warn-textrel` asked. -/
theorem set_keyword {w k} (m : Keyword w k) {a : Str} (t : Text a w) {s : State} {b : Bald σ} (h : Carries s b)
    (here : ∀ on, k = .switch .ExecutableStack on → s.job.stacked = true) {j free : Nat} (r : Spare b (j+1) free) :
    ∃ link, bald_args_z_words.set a b.link = ok (true,link) ∧ Carries (told k s) {b with link} ∧ Spare {b with link} j free := by
  have main (z) : ∃ link, bald_args_z_words.known a {b.link with reports := {b.link.reports with text_relocations := z}} = ok (true,link) ∧
      Carries (told k s) {b with link} ∧ Spare {b with link} j free := by
    have old := h.more
    exact known_keyword (b := {b with link := {b.link with reports := {b.link.reports with text_relocations := z}}}) m t (carried% h h.switches (kept% old)) here
      ⟨r.inputs,r.dirs,r.forced,r.plugins,r.names⟩
  obtain ⟨on,eq⟩ : ∃ on : Bool, bald_args_z_words.set a b.link = bald_args_z_words.known a
      {b.link with reports := if on then {b.link.reports with text_relocations := none} else b.link.reports} := by
    unfold bald_args_z_words.set
    simp only [core.str.traits.PartialEqStr.eq,bind_ok]
    split
    · exact ⟨true,by simp only [bind_ok,↓reduceIte]⟩
    split
    · exact ⟨true,by simp only [bind_ok,↓reduceIte]⟩
    split
    · exact ⟨true,by simp only [bind_ok,↓reduceIte]⟩
    · exact ⟨false,by simp only [bind_ok,Bool.false_eq_true,↓reduceIte]⟩
  rw [eq]
  cases on
  · exact main b.link.reports.text_relocations
  · exact main none

#print axioms flag_eq
#print axioms set_keyword
end CommandKeywords
