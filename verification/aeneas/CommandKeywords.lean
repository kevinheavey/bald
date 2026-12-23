import CommandRead

/-! The words after `-z`: what Bald's `keyword::set` makes of each covered one. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandRead
open bald_args_z_switches (Switch)
namespace CommandKeywords
variable {σ : Type} [Foreign σ]

/-- Set bits of DT_FLAGS_1. -/
def bits (n : Std.U64) (f : bald_args_elf.ZFlags) : bald_args_elf.ZFlags := {f with dt_flags_1 := f.dt_flags_1 ||| n}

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

theorem short_marks : (∀ r ∈ marks, r.1.toByteArray.size ≤ U32.max) ∧ (∀ r ∈ switches, r.1.toByteArray.size ≤ U32.max) := by
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have one : ∀ r ∈ marks, r.1.toByteArray.size ≤ 64 := by simp only [marks,List.forall_mem_cons]; decide +kernel
  have two : ∀ r ∈ switches, r.1.toByteArray.size ≤ 64 := by simp only [switches,List.forall_mem_cons]; decide +kernel
  exact ⟨fun r m => (one r m).trans max,fun r m => (two r m).trans max⟩

/-- What the tables of Bald say about a row of `keywords`. -/
def Knows (w : String) : Word → Prop
  | .switch s on => switches.lookup w = some (some (s,on))
  | .mark n => switches.lookup w = none ∧ ∃ c, marks.lookup w = some (bits c) ∧ c.val = n
  | .noDelete => switches.lookup w = none ∧ marks.lookup w = some (bits bald_elf_types.DF_1_NODELETE)
  | .noOpen => switches.lookup w = none ∧ marks.lookup w = some (bits bald_elf_types.DF_1_NOOPEN)
  | .origin => switches.lookup w = none ∧ w = "origin"
  | .defs => switches.lookup w = none ∧ marks.lookup w = none ∧ w = "defs"
  | .undefs => switches.lookup w = none ∧ marks.lookup w = none ∧ w = "undefs"
  | .muldefs => switches.lookup w = none ∧ marks.lookup w = none ∧ w = "muldefs"

/-- The bits of `bald-elf-types`. -/
local macro "value" : term => `(by simp [bald_elf_types.DF_1_GLOBAL,bald_elf_types.DF_1_LOADFLTR,
  bald_elf_types.DF_1_INITFIRST,bald_elf_types.DF_1_INTERPOSE,bald_elf_types.DF_1_NODEFLIB,bald_elf_types.DF_1_NODUMP])

theorem knows : ∀ r ∈ keywords, r.1 ≠ "nognustack" ∧ Knows r.1 r.2 := by
  simp only [keywords,List.forall_mem_cons,Knows]
  refine ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by
    decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by
    decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by decide,rfl⟩,⟨by
    decide,rfl⟩,⟨by decide,rfl,rfl,trivial⟩,⟨by decide,rfl,rfl,trivial⟩,⟨by decide,rfl,rfl,trivial⟩,⟨by
    decide,rfl,trivial⟩,⟨by decide,rfl,rfl⟩,⟨by decide,rfl,rfl⟩,⟨by decide,rfl,_,rfl,value⟩,⟨by
    decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,⟨by
    decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,⟨by decide,rfl,_,rfl,value⟩,nofun⟩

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

/-- `str` for a short word, in a form that can be computed. -/
private def lit (w : String) : Str :=
  if h : w.toByteArray.size ≤ 64 then toStr w (h.trans (by rw [U32.max_eq]; omega)) else toStr ""

private theorem str_lit {w : String} (h : w.toByteArray.size ≤ 64) : str w = lit w := by
  rw [lit,dite_eq_left h,toStr_str]

set_option maxHeartbeats 1000000 in
/-- Bald takes a covered keyword, and both programs then hold the same settings. -/
theorem set_keyword {w k} (m : (w,k) ∈ keywords) {a : Str} (t : Text a w) {s : State} {b : Bald σ} (h : Carries s b) :
    ∃ z, bald_args_tables.keyword.set a b.link.z = ok (true,z) ∧ Carries (told k s) {b with link := {b.link with z}} := by
  obtain ⟨other,knows⟩ := knows _ m
  have p1 := pick_text short_marks.1 t
  have p2 := pick_text short_marks.2 t
  have small : "nognustack".toByteArray.size ≤ U32.max := by rw [U32.max_eq]; decide +kernel
  have no : a ≠ str "nognustack" := by
    rintro rfl
    have : ok w = ok "nognustack" := t.symm.trans (text_str small)
    exact other (by simpa using this)
  have found : bald_args_tables.keyword.set a b.link.z =
      match (switches.lookup w).join with
      | some (s,on) => do let z ← Switch.set s b.link.z on; ok (true,z)
      | none => match marks.lookup w with
        | some m => ok (true,{b.link.z with flags := m b.link.z.flags})
        | none => if a = str "defs" then do
            let u ← bald_args_unresolved.UnresolvedPolicy.set_defs b.link.z.unresolved
            ok (true,{b.link.z with unresolved := u})
          else if a = str "undefs" then do
            let u ← bald_args_unresolved.UnresolvedPolicy.set_undefs b.link.z.unresolved
            ok (true,{b.link.z with unresolved := u})
          else if a = str "muldefs" then do
            let d ← bald_args_common.MultipleDefinitions.allow_from_z b.link.z.multiple_definitions false
            ok (true,{b.link.z with multiple_definitions := d})
          else ok (false,b.link.z) := by
    simp only [bald_args_tables.keyword.set,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,no,decide_false,
      Bool.false_eq_true,↓reduceIte,parse_switch,p2,flag_eq,p1,decide_eq_true_eq]
    cases (switches.lookup w).join with
    | some r => rfl
    | none => cases marks.lookup w <;> rfl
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
      · exact carried% h ⟨now,relro,copies,by
        simp [told,State.loading,State.link]⟩ (kept% old)
    case RelativeRelocs =>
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
    obtain ⟨k1,k2,rfl⟩ := knows
    obtain ⟨u,made,same⟩ := defined old.undefined
    apply Exists.intro; constructor
    · rw [found]
      simp only [k1,k2,t.eq (text_str (by rw [U32.max_eq]; decide +kernel)),Option.join_none,↓reduceIte,made,bind_ok]
      rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact same
  | undefs =>
    obtain ⟨k1,k2,rfl⟩ := knows
    have a1 : str "undefs" ≠ str "defs" := by
      rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel
    apply Exists.intro; constructor
    · rw [found]
      simp only [k1,k2,t.eq (text_str (by rw [U32.max_eq]; decide +kernel)),Option.join_none,a1,↓reduceIte,
        bald_args_unresolved.UnresolvedPolicy.set_undefs,bind_ok]
      rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact ⟨⟨rfl,rfl⟩,old.undefined.2⟩
  | muldefs =>
    obtain ⟨k1,k2,rfl⟩ := knows
    have a1 : str "muldefs" ≠ str "defs" ∧ str "muldefs" ≠ str "undefs" := by
      rw [str_lit (by decide +kernel),str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel
    apply Exists.intro; constructor
    · rw [found]
      simp only [k1,k2,t.eq (text_str (by rw [U32.max_eq]; decide +kernel)),Option.join_none,a1.1,a1.2,↓reduceIte, bald_args_common.MultipleDefinitions.allow_from_z,Bool.false_eq_true,bind_ok]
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
  | mark n =>
    obtain ⟨k1,c,k2,rfl⟩ := knows
    apply Exists.intro; constructor
    · rw [found,k1,k2]; rfl
    refine carried% h ⟨now,relro,copies,stack⟩ ?_
    more old
    exact mark_bits old.marks

#print axioms flag_eq
#print axioms set_keyword
end CommandKeywords
