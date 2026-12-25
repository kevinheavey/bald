import WordKinds
/-! Which 64-bit words of the inputs the loader fills in an x86-64 output, and with what: an address by name, the answer of a resolver, or an address in this image. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
set_option linter.unusedSimpArgs false
namespace LoaderWords
open GlobalFlags WordKinds
open bald_input_types (GlobalId)
open bald_got_key (GotTarget)
variable {σ : Type} [Foreign σ]

section
variable [ForeignCalls σ]
/-- A 64-bit address is not among the types that only the loader can write. -/
theorem address_site (others : bald_reloc_scan.loader_type_word .X86_64 1#u32 = ok false) : loader_type_site .X86_64 1#u32 = ok false := by
  simp [loader_type_site,size_site,bald_elf_types.Arch.is_x86_64,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant,others]
  refine (bind_tc_ok false _).trans ?_
  simp only [Bool.false_eq_true,ite_false]
  refine (bind_tc_ok false _).trans ?_
  simp only [Bool.false_eq_true,ite_false]

/-- A 64-bit address is no operand of a thread-local instruction. -/
private theorem no_got : got_address_site .X86_64 1#u32 = ok false := by
  simp [got_address_site,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

/-- The loader adds the load address to a word that names global `g`. -/
theorem relative (r : bald_resolve_types.Resolution) (f : Std.U8) (iplt : Option bald_iplt_table.IpltTable) (g : GlobalId) (addend : Std.I64) (answer : Bool) (answer_ : answer = decide (addend = 0#i64))
    (others : bald_reloc_scan.loader_type_word .X86_64 1#u32 = ok false)
    (assigned : r.absolute_assigned.val.Pairwise fun a b => a.val < b.val) :
    Every (relative_global_word r (f,iplt) g (.X86_64,1#u32) (addend,answer)) fun b =>
      b = true ↔ has f 4#u8 ∧ (¬has f 1#u8 ∨ has f 8#u8) ∧ ¬Fixed r g ∧ ¬(has f 16#u8 ∧ ¬has f 1#u8 ∧ addend = 0#i64) := by
  refine (relative_global r f iplt g .X86_64 1#u32 addend answer assigned).imp fun b h => h.trans ?_
  have asks : Answered .X86_64 iplt (.Global g) addend answer ↔ addend = 0#i64 := by
    subst answer_
    simp only [Answered,reduceCtorEq,false_and,not_false_iff,true_and,decide_eq_true_eq]
    tauto
  have no_power : ¬Power2 .X86_64 := by simp [Power2]
  rw [asks,no_got,address_site others]
  simp only [no_power,false_and,or_false,ok.injEq,Bool.false_eq_true,false_or,implies_true,true_and]
  tauto

end

/-- The loader finds the definition of a word that names global `g`, or looks for it. -/
theorem symbolic (obj : bald_input_types.ObjectFile) (preemptible : bald_layout_types.GlobalSet) (f : Std.U8) (g : GlobalId) (x86 : obj.e_machine ≠ 21#u16) :
    Every (named_word obj (preemptible,f) g) fun b => b = true ↔ has f 8#u8 ∨ has f 16#u8 ∧ has f 1#u8 ∨ bald_layout_types.GlobalSet.contains preemptible g = ok true := by
  refine (named obj preemptible f g).imp fun b h => h.trans ?_
  have other : ¬Power2File obj := fun h => x86 h.1
  simp only [other,and_false,not_false_iff,and_true]

/-- The word gets the answer of a resolver of this image. -/
theorem irelative (obj : bald_input_types.ObjectFile) (f : Std.U8) (iplt : Option bald_iplt_table.IpltTable) (g : GlobalId) (x86 : obj.e_machine ≠ 21#u16) :
    Every (irelative_global obj (f,iplt) g) fun o => (o = some (GotTarget.Global g) ∨ o = none) ∧
      (o = some (GotTarget.Global g) ↔ has f 16#u8 ∧ has f 4#u8 ∧ ¬has f 1#u8 ∧ canonical_ifunc iplt (GotTarget.Global g) = ok false) := by
  refine (irelative_global_ obj f iplt g).imp fun o h => ⟨h.1,h.2.trans ?_⟩
  have other : ¬Power2File obj := fun h => x86 h.1
  simp only [other,false_and,or_false]

private theorem writable : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
private theorem notext : bald_reloc_scan.GF_NOTEXT_WORD = ok 128#u8 := by unfold bald_reloc_scan.GF_NOTEXT_WORD; rfl

/-- The section may change when the file is loaded. -/
def Writable (obj : bald_input_types.ObjectFile) (at_ : Std.Usize) : Prop := ∃ s, obj.sections.val[at_.val]? = some s ∧ s.sh_flags &&& 1#u64 ≠ 0#u64

/-- A word that names an optional symbol without a definition is left to the loader if the loader looks for the symbol and may write there. -/
theorem weak_word (obj : bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (at_ : Std.Usize) (f : Std.U8) (g : GlobalId) {d : bald_resolve_types.Global}
    (def_ : r.globals.val[g.val]? = some d) :
    Every (undefined_weak_word obj r at_ f g) fun b => b = true ↔ d.def = .WeakUndef ∧ has f 1#u8 ∧ (has f 128#u8 ∨ Writable obj at_) := by
  unfold undefined_weak_word
  simp only [interposable,notext,writable,bind_ok,lift]
  refine Every.step fun i hi => Every.step fun e he => ?_
  obtain rfl : e = d := by
    simp only [GlobalId.index,ok.injEq] at hi; subst hi
    have : r.globals.val[(UScalar.cast .Usize g : Std.Usize).val]? = some e := got he
    rw [show (UScalar.cast .Usize g : Std.Usize).val = g.val by simp,def_] at this
    exact (Option.some.inj this).symm
  refine Every.step fun a ha => Every.step fun c hc => ?_
  have a_ : a = true ↔ e.def = .WeakUndef := by
    split at ha <;> (rw [ok.injEq] at ha; subst ha) <;> simp_all
  have c_ : c = true ↔ e.def = .WeakUndef ∧ has f 1#u8 := by
    split at hc
    · rename_i x
      rw [ok.injEq] at hc; subst hc; rw [flag]; simp [a_.1 x]
    · rename_i x
      rw [ok.injEq] at hc; subst hc; simp [mt a_.2 x]
  refine Every.either (fun x => Every.either (fun y => Every.value ?_) fun y => Every.step fun s hs => Every.value ?_) fun x => Every.value ?_
  · simp [c_.1 x,(flag _ _).1 y]
  · have := c_.1 x
    have y := mt (flag _ _).2 y
    have s_ := got hs
    simp only [this,y,true_and,false_or,bne_iff_ne,Writable,s_,Option.some.injEq,exists_eq_left']
  · have := mt c_.2 x
    simp only [Bool.false_eq_true,false_iff]
    tauto

/-- What the flags of a global say when the tables of slots are done. `placed`: a name of a library has a copy or a PLT entry as its address in this file.
A canonical IFUNC, whose address is its stub, is an ordinary function from then on. -/
structure Settled (files : Slice bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (policy : WeakPolicy) (g : GlobalId) (d : bald_resolve_types.Global) (preempt : Bool)
    (canonical placed : Prop) (f : Std.U8) : Prop where
  library : has f 8#u8 ↔ Library d
  moves : has f 4#u8 ↔ Moves files r g d ∨ placed
  own : has f 16#u8 ↔ Own files r g d preempt ∧ ¬canonical
  loader : has f 1#u8 ↔ Library d ∨ preempt = true ∨ Open policy d preempt

/-- A 64-bit address in a file that can move gets a record of the loader exactly if the loader chooses the definition, or the address moves. -/
theorem filled [ForeignCalls σ] {files : Slice bald_input_types.ObjectFile} {r : bald_resolve_types.Resolution} {policy : WeakPolicy} {g : GlobalId} {d : bald_resolve_types.Global} {preempt : Bool}
    {preemptible : bald_layout_types.GlobalSet} {iplt : Option bald_iplt_table.IpltTable} {placed : Prop} {f : Std.U8} {obj : bald_input_types.ObjectFile} {at_ : Std.Usize} {addend : Std.I64}
    (set : Settled files r policy g d preempt (canonical_ifunc iplt (GotTarget.Global g) = ok true) placed f) (kept : placed → Library d) (def_ : r.globals.val[g.val]? = some d)
    (exports : bald_layout_types.GlobalSet.contains preemptible g = ok preempt) (stubs : ∃ b, canonical_ifunc iplt (GotTarget.Global g) = ok b)
    (x86 : obj.e_machine ≠ 21#u16) (others : bald_reloc_scan.loader_type_word .X86_64 1#u32 = ok false)
    (assigned : r.absolute_assigned.val.Pairwise fun a b => a.val < b.val)
    {moving named weak : Bool} {own : Option GotTarget}
    (h1 : relative_global_word r (f,iplt) g (.X86_64,1#u32) (addend,decide (addend = 0#i64)) = ok moving) (h2 : named_word obj (preemptible,f) g = ok named)
    (h3 : undefined_weak_word obj r at_ f g = ok weak) (h4 : irelative_global obj (f,iplt) g = ok own) :
    (moving = true ∨ named = true ∨ weak = true ∨ own = some (GotTarget.Global g)) ↔
      Library d ∨ preempt = true ∨ Open policy d preempt ∧ (has f 128#u8 ∨ Writable obj at_) ∨ Moves files r g d ∧
        (¬Fixed r g ∨ Own files r g d preempt ∧ canonical_ifunc iplt (GotTarget.Global g) = ok false) := by
  have a := relative r f iplt g addend _ rfl others assigned moving h1
  have b := symbolic obj preemptible f g x86 named h2
  have c := weak_word obj r at_ f g def_ weak h3
  have e := (irelative obj f iplt g x86 own h4).2
  have apart : Open policy d preempt → d.def = .WeakUndef ∧ ¬Moves files r g d ∧ ¬Own files r g d preempt := by
    unfold Open Moves Own
    cases d.def <;> simp
  have undefined : d.def = .WeakUndef → ¬Library d := by
    unfold Library
    intro x; rw [x]; exact not_false
  have stub : canonical_ifunc iplt (GotTarget.Global g) = ok true ↔ ¬canonical_ifunc iplt (GotTarget.Global g) = ok false := by
    obtain ⟨b,h⟩ := stubs
    rw [h]; cases b <;> simp
  have export_ : bald_layout_types.GlobalSet.contains preemptible g = ok true ↔ preempt = true := by rw [exports]; simp
  dsimp only at a b c
  rw [a,b,c,e,export_,set.library,set.moves,set.own,set.loader,stub]
  by_cases lib : Library d
  · simp [lib]
  by_cases pre : preempt = true
  · simp [pre]
  have none_ : ¬placed := mt kept lib
  obtain rfl : preempt = false := by simpa using pre
  simp only [lib,none_,false_or,or_false,Bool.false_eq_true]
  by_cases o : Open policy d false
  · obtain ⟨x,y,z⟩ := apart o
    simp only [o,x,y,z,or_true,true_and,false_and,and_false,false_or,or_false]
  · simp only [o]
    clear a b c e apart undefined stub export_ set h1 h2 h3 h4
    generalize Moves files r g d = M,Own files r g d false = O,Fixed r g = F,(canonical_ifunc iplt (GotTarget.Global g) = ok false) = C,(addend = 0#i64) = A
    by_cases m : M <;> by_cases o : O <;> by_cases s : F <;> by_cases c : C <;> by_cases z : A <;> simp [m,o,s,c,z]

#print axioms filled
#print axioms relative
#print axioms symbolic
#print axioms irelative
end LoaderWords
