import GlobalFlags
/-! Which 64-bit words of the inputs the loader fills in an x86-64 output, and with what: an address by name, the answer of a resolver, or an address in this image. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
set_option linter.unusedSimpArgs false
namespace LoaderWords
open GlobalFlags
open bald_input_types (GlobalId)
open bald_got_key (GotTarget)
variable {σ : Type} [Foreign σ]

private theorem machine : bald_elf_types.EM_PPC64 = 21#u16 := by unfold bald_elf_types.EM_PPC64; rfl

/-- The word of a constant that a script or an option gives. -/
def Fixed (r : bald_resolve_types.Resolution) (g : GlobalId) : Prop := g ∈ r.absolute_assigned.val

private theorem flag (f b : Std.U8) : (f &&& b != 0#u8) = true ↔ has f b := bne_iff_ne
private theorem noflag (f b : Std.U8) : f &&& b = 0#u8 ↔ ¬has f b := by unfold has; exact not_not.symm
private theorem both (f : Std.U8) : f &&& (16#u8 ||| 4#u8) = 16#u8 ||| 4#u8 ↔ has f 16#u8 ∧ has f 4#u8 := by
  have all : ∀ b : BitVec 8, decide (b &&& (16#8 ||| 4#8) = 16#8 ||| 4#8) = (decide (b &&& 16#8 ≠ 0) && decide (b &&& 4#8 ≠ 0)) := by decide
  rw [known f 16#u8 _ rfl,known f 4#u8 _ rfl,← Bool.and_eq_true]
  refine Iff.trans ⟨fun e => ?_,fun e => UScalar.eq_of_val_eq ?_⟩ (Bool.eq_iff_iff.1 (all f.bv))
  · exact decide_eq_true (congrArg UScalar.bv e)
  · exact congrArg BitVec.toNat (of_decide_eq_true e)

theorem fixed_word_exact (r : bald_resolve_types.Resolution) (g : GlobalId)
    (assigned : r.absolute_assigned.val.Pairwise fun a b => a.val < b.val) :
    Every (fixed_word r g) fun b => b = true ↔ Fixed r g := by
  have here := assigned_ r g assigned
  unfold fixed_word
  refine Every.step fun e he => Every.either (fun x => Every.value ?_) fun _ => Every.step fun i hi => fun q hq => ?_
  · have none_ : r.absolute_assigned.val = [] := by simpa [alloc.vec.Vec.is_empty,x] using he
    simp [Fixed,none_]
  · rw [hi,bind_ok,hq,ok.injEq] at here
    rw [here,decide_eq_true_iff]; rfl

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
  have fix := fixed_word_exact r g assigned
  have takes : takes_answer .X86_64 iplt g (addend,answer) = ok (decide (addend = 0#i64)) := by
    subst answer_
    unfold takes_answer
    by_cases z : addend = 0#i64 <;>
      simp [z,bald_got_key.GotTarget.global,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have tail (free : ¬(has f 16#u8 ∧ ¬has f 1#u8 ∧ has f 4#u8 ∧ addend = 0#i64)) : Every (do
      let moves ← if (f &&& 4#u8 != 0#u8) = true then
          if f &&& 1#u8 = 0#u8 then
            if f &&& 8#u8 = 0#u8 then ok true
            else do
              let b1 ← loader_type_site .X86_64 1#u32
              ok (decide ¬b1 = true)
          else
            if (f &&& 8#u8 != 0#u8) = true then
              if f &&& 8#u8 = 0#u8 then ok true
              else do
                let b1 ← loader_type_site .X86_64 1#u32
                ok (decide ¬b1 = true)
            else ok false
        else ok false
      if moves = true then do
        let b1 ← fixed_word r g
        if b1 = true then got_address_site .X86_64 1#u32 else ok true
      else got_address_site .X86_64 1#u32) fun b => b = true ↔ has f 4#u8 ∧ (¬has f 1#u8 ∨ has f 8#u8) ∧ ¬Fixed r g ∧ ¬(has f 16#u8 ∧ ¬has f 1#u8 ∧ addend = 0#i64) := by
    rw [no_got]
    refine Every.step fun m hm => ?_
    simp only [address_site others,bind_ok] at hm
    have m_ : m = true ↔ has f 4#u8 ∧ (¬has f 1#u8 ∨ has f 8#u8) := by
      split at hm
      · rename_i x
        have x := (flag _ _).1 x
        split at hm
        · rename_i y
          have y := (noflag _ _).1 y
          split at hm <;> (rw [ok.injEq] at hm; subst hm; simp [x,y])
        · rename_i y
          have y := not_not.1 (mt (noflag _ _).2 y)
          split at hm
          · rename_i z
            have z := (flag _ _).1 z
            split at hm <;> (rw [ok.injEq] at hm; subst hm; simp [x,z])
          · rename_i z
            have z := mt (flag _ _).2 z
            rw [ok.injEq] at hm; subst hm; simp [y,z]
      · rename_i x
        have x := mt (flag _ _).2 x
        rw [ok.injEq] at hm; subst hm; simp [x]
    refine Every.either (fun x => (Every.step fun b hb => Every.either (fun y => Every.value ?_) fun y => Every.value ?_)) fun x => Every.value ?_
    · have := (fix b hb).1 y
      simp only [Bool.false_eq_true,false_iff]
      tauto
    · have := mt (fix b hb).2 y
      have := m_.1 x
      simp only [true_iff]
      tauto
    · have := mt m_.2 x
      simp only [Bool.false_eq_true,false_iff]
      tauto
  unfold relative_global_word
  simp only [interposable,relaxable,base,dynamic,ifunc,bind_ok,uncurry,lift,Bool.false_eq_true,ite_false]
  have b := both f
  refine Every.step fun own ho => ?_
  have own_ : own = (.X86_64,decide (has f 16#u8 ∧ has f 4#u8 ∧ ¬has f 1#u8)) := by
    split at ho
    · rename_i x
      have x := b.1 x
      split at ho <;> rename_i y <;> (rw [ok.injEq] at ho; subst ho)
      · have y := (noflag _ _).1 y
        simp [x,y]
      · have y := not_not.1 (mt (noflag _ _).2 y)
        simp [y]
    · rename_i x
      have x := mt b.2 x
      rw [ok.injEq] at ho; subst ho
      congr 1
      exact (decide_eq_false (by tauto)).symm
  subst own_
  refine Every.either (fun x => ?_) fun x => tail (by simp only [decide_eq_true_eq] at x; tauto)
  have x := of_decide_eq_true x
  rw [takes]
  refine Every.known rfl (Every.either (fun y => Every.value ?_) fun y => tail (by simp only [decide_eq_true_eq] at y; tauto))
  have y := of_decide_eq_true y
  simp only [Bool.false_eq_true,false_iff]
  tauto

end

/-- The loader finds the definition of a word that names global `g`, or looks for it. -/
theorem symbolic (obj : bald_input_types.ObjectFile) (preemptible : bald_layout_types.GlobalSet) (f : Std.U8) (g : GlobalId) (x86 : obj.e_machine ≠ 21#u16) :
    Every (named_word obj (preemptible,f) g) fun b => b = true ↔ has f 8#u8 ∨ has f 16#u8 ∧ has f 1#u8 ∨ bald_layout_types.GlobalSet.contains preemptible g = ok true := by
  have two : f &&& (16#u8 ||| 1#u8) = 16#u8 ||| 1#u8 ↔ has f 16#u8 ∧ has f 1#u8 := by
    have all : ∀ b : BitVec 8, decide (b &&& (16#8 ||| 1#8) = 16#8 ||| 1#8) = (decide (b &&& 16#8 ≠ 0) && decide (b &&& 1#8 ≠ 0)) := by decide
    rw [known f 16#u8 _ rfl,known f 1#u8 _ rfl,← Bool.and_eq_true]
    refine Iff.trans ⟨fun e => ?_,fun e => UScalar.eq_of_val_eq ?_⟩ (Bool.eq_iff_iff.1 (all f.bv))
    · exact decide_eq_true (congrArg UScalar.bv e)
    · exact congrArg BitVec.toNat (of_decide_eq_true e)
  have own : Every (exported_ifunc obj f) fun b => b = true ↔ has f 16#u8 ∧ has f 1#u8 := by
    unfold exported_ifunc
    simp only [interposable,relaxable,ifunc,bind_ok,lift,machine,x86,ite_false]
    refine Every.either (fun x => ?_) fun x => Every.value ?_
    · have := two.1 x
      split <;> exact Every.known rfl (Every.value (by simp [this]))
    · have := mt two.2 x
      simp only [Bool.false_eq_true,false_iff]; exact this
  unfold named_word
  simp only [dynamic,bind_ok,uncurry,lift]
  refine Every.either (fun x => Every.value (by simp [(flag _ _).1 x])) fun x => Every.step fun b hb => Every.either (fun y => Every.value (by subst y; simp [hb])) fun y => ?_
  refine own.imp fun r h => ?_
  have x := mt (flag _ _).2 x
  simp only [Bool.not_eq_true] at y
  subst y
  rw [h,hb]; simp [x]

/-- The word gets the answer of a resolver of this image. -/
theorem irelative (obj : bald_input_types.ObjectFile) (f : Std.U8) (iplt : Option bald_iplt_table.IpltTable) (g : GlobalId) (x86 : obj.e_machine ≠ 21#u16) :
    Every (irelative_global obj (f,iplt) g) fun o => (o = some (GotTarget.Global g) ∨ o = none) ∧
      (o = some (GotTarget.Global g) ↔ has f 16#u8 ∧ has f 4#u8 ∧ ¬has f 1#u8 ∧ canonical_ifunc iplt (GotTarget.Global g) = ok false) := by
  unfold irelative_global
  simp only [interposable,relaxable,base,ifunc,bind_ok,uncurry,lift,machine,x86,ite_false,bald_got_key.GotTarget.global]
  refine Every.step fun own ho => ?_
  have own_ : own = true ↔ has f 16#u8 ∧ has f 4#u8 ∧ ¬has f 1#u8 := by
    split at ho
    · rename_i x
      have x := (flag _ _).1 x
      split at ho
      · rename_i y
        have y := (flag _ _).1 y
        split at ho <;> rename_i z <;> (rw [ok.injEq] at ho; subst ho)
        · have z := (noflag _ _).1 z
          simp [x,y,z]
        · have z := not_not.1 (mt (noflag _ _).2 z)
          simp [z]
      · rename_i y
        have y := mt (flag _ _).2 y
        rw [ok.injEq] at ho; subst ho; simp [y]
    · rename_i x
      have x := mt (flag _ _).2 x
      rw [ok.injEq] at ho; subst ho; simp [x]
  refine Every.either (fun x => Every.step fun b hb => Every.either (fun y => Every.value ?_) fun y => Every.value ?_) fun x => Every.value ?_
  · subst y; simp [hb]
  · have := own_.1 x
    simp only [Bool.not_eq_true] at y
    subst y; simp [hb,this]
  · have := mt own_.2 x
    simp only [or_true,reduceCtorEq,false_iff,true_and]
    tauto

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

/-- A symbol of a file that names global `g`, whose flags are `f`. -/
structure Names (obj : bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (flags : Slice Std.U8) (target : bald_input_types.InputSymbolId) (g : GlobalId) (f : Std.U8) : Prop where
  symbol : target.sym.val < obj.symbols.val.length
  global : file_global obj r target = ok (some g)
  flags : flags.val[g.val]? = some f

private theorem cast_val (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp

section
variable {obj : bald_input_types.ObjectFile} {r : bald_resolve_types.Resolution} {flags : Slice Std.U8} {target : bald_input_types.InputSymbolId} {g : GlobalId} {f : Std.U8}

private theorem Names.read (h : Names obj r flags target g f) : Slice.index_usize flags (UScalar.cast .Usize g) = ok f := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,cast_val,h.flags]

private theorem Names.inside (h : Names obj r flags target g f) : ¬ (UScalar.cast .Usize target.sym : Std.Usize) ≥ Slice.len obj.symbols := by
  have := h.symbol
  rw [ge_iff_le,UScalar.le_equiv,cast_val]
  simp; omega

private theorem Names.later (h : Names obj r flags target g f) : ¬ (UScalar.cast .Usize target.sym : Std.Usize) < obj.first_global := by
  intro local_
  have := h.global
  unfold file_global at this
  simp only [bald_input_types.SymbolId.index,bind_ok,local_,ite_true,ok.injEq] at this
  cases this

/-- `base_relative_site` for a 64-bit address of a global is the first of the steps in `filled`. -/
theorem relative_site [ForeignCalls σ] (h : Names obj r flags target g f) (iplt : Option bald_iplt_table.IpltTable) (addend : Std.I64) (others : bald_reloc_scan.tp_word .X86_64 1#u32 = ok false) :
    base_relative_site obj r (flags,iplt) target .X86_64 (1#u32,addend) = relative_global_word r (f,iplt) g (.X86_64,1#u32) (addend,decide (addend = 0#i64)) := by
  unfold base_relative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,h.inside,ite_false,others,Bool.false_eq_true,h.global,GlobalId.index,h.read]
  have x86 : bald_elf_types.Arch.is_arm .X86_64 = ok false ∧ bald_elf_types.Arch.is_aarch64 .X86_64 = ok false ∧ bald_elf_types.Arch.is_riscv .X86_64 = ok false ∧
      bald_elf_types.Arch.is_ppc64 .X86_64 = ok false := ⟨rfl,rfl,rfl,rfl⟩
  by_cases z : addend = 0#i64 <;> simp [z,x86]

/-- `symbolic_word_gidx` asks the second step, and the third if a word may stay open. -/
theorem symbolic_site (h : Names obj r flags target g f) (preemptible : bald_layout_types.GlobalSet) (at_ : Std.Usize) {named weak : Bool} (h2 : named_word obj (preemptible,f) g = ok named)
    (h3 : undefined_weak_word obj r at_ f g = ok weak) : symbolic_word_gidx obj r (preemptible,flags) at_ target true = ok (if named || weak then some g else none) := by
  unfold symbolic_word_gidx
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,h.inside,h.later,ite_false,h.global,GlobalId.index,h.read,core.option.Try.branch,h2,h3]
  cases named <;> cases weak <;> simp

/-- `irelative_site` is the last step. -/
theorem irelative_site_ (h : Names obj r flags target g f) (iplt : Option bald_iplt_table.IpltTable) : irelative_site obj r (flags,iplt) target = irelative_global obj (f,iplt) g := by
  unfold irelative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,h.inside,ite_false,h.global,GlobalId.index,h.read]
end

#print axioms filled
#print axioms relative
#print axioms symbolic
#print axioms irelative
#print axioms relative_site
#print axioms symbolic_site
#print axioms irelative_site_
end LoaderWords
