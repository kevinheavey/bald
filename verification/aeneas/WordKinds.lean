import GlobalFlags
/-! Which words of the inputs the loader fills, for every type of relocation and every architecture. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
namespace WordKinds
open GlobalFlags
open bald_input_types (GlobalId)
open bald_got_key (GotTarget)
variable {σ : Type} [Foreign σ]

theorem flag (f b : Std.U8) : (f &&& b != 0#u8) = true ↔ has f b := bne_iff_ne
theorem noflag (f b : Std.U8) : f &&& b = 0#u8 ↔ ¬has f b := by unfold has; exact not_not.symm
theorem flag' (f b : Std.U8) : ¬f &&& b = 0#u8 ↔ has f b := Iff.rfl

/-- The word of a constant that a script or an option gives. -/
def Fixed (r : bald_resolve_types.Resolution) (g : GlobalId) : Prop := g ∈ r.absolute_assigned.val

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

theorem bind_ok_ex {α β : Type} {m : Result α} {k : α → Result β} {r : β} (h : (Bind.bind m k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  cases m <;> simp_all

theorem Every.self (m : Result Bool) : Every m fun b => b = true ↔ m = ok true := fun r run => by rw [run,ok.injEq]

/-- An IFUNC of this image answers for its name: a stub is not its address on 64-bit PowerPC with descriptors, and the word asks for the resolver's answer. -/
def Answered (a : bald_elf_types.Arch) (iplt : Option bald_iplt_table.IpltTable) (t : GotTarget) (addend : Std.I64) (answer : Bool) : Prop :=
  ¬(a = .Ppc64V1 ∧ canonical_ifunc iplt t = ok true) ∧ (answer = true ∨ addend = 0#i64 ∧ answered_word iplt t = ok true)

deriving instance DecidableEq for bald_elf_types.Arch
private theorem same (a : bald_elf_types.Arch) : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq a .Ppc64V1 = ok (decide (a = .Ppc64V1)) := by
  cases a <;> simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

theorem takes (a : bald_elf_types.Arch) (iplt : Option bald_iplt_table.IpltTable) (g : GlobalId) (addend : Std.I64) (answer : Bool) :
    Every (takes_answer a iplt g (addend,answer)) fun b => b = true ↔ Answered a iplt (.Global g) addend answer := by
  unfold takes_answer Answered
  simp only [uncurry,bald_got_key.GotTarget.global,bind_ok,same]
  have rest (free : ¬(a = .Ppc64V1 ∧ canonical_ifunc iplt (.Global g) = ok true)) :
      Every (if answer = true then ok true else if addend = 0#i64 then answered_word iplt (.Global g) else ok false) fun b => b = true ↔
        ¬(a = .Ppc64V1 ∧ canonical_ifunc iplt (.Global g) = ok true) ∧ (answer = true ∨ addend = 0#i64 ∧ answered_word iplt (.Global g) = ok true) := by
    refine Every.either (fun x => Every.value ?_) fun x => Every.either (fun y => (Every.self _).imp fun b h => ?_) fun y => Every.value ?_
    · simp only [free,x]; simp
    · rw [h]; simp only [free,x,y]; simp
    · simp only [free,x,y]; simp
  refine Every.either (fun x => Every.step fun b hb => Every.either (fun y => Every.value ?_) fun y => rest ?_) fun x => rest ?_
  · subst y; simp [of_decide_eq_true x,hb]
  · rw [hb]; simp [y]
  · intro h; exact x (decide_eq_true h.1)

def Power2 (a : bald_elf_types.Arch) : Prop := a = .Ppc64 ∨ a = .Ppc64Be

/-- The loader adds the load address to a word that names global `g`, or the word is the address of a GOT entry. -/
theorem relative_global (r : bald_resolve_types.Resolution) (f : Std.U8) (iplt : Option bald_iplt_table.IpltTable) (g : GlobalId) (a : bald_elf_types.Arch) (t : Std.U32) (addend : Std.I64) (answer : Bool)
    [ForeignCalls σ] (assigned : r.absolute_assigned.val.Pairwise fun a b => a.val < b.val) :
    Every (relative_global_word r (f,iplt) g (a,t) (addend,answer)) fun b =>
      b = true ↔ ¬(has f 16#u8 ∧ has f 4#u8 ∧ (¬has f 1#u8 ∨ Power2 a ∧ has f 2#u8) ∧ Answered a iplt (.Global g) addend answer) ∧
        (got_address_site a t = ok true ∨ has f 4#u8 ∧ (¬has f 1#u8 ∨ has f 8#u8) ∧ (has f 8#u8 → loader_type_site a t = ok false) ∧ ¬Fixed r g) := by
  have fix := fixed_word_exact r g assigned
  have asks := takes a iplt g addend answer
  have two : has f 4#u8 → (has f 16#u8 ∧ has f 4#u8 ∧ (¬has f 1#u8 ∨ Power2 a ∧ has f 2#u8) ∧ Answered a iplt (.Global g) addend answer ↔
      (has f 16#u8 ∧ (¬has f 1#u8 ∨ Power2 a ∧ has f 2#u8)) ∧ Answered a iplt (.Global g) addend answer) := by tauto
  unfold relative_global_word
  simp only [interposable,relaxable,base,dynamic,ifunc,bind_ok,uncurry,lift]
  refine Every.either (fun x => (Every.self _).imp fun b h => ?_) fun four => ?_
  · rw [h]; simp [(noflag _ _).1 x]
  have four := (flag' _ _).1 four
  rw [two four]
  simp only [four,true_and]
  clear two
  generalize Answered a iplt (.Global g) addend answer = ask at *
  generalize got_ : got_address_site a t = own at *
  have tail {q : Prop} (free : ¬q) : Every (do
      let moves ← if f &&& 1#u8 = 0#u8 then
          if f &&& 8#u8 = 0#u8 then ok true
          else do
            let b1 ← loader_type_site a t
            ok (decide ¬b1 = true)
        else
          if (f &&& 8#u8 != 0#u8) = true then
            if f &&& 8#u8 = 0#u8 then ok true
            else do
              let b1 ← loader_type_site a t
              ok (decide ¬b1 = true)
          else ok false
      if moves = true then do
        let b1 ← fixed_word r g
        if b1 = true then own else ok true
      else own) fun b => b = true ↔ ¬q ∧ (own = ok true ∨ (¬has f 1#u8 ∨ has f 8#u8) ∧ (has f 8#u8 → loader_type_site a t = ok false) ∧ ¬Fixed r g) := by
    refine Every.step fun m hm => ?_
    have m_ : m = true ↔ (¬has f 1#u8 ∨ has f 8#u8) ∧ (has f 8#u8 → loader_type_site a t = ok false) := by
      simp only [noflag,flag] at hm
      generalize loader_type_site a t = site at *
      by_cases h : ∃ b, site = ok b
      · obtain ⟨b,rfl⟩ := h
        by_cases p : has f 1#u8 <;> by_cases q : has f 8#u8 <;> cases b <;> simp_all
      · by_cases p : has f 1#u8 <;> by_cases q : has f 8#u8 <;> simp only [p,q,not_true,not_false_iff,ite_true,ite_false] at hm ⊢
        · obtain ⟨b,x,_⟩ := bind_ok_ex hm
          exact absurd ⟨b,x⟩ h
        · simpa using hm.symm
        · obtain ⟨b,x,_⟩ := bind_ok_ex hm
          exact absurd ⟨b,x⟩ h
        · simpa using hm.symm
    refine Every.either (fun x => Every.step fun b hb => Every.either (fun y => (Every.self _).imp fun c h => ?_) fun y => Every.value ?_) fun x => (Every.self _).imp fun c h => ?_
    · have := (fix b hb).1 y
      rw [h]; tauto
    · have := mt (fix b hb).2 y
      have := m_.1 x
      simp only [true_iff]; tauto
    · have := mt m_.2 x
      rw [h]; tauto
  refine Every.step fun own_ ho => ?_
  have own_eq : own_.1 = a ∧ (own_.2 = true ↔ has f 16#u8 ∧ (¬has f 1#u8 ∨ Power2 a ∧ has f 2#u8)) := by
    revert own_ ho
    simp only [noflag,flag]
    refine Every.either (fun x => Every.either (fun y => Every.value ?_) fun y => Every.step fun p hp => Every.step fun q hq => Every.value ?_) fun x => Every.value ?_
    · simp [x,y]
    · have p_ : p = true ↔ Power2 a := by
        unfold Power2
        cases a <;> simp only [ok.injEq] at hp <;> subst hp <;> simp
      refine ⟨rfl,?_⟩
      have y := not_not.1 y
      by_cases z : p = true
      · rw [ite_eq_left z,ok.injEq] at hq; subst hq
        simpa [y,p_.1 z,x] using flag f 2#u8
      · rw [ite_eq_right z,ok.injEq] at hq; subst hq
        simp [y,mt p_.2 z]
    · simp [x]
  obtain ⟨own1,own2⟩ := own_
  obtain ⟨e,own_eq⟩ := own_eq
  dsimp only at e own_eq ⊢
  subst e
  simp only [uncurry,got_]
  rw [← own_eq]
  refine Every.either (fun x => Every.step fun b hb => Every.either (fun y => Every.value ?_) fun y => tail ?_) fun x => tail ?_
  · simp [x,(asks b hb).1 y]
  · exact fun h => y ((asks b hb).2 h.2)
  · exact fun h => x h.1

private theorem ten : bald_elf_types.STT_GNU_IFUNC = 10#u8 := by unfold bald_elf_types.STT_GNU_IFUNC; rfl
private theorem machine : bald_elf_types.EM_PPC64 = 21#u16 := by unfold bald_elf_types.EM_PPC64; rfl

/-- The same for a word that names a symbol that only its file sees. -/
theorem relative_local (obj : bald_input_types.ObjectFile) (iplt : Option bald_iplt_table.IpltTable) (target : bald_input_types.InputSymbolId) (a : bald_elf_types.Arch) (t : Std.U32) (addend : Std.I64) (answer : Bool)
    {s : bald_elf_abi.Sym} (here : obj.symbols.val[target.sym.val]? = some s) :
    Every (relative_local_word obj iplt target (a,t) (addend,answer)) fun b =>
      b = true ↔ ¬(bald_elf_abi.Sym.sym_type s = ok 10#u8 ∧ (answer = true ∨ addend = 0#i64 ∧ answered_word iplt (.Local target.file target.sym) = ok true) ∧
          ¬canonical_ifunc iplt (.Local target.file target.sym) = ok true) ∧
        (got_address_site a t = ok true ∨ bald_elf_abi.Sym.is_undef s = ok false ∧ bald_elf_abi.Sym.is_abs s = ok false) := by
  have tail {q : Prop} (free : ¬q) : Every (do
      let b1 ← bald_elf_abi.Sym.is_undef s
      if b1 = true then got_address_site a t else do
        let b2 ← bald_elf_abi.Sym.is_abs s
        if b2 = true then got_address_site a t else ok true) fun b => b = true ↔ ¬q ∧
        (got_address_site a t = ok true ∨ bald_elf_abi.Sym.is_undef s = ok false ∧ bald_elf_abi.Sym.is_abs s = ok false) := by
    refine Every.step fun b hb => Every.either (fun x => (Every.self _).imp fun c h => ?_) fun x => Every.step fun d hd => Every.either (fun y => (Every.self _).imp fun c h => ?_) fun y => Every.value ?_
    · rw [h,hb]; simp [free,x]
    · rw [h,hb,hd]; simp [free,x,y]
    · rw [hb,hd]; simp [free,x,y]
  unfold relative_local_word
  simp only [uncurry,bald_input_types.SymbolId.index,bald_got_key.GotTarget.local,bind_ok,ten]
  refine Every.step fun s_ hs => ?_
  obtain rfl : s_ = s := by
    have : obj.symbols.val[(UScalar.cast .Usize target.sym : Std.Usize).val]? = some s_ := got hs
    rw [show (UScalar.cast .Usize target.sym : Std.Usize).val = target.sym.val by simp,here] at this
    exact (Option.some.inj this).symm
  refine Every.step fun k hk => Every.either (fun x => Every.either (fun y => ?_) fun y => Every.either (fun z => Every.step fun b hb => Every.either (fun w => ?_) fun w => tail ?_) fun z => tail ?_) fun x => tail ?_
  · refine Every.step fun c hc => Every.either (fun v => tail ?_) fun v => Every.value ?_
    · rw [hc]; simp [v]
    · rw [hk,hc]; simp [x,y,v]
  · refine Every.step fun c hc => Every.either (fun v => tail ?_) fun v => Every.value ?_
    · rw [hc]; simp [v]
    · rw [hk,hc,hb]; simp [x,z,w,v]
  · rw [hb]; simp [y,w]
  · simp [y,z]
  · rw [hk]; simp [x]

/-- The object is for 64-bit PowerPC without descriptors. -/
def Power2File (obj : bald_input_types.ObjectFile) : Prop := obj.e_machine = 21#u16 ∧ obj.e_flags &&& 3#u32 = 2#u32

/-- The word that names global `g` gets the answer of a resolver of this image. -/
theorem irelative_global_ (obj : bald_input_types.ObjectFile) (f : Std.U8) (iplt : Option bald_iplt_table.IpltTable) (g : GlobalId) :
    Every (irelative_global obj (f,iplt) g) fun o => (o = some (GotTarget.Global g) ∨ o = none) ∧
      (o = some (GotTarget.Global g) ↔ has f 16#u8 ∧ has f 4#u8 ∧ (¬has f 1#u8 ∨ Power2File obj ∧ has f 2#u8) ∧ canonical_ifunc iplt (GotTarget.Global g) = ok false) := by
  unfold irelative_global
  simp only [interposable,relaxable,base,ifunc,bind_ok,uncurry,lift,machine,bald_got_key.GotTarget.global]
  refine Every.step fun own ho => ?_
  have own_ : own = true ↔ has f 16#u8 ∧ has f 4#u8 ∧ (¬has f 1#u8 ∨ Power2File obj ∧ has f 2#u8) := by
    revert own ho
    simp only [noflag,flag]
    unfold Power2File
    refine Every.either (fun x => Every.either (fun y => Every.either (fun z => Every.value ?_) fun z => Every.either (fun u => Every.either (fun v => Every.value ?_) fun v => Every.value ?_) fun u => Every.value ?_) fun y => Every.value ?_) fun x => Every.value ?_
    · simp [x,y,z]
    · simpa [x,y,not_not.1 z,u,v] using flag f 2#u8
    · simp [not_not.1 z,v]
    · simp [not_not.1 z,u]
    · simp [y]
    · simp [x]
  refine Every.either (fun x => Every.step fun b hb => Every.either (fun y => Every.value ?_) fun y => Every.value ?_) fun x => Every.value ?_
  · subst y; simp [hb]
  · simp only [Bool.not_eq_true] at y
    subst y; simp [hb,own_.1 x]
  · have := mt own_.2 x
    simp only [or_true,reduceCtorEq,false_iff,true_and]
    tauto

theorem irelative_local_ (obj : bald_input_types.ObjectFile) (iplt : Option bald_iplt_table.IpltTable) (target : bald_input_types.InputSymbolId)
    {s : bald_elf_abi.Sym} (here : obj.symbols.val[target.sym.val]? = some s) :
    Every (irelative_local obj iplt target) fun o => (o = some (GotTarget.Local target.file target.sym) ∨ o = none) ∧
      (o = some (GotTarget.Local target.file target.sym) ↔ bald_elf_abi.Sym.sym_type s = ok 10#u8 ∧ bald_elf_abi.Sym.is_undef s = ok false ∧ canonical_ifunc iplt (.Local target.file target.sym) = ok false) := by
  unfold irelative_local
  simp only [bald_input_types.SymbolId.index,bald_got_key.GotTarget.local,bind_ok,ten]
  refine Every.step fun s_ hs => ?_
  obtain rfl : s_ = s := by
    have : obj.symbols.val[(UScalar.cast .Usize target.sym : Std.Usize).val]? = some s_ := got hs
    rw [show (UScalar.cast .Usize target.sym : Std.Usize).val = target.sym.val by simp,here] at this
    exact (Option.some.inj this).symm
  refine Every.step fun k hk => Every.step fun own ho => ?_
  have own_ : own = true ↔ k = 10#u8 ∧ bald_elf_abi.Sym.is_undef s_ = ok false := by
    revert own ho
    refine Every.either (fun x => Every.step fun u hu => Every.value ?_) fun x => Every.value ?_
    · rw [hu]; simp [x]
    · simp [x]
  refine Every.either (fun x => Every.step fun b hb => Every.either (fun y => Every.value ?_) fun y => Every.value ?_) fun x => Every.value ?_
  · subst y; simp [hb]
  · simp only [Bool.not_eq_true] at y
    subst y; simp [hb,hk,own_.1 x]
  · have := mt own_.2 x
    simp only [or_true,reduceCtorEq,false_iff,true_and,hk,ok.injEq]
    tauto

/-- The loader finds the definition of a word that names global `g`, or looks for it. -/
theorem named (obj : bald_input_types.ObjectFile) (preemptible : bald_layout_types.GlobalSet) (f : Std.U8) (g : GlobalId) :
    Every (named_word obj (preemptible,f) g) fun b => b = true ↔
      has f 8#u8 ∨ has f 16#u8 ∧ has f 1#u8 ∧ ¬(has f 2#u8 ∧ Power2File obj) ∨ bald_layout_types.GlobalSet.contains preemptible g = ok true := by
  have two : f &&& (16#u8 ||| 1#u8) = 16#u8 ||| 1#u8 ↔ has f 16#u8 ∧ has f 1#u8 := by
    have all : ∀ b : BitVec 8, decide (b &&& (16#8 ||| 1#8) = 16#8 ||| 1#8) = (decide (b &&& 16#8 ≠ 0) && decide (b &&& 1#8 ≠ 0)) := by decide
    rw [known f 16#u8 _ rfl,known f 1#u8 _ rfl,← Bool.and_eq_true]
    refine Iff.trans ⟨fun e => ?_,fun e => UScalar.eq_of_val_eq ?_⟩ (Bool.eq_iff_iff.1 (all f.bv))
    · exact decide_eq_true (congrArg UScalar.bv e)
    · exact congrArg BitVec.toNat (of_decide_eq_true e)
  have own : Every (exported_ifunc obj f) fun b => b = true ↔ has f 16#u8 ∧ has f 1#u8 ∧ ¬(has f 2#u8 ∧ Power2File obj) := by
    unfold exported_ifunc
    simp only [interposable,relaxable,ifunc,bind_ok,lift,machine,two,flag]
    unfold Power2File
    refine Every.either (fun x => Every.step fun b hb => Every.value ?_) fun x => Every.value ?_
    · have b_ : b = true ↔ has f 2#u8 ∧ obj.e_machine = 21#u16 ∧ obj.e_flags &&& 3#u32 = 2#u32 := by
        revert b hb
        refine Every.either (fun y => Every.either (fun z => Every.value ?_) fun z => Every.value ?_) fun y => Every.value ?_
        · simp only [decide_eq_true_eq,y,z,true_and]
        · simp only [Bool.false_eq_true,z,false_and,and_false]
        · simp only [Bool.false_eq_true,y,false_and]
      rw [decide_eq_true_iff,b_]; simp only [x,true_and]
    · simp only [Bool.false_eq_true,false_iff]; tauto
  unfold named_word
  simp only [dynamic,bind_ok,uncurry,lift,flag]
  refine Every.either (fun x => Every.value (by simp [x])) fun x => Every.step fun b hb => Every.either (fun y => Every.value (by subst y; simp [hb])) fun y => ?_
  refine own.imp fun r h => ?_
  simp only [Bool.not_eq_true] at y
  subst y
  rw [h,hb]; simp [x]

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

private theorem inside (h : target.sym.val < obj.symbols.val.length) : ¬ (UScalar.cast .Usize target.sym : Std.Usize) ≥ Slice.len obj.symbols := by
  rw [ge_iff_le,UScalar.le_equiv,cast_val]
  simp; omega

private theorem outside (h : obj.symbols.val.length ≤ target.sym.val) : (UScalar.cast .Usize target.sym : Std.Usize) ≥ Slice.len obj.symbols := by
  rw [ge_iff_le,UScalar.le_equiv,cast_val]
  simp; omega

private theorem Names.later (h : Names obj r flags target g f) : ¬ (UScalar.cast .Usize target.sym : Std.Usize) < obj.first_global := by
  intro local_
  have := h.global
  unfold file_global at this
  simp only [bald_input_types.SymbolId.index,bind_ok,local_,ite_true,ok.injEq] at this
  cases this

private theorem local_early (h : file_global obj r target = ok none) : (UScalar.cast .Usize target.sym : Std.Usize) < obj.first_global := by
  by_contra later
  unfold file_global at h
  simp only [bald_input_types.SymbolId.index,bind_ok,later,ite_false] at h
  obtain ⟨_,_,h⟩ := bind_ok_ex h
  obtain ⟨_,_,h⟩ := bind_ok_ex h
  obtain ⟨_,_,h⟩ := bind_ok_ex h
  obtain ⟨_,_,h⟩ := bind_ok_ex h
  simp at h

/-- The architectures on which a word that names an IFUNC, without an addend, gets the resolver's answer by itself. -/
def Direct (a : bald_elf_types.Arch) : Prop :=
  a ∈ [.X86_64,.X86,.X32,.Arm,.ArmBe,.Aarch64,.Aarch64Be,.Riscv64,.Riscv64Be,.Riscv32,.Riscv32Be,.Ppc64,.Ppc64Be,.Ppc64V1]
instance (a : bald_elf_types.Arch) : Decidable (Direct a) := by unfold Direct; infer_instance

section
variable [ForeignCalls σ]

/-- A word of a relocation with a wrong symbol, or with an offset from the thread pointer, is no address in this image. -/
theorem relative_none (iplt : Option bald_iplt_table.IpltTable) (a : bald_elf_types.Arch) (t : Std.U32) (addend : Std.I64)
    (h : obj.symbols.val.length ≤ target.sym.val ∨ bald_reloc_scan.tp_word a t = ok true) : base_relative_site obj r (flags,iplt) target a (t,addend) = ok false := by
  unfold base_relative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry]
  by_cases x : obj.symbols.val.length ≤ target.sym.val
  · simp only [outside x,ite_true]
  · simp only [inside (Nat.lt_of_not_le x),ite_false,h.resolve_left x,bind_ok,ite_true]

/-- `base_relative_site` for a word that names a global. -/
theorem relative_site (h : Names obj r flags target g f) (iplt : Option bald_iplt_table.IpltTable) {a : bald_elf_types.Arch} {t : Std.U32} (addend : Std.I64) (plain : bald_reloc_scan.tp_word a t = ok false) :
    base_relative_site obj r (flags,iplt) target a (t,addend) = relative_global_word r (f,iplt) g (a,t) (addend,decide (addend = 0#i64 ∧ Direct a)) := by
  unfold base_relative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,inside h.symbol,ite_false,plain,Bool.false_eq_true,h.global,GlobalId.index,h.read]
  by_cases z : addend = 0#i64
  · cases a <;> simp [z,Direct,bald_elf_types.Arch.is_arm,bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.is_riscv,bald_elf_types.Arch.is_ppc64]
  · simp [z]

/-- `base_relative_site` for a word that names a local symbol. -/
theorem relative_site_local (here : target.sym.val < obj.symbols.val.length) (early : file_global obj r target = ok none) (iplt : Option bald_iplt_table.IpltTable) {a : bald_elf_types.Arch} {t : Std.U32} (addend : Std.I64)
    (plain : bald_reloc_scan.tp_word a t = ok false) :
    base_relative_site obj r (flags,iplt) target a (t,addend) = relative_local_word obj iplt target (a,t) (addend,decide (addend = 0#i64 ∧ Direct a)) := by
  unfold base_relative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,inside here,ite_false,plain,Bool.false_eq_true,early]
  by_cases z : addend = 0#i64
  · cases a <;> simp [z,Direct,bald_elf_types.Arch.is_arm,bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.is_riscv,bald_elf_types.Arch.is_ppc64]
  · simp [z]
end

/-- `symbolic_word_gidx` for a word that names a global. A word of a weak name asks further only if such words may stay open. -/
theorem symbolic_site (h : Names obj r flags target g f) (preemptible : bald_layout_types.GlobalSet) (at_ : Std.Usize) {open_ named weak : Bool} (h2 : named_word obj (preemptible,f) g = ok named)
    (h3 : undefined_weak_word obj r at_ f g = ok weak) : symbolic_word_gidx obj r (preemptible,flags) at_ target open_ = ok (if named || (open_ && weak) then some g else none) := by
  unfold symbolic_word_gidx
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,inside h.symbol,h.later,ite_false,h.global,GlobalId.index,h.read,core.option.Try.branch,h2,h3]
  cases named <;> cases weak <;> cases open_ <;> simp

/-- The loader finds no local symbol by its name. -/
theorem symbolic_none (preemptible : bald_layout_types.GlobalSet) (at_ : Std.Usize) (open_ : Bool) (h : obj.symbols.val.length ≤ target.sym.val ∨ file_global obj r target = ok none) :
    symbolic_word_gidx obj r (preemptible,flags) at_ target open_ = ok none := by
  unfold symbolic_word_gidx
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry]
  by_cases x : (UScalar.cast .Usize target.sym : Std.Usize) < obj.first_global
  · simp only [x,ite_true]
  · have := h.resolve_right fun y => x (local_early y)
    simp only [x,ite_false,outside this,ite_true]

/-- `irelative_site` for a word that names a global. -/
theorem irelative_site_ (h : Names obj r flags target g f) (iplt : Option bald_iplt_table.IpltTable) : irelative_site obj r (flags,iplt) target = irelative_global obj (f,iplt) g := by
  unfold irelative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,inside h.symbol,ite_false,h.global,GlobalId.index,h.read]

/-- `irelative_site` for a word that names a local symbol. -/
theorem irelative_site_local (here : target.sym.val < obj.symbols.val.length) (early : file_global obj r target = ok none) (iplt : Option bald_iplt_table.IpltTable) :
    irelative_site obj r (flags,iplt) target = irelative_local obj iplt target := by
  unfold irelative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,inside here,ite_false,early]

theorem irelative_none (h : obj.symbols.val.length ≤ target.sym.val) (iplt : Option bald_iplt_table.IpltTable) : irelative_site obj r (flags,iplt) target = ok none := by
  unfold irelative_site
  simp only [bald_input_types.SymbolId.index,bind_ok,uncurry,outside h,ite_true]
end

#print axioms relative_global
#print axioms relative_local
#print axioms relative_none
#print axioms relative_site
#print axioms relative_site_local
#print axioms irelative_global_
#print axioms irelative_local_
#print axioms irelative_none
#print axioms irelative_site_
#print axioms irelative_site_local
#print axioms named
#print axioms symbolic_none
#print axioms symbolic_site
end WordKinds
