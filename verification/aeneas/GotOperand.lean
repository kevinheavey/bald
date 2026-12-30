import GotWritten

/-! An operand from the GOT that becomes a number, as `rewrite_immediate` writes it, in the words of the claim about whole links (`RelaxMeans.immediate`, `moved`). -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace GotWritten
open SystemLink SystemLink.Meaning SystemLink.Stages Got.Forms Got.Rewrite
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {s t : Slice Std.U8} {i : ApplyInput (σ := σ)}
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {fit : Fit}

/-- The new prefix. -/
theorem moved_is (q : bald_x86_got_relax.Prefix) (p : Std.U8) (n : Nat) (typed : Got.Range.promise n = some q) (some_ : q ≠ .None) (shape : Shaped q p.val) :
    (n = 42 ∨ n = 43) ∧ RelaxMeans.moved n p.val = (swapped q p).val := by
  obtain ⟨b⟩ := p
  unfold Got.Range.promise at typed
  have rex : ∀ b : BitVec 8, b.toNat/16 = 4 → RelaxMeans.moved 42 b.toNat = ((b &&& 72#8) ||| ((b >>> 2) &&& 1#8)).toNat := by decide +kernel
  have rex2 : ∀ b : BitVec 8, RelaxMeans.moved 43 b.toNat = ((b &&& 8#8) ||| ((b >>> 2) &&& 16#8) ||| ((b >>> 2) &&& 1#8)).toNat := by decide +kernel
  split at typed
  · cases typed; exact absurd rfl some_
  split at typed
  · next h => cases typed; subst h; exact ⟨.inl rfl,rex b shape⟩
  split at typed
  · next h => cases typed; subst h; exact ⟨.inr rfl,rex2 b⟩
  · cases typed

private def mix (g b : BitVec 8) : BitVec 8 := (192#8 ||| (g <<< 3)) ||| ((b >>> 3) &&& 7#8)
private def part (o : BitVec 8) : BitVec 8 := (o >>> 3) &&& 7#8

private theorem mixed (g b : BitVec 8) (small : g.toNat < 8) (rip : b.toNat/64 = 0 ∧ b.toNat%8 = 5) : (mix g b).toNat = 0xc0+8*g.toNat+b.toNat/8%8 := by
  have all : ∀ g : Fin 8, ∀ b : BitVec 8, b.toNat/64 = 0 ∧ b.toNat%8 = 5 → (mix (BitVec.ofNat 8 g.val) b).toNat = 0xc0+8*g.val+b.toNat/8%8 := by decide +kernel
  have := all ⟨g.toNat,small⟩ b rip
  simpa using this

private theorem parted : ∀ o : BitVec 8, o.toNat < 0x40 → (part o).toNat = o.toNat/8 := by decide +kernel

/-- The new opcode and the byte with the register. -/
theorem immediate_is (op m : Std.U8) (known : loads op.val ≠ none) (rip : m.val/64 = 0 ∧ m.val%8 = 5) :
    RelaxMeans.immediate op.val m.val = some ((opcode op).val,(modrm (number op) m).val) := by
  obtain ⟨o⟩ := op
  obtain ⟨b⟩ := m
  have mode : ∀ g, (modrm ⟨g⟩ ⟨b⟩).val = (mix g b).toNat := fun _ => rfl
  have ops : ∀ o : BitVec 8, loads o.toNat ≠ none → (o = 139#8 ∨ o = 133#8 ∨ o.toNat < 0x40 ∧ o.toNat%8 = 3) := by decide +kernel
  have load : ((⟨o⟩ : Std.U8) = 139#u8) ↔ o = 139#8 := UScalar.eq_equiv_bv_eq _ _
  have test : ((⟨o⟩ : Std.U8) = 133#u8) ↔ o = 133#8 := UScalar.eq_equiv_bv_eq _ _
  rcases ops o known with rfl | rfl | ⟨low,three⟩
  · simp only [opcode,number,load,test,true_or,ite_true]
    rw [show modrm 0#u8 ⟨b⟩ = modrm ⟨0#8⟩ ⟨b⟩ from rfl,mode,mixed _ _ (by decide) rip]
    rfl
  · simp only [opcode,number,load,test,or_true,ite_true,show ¬(133#8 : BitVec 8) = 139#8 by decide,ite_false]
    rw [show modrm 0#u8 ⟨b⟩ = modrm ⟨0#8⟩ ⟨b⟩ from rfl,mode,mixed _ _ (by decide) rip]
    rfl
  · have a : o ≠ 139#8 := by rintro rfl; revert low; decide
    have e : o ≠ 133#8 := by rintro rfl; revert low; decide
    have small := parted o low
    simp only [opcode,number,load,test,a,e,or_self,ite_false]
    have value : (UScalar.mk o : Std.U8).val = o.toNat := rfl
    have shape : modrm (⟨(⟨o⟩ : Std.U8).bv >>> 3⟩ &&& 7#u8) ⟨b⟩ = modrm ⟨part o⟩ ⟨b⟩ := rfl
    rw [shape,mode,mixed _ _ (by omega) rip,small]
    have value' : (UScalar.mk b : Std.U8).val = b.toNat := rfl
    unfold RelaxMeans.immediate
    split
    · next h => rw [value] at h; omega
    · next h => rw [value] at h; omega
    · rw [value,ite_eq_left (by simp; omega)]
      refine congrArg some (Prod.ext rfl ?_)
      show 0xc0+o.toNat+RelaxMeans.register b.toNat-3 = 0xc0+8*(o.toNat/8)+b.toNat/8%8
      unfold RelaxMeans.register
      omega

/-! ## The bytes in the file -/

/-- The section after the change: the bytes from the prefix on, and the number. -/
theorem laid {dst x : Slice Std.U8} {off a b c : Std.Usize} {p op m : Std.U8} {v : List Std.U8} (three : 3 ≤ off.val)
    (four : v.length = 4) (room : off.val+4 ≤ dst.val.length) (ia : a.val = off.val-3) (ib : b.val = off.val-2) (ic : c.val = off.val-1)
    (is : x.val = (((dst.set a p).set b op).set c m).val.setSlice! off.val v) : (x.val.drop (off.val-3)).take 7 = [p,op,m]++v := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  case isFalse => rw [List.getElem?_eq_none (by simp [four]; omega)]
  next lt =>
  rw [List.getElem?_drop,is,Apply.edited]
  simp only [Slice.set_val_eq,List.length_set,four]
  by_cases late : 3 ≤ j
  · rw [ite_eq_left ⟨by omega,by omega,by omega⟩,List.getElem?_append_right (by simpa using late)]
    simp only [List.length_cons,List.length_nil]
    congr 1; omega
  · rw [ite_eq_right (by omega),List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_set,List.length_set,ia,ib,ic]
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> (repeat' split) <;> first | rfl | omega

/-- The same without a prefix. -/
theorem laid_short {dst x : Slice Std.U8} {off b c : Std.Usize} {op m : Std.U8} {v : List Std.U8} (two : 2 ≤ off.val) (four : v.length = 4)
    (room : off.val+4 ≤ dst.val.length) (ib : b.val = off.val-2) (ic : c.val = off.val-1) (is : x.val = ((dst.set b op).set c m).val.setSlice! off.val v) :
    (x.val.drop (off.val-2)).take 6 = [op,m]++v := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  case isFalse => rw [List.getElem?_eq_none (by simp [four]; omega)]
  next lt =>
  rw [List.getElem?_drop,is,Apply.edited]
  simp only [Slice.set_val_eq,List.length_set,four]
  by_cases late : 2 ≤ j
  · rw [ite_eq_left ⟨by omega,by omega,by omega⟩,List.getElem?_append_right (by simpa using late)]
    simp only [List.length_cons,List.length_nil]
    congr 1; omega
  · rw [ite_eq_right (by omega),List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_set,List.length_set,ib,ic]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> (repeat' split) <;> first | rfl | omega

theorem read_old {k : Nat} (le : k ≤ i.rela.r_offset.val) (some_ : 0 < k) (room : i.rela.r_offset.val ≤ i.src.val.length) :
    ∃ b : Std.U8, i.src.val[i.rela.r_offset.val-k]? = some b ∧ old i k = some b.val := by
  have lt : i.rela.r_offset.val-k < i.src.val.length := by omega
  refine ⟨i.src.val[i.rela.r_offset.val-k],List.getElem?_eq_getElem lt,?_⟩
  unfold old back
  rw [ite_eq_left le,List.getElem?_eq_getElem lt]; rfl

/-- An instruction with a prefix that the relocation names has it. -/
theorem prefixed_form {n op m : Nat} {p q : Option Nat} {x lld : Bool} (h : form n p q op m x lld ≠ .Slot) : (n = 42 → p ≠ none) ∧ (n = 43 → q ≠ none) := by
  constructor
  · rintro rfl rfl; exact h (by simp [form,Rex])
  · rintro rfl rfl; exact h (by simp [form])

/-- The kinds that can take a number. -/
abbrev Takes (kind : bald_x86_got_relax.GotUse) : Prop := Operand kind

/-- **How Bald makes the operand a number**: a new opcode and register byte, and a new prefix if there is one. `dst` can differ from the section in the opcode of a load. -/
theorem rewrites (flat : i.rela.r_offset.val = i.off.val) (room : i.off.val+4 ≤ s.val.length) (fresh : Apply.Fresh s i (reach i.rtype.val)) {flags : Option Std.U8} {kind : bald_x86_got_relax.GotUse}
    {q : bald_x86_got_relax.Prefix} (chosen : got.got_use i flags (Apply.pic i) = ok kind) (takes : Operand kind) (typed : Got.Range.promise i.rtype.val = some q)
    (map : ∀ b, i.rtype.val = 43 → old i 3 = some b → b < 128)
    {dst : Slice Std.U8} (long : dst.val.length = s.val.length) (same : ∀ k, k+2 ≠ i.off.val → dst.val[k]? = s.val[k]?)
    (opcode_ : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate → dst.val[i.off.val-2]? = s.val[i.off.val-2]?) :
    ∃ (a b c : Std.Usize) (p op m : Std.U8) (insn : Insn), (q ≠ .None → a.val = i.off.val-3) ∧ b.val = i.off.val-2 ∧ c.val = i.off.val-1 ∧ (q ≠ .None → 3 ≤ i.off.val ∧ old i 3 = some p.val) ∧
      old i 2 = some op.val ∧ old i 1 = some m.val ∧ Loads q p.val op.val m.val insn ∧
      bald_x86_got_relax.rewrite_immediate dst i.off kind q = ok (((if q = .None then dst else dst.set a (swapped q p)).set b (opcode op)).set c (modrm (number op) m)) := by
  have some_ : kind ≠ .Slot := by rintro rfl; rcases takes with h | h | h | h <;> cases h
  obtain ⟨back_,start,after,e,shape⟩ := classified chosen some_
  have start' : 2 ≤ i.off.val := by rw [← flat]; exact start
  have srcs : i.rela.r_offset.val ≤ i.src.val.length := by omega
  obtain ⟨op,atO,oldO⟩ := read_old (i := i) (k := 2) start (by decide) srcs
  obtain ⟨m,atM,oldM⟩ := read_old (i := i) (k := 1) (by omega) (by decide) srcs
  have named := prefixed_form (n := i.rtype.val) (by rw [shape]; exact some_)
  have kinds : q ≠ .None → i.rtype.val = 42 ∨ i.rtype.val = 43 := by
    intro other
    unfold Got.Range.promise at typed
    split at typed
    · cases typed; exact absurd rfl other
    split at typed
    · exact .inl ‹_›
    split at typed
    · exact .inr ‹_›
    · cases typed
  have three : q ≠ .None → 3 ≤ i.rela.r_offset.val := by
    intro other
    have kinds := kinds other
    by_contra small
    rcases kinds with k | k
    · exact named.1 k (by unfold old back; rw [ite_eq_right small])
    · exact named.2 k (by unfold old back; rw [ite_eq_right (by omega)])
  rw [oldO,oldM,Option.getD_some,Option.getD_some] at shape
  obtain ⟨insn,loaded,known⟩ := Got.Rewrite.classified i.rtype.val q (old i 3) (old i 4) op.val m.val e i.layout.lld typed (by rw [shape]; exact takes)
    (by rintro rfl b mem
        refine map b ?_ mem
        unfold Got.Range.promise at typed
        split at typed
        · cases typed
        split at typed
        · cases typed
        split at typed
        · assumption
        · cases typed)
    (fun other none_ => by obtain ⟨_,_,is⟩ := read_old (i := i) (k := 3) (three other) (by decide) srcs; rw [is] at none_; cases none_)
  rw [shape] at known
  obtain ⟨p,value,atP⟩ : ∃ p : Std.U8, p.val = (old i 3).getD 0 ∧ (3 ≤ i.rela.r_offset.val → i.src.val[i.rela.r_offset.val-3]? = some p ∧ old i 3 = some p.val) := by
    by_cases le : 3 ≤ i.rela.r_offset.val
    · obtain ⟨p,at_,is⟩ := read_old (i := i) le (by decide) srcs
      exact ⟨p,by rw [is]; rfl,fun _ => ⟨at_,is⟩⟩
    · exact ⟨0#u8,by unfold old back; rw [ite_eq_right le]; rfl,fun h => absurd h le⟩
  rw [← value] at loaded
  obtain ⟨b,-,-,ib⟩ := Straight.minusSize i.off 2#usize start'
  obtain ⟨c',-,-,ic⟩ := Straight.minusSize i.off 1#usize (by change 1 ≤ _; omega)
  have ib : b.val = i.off.val-2 := ib
  have ic : c'.val = i.off.val-1 := ic
  obtain ⟨a,ia⟩ : ∃ a : Std.Usize, q ≠ .None → a.val = i.off.val-3 := by
    by_cases none_ : q = .None
    · exact ⟨i.off,fun h => absurd none_ h⟩
    · obtain ⟨a,-,-,ia⟩ := Straight.minusSize i.off 3#usize (by change 3 ≤ _; rw [← flat]; exact three none_)
      exact ⟨a,fun _ => ia⟩
  have wrote := Got.Rewrite.edits dst i.off a b c' kind q p op m insn (by omega) start' (fun h => by rw [← flat]; exact three h) ia ib ic
    (fun h => by
      have le := three h
      rw [ia h,same _ (by rw [← flat]; omega),fresh 3 (Nat.le_of_eq (ite_eq_left (kinds h)).symm) le]; exact (atP le).1)
    (fun h => by
      have : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate := by
        rcases takes with rfl | rfl | rfl | rfl
        · exact absurd known.1 h
        · exact absurd known.1 h
        · exact .inl rfl
        · exact .inr rfl
      rw [ib,opcode_ this,fresh 2 (reach_two _) start]; exact atO)
    (by rw [ic,same _ (by omega),fresh 1 (reach_one _) (by omega)]; exact atM) loaded known
  exact ⟨a,b,c',p,op,m,insn,ia,ib,ic,fun h => ⟨by rw [← flat]; exact three h,(atP (three h)).2⟩,oldO,oldM,loaded,wrote⟩

/-- What Bald accepts as the number of an operation: all that the instruction can have. -/
theorem short {n code op m p : Nat} {b c : Option Nat} {executable lld : Bool} {kind : bald_x86_got_relax.GotUse} {v : Int} (shape : form n b c op m executable lld = kind)
    (const : Got.Range.Constant 0 kind v) (which : n = 41 ∨ (n = 42 ∨ n = 43) ∧ b = some p) (same : code = n) : RelaxMeans.Short code p v := by
  subst same
  have parts : Got.Range.Near 0 v ∨ (kind = .RelaxMov32ToLea ∨ kind = .RelaxAlu32ToImmediate) ∧ 0 ≤ v ∧ v < 2^32 := by
    cases kind <;> first
      | exact .inr ⟨.inl rfl,const⟩
      | exact .inr ⟨.inr rfl,const⟩
      | exact .inl const
      | exact False.elim const
  rcases parts with near_ | ⟨narrow_,range⟩
  · unfold Got.Range.Near at near_
    exact .inl ⟨by omega,by omega⟩
  refine .inr ⟨?_,range⟩
  rcases which with e | ⟨e | e,rfl⟩
  · exact .inl e
  all_goals
    right
    subst e
    have narrow : ¬Wide (some p) := by
      intro wide
      unfold form prefixed at shape
      rcases narrow_ with rfl | rfl <;> (repeat' split at shape) <;> simp_all
    have : ¬p/8%2 = 1 := fun h => narrow ⟨p,rfl,h⟩
    omega

/-- **An operand that Bald makes a number is right.** `dst` is the section when Bald changes the instruction: that of the input, but for the opcode of a load.
A REX2 prefix selects the ordinary opcodes, as the relocation promises. An operation with 32 bits takes the number without its sign, so it can have any address below 4 GiB. -/
theorem operand (site : Site s i base S d r) (fresh : Apply.Fresh s i (reach i.rtype.val)) {flags : Option Std.U8} {kind : bald_x86_got_relax.GotUse} {q : bald_x86_got_relax.Prefix}
    (chosen : got.got_use i flags (Apply.pic i) = ok kind) (takes : Operand kind) (typed : Got.Range.promise i.rtype.val = some q)
    (map : ∀ b, i.rtype.val = 43 → old i 3 = some b → b < 128)
    {dst x y : Slice Std.U8} (long : dst.val.length = s.val.length) (same : ∀ k, k+2 ≠ i.off.val → dst.val[k]? = s.val[k]?)
    (opcode_ : kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate → dst.val[i.off.val-2]? = s.val[i.off.val-2]?)
    (run : bald_x86_got_relax.rewrite_immediate dst i.off kind q = ok y) (is : i.off.val+4 ≤ y.val.length → x.val = y.val.setSlice! i.off.val (Apply.little 4 (IScalar.hcast .U32 i.symbol : Std.U32).val))
    (there : if r.code = 41 then There c base x i.off.val 2 6 else There c base x i.off.val 3 7)
    (const : Got.Range.Constant 0 kind i.symbol.val)
    (stays : c.view.kind = 2 ∨ c.immobile (c.link.key file r.symbol) = true) (ok_ : c.stands (c.link.key file r.symbol) S 0 true = true) :
    c.field base file d r (RelaxMeans.rule fit) = some (if r.code = 41 then (r.offset-2,6) else (r.offset-3,7)) ∧ Same s x i.off.val (if r.code = 41 then 2 else 3) := by
  have some_ : kind ≠ .Slot := by rintro rfl; rcases takes with h | h | h | h <;> cases h
  obtain ⟨back_,start,after,_,shape⟩ := classified chosen some_
  have start' : 2 ≤ i.off.val := by rw [← site.same]; exact start
  have room := site.room
  rw [site.symbol.val] at const
  obtain ⟨a,b,c',p,op,m,insn,ia,ib,ic,three,oldO,oldM,loaded,wrote⟩ := rewrites site.same room fresh chosen takes typed map long same opcode_
  have : y = _ := ParseRun.same (run.symm.trans wrote)
  subst this
  have number_ : (IScalar.hcast .U32 i.symbol : Std.U32).val = CoreLink.Patch.word 4 (SystemLink.reduce .signed S) := by rw [site.symbol.word32,word_near]
  have is := is (by have : dst.val.length = s.val.length := long; split <;> simp <;> omega)
  rw [number_] at is
  have small : SystemLink.reduce .signed S % 2^64 = S := by rw [near]; exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast site.small)
  have loads_ : RelaxMeans.Loads d r op.val m.val := {
    far := by rw [site.offset]; exact start'
    addend := by rw [site.addend,back_]
    was := ⟨site.data 2 (by decide) (by rw [site.offset]; exact start') _ oldO,site.data 1 (by decide) (by rw [site.offset]; omega) _ oldM⟩
    form := mode ⟨loaded.2.2.1,loaded.2.2.2.1⟩ m.hBounds }
  have form := immediate_is op m (by rw [loaded.2.1]; nofun) ⟨loaded.2.2.1,loaded.2.2.2.1⟩
  by_cases none_ : q = .None
  · subst none_
    have code : r.code = 41 := by
      rw [site.code]
      unfold Got.Range.promise at typed
      split at typed
      · assumption
      split at typed
      · cases typed
      split at typed
      · cases typed
      · cases typed
    rw [ite_eq_left code] at there ⊢
    rw [ite_eq_left code]
    unfold There at there
    rw [laid_short start' (Apply.little_length ..) (by rw [long]; omega) ib ic (by simpa using is),List.map_append,four_codes,← site.offset] at there
    refine ⟨GotChanged.number code loads_ form there small (short shape const (.inl (by rw [← site.code]; exact code)) (by rw [site.code])) stays ok_,fun j out => ?_⟩
    simp only [ite_true] at is
    rw [is,Apply.edited,ite_eq_right (by rw [Apply.little_length]; omega)]
    simp only [Slice.set_val_eq]
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
    exact same j (by omega)
  · obtain ⟨codes_,prefix_⟩ := moved_is q p i.rtype.val typed none_ loaded.1
    have other : ¬r.code = 41 := by rw [site.code]; omega
    obtain ⟨three,atP⟩ := three none_
    rw [ite_eq_right other] at there ⊢
    rw [ite_eq_right other]
    unfold There at there
    rw [laid three (Apply.little_length ..) (by rw [long]; omega) (ia none_) ib ic (by simpa [none_] using is),List.map_append,four_codes,← site.offset] at there
    refine ⟨?_,fun j out => ?_⟩
    case refine_2 =>
      have a_is := ia none_
      simp only [none_,ite_false] at is
      rw [is,Apply.edited,ite_eq_right (by rw [Apply.little_length]; omega)]
      simp only [Slice.set_val_eq]
      rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
      exact same j (by omega)
    refine GotChanged.number_prefixed (p := p.val) (by rw [site.code]; exact codes_) (by rw [site.offset]; exact three)
      (site.data 3 (by decide) (by rw [site.offset]; exact three) _ atP) loads_ form ?_ small (short shape const (.inr ⟨codes_,atP⟩) (by rw [site.code])) stays ok_
    rw [site.code,prefix_]
    exact there

#print axioms operand

end GotWritten
