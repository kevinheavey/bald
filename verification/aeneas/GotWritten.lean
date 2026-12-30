import ApplyGot
import ApplyRule
import ApplyTlsWritten
import GotRewrite
import ParseRun
import GotChanged

/-! Where Bald changes an instruction so that it does without its word in the GOT, the new code is right in the sense of the claim about whole links (`Case.field`).
`ApplyGot` has the bytes that Bald writes, `GotForms` which instructions it changes, and `GotChanged` when such code is right. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace GotWritten
open SystemLink SystemLink.Meaning SystemLink.Stages Got.Forms
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {s t : Slice Std.U8} {i : ApplyInput (σ := σ)}

theorem took {α β : Type} {m : Std.Result α} {k : α → Std.Result β} {y : β} (h : (m >>= k) = ok y) : ∃ x, m = ok x ∧ k x = ok y := ParseRun.bind_ok.mp h

/-- The bytes before the field in the input. -/
abbrev old (i : ApplyInput (σ := σ)) (k : Nat) : Option Nat := back i.src.val i.rela.r_offset.val k

/-- **What Bald changes is an instruction of one of the forms**, whose field is complete. -/
theorem classified {flags : Option Std.U8} {pic : Bool} {use_ : bald_x86_got_relax.GotUse} (h : got.got_use i flags pic = ok use_) (some_ : use_ ≠ .Slot) :
    i.addend.val = -4 ∧ 2 ≤ i.rela.r_offset.val ∧ i.rela.r_offset.val+4 ≤ i.src.val.length ∧
      ∃ executable, form i.rtype.val (old i 3) (old i 4) ((old i 2).getD 0) ((old i 1).getD 0) executable i.layout.lld = use_ := by
  unfold got.got_use at h
  obtain ⟨_,_,h⟩ := took h
  split at h
  case isFalse => exact absurd (ParseRun.same h).symm some_
  obtain ⟨_,_,h⟩ := took h
  obtain ⟨_,_,h⟩ := took h
  split at h
  case isFalse => exact absurd (ParseRun.same h).symm some_
  obtain ⟨_,_,h⟩ := took h
  obtain ⟨_,_,h⟩ := took h
  obtain ⟨_,_,h⟩ := took h
  obtain ⟨_,_,h⟩ := took h
  obtain ⟨_,_,h⟩ := took h
  rw [classify_exact] at h
  have h := ParseRun.same h
  split at h
  · next c => exact ⟨c.1,c.2.1,c.2.2,_,h⟩
  · exact absurd h.symm some_

theorem mode {m : Nat} (r : Rip m) (_ : m < 256) : m%64/8*8+5 = m := by unfold Rip at r; omega

/-- Calls. -/
theorem call_form {n op m : Nat} {p q : Option Nat} {x lld : Bool} (h : form n p q op m x lld = .RelaxCallToDirect) :
    (n = 9 ∨ n = 41) ∧ op = 0xff ∧ m = 0x15 := by
  unfold form Got.Forms.plain prefixed legacy at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i a b c d; have := Decidable.not_not.mp b; unfold Rip at this; exact ⟨.inr a,c,by omega⟩)
    | (rename_i a b; exact ⟨.inl a.1,b⟩)

theorem jump_form {n op m : Nat} {p q : Option Nat} {x lld : Bool} (h : form n p q op m x lld = .RelaxJumpToDirect) : n = 41 ∧ op = 0xff ∧ m = 0x25 := by
  unfold form Got.Forms.plain prefixed legacy at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i a b c d e; have := Decidable.not_not.mp b; unfold Rip at this; exact ⟨a,c,by omega⟩)

/-- Loads. A relocation of the old kind has a prefix with W if the load has 64 bits. -/
theorem load_form {n op m : Nat} {p q : Option Nat} {x lld : Bool} {kind : bald_x86_got_relax.GotUse} (mov : kind = .RelaxMovToLea ∨ kind = .RelaxMov32ToLea)
    (h : form n p q op m x lld = kind) : (n = 9 ∧ (kind = .RelaxMovToLea → ∃ b, p = some b ∧ b/8 = 9) ∨ n = 41 ∨ n = 42 ∨ n = 43) ∧ op = 0x8b ∧ Rip m := by
  unfold form Got.Forms.plain prefixed legacy at h
  repeat' split at h
  all_goals try (exfalso; obtain rfl | rfl := mov <;> cases h; done)
  all_goals first
    | (rename_i a b c d; exact ⟨by omega,d.1,Decidable.not_not.mp a⟩)
    | (rename_i a b c d e; exact ⟨by omega,d,Decidable.not_not.mp c⟩)
    | (rename_i a b c d
       simp only [not_or,Decidable.not_not] at c
       refine ⟨.inl ⟨a.1,fun e => ?_⟩,c.1.1,c.1.2⟩
       first
       | (obtain ⟨⟨v,mem,four⟩,w,mem',bit⟩ := d
          cases Option.mem_unique mem mem'
          exact ⟨v,mem,by omega⟩)
       | (rw [e] at h; cases h))

/-- What the applier writes for a distance: the value that the field holds, read with its sign. -/
theorem near {x : Int} : SystemLink.reduce .signed x % 2^64 = x % 2^64 := by
  have := SystemLink.reduce_exact .signed x 8
  simpa using this

theorem word_near (x : Int) : CoreLink.Patch.word 4 (SystemLink.reduce .signed x) = CoreLink.Patch.word 4 x := by
  have := near (x := x)
  unfold CoreLink.Patch.word
  congr 1
  simp only [Nat.reduceMul,Nat.reducePow] at *
  push_cast at *
  omega

theorem byte_is (n : Nat) : (Apply.byte n).val = n%256 := BitVec.toNat_ofNat ..

theorem four_codes (n : Nat) : (Apply.little 4 n).map (·.val) = four n := by
  simp only [Apply.little,four,List.map_cons,List.map_nil,byte_is,Nat.div_div_eq_div_mul]

/-- **What the file has to have at the instruction:** the bytes that Bald wrote, `n` of them from `back` before the field on. -/
def There (c : Case) (base : Nat) (t : Slice Std.U8) (off back n : Nat) : Prop := Code c (base+off-back) (((t.val.drop (off-back)).take n).map (·.val))

theorem put_there {l x : List Std.U8} {k : Nat} (room : k+x.length ≤ l.length) : ((l.setSlice! k x).drop k).take x.length = x := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  · next h => rw [List.getElem?_drop,Apply.edited,ite_eq_left ⟨by omega,by omega,by omega⟩,show k+j-k = j by omega]
  · next h => rw [List.getElem?_eq_none (by omega)]

/-- Bald changes at most the field and the `back` bytes before it. -/
def Same (s t : Slice Std.U8) (off back : Nat) : Prop := ∀ j, j+back < off ∨ off+4 ≤ j → t.val[j]? = s.val[j]?

/-- How many bytes before the field belong to an instruction that can do without the GOT, by the code of the relocation. -/
def reach (code : Nat) : Nat := if code = 42 ∨ code = 43 then 3 else 2
theorem reach_two (code : Nat) : 2 ≤ reach code := by unfold reach; split <;> decide
theorem reach_one (code : Nat) : 1 ≤ reach code := Nat.le_trans (by decide) (reach_two code)

/-- The relocation, its place and its symbol, as Bald has them and as the claim sees them. -/
structure Site (s : Slice Std.U8) (i : ApplyInput (σ := σ)) (base S : Nat) (d : Contribution) (r : Reloc) : Prop where
  code : r.code = i.rtype.val
  addend : r.addend = i.addend.val
  offset : r.offset = i.off.val
  same : i.rela.r_offset.val = i.off.val
  data : ∀ k ≤ 6, k ≤ r.offset → ∀ v, old i k = some v → Relr.Elf.bytes d.data (r.offset-k) = v
  place : Apply.Is i.place (base+r.offset : Nat)
  symbol : Apply.Is i.symbol S
  small : S < 2^64
  room : i.off.val+4 ≤ s.val.length

namespace Site
variable {base S : Nat} {d : Contribution} {r : Reloc} (h : Site s i base S d r)
include h

/-- The distance as Bald computes it. -/
theorem distance : Apply.Is (core.num.I64.wrapping_sub (core.num.I64.wrapping_add i.symbol i.addend) i.place) ((S : Int)+r.addend-(base+r.offset : Nat)) := by
  rw [h.addend]
  exact (h.symbol.add (Apply.Is.self _)).sub h.place

theorem was {k v : Nat} (le : k ≤ 6) (inside : k ≤ r.offset) (is : (old i k).getD 0 = v) (some_ : v ≠ 0) : Relr.Elf.bytes d.data (r.offset-k) = v := by
  refine h.data k le inside v ?_
  cases e : old i k with
  | none => rw [e] at is; exact absurd is.symm some_
  | some w => rw [e] at is; exact congrArg some is

end Site

variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {fit : Fit}

theorem byte_small (k : Nat) : (old i k).getD 0 < 256 := by
  unfold old back
  split
  · cases i.src.val[i.rela.r_offset.val-k]? with
    | none => decide
    | some b => exact b.hBounds
  · decide

/-- The four bytes after `back` others. -/
theorem code_of {l : List Std.U8} {base off back : Nat} {x : List Std.U8} (is : t.val = l.setSlice! (off-back) x) (room : off-back+x.length ≤ l.length)
    (there : There c base t off back x.length) : Code c (base+off-back) (x.map (·.val)) := by
  unfold There at there
  rwa [is,put_there room] at there

/-- **A call through the word that Bald makes direct is right.** Bald puts `addr32` before it, as GNU ld and LLD do unless `-z call-nop` asks for something else. -/
theorem call (site : Site s i base S d r) {flags : Option Std.U8} (chosen : got.got_use i flags (Apply.pic i) = ok .RelaxCallToDirect)
    (run : got.relax s i.off (i.rtype,.RelaxCallToDirect) (Apply.pic i,false) (103#u8,false) (i.symbol,i.addend,i.place) = ok (true,t))
    (there : There c base t i.off.val 2 6) (ok_ : c.reaches (c.link.key file r.symbol) S = true) :
    c.field base file d r (RelaxMeans.rule fit) = some (r.offset-2,6) ∧ Same s t i.off.val 2 := by
  obtain ⟨back_,start,_,x,shape⟩ := classified chosen nofun
  obtain ⟨which,op,m⟩ := call_form shape
  have start : 2 ≤ i.off.val := by rw [← site.same]; exact start
  have dist := site.distance
  by_cases fits : Apply.Small 32 (SystemLink.reduce .signed ((S : Int)+r.addend-(base+r.offset : Nat)))
  case neg =>
    rw [Apply.keep_branch s i.off i.rtype (Apply.pic i) 103#u8 false i.symbol i.addend i.place dist false .RelaxCallToDirect (.inr (.inl ⟨rfl,by simpa using fits⟩))] at run
    have := ParseRun.same run
    cases this
  obtain ⟨t',run',is⟩ := Apply.relax_call s i.off i.rtype (Apply.pic i) 103#u8 false i.symbol i.addend i.place dist (by simpa using fits) start site.room
  have : t' = t := by have := ParseRun.same (run'.symm.trans run); cases this; rfl
  subst this
  simp only [Bool.false_eq_true,ite_false] at is
  have code := code_of (c := c) (base := base) (back := 2) (off := i.off.val) is (by have := site.room; simp [Apply.little_length]; omega) (by simpa [Apply.little_length] using there)
  simp only [List.map_append,four_codes,← word_near ((S : Int)+r.addend-(base+r.offset : Nat))] at code
  rw [← site.offset] at code
  refine ⟨GotChanged.call (by rw [site.code]; omega) (by rw [site.offset]; exact start) (by rw [site.addend,back_])
    ⟨site.was (by decide) (by rw [site.offset]; exact start) op (by decide),site.was (by decide) (by rw [site.offset]; omega) m (by decide)⟩ code site.small near fits.1 fits.2 ok_,fun j out => ?_⟩
  rw [is,Apply.edited,ite_eq_right (by simp [Apply.little_length]; omega)]

/-- **A jump through the word that Bald makes direct is right.** -/
theorem jump (site : Site s i base S d r) {flags : Option Std.U8} {nop : Std.U8} {after : Bool} (chosen : got.got_use i flags (Apply.pic i) = ok .RelaxJumpToDirect)
    (run : got.relax s i.off (i.rtype,.RelaxJumpToDirect) (Apply.pic i,false) (nop,after) (i.symbol,i.addend,i.place) = ok (true,t))
    (there : There c base t i.off.val 2 6) (ok_ : c.reaches (c.link.key file r.symbol) S = true) :
    c.field base file d r (RelaxMeans.rule fit) = some (r.offset-2,6) ∧ Same s t i.off.val 2 := by
  obtain ⟨back_,start,_,x,shape⟩ := classified chosen nofun
  obtain ⟨which,op,m⟩ := jump_form shape
  have start : 2 ≤ i.off.val := by rw [← site.same]; exact start
  have dist := site.distance
  by_cases fits : Apply.Small 32 (SystemLink.reduce .signed ((S : Int)+r.addend-(base+r.offset : Nat)+1))
  case neg =>
    rw [Apply.keep_branch s i.off i.rtype (Apply.pic i) nop after i.symbol i.addend i.place dist false .RelaxJumpToDirect (.inr (.inr ⟨rfl,fits⟩))] at run
    have := ParseRun.same run
    cases this
  obtain ⟨t',run',is⟩ := Apply.relax_jump s i.off i.rtype (Apply.pic i) nop after i.symbol i.addend i.place dist fits start site.room
  have : t' = t := by have := ParseRun.same (run'.symm.trans run); cases this; rfl
  subst this
  have code := code_of (c := c) (base := base) (back := 2) (off := i.off.val) is (by have := site.room; simp [Apply.little_length]; omega) (by simpa [Apply.little_length] using there)
  have wrap := near (x := (S : Int)+r.addend-(base+r.offset : Nat)+1)
  have back : SystemLink.reduce .signed ((S : Int)+r.addend-(base+r.offset : Nat)+1) = SystemLink.reduce .signed ((S : Int)+r.addend-(base+r.offset : Nat)+1)-1+1 := by omega
  simp only [List.map_append,four_codes,← word_near ((S : Int)+r.addend-(base+r.offset : Nat)+1)] at code
  rw [← site.offset] at code
  unfold Apply.Small at fits
  rw [back] at code fits
  refine ⟨GotChanged.jump (.inr (by rw [site.code]; exact which)) (by rw [site.offset]; exact start) (by rw [site.addend,back_])
    ⟨site.was (by decide) (by rw [site.offset]; exact start) op (by decide),site.was (by decide) (by rw [site.offset]; omega) m (by decide)⟩ code site.small (by omega) fits.1 fits.2 ok_,fun j out => ?_⟩
  rw [is,Apply.edited,ite_eq_right (by simp [Apply.little_length]; omega)]

/-! ## Loads -/

theorem fallback (v : Std.I64) (n : Std.U32) (prefer : Bool) :
    got.needs_mov_fallback v n prefer = ok (!decide (Apply.Small 32 v.val) || prefer && (Got.Range.promise n.val).isSome) := by
  unfold got.needs_mov_fallback
  rw [Apply.check_i32]
  by_cases fits : Apply.Small 32 v.val
  · cases prefer <;> cases p : Got.Range.promise n.val <;>
      simp [fits,p,core.result.Result.is_err,Got.Range.promised,core.option.Option.is_some]
  · simp [fits,core.result.Result.is_err]

theorem decided (kind : bald_x86_got_relax.GotUse) (n : Std.U32) (pic absolute : Bool) (v a p : Std.I64) (some_ : kind ≠ .Slot) :
    bald_x86_got_relax.GotWrite.decide kind n pic absolute (v,a,p) = ok (match Got.Range.settle 0 kind n.val pic absolute v.val (Got.Range.distance v.val a.val p.val) with
      | .PcRelative => .PcRelative
      | .Immediate q => .Immediate ⟨kind,q,IScalar.hcast .U32 v⟩
      | .Slot => .Slot) := by
  have reach := Got.Range.reach_exact 0#i64 kind n pic absolute v a p (by decide)
  rw [show (0#i64 : Std.I64).val = 0 from rfl] at reach
  unfold bald_x86_got_relax.GotWrite.decide
  have other : bald_x86_got_relax.GotUse.Insts.CoreCmpPartialEqGotUse.eq kind .Slot = ok false := by
    cases kind <;> first | (exact absurd rfl some_) | simp [bald_x86_got_relax.GotUse.Insts.CoreCmpPartialEqGotUse.eq,Discriminant.read_discriminant,bald_x86_got_relax.GotUse.read_discriminant]
  simp only [other,reach,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  split <;> rename_i e <;> simp only [e,lift,bind_ok,bind_tc_ok]
  rfl

/-- Two ways to say the distance. -/
theorem distance_is (site : Site s i base S d r) : Got.Range.distance i.symbol.val i.addend.val i.place.val = SystemLink.reduce .signed ((S : Int)+r.addend-(base+r.offset : Nat)) := by
  rw [site.symbol.val,site.place.val,site.addend]
  unfold Got.Range.distance Int.bmod SystemLink.reduce
  simp only [Nat.reduceMul,Nat.reduceSub,Nat.reducePow,Int.reducePow,Nat.cast_ofNat]
  push_cast
  split <;> omega

theorem laid_lea {x : Slice Std.U8} {off : Nat} {m : Std.U8} {v : List Std.U8} (two : 2 ≤ off) (four : v.length = 4) (room : off+4 ≤ s.val.length)
    (kept : s.val[off-1]? = some m) (is : x.val = (s.val.setSlice! (off-2) (Apply.codes [0x8d])).setSlice! off v) :
    (x.val.drop (off-2)).take 6 = [Apply.byte 0x8d,m]++v ∧ Same s x off 2 := by
  constructor
  · apply List.ext_getElem?
    intro j
    rw [List.getElem?_take]
    split
    case isFalse => rw [List.getElem?_eq_none (by simp [four]; omega)]
    next lt =>
    rw [List.getElem?_drop,is,Apply.edited,Apply.edited,Apply.edited_length,four]
    by_cases late : 2 ≤ j
    · rw [ite_eq_left ⟨by omega,by omega,by omega⟩,List.getElem?_append_right (by simpa using late)]
      simp only [List.length_cons,List.length_nil]
      congr 1; omega
    · rw [ite_eq_right (by omega),List.getElem?_append_left (by simp; omega)]
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · rw [ite_eq_left ⟨by omega,by simp [Apply.codes],by omega⟩]; simp [Apply.codes]
      · rw [ite_eq_right (by simp [Apply.codes]),show off-2+1 = off-1 by omega,kept]; rfl
  · intro j out
    rw [is,Apply.edited,Apply.edited,ite_eq_right (by rw [four]; omega),ite_eq_right (by simp [Apply.codes]; omega)]

end GotWritten
