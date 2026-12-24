import LayoutDefaultAddresses
import LoopRounds
import LoopRun
import Straight

/-! Which links `bald_layout_default_addresses` lays out, as far as their sections and page sizes decide it, and with which options. -/
open Aeneas Aeneas.Std Result
namespace OrdinaryOptions
set_option linter.unusedSimpArgs false
open bald_layout_default_addresses

abbrev Section := bald_layout_merge_types.OutputSection

/-- A loaded section with bytes that is aligned to more than a page. -/
def Wide (page : Std.U64) (s : Section) : Prop := page.val < s.align.val ∧ s.size.val ≠ 0 ∧ s.flags.val.testBit 1 = true

/-- The options are those of the link, and the page sizes are powers of two. -/
structure Given (link : Link) (o : Options) : Prop where
  base : o.base = link.base
  headers : o.headers = link.headers
  load : UScalar.val (ty := .U64) o.pages.load = link.page.val
  relroPage : UScalar.val (ty := .U64) o.pages.relro = link.relro_page.val
  separate : o.separate = link.separate
  relro : o.relro = link.relro
  now : o.now = link.now
  lazy : o.lazy = if link.now ∨ link.relro = false then 0#u64 else link.reserved
  word : o.word = link.word
  apart : o.apart = link.apart
  powers : link.page.val.isPowerOfTwo ∧ link.relro_page.val.isPowerOfTwo

private theorem made (a : Std.U64) :
    bald_arithmetic.Pow2Alignment.new a = ok (if a.val.isPowerOfTwo then some a else none) := by
  unfold bald_arithmetic.Pow2Alignment.new
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,decide_eq_true_eq]
  split <;> rfl

private theorem flag (x : Std.U64) : (x &&& 2#u64 != 0#u64) = x.val.testBit 1 := by
  have e : (x &&& 2#u64 = 0#u64) ↔ x.val &&& 2 = 0 := by rw [UScalar.eq_equiv,UScalar.val_and]; rfl
  have t : x.val &&& 2 = if x.val.testBit 1 then 2 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show (2 : Nat) = 2^1 from rfl,Nat.testBit_two_pow]
    by_cases h : 1 = i
    · subst h; cases x.val.testBit 1 <;> decide
    · have k : Nat.testBit 2 i = false := by
        rw [show (2 : Nat) = 2^1 from rfl,Nat.testBit_two_pow]; simp [h]
      cases x.val.testBit 1 <;> simp [h,k]
  cases h : x.val.testBit 1 <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at t
  · simp [e.mpr t]
  · have : ¬ x &&& 2#u64 = 0#u64 := fun a => by have := e.mp a; omega
    simp [this]

private theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; rw [Straight.shl _ _ (by decide)]; rfl

/-- **The options exist exactly if no loaded section with bytes is aligned to more than a page and both page sizes are powers of two.** -/
theorem options_exact (link : Link) (outs : Slice Section) : ∃ r, options link outs = ok r ∧
    (∀ o, r = some o → Given link o ∧ ∀ s ∈ outs.val, ¬ Wide link.page s) ∧
    (r = none → (∃ s ∈ outs.val, Wide link.page s) ∨ ¬ (link.page.val.isPowerOfTwo ∧ link.relro_page.val.isPowerOfTwo)) := by
  unfold options options_loop
  suffices walk : ∀ (n : Nat) (i : Std.Usize), outs.val.length - i.val = n → (∀ (k : Nat) s, k < i.val → outs.val[k]? = some s → ¬ Wide link.page s) →
      ∃ r, loop (fun i => options_loop.body link outs i) i = ok r ∧ (∀ o, r = some o → Given link o ∧ ∀ s ∈ outs.val, ¬ Wide link.page s) ∧
        (r = none → (∃ s ∈ outs.val, Wide link.page s) ∨ ¬ (link.page.val.isPowerOfTwo ∧ link.relro_page.val.isPowerOfTwo)) from
    walk _ 0#usize rfl fun k s lt => absurd lt (by simp)
  intro n
  induction n with
  | zero =>
    intro i e none_
    have over : ¬ i < Slice.len outs := by have := Slice.len_val outs; scalar_tac
    have all_ : ∀ s ∈ outs.val, ¬ Wide link.page s := fun s m => by
      obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
      exact none_ k s (by have := (List.getElem?_eq_some_iff.mp f).1; omega) f
    by_cases p : link.page.val.isPowerOfTwo
    · by_cases q : link.relro_page.val.isPowerOfTwo
      · refine ⟨some ⟨link.base,link.headers,⟨link.page,link.relro_page⟩,link.separate,link.relro,
          if link.now ∨ link.relro = false then 0#u64 else link.reserved,link.word,link.apart,link.now⟩,LoopRounds.last ?_,?_,fun h => by cases h⟩
        · unfold options_loop.body
          simp only [over,ite_false,made,p,q,ite_true,bind_ok,core.option.Try.branch]
          cases link.now <;> cases link.relro <;> simp
        · intro o h
          cases h
          exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,p,q⟩,all_⟩
      · refine ⟨none,LoopRounds.last ?_,(fun _ h => by cases h),fun _ => .inr fun h => q h.2⟩
        unfold options_loop.body
        simp [over,made,p,q,core.option.Try.branch,core.option.FromResidual.from_residual]
    · refine ⟨none,LoopRounds.last ?_,(fun _ h => by cases h),fun _ => .inr fun h => p h.1⟩
      unfold options_loop.body
      simp [over,made,p,core.option.Try.branch,core.option.FromResidual.from_residual]
  | succ n ih =>
    intro i e none_
    have inside : i.val < outs.val.length := by omega
    have under : i < Slice.len outs := by have := Slice.len_val outs; scalar_tac
    have get_ : Slice.index_usize outs i = ok outs.val[i.val] := LoopRun.peek (List.getElem?_eq_getElem inside)
    obtain ⟨j,next,next',jv⟩ := LoopRun.up i (by have := Slice.len_val outs; scalar_tac)
    by_cases w : Wide link.page outs.val[i.val]
    · refine ⟨none,LoopRounds.last ?_,(fun _ h => by cases h),fun _ => .inl ⟨_,List.getElem_mem inside,w⟩⟩
      have a : outs.val[i.val].align > link.page := by have := w.1; scalar_tac
      have b : (outs.val[i.val].size != 0#u64) = true := by
        rw [bne_iff_ne,ne_eq,UScalar.eq_equiv]; exact w.2.1
      unfold options_loop.body
      simp only [under,ite_true,get_,bind_ok,a,b,alloc_flag,lift,flag,w.2.2]
    · obtain ⟨r,run,rest⟩ := ih j (by omega) fun k s lt f => by
        rcases Nat.lt_or_eq_of_le (show k ≤ i.val by omega) with h|rfl
        · exact none_ k s h f
        · rw [List.getElem?_eq_getElem inside] at f
          cases f; exact w
      refine ⟨r,(LoopRounds.more ?_).trans run,rest⟩
      unfold options_loop.body
      simp only [under,ite_true,get_,bind_ok,alloc_flag,lift,flag,next,next']
      split
      · split
        · split
          · rename_i a b c
            refine absurd ⟨by scalar_tac,?_,c⟩ w
            rw [bne_iff_ne,ne_eq,UScalar.eq_equiv] at b; exact b
          · rfl
        · rfl
      · rfl

#print axioms options_exact
end OrdinaryOptions
