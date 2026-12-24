import LayoutSymbolRange
import Straight
import LoopRounds
import AlignUp

/-! Which sections end the code and the initialized data of an image: `last_code` finds the end of
the first run of code, and `last_initialized` the last section that it counts. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace ImageEnds
open bald_layout_symbol_range bald_layout_symbol_range.bald_layout_merge_types
variable {σ : Type} [Foreign σ]
abbrev Image (σ : Type) [Foreign σ] := Slice (OutputSection (σ := σ))

def code (s : OutputSection (σ := σ)) : Prop := s.flags &&& 4#u64 ≠ 0#u64

/-- The section at `k` ends the first run of code. -/
def Ends (l : List (OutputSection (σ := σ))) (k : Nat) : Prop :=
  ∃ a ≤ k, (∀ i s, a ≤ i → i ≤ k → l[i]? = some s → code s) ∧ (∀ i s, i < a → l[i]? = some s → ¬code s) ∧
    k < l.length ∧ ∀ s, l[k + 1]? = some s → ¬code s

private theorem fetch (l : Image σ) (i : Std.Usize) (lt : i.val < l.val.length) :
    ∃ s, l.index_usize i = ok s ∧ l.val[i.val]? = some s :=
  ⟨l.val[i.val],by simp [Slice.index_usize,List.getElem?_eq_getElem lt],List.getElem?_eq_getElem lt⟩

/-- What the loop knows about the sections before `n`. -/
private def Seen (l : List (OutputSection (σ := σ))) (last : Option Std.Usize) (n : Nat) : Prop :=
  match last with
  | none => ∀ i s, i < n → l[i]? = some s → ¬code s
  | some k => k.val + 1 = n ∧ ∃ a ≤ k.val, (∀ i s, a ≤ i → i ≤ k.val → l[i]? = some s → code s) ∧ ∀ i s, i < a → l[i]? = some s → ¬code s

private theorem executes : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
  simp [bald_elf_types.SHF_EXECINSTR]; rfl

private theorem large : edges.LARGE = ok 0x10000000#u64 := by
  simp [edges.LARGE]; rfl

-- Additions are checked or wrap, depending on the build.
set_option linter.unusedSimpArgs false in
private theorem walk (l : Image σ) : ∀ (m : Nat) (last : Option Std.Usize) (i : Std.Usize), l.val.length - i.val = m → i.val ≤ l.val.length →
    Seen l.val last i.val → ∃ r, edges.last_code_loop l last i = ok r ∧
      (r = none → ∀ s ∈ l.val, ¬code s) ∧ ∀ k, r = some k → Ends l.val k.val := by
  intro m
  have flag := executes
  induction m with
  | zero =>
    intro last i gap le seen
    have e : i.val = l.val.length := by omega
    refine ⟨last,LoopRounds.last ?_,?_,?_⟩
    · have : ¬i < Slice.len l := by simp [Slice.len]; scalar_tac
      simp only [edges.last_code_loop.body,this,ite_false]
    · rintro rfl s mem
      obtain ⟨n,h⟩ := List.mem_iff_getElem?.mp mem
      exact seen n s (e ▸ (List.getElem?_eq_some_iff.mp h).1) h
    · rintro k rfl
      obtain ⟨next,a,le',run,before⟩ := seen
      exact ⟨a,le',run,before,by omega,fun s h => by
        have := (List.getElem?_eq_some_iff.mp h).1; omega⟩
  | succ m ih =>
    intro last i gap le seen
    have lt : i.val < l.val.length := by omega
    obtain ⟨s,get,at_⟩ := fetch l i lt
    have inside : i < Slice.len l := by simp [Slice.len]; scalar_tac
    obtain ⟨j,sum,wrap,jv⟩ := Straight.plusSize i 1#usize (by have := l.property; scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using jv
    by_cases c : s.flags &&& 4#u64 = 0#u64
    · cases last with
      | some k =>
        obtain ⟨next,a,le',run,before⟩ := seen
        refine ⟨some k,LoopRounds.last ?_,by simp,?_⟩
        · simp only [edges.last_code_loop.body,inside,ite_true,get,bind_ok,flag,lift,c,core.option.Option.is_some,Option.isSome_some,
            ite_true,bne_self_eq_false,Bool.false_eq_true,ite_false]
        · intro k' h
          cases h
          exact ⟨a,le',run,before,by omega,fun t h => by
            rw [next,at_] at h; cases h; exact fun h => h c⟩
      | none =>
        obtain ⟨r,go,rest⟩ := ih none j (by omega) (by omega) (by
          intro n t lt' h
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (jv ▸ lt')) with h'|h'
          · exact seen n t h' h
          · subst h'; rw [at_] at h; cases h; exact fun h => h c)
        refine ⟨r,(LoopRounds.more ?_).trans go,rest⟩
        simp only [edges.last_code_loop.body,inside,ite_true,get,bind_ok,flag,lift,c,core.option.Option.is_some,Option.isSome_none,
          bne_self_eq_false,Bool.false_eq_true,ite_false,sum,wrap]
    · obtain ⟨r,go,rest⟩ := ih (some i) j (by omega) (by omega) (by
        refine ⟨jv.symm,?_⟩
        cases last with
        | none =>
          exact ⟨i.val,le_rfl,fun n t p q h => by
            obtain rfl : n = i.val := by omega
            rw [at_] at h; cases h; exact c,fun n t p h => seen n t p h⟩
        | some k =>
          obtain ⟨next,a,le',run,before⟩ := seen
          refine ⟨a,by omega,fun n t p q h => ?_,before⟩
          by_cases e : n = i.val
          · subst e; rw [at_] at h; cases h; exact c
          · exact run n t p (by omega) h)
      refine ⟨r,(LoopRounds.more ?_).trans go,rest⟩
      have : (s.flags &&& 4#u64 != 0#u64) = true := bne_iff_ne.mpr c
      simp only [edges.last_code_loop.body,inside,ite_true,get,bind_ok,flag,lift,this,sum,wrap]

theorem code_exact (l : Image σ) : ∃ r, edges.last_code l = ok r ∧ (r = none → ∀ s ∈ l.val, ¬code s) ∧
    ∀ k, r = some k → Ends l.val k.val :=
  walk l _ none 0#usize rfl (Nat.zero_le _) (fun i s h => by simp at h)

set_option linter.unusedSimpArgs false in
private theorem back {T : Type} (inst : core.ops.function.Fn T (OutputSection (σ := σ)) Bool) (f : T) (l : Image σ)
    (target : bald_elf_types.Arch × Bool) (relro : Std.U64 × Std.U64) (P Q : OutputSection (σ := σ) → Bool)
    (first : ∀ s ∈ l.val, edges.initialized s target relro = ok (P s)) (second : ∀ s ∈ l.val, inst.call f s = ok (Q s)) :
    ∀ (m : Nat) (i : Std.Usize), i.val = m → i.val ≤ l.val.length →
      ∃ r, edges.last_initialized_loop inst l target relro f i = ok r ∧
        (r = none → ∀ n s, n < i.val → l.val[n]? = some s → (P s && Q s) = false) ∧
        ∀ k, r = some k → (∃ s, l.val[k.val]? = some s ∧ (P s && Q s) = true) ∧
          ∀ n s, k.val < n → n < i.val → l.val[n]? = some s → (P s && Q s) = false := by
  intro m
  induction m with
  | zero =>
    intro i e _
    refine ⟨none,LoopRounds.last ?_,fun _ n s h => by omega,by simp⟩
    have : ¬i > 0#usize := by scalar_tac
    simp only [edges.last_initialized_loop.body,this,ite_false]
  | succ m ih =>
    intro i e le
    have pos : i > 0#usize := by scalar_tac
    obtain ⟨j,sub,wrap,jv⟩ := Straight.minusSize i 1#usize (by scalar_tac)
    have jv : j.val = i.val - 1 := by simpa using jv
    obtain ⟨s,get,at_⟩ := fetch l j (by omega)
    have mem := List.mem_of_getElem? at_
    cases b : (P s && Q s) with
    | true =>
      obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp b
      refine ⟨some j,LoopRounds.last ?_,by simp,?_⟩
      · simp only [edges.last_initialized_loop.body,pos,ite_true,sub,wrap,lift,bind_ok,get,first s mem,p,second s mem,q]
      · intro k h
        cases h
        exact ⟨⟨s,at_,b⟩,fun n t p q => by omega⟩
    | false =>
      obtain ⟨r,go,none_,some_⟩ := ih j (by omega) (by omega)
      have step (n : Nat) (t) (h : n < i.val) (h' : ¬n < j.val) (f : l.val[n]? = some t) : (P t && Q t) = false := by
        obtain rfl : n = j.val := by omega
        rw [at_] at f; cases f; exact b
      refine ⟨r,(LoopRounds.more ?_).trans go,fun e n t h f => ?_,fun k e => ⟨(some_ k e).1,fun n t p q f => ?_⟩⟩
      · simp only [edges.last_initialized_loop.body,pos,ite_true,sub,wrap,lift,bind_ok,get,first s mem]
        cases p : P s
        · simp
        · have q : Q s = false := by rw [p] at b; simpa using b
          simp [second s mem,q]
      · by_cases h' : n < j.val
        · exact none_ e n t h' f
        · exact step n t h h' f
      · by_cases h' : n < j.val
        · exact (some_ k e).2 n t p h' f
        · exact step n t q h' f

/-- For x86-64 and GNU mode. -/
def initialized (relro : Std.U64 × Std.U64) (s : OutputSection (σ := σ)) : Bool :=
  s.sh_type != 8#u32 && !(decide (relro.1.val ≤ s.addr.val) && decide (s.addr.val < relro.2.val) && decide (s.size.val ≤ relro.2.val - s.addr.val)) &&
    decide (s.flags &&& 0x10000000#u64 = 0#u64)

set_option linter.unusedSimpArgs false in
theorem initialized_exact (relro : Std.U64 × Std.U64) (s : OutputSection (σ := σ)) :
    edges.initialized s (.X86_64,false) relro = ok (initialized relro s) := by
  obtain ⟨a,b⟩ := relro
  simp only [edges.initialized,edges.ordinary,large,bind_ok,lift,uncurry_apply_pair]
  have kind : OutputSection.is_nobits s = ok (decide (s.sh_type = 8#u32)) := by
    simp [OutputSection.is_nobits,bald_elf_types.SHT_NOBITS]
  have same : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch .X86_64 .X86_64 = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq]
  have one : a ≤ s.addr ↔ a.val ≤ s.addr.val := Iff.rfl
  have two : s.addr < b ↔ s.addr.val < b.val := Iff.rfl
  simp only [kind,same,bind_ok,initialized,one,two,Bool.false_eq_true,ite_false]
  by_cases x : a.val ≤ s.addr.val
  swap
  · by_cases k : s.sh_type = 8#u32 <;> simp [k,x]
  by_cases y : s.addr.val < b.val
  swap
  · by_cases k : s.sh_type = 8#u32 <;> simp [k,x,y]
  obtain ⟨d,sub,wrap,dv⟩ := Straight.minus64 b s.addr (Nat.le_of_lt y)
  have three : s.size ≤ d ↔ s.size.val ≤ b.val - s.addr.val := by rw [← dv]; rfl
  by_cases k : s.sh_type = 8#u32 <;> by_cases z : s.size.val ≤ b.val - s.addr.val <;> simp [k,x,y,sub,wrap,z,dv]

/-- The last section that ends the data, if `counts` accepts every section. That is so without a script. -/
theorem data_exact {T : Type} (inst : core.ops.function.Fn T (OutputSection (σ := σ)) Bool) (f : T) (l : Image σ)
    (relro : Std.U64 × Std.U64) (all : ∀ s ∈ l.val, inst.call f s = ok true) :
    ∃ r, edges.last_initialized inst l (.X86_64,false) relro f = ok r ∧
      (r = none → ∀ s ∈ l.val, initialized relro s = false) ∧
      ∀ k, r = some k → (∃ s, l.val[k.val]? = some s ∧ initialized relro s = true) ∧
        ∀ n s, k.val < n → l.val[n]? = some s → initialized relro s = false := by
  obtain ⟨r,go,none_,some_⟩ := back inst f l (.X86_64,false) relro (initialized relro) (fun _ => true)
    (fun s _ => initialized_exact relro s) all _ (Slice.len l) rfl (by simp)
  have len {n s} (h : l.val[n]? = some s) : n < (Slice.len l).val := by simpa using (List.getElem?_eq_some_iff.mp h).1
  refine ⟨r,go,fun e s mem => ?_,fun k e => ?_⟩
  · obtain ⟨n,h⟩ := List.mem_iff_getElem?.mp mem
    simpa using none_ e n s (len h) h
  · obtain ⟨⟨s,h,p⟩,later⟩ := some_ k e
    exact ⟨⟨s,h,by simpa using p⟩,fun n t lt h => by simpa using later n t lt (len h) h⟩

set_option linter.unusedSimpArgs false in
/-- GNU ld rounds `_end` up to a whole word. -/
theorem end_exact {v : Std.U64} (room : v.val + 7 < 2^64) : ∃ r, end_value v .X86_64 true = ok r ∧ r.val = (v.val + 7) / 8 * 8 := by
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 8#u64 1#u64 (by decide)
  have mv : m.val = 7 := by simpa using mv
  obtain ⟨s,_,add,sv⟩ := Straight.plus64 v m (by rw [mv]; scalar_tac)
  have word : bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 := by
    simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
  refine ⟨s &&& ~~~m,?_,?_⟩
  · have add : core.num.U64.wrapping_add v m = s := add
    simp only [end_value,word,bind_ok,sub,wrap,lift,ite_true,add]
  · have := AlignUp.masked (a := 8#u64) (x := v) (m := m) (y := s) ⟨3,by decide,by decide⟩ (by rw [mv]; decide) sv
    rw [this]
    unfold RunPacking.up
    simp

#print axioms code_exact
#print axioms data_exact
#print axioms end_exact
end ImageEnds
