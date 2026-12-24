import ParseReads

/-! What the walk over the sections refuses. Each error it returns names a
section whose header breaks one of three rules. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_parse_tables
open bald_input_section_classify (NameScan)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Measuring the names returns no error. It can only fail if it is called
for another number of sections, or for a name of 4 GiB. -/
structure Measures (σ : Type) [Foreign σ] [Calls σ] : Prop where
  new : ∀ {l names lengths r b}, NameScan.new (σ := σ) l names lengths = ok (r,b) → ∃ s, r = .Ok s
  next : ∀ {s r t b}, NameScan.measure_next (σ := σ) s = ok (r,t,b) → ∃ u, r = .Ok u
  finish : ∀ {s r b}, NameScan.finish (σ := σ) s = ok (r,b) → ∃ m, r = .Ok m

/-- The upper half of a 64-bit number that a lowest set bit in the lower half leaves. -/
private theorem upper (x y : Nat) (h : (x &&& y) / 2^32 = 0) : x / 2^32 &&& y / 2^32 = 0 := by
  rw [← h]
  simp only [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]

/-- A power of two above 4 GiB is a multiple of 4 GiB. -/
theorem high_power {x : Nat} (big : 2^32 ≤ x) (one : x &&& (x - 1) = 0) : x % 2^32 = 0 := by
  by_contra low
  have := upper x (x-1) (by rw [one]; rfl)
  rw [show (x-1)/2^32 = x/2^32 by omega,Nat.and_self] at this
  omega

/-- So is any number whose lowest set bit lies there. -/
theorem high_lowest {x : Nat} (small : x < 2^64) (big : 2^32 ≤ x &&& (2^64 - x)) : x % 2^32 = 0 := by
  by_contra low
  have zero : (x &&& (2^64 - x)) / 2^32 = 0 := by
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
    simp only [Nat.shiftRight_eq_div_pow]
    rw [show (2^64 - x)/2^32 = 2^32 - (x/2^32 + 1) by omega]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_succ (by omega),Nat.zero_testBit]
    cases (x/2^32).testBit i <;> simp
  omega

/-- A header that the walk refuses. Its alignment is a power of two. -/
def Refused (d names : Slice Std.U8) (x : Shdr) : Prop :=
  names.val.length ≤ x.sh_name.val ∨
    (4294967296 ≤ x.sh_addralign.val ∧ x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64) ∨
    stored_inside d x = ok false

/-- One step moves on, or it returns an error only for such a header. -/
theorem step_refuses (quiet : Measures σ) {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns y} {k}
    (gnu : policy.lld = false) (at_ : Before l k it)
    (h : walk_sections_loop.body (σ := σ) nm d e l names policy it back s ns = ok y) :
    (∃ it' rest, y = .cont (it',rest) ∧ k < l.val.length ∧ Before l (k+1) it') ∨
      ∃ z, y = .done z ∧ ∀ err, z = .Err err → ∃ x ∈ l.val, Refused d names x := by
  unfold walk_sections_loop.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,_⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ step
  · peel h with f _f
    peel h with g fin
    obtain ⟨r,_⟩ := g
    obtain ⟨m,rfl⟩ := quiet.finish fin
    peel h with c go
    cases same go
    cases same h
    exact .inr ⟨_,rfl,fun _ e => by cases e⟩
  · have mem := List.mem_of_getElem? here
    peel h with ahead _a
    peel h with _u _p
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,h⟩ := h
    peel h with low low_
    peel h with bits bits_
    obtain ⟨_,h⟩ | ⟨one,h⟩ := tested h
    · cases same h
      exact .inr ⟨_,rfl,fun _ e => by cases e⟩
    have one : x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64 := by
      rw [← same bits_,← same low_] at one
      simpa only [bne_iff_ne,ne_eq,not_not] using one
    peel h with off cast
    obtain ⟨far,h⟩ | ⟨_,h⟩ := tested h
    · peel h with err' _e
      cases same h
      refine .inr ⟨_,rfl,fun _ _ => ⟨x,mem,.inl ?_⟩⟩
      rw [← same cast] at far
      have : names.len.val ≤ (UScalar.cast .Usize x.sh_name : Usize).val := far
      rwa [widened] at this
    peel h with top max
    obtain ⟨big,h⟩ | ⟨_,h⟩ := tested h
    · peel h with err' _e
      cases same h
      refine .inr ⟨_,rfl,fun _ _ => ⟨x,mem,.inr (.inl ⟨?_,one⟩)⟩⟩
      rw [← same max] at big
      have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val < x.sh_addralign.val := big
      rw [show (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 4294967295 by decide] at this
      omega
    peel h with low' low'_
    peel h with bits' bits'_
    replace h := (tested h).resolve_left fun ⟨no,_⟩ => by
      rw [← same bits'_,← same low'_,one] at no
      simp at no
    obtain ⟨_,h⟩ := h
    peel h with nm' _n
    peel h with r measured
    obtain ⟨r,ns',back'⟩ := r
    obtain ⟨u,rfl⟩ := quiet.next measured
    peel h with c go
    cases same go
    peel h with r _r
    obtain ⟨b,scan'⟩ := r
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · cases same h
      exact .inr ⟨_,rfl,fun _ e => by cases e⟩
    peel h with inside in_
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    · cases same h
      exact .inl ⟨_,_,rfl,(List.getElem?_eq_some_iff.mp here).1,at'⟩
    · peel h with err' _e
      cases same h
      refine .inr ⟨_,rfl,fun _ _ => ⟨x,mem,.inr (.inr ?_)⟩⟩
      rw [in_]
      simpa using no

theorem loop_refuses (quiet : Measures σ) {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns err}
    (gnu : policy.lld = false) (at_ : Before l 0 it)
    (h : walk_sections_loop (σ := σ) it back nm d e l names policy s ns = ok (.Err err)) : ∃ x ∈ l.val, Refused d names x := by
  unfold walk_sections_loop at h
  refine loop_ok (fun a => ∃ k, Before l k a.1) (fun a => l.val.length - a.1.iter.i)
    (fun r => ∀ err, r = .Err err → ∃ x ∈ l.val, Refused d names x) ?_ ?_ _ _ ⟨0,at_⟩ h err rfl
  · rintro ⟨it,back,s,ns⟩ y ⟨k,at_⟩ run
    obtain ⟨it',rest,e,lt,at'⟩ | ⟨_,e,_⟩ := step_refuses quiet gnu at_ run
    · cases e
      refine ⟨⟨k+1,at'⟩,?_⟩
      dsimp only at at_ ⊢
      rw [at_.1,at'.1]
      dsimp only
      omega
    · cases e
  · rintro ⟨it,back,s,ns⟩ z ⟨k,at_⟩ run
    obtain ⟨_,_,e,_⟩ | ⟨_,e,bad⟩ := step_refuses quiet gnu at_ run
    · cases e
    · cases e
      exact bad

theorem walk_refuses (quiet : Measures σ) {storage} {nm : Str} {headers policy err} (gnu : policy.lld = false)
    (h : walk_sections (σ := σ) storage nm headers policy = ok (.Err err)) :
    ∃ x ∈ headers.sections.val, Refused headers.data headers.shstrtab x := by
  unfold walk_sections at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with d _d
  peel h with r new_
  obtain ⟨r,_⟩ := r
  obtain ⟨m,rfl⟩ := quiet.new new_
  peel h with cf go
  obtain ⟨cf,_⟩ := cf
  simp only [core.result.Result.Insts.CoreOpsTry.branch_mut] at go
  cases (same go)
  peel h with it first
  cases same first
  peel h with it start
  cases same start
  exact loop_refuses quiet gnu ⟨rfl,rfl⟩ h

end bald_input_parse
