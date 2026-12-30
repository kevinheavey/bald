import ParseReads

/-! What the walk over the sections refuses. Each error it returns names a
section whose header breaks one of three rules. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_parse_tables
open bald_input_section_classify (NameScan)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `nul_len` finds the first zero byte. Its model says so: the function picks its code by the CPU's features, and
[SimdScan](SimdScan.lean) proves it for both versions. -/
theorem nul_len_ok {s : Slice Std.U8} {n} (run : bald_input_name.nul_len s = ok n) :
    n.val = ((s.val.map (·.val)).takeWhile (· != 0)).length := by
  unfold bald_input_name.nul_len at run
  rw [← same run]
  refine (UScalar.ofNatCore_val_eq _).trans ?_
  generalize s.val = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases zero : a.val = 0
    · simp [List.findIdx_cons,zero]
    · simp [List.findIdx_cons,zero]
      simpa using ih

/-- `c_str` returns the name up to its zero byte. -/
theorem c_str_ok {names : Slice Std.U8} {off n} (h : bald_input_name.c_str names off = ok n) :
    n.val.map (·.val) = BaldStage.text names off.val := by
  unfold bald_input_name.c_str at h
  peel h with start low
  cases same low
  unfold BaldStage.text
  obtain ⟨past,h⟩ | ⟨inside,h⟩ := tested h
  · cases same h
    have past : names.val.length ≤ off.val := by scalar_tac
    simp [List.drop_eq_nil_of_le past,Array.to_slice,Std.Array.empty]
  · peel h with rest cut
    peel h with len scan
    have rest_ : rest.val = names.val.drop off.val := by
      have spec := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨UScalar.cast .Usize off⟩ names (by scalar_tac)
      rw [show core.slice.index.SliceIndexRangeFromUsizeSlice.index _ names = ok rest from cut] at spec
      simpa using ((Std.WP.spec_ok _).mp spec).1
    have len_ := nul_len_ok scan
    have n_ : n.val = rest.val.take len.val := by
      have fits : len.val ≤ rest.val.length := by
        rw [len_]; exact (List.takeWhile_prefix _).length_le.trans (by simp)
      have spec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨len⟩ rest fits
      rw [show core.slice.index.SliceIndexRangeToUsizeSlice.index _ rest = ok n from h] at spec
      simpa using ((Std.WP.spec_ok _).mp spec).1
    rw [n_,len_,rest_,List.map_take]
    exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

/-- The scan of the names has measured the first `k` sections. -/
def Measured (l : Slice Shdr) (names : Slice Std.U8) (k : Nat) (s : NameScan) : Prop :=
  s.sections = l ∧ s.shstrtab = names ∧ s.next.val = k ∧ k ≤ l.val.length ∧ s.lengths.val.length = l.val.length

theorem short_text (names : Slice Std.U8) (off : Nat) : (BaldStage.text names off).length ≤ names.val.length := by
  unfold BaldStage.text
  refine (List.takeWhile_prefix _).length_le.trans ?_
  simp

theorem measured_new {l : Slice Shdr} {names lengths r b} (same_ : l.val.length = lengths.val.length)
    (h : NameScan.new l names lengths = ok (r,b)) : ∃ s, r = .Ok s ∧ Measured l names 0 s := by
  unfold NameScan.new at h
  dsimp only at h
  peel h with c test
  obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
  · exfalso
    have eq : l.len = lengths.len := UScalar.eq_of_val_eq same_
    rw [eq] at test
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not] at test
    cases same test
    simp at yes
  · cases same h
    exact ⟨_,rfl,rfl,rfl,rfl,Nat.zero_le _,same_.symm⟩

theorem measured_next {l : Slice Shdr} {names : Slice Std.U8} {k} {s : NameScan} {r t b}
    (at_ : Measured l names k s) (lt : k < l.val.length) (small : names.val.length < 4294967295)
    (h : NameScan.measure_next s = ok (r,t,b)) : ∃ u, r = .Ok u ∧ Measured l names (k+1) t := by
  obtain ⟨rfl,rfl,rfl,_,wide⟩ := at_
  have room := s.sections.property
  unfold NameScan.measure_next at h
  have slot : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice _) s.lengths s.next =
      ok (s.lengths.val[s.next.val]?,s.lengths.set_opt s.next) := by simp [core.slice.Slice.get_mut]
  have keeps (o) : (s.lengths.set_opt s.next o).val.length = s.sections.val.length := by
    rw [← wide]
    cases o <;> simp [Slice.set_opt]
  peel h with o get
  cases got get
  peel h with r write
  cases same (slot.symm.trans write)
  rw [List.getElem?_eq_getElem (by omega : s.next.val < s.sections.val.length),
    List.getElem?_eq_getElem (by omega : s.next.val < s.lengths.val.length)] at h
  dsimp only at h
  peel h with lazy_ _z
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with n total
    cases same h
    have : n.val = s.next.val + 1 := by sum total under s.sections.len
    exact ⟨_,rfl,rfl,rfl,by dsimp only; omega,lt,keeps _⟩
  · peel h with v name_
    peel h with top max
    peel h with c test
    obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
    · exfalso
      have length := congrArg List.length (c_str_ok name_)
      rw [List.length_map] at length
      have := short_text s.shstrtab (s.sections.val[s.next.val]).sh_name.val
      have lt : v.len < top := by
        show v.val.length < top.val
        rw [← same max,widened,show (core.num.U32.MAX).val = 4294967295 by decide]
        omega
      simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not] at test
      cases same test
      simp [lt] at yes
    · peel h with v' _v
      peel h with n total
      cases same h
      have : n.val = s.next.val + 1 := by sum total under s.sections.len
      exact ⟨_,rfl,rfl,rfl,by dsimp only; omega,lt,keeps _⟩

theorem measured_finish {l : Slice Shdr} {names : Slice Std.U8} {k} {s : NameScan} {r b}
    (at_ : Measured l names k s) (done_ : l.val.length ≤ k) (h : NameScan.finish s = ok (r,b)) : ∃ m, r = .Ok m ∧ m.sections = l ∧ m.lengths.val.length = l.val.length := by
  obtain ⟨rfl,_,at_,le,wide⟩ := at_
  unfold NameScan.finish at h
  dsimp only at h
  peel h with c test
  obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
  · exfalso
    have eq : s.next = s.sections.len := UScalar.eq_of_val_eq (by show s.next.val = s.sections.val.length; omega)
    rw [eq] at test
    simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not] at test
    cases same test
    simp at yes
  · cases same h
    exact ⟨_,rfl,rfl,wide⟩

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
def Refused (lld : Bool) (d names : Slice Std.U8) (x : Shdr) : Prop :=
  names.val.length ≤ x.sh_name.val ∨
    (4294967296 ≤ x.sh_addralign.val ∧ x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64) ∨
    stored_inside d x = ok false ∨
    -- GNU mode repairs these.
    (lld = true ∧ x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 ≠ 0#u64)

/-- One step moves on, or it returns an error only for such a header. -/
theorem step_refuses {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns y} {k}
    (small : names.val.length < 4294967295) (at_ : Before l k it) (measured_ : Measured l names k ns)
    (h : walk_sections_loop.body nm d e l names policy it back s ns = ok y) :
    (∃ it' back' s' ns', y = .cont (it',back',s',ns') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ Measured l names (k+1) ns') ∨
      ∃ z, y = .done z ∧ (∀ scan, z = .Ok (.Object scan) → scan.names.sections = l ∧ scan.names.lengths.val.length = l.val.length) ∧ (z = .Ok .Unaligned → policy.lld = false) ∧ ∀ err, z = .Err err → ∃ x ∈ l.val, Refused policy.lld d names x := by
  unfold walk_sections_loop.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,over⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ step
  · peel h with f _f
    peel h with g fin
    obtain ⟨r,_⟩ := g
    obtain ⟨m,rfl,wide⟩ := measured_finish measured_ over fin
    peel h with c go
    cases same go
    cases same h
    exact .inr ⟨_,rfl,(fun _ e => by cases e; exact wide),(fun e => by cases e),fun _ e => by cases e⟩
  · have mem := List.mem_of_getElem? here
    peel h with ahead _a
    peel h with _u _p
    obtain ⟨on,h⟩ | ⟨off,h⟩ := tested h
    on_goal 1 => have aligned : policy.lld = true ∨ x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64 := .inl on
    on_goal 2 =>
      peel h with low low_
      peel h with bits bits_
      obtain ⟨_,h⟩ | ⟨one,h⟩ := tested h
      · cases same h
        exact .inr ⟨_,rfl,(fun _ e => by cases e),(fun _ => by simpa using off),fun _ e => by cases e⟩
      have aligned : policy.lld = true ∨ x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64 := by
        rw [← same bits_,← same low_] at one
        exact .inr (by simpa only [bne_iff_ne,ne_eq,not_not] using one)
    all_goals
      have odd (big : 4294967296 ≤ x.sh_addralign.val) : Refused policy.lld d names x := by
        by_cases one : x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64 = 0#u64
        · exact .inr (.inl ⟨big,one⟩)
        · exact .inr (.inr (.inr ⟨aligned.resolve_right one,one⟩))
      peel h with off cast
      obtain ⟨far,h⟩ | ⟨_,h⟩ := tested h
      · peel h with err' _e
        cases same h
        refine .inr ⟨_,rfl,(fun _ e => by cases e),(fun e => by cases e),fun _ _ => ⟨x,mem,.inl ?_⟩⟩
        rw [← same cast] at far
        have : names.len.val ≤ (UScalar.cast .Usize x.sh_name : Usize).val := far
        rwa [widened] at this
      peel h with top max
      obtain ⟨big,h⟩ | ⟨_,h⟩ := tested h
      · peel h with err' _e
        cases same h
        refine .inr ⟨_,rfl,(fun _ e => by cases e),(fun e => by cases e),fun _ _ => ⟨x,mem,odd ?_⟩⟩
        rw [← same max] at big
        have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val < x.sh_addralign.val := big
        rw [show (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 4294967295 by decide] at this
        omega
      peel h with low' low'_
      peel h with bits' bits'_
      obtain ⟨no,h⟩ | ⟨_,h⟩ := tested h
      · peel h with err' _e
        cases same h
        refine .inr ⟨_,rfl,(fun _ e => by cases e),(fun e => by cases e),fun _ _ => ⟨x,mem,.inr (.inr (.inr ?_))⟩⟩
        rw [← same bits'_,← same low'_] at no
        have no := by simpa only [bne_iff_ne,ne_eq] using no
        exact ⟨aligned.resolve_right no,no⟩
      peel h with nm' _n
      peel h with r measured
      obtain ⟨r,ns',back'⟩ := r
      obtain ⟨u,rfl,measured'⟩ := measured_next measured_ (List.getElem?_eq_some_iff.mp here).1 small measured
      peel h with c go
      cases same go
      peel h with r _r
      obtain ⟨b,scan'⟩ := r
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · cases same h
        exact .inr ⟨_,rfl,(fun _ e => by cases e),(fun e => by cases e),fun _ e => by cases e⟩
      peel h with inside in_
      obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
      · cases same h
        exact .inl ⟨_,_,_,_,rfl,(List.getElem?_eq_some_iff.mp here).1,at',measured'⟩
      · peel h with err' _e
        cases same h
        refine .inr ⟨_,rfl,(fun _ e => by cases e),(fun e => by cases e),fun _ _ => ⟨x,mem,.inr (.inr (.inl ?_))⟩⟩
        rw [in_]
        simpa using no

/-- What the walk returns: the measured names of all sections, or an error only for a refused header. -/
def Ends (lld : Bool) (d : Slice Std.U8) (l : Slice Shdr) (names : Slice Std.U8) (r : core.result.Result (Walk) anyhow.Error) : Prop :=
  (∀ scan, r = .Ok (.Object scan) → scan.names.sections = l ∧ scan.names.lengths.val.length = l.val.length) ∧ (r = .Ok .Unaligned → lld = false) ∧ ∀ err, r = .Err err → ∃ x ∈ l.val, Refused lld d names x

theorem loop_ends {nm : Str} {d : Slice Std.U8} {e l names policy it back s ns r}
    (small : names.val.length < 4294967295) (at_ : Before l 0 it) (measured_ : Measured l names 0 ns)
    (h : walk_sections_loop it back nm d e l names policy s ns = ok r) : Ends policy.lld d l names r := by
  unfold walk_sections_loop at h
  refine loop_ok (fun a => ∃ k, Before l k a.1 ∧ Measured l names k a.2.2.2) (fun a => l.val.length - a.1.iter.i)
    (Ends policy.lld d l names) ?_ ?_ _ _ ⟨0,at_,measured_⟩ h
  · rintro ⟨it,back,s,ns⟩ y ⟨k,at_,measured_⟩ run
    obtain ⟨it',_,_,_,e,lt,at',measured'⟩ | ⟨_,e,_⟩ := step_refuses small at_ measured_ run
    · cases e
      refine ⟨⟨k+1,at',measured'⟩,?_⟩
      dsimp only at at_ ⊢
      rw [at_.1,at'.1]
      dsimp only
      omega
    · cases e
  · rintro ⟨it,back,s,ns⟩ z ⟨k,at_,measured_⟩ run
    obtain ⟨_,_,_,_,e,_⟩ | ⟨_,e,bad⟩ := step_refuses small at_ measured_ run
    · cases e
    · cases e
      exact bad

omit [Calls σ] in
theorem walk_ends {storage} {nm : Str} {headers policy r}
    (small : headers.shstrtab.val.length < 4294967295)
    (h : walk_sections (σ := σ) storage nm headers policy = ok r) :
    Ends policy.lld headers.data headers.sections headers.shstrtab r := by
  unfold walk_sections at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with d blank_
  peel h with r new_
  obtain ⟨r,_⟩ := r
  obtain ⟨m,rfl,measured_⟩ := measured_new (by
    simp only [bald_input_storage.LinkStorage.slice_zeroed] at blank_
    rw [← same blank_]
    simp) new_
  peel h with cf go
  obtain ⟨cf,_⟩ := cf
  simp only [core.result.Result.Insts.CoreOpsTry.branch_mut] at go
  cases (same go)
  peel h with it first
  cases same first
  peel h with it start
  cases same start
  exact loop_ends small ⟨rfl,rfl⟩ measured_ h

end bald_input_parse
