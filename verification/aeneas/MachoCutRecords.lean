import MachoCutKinds

/-! Where Bald cuts a section of records. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open MachoInput (Orderly sectionOf pushed)
open MachoLink.Bald (stringObjects Held Proposed)
open Stub (field)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What a function adds to a list of offsets. -/
def Adds (P : Nat → Prop) (old new : alloc.vec.Vec Std.U64) : Prop := ∀ c ∈ new.val, c ∈ old.val ∨ P c.val

theorem Adds.none {P : Nat → Prop} (v) : Adds P v v := fun _ m => .inl m

theorem Adds.push {P : Nat → Prop} {u v w} (before : Adds P u v) {x} (h : alloc.vec.Vec.push v x = ok w) (good : P x.val) : Adds P u w := by
  intro c m
  rw [pushed h] at m
  rcases List.mem_append.mp m with m | m
  · exact before c m
  · obtain rfl := List.mem_singleton.mp m
    exact .inr good

theorem Adds.mono {P Q : Nat → Prop} {u v} (h : Adds P u v) (imp : ∀ c, P c → Q c) : Adds Q u v := fun c m => (h c m).imp_right (imp _)

theorem steps_ok {it it' : core.ops.range.Range Std.U64} {o} (h : core.iter.range.IteratorRange.next core.iter.range.StepU64 it = ok (o,it')) :
    (o = none ∧ it.end.val ≤ it.start.val) ∨ (o = some it.start ∧ it.start.val < it.end.val ∧ it'.end = it.end ∧ it'.start.val = it.start.val + 1) := by
  by_cases lt : it.start.val < it.end.val
  · have spec := core.iter.range.IteratorRange.next_U64_some_spec it lt
    rw [h] at spec
    simp only [WP.spec_ok] at spec
    exact .inr ⟨spec.1,lt,spec.2.2,spec.2.1⟩
  · have spec := core.iter.range.IteratorRange.next_U64_none_spec it (by omega)
    rw [h] at spec
    simp only [WP.spec_ok] at spec
    exact .inl ⟨spec.1,by omega⟩

/-- Without overflow checks a product is only known below the limit of 64 bits. -/
theorem wrapped_times {a b c : Std.U64} (h : lift (core.num.U64.wrapping_mul a b) = ok c) : c.val = a.val * b.val % 2^64 := by
  rw [← same h]
  simp only [core.num.U64.wrapping_mul,UScalar.wrapping_mul_val_eq,UScalar.size_def]
  rfl

theorem wrapped_plus {a b c : Std.U64} (h : lift (core.num.U64.wrapping_add a b) = ok c) : c.val = (a.val + b.val) % 2^64 := by
  rw [← same h]
  simp only [core.num.U64.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def]
  rfl

theorem below (a : Std.U64) : a.val < 2^64 := by have := a.hBounds; simpa using this

theorem exact_times {a b c : Std.U64} (h : a * b = ok c) : c.val = a.val * b.val % 2^64 := by
  rw [← times h]; exact (Nat.mod_eq_of_lt (below c)).symm

theorem exact_plus {a b c : Std.U64} (h : a + b = ok c) : c.val = (a.val + b.val) % 2^64 := by
  rw [← plus h]; exact (Nat.mod_eq_of_lt (below c)).symm

/-- Both overflow modes give the product modulo 2^64. -/
macro "product64 " h:ident : tactic => `(tactic| first | exact exact_times $h | exact wrapped_times $h)

macro "sum64 " h:ident : tactic => `(tactic| first | exact exact_plus $h | exact wrapped_plus $h)

theorem every_ok {width size : Std.U64} {cuts cuts'} (pos : 0 < width.val) (h : offsets.every width size cuts = ok cuts') :
    Adds (fun c => width.val ∣ c ∧ c ≤ size.val) cuts cuts' := by
  unfold offsets.every at h
  peel h with count e1
  peel h with i e2
  peel h with cuts1 e3
  have count_ : count.val * width.val < size.val + width.val := by
    have spec := core.num.U64.div_ceil.spec_bounds size width (by omega)
    rw [e1] at spec
    simp only [WP.spec_ok] at spec
    exact spec.2
  have start_ : cuts1.val = cuts.val := by
    unfold alloc.vec.Vec.reserve at e3
    cases same e3; rfl
  unfold offsets.every_loop at h
  refine loop_ok (Inv := fun x => x.1.end = count ∧ Adds (fun c => width.val ∣ c ∧ c ≤ size.val) cuts x.2) (left := fun x => x.1.end.val - x.1.start.val) (Post := Adds _ cuts) ?_ ?_ _ _ ⟨rfl,fun c m => .inl (start_ ▸ m)⟩ h
  · rintro ⟨it,cs⟩ ⟨it',cs'⟩ ⟨end_,adds⟩ run
    dsimp only at end_ adds ⊢
    unfold offsets.every_loop.body at run
    two run with o it1 step
    rcases steps_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e,s⟩
    · cases same run
    peel run with v mul
    peel run with cs1 push
    cases same run
    have value : v.val = it.start.val * width.val % 2^64 := by product64 mul
    have small : it.start.val * width.val < size.val := by
      have : (it.start.val+1) * width.val ≤ count.val * width.val := Nat.mul_le_mul_right _ (by rw [← end_]; omega)
      rw [Nat.add_mul] at this
      omega
    rw [Nat.mod_eq_of_lt (by have := below size; omega)] at value
    exact ⟨⟨e.trans end_,adds.push push ⟨value ▸ Nat.dvd_mul_left _ _,by omega⟩⟩,by rw [e,s]; omega⟩
  · rintro ⟨it,cs⟩ cs' ⟨end_,adds⟩ run
    dsimp only at end_ adds ⊢
    unfold offsets.every_loop.body at run
    two run with o it1 step
    rcases steps_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e,s⟩
    · cases same run; exact adds
    peel run with v mul
    peel run with cs1 push
    cases same run

theorem numbers_ok {width size : Std.U64} {shared : Slice Bool} {cuts cuts'} (step_ : width.val ∣ 2^64) (h : offsets.shared_numbers width size shared cuts = ok cuts') :
    Adds (fun c => width.val ∣ c ∧ c ≤ size.val) cuts cuts' := by
  unfold offsets.shared_numbers at h
  peel h with i e1
  cases same e1
  peel h with it e2
  cases same e2
  unfold offsets.shared_numbers_loop at h
  refine loop_ok (Inv := fun x => ∃ k, Before shared k x.1 ∧ Adds (fun c => width.val ∣ c ∧ c ≤ size.val) cuts x.2) (left := fun x => shared.val.length - x.1.count.val) (Post := Adds _ cuts) ?_ ?_ _ _ ⟨0,⟨rfl,rfl⟩,.none _⟩ h
  · rintro ⟨it,cs⟩ ⟨it',cs'⟩ ⟨k,at_,adds⟩ run
    dsimp only at at_ adds ⊢
    unfold offsets.shared_numbers_loop.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,x,rfl,hi,hx,next⟩
    · cases same run
    have less : shared.val.length - it1.count.val < shared.val.length - it.count.val := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [next.2,at_.2]; omega
    try dsimp only at run
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with i1 _u
      peel run with start mul
      have s1 : width.val ∣ start.val := by
        have value : start.val = i1.val * width.val % 2^64 := by product64 mul
        rw [value]; exact (Nat.dvd_mod_iff step_).mpr (Nat.dvd_mul_left _ _)
      two run with cs1 it2 first_
      have adds : it2 = it1 ∧ Adds (fun c => width.val ∣ c ∧ c ≤ size.val) cuts cs1 := by
        rcases tested first_ with ⟨_,first_⟩ | ⟨_,first_⟩
        · peel first_ with v1 more
          cases same first_
          rcases tested more with ⟨lt,more⟩ | ⟨_,more⟩
          · exact ⟨rfl,adds.push more ⟨s1,Nat.le_of_lt lt⟩⟩
          · cases same more; exact ⟨rfl,adds⟩
        · cases same first_; exact ⟨rfl,adds⟩
      obtain ⟨own,adds⟩ := adds
      rw [own] at run
      peel run with stop sum_
      have s2 : width.val ∣ stop.val := by
        have value : stop.val = (start.val + width.val) % 2^64 := by sum64 sum_
        rw [value]; exact (Nat.dvd_mod_iff step_).mpr (Nat.dvd_add s1 (Nat.dvd_refl _))
      rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
      · peel run with cs2 push
        cases same run
        exact ⟨⟨_,next,adds.push push ⟨s2,Nat.le_of_lt lt⟩⟩,less⟩
      · cases same run
        exact ⟨⟨_,next,adds⟩,less⟩
    · cases same run
      exact ⟨⟨_,next,adds⟩,less⟩
  · rintro ⟨it,cs⟩ cs' ⟨k,at_,adds⟩ run
    dsimp only at at_ adds ⊢
    unfold offsets.shared_numbers_loop.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,x,rfl,hi,hx,next⟩
    · cases same run; exact adds
    exfalso
    try dsimp only at run
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with i1 _u
      peel run with start mul
      two run with cs1 it2 first_
      peel run with stop sum_
      rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
      · peel run with cs2 push
        cases same run
      · cases same run
    · cases same run

/-! ## Strings -/

/-- After a zero of `l`, or at its end. -/
def After (l : List Std.U8) (c : Nat) : Prop := 0 < c ∧ c ≤ l.length ∧ (c < l.length → l[c-1]? = some 0#u8)

/-- Positions of zeros before the last byte. -/
def Zeros (l : List Std.U8) (at_ : List Std.Usize) : Prop := ∀ i ∈ at_, i.val + 1 < l.length ∧ l[i.val]? = some 0#u8

theorem zeros_ok {l s : Slice Std.U8} {n i : Std.Usize} {it : memchr_1.memchr.Memchr} (long : i = Slice.len l) (less : i - 1#usize = ok n ∨ (lift (Std.Usize.wrapping_sub i 1#usize) = ok n)) (some_ : 0 < l.val.length)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) l { «end» := n } = ok s)
    (h : memchr_1.memchr.memchr_iter 0#u8 s = ok it) : Zeros l.val it := by
  subst long
  have n_ : n.val = l.val.length - 1 := by
    rcases less with h | h
    · rw [minus h]; simp
    · rw [wrapped_minus h (by simp; omega)]; simp
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
  split at cut
  rotate_left
  · exact (failed cut).elim
  have part : s.val = l.val.take n.val := by cases same cut; simp [List.slice]
  unfold memchr_1.memchr.memchr_iter at h
  cases same h
  intro x m
  obtain ⟨j,mj,e⟩ := List.mem_filterMap.mp m
  have lt := List.mem_range.mp mj
  split at e
  · rename_i zero
    cases e
    rw [part,List.length_take] at lt
    have value : (⟨BitVec.ofNat _ j⟩ : Std.Usize).val = j := by
      have := l.property
      have bound : j < 2^UScalarTy.Usize.numBits := by scalar_tac
      show (BitVec.ofNat _ j).toNat = j
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bound
    rw [value]
    rw [part,List.getElem?_take_of_lt (by omega)] at zero
    exact ⟨by omega,zero⟩
  · cases e

theorem Zeros.next {l : List Std.U8} {it it' : memchr_1.memchr.Memchr} (z : Zeros l it) {o} (h : memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize.next it = ok (o,it')) :
    Zeros l it' ∧ (o = none ∨ ∃ i, o = some i ∧ i.val + 1 < l.length ∧ l[i.val]? = some 0#u8 ∧ it'.length < it.length) := by
  unfold memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize.next at h
  cases same h
  cases it with
  | nil => exact ⟨z,.inl rfl⟩
  | cons a rest => exact ⟨fun i m => z i (List.mem_cons_of_mem _ m),.inr ⟨a,rfl,(z a (by simp)).1,(z a (by simp)).2,by simp⟩⟩

theorem strings_every {l : Slice Std.U8} {cuts cuts'} (some_ : 0 < l.val.length) (h : offsets.every_string l cuts = ok cuts') : Adds (After l.val) cuts cuts' := by
  unfold offsets.every_string at h
  try dsimp only at h
  peel h with n sub
  peel h with s cut
  peel h with it made
  have z := zeros_ok rfl (by first | exact .inl sub | exact .inr sub) some_ cut made
  unfold offsets.every_string_loop at h
  refine loop_ok (Inv := fun x => Zeros l.val x.1 ∧ Adds (After l.val) cuts x.2) (left := fun x => List.length x.1) (Post := Adds _ cuts) ?_ ?_ _ _ ⟨z,.none _⟩ h
  · rintro ⟨it,cs⟩ ⟨it',cs'⟩ ⟨z,adds⟩ run
    dsimp only at z adds ⊢
    unfold offsets.every_string_loop.body at run
    two run with o it1 step
    obtain ⟨z',rfl | ⟨i,rfl,low,zero,less⟩⟩ := z.next step
    · cases same run
    peel run with i1 wide
    peel run with i2 sum_
    peel run with cs1 push
    cases same run
    have a : i1.val = i.val := by rw [← same wide]; exact widened64 i
    have b : i2.val = i.val + 1 := by
      have value : i2.val = (i1.val + (1#u64).val) % 2^64 := by sum64 sum_
      have one : (1#u64).val = 1 := rfl
      have := below i1
      have room := below (UScalar.cast .U64 (Slice.len l))
      rw [widened64,Slice.len_val] at room
      rw [value,one,a]
      exact Nat.mod_eq_of_lt (Nat.lt_trans low room)
    exact ⟨⟨z',adds.push push ⟨by omega,by omega,fun _ => by rw [b]; exact zero⟩⟩,less⟩
  · rintro ⟨it,cs⟩ cs' ⟨z,adds⟩ run
    dsimp only at z adds ⊢
    unfold offsets.every_string_loop.body at run
    two run with o it1 step
    obtain ⟨z',rfl | ⟨i,rfl,low,zero,less⟩⟩ := z.next step
    · cases same run; exact adds
    peel run with i1 wide
    peel run with i2 sum_
    peel run with cs1 push
    cases same run

theorem strings_shared {l : Slice Std.U8} {shared : Slice Bool} {cuts cuts'} (some_ : 0 < l.val.length) (h : offsets.shared_strings l shared cuts = ok cuts') : Adds (After l.val) cuts cuts' := by
  unfold offsets.shared_strings at h
  try dsimp only at h
  peel h with n sub
  peel h with s cut
  peel h with it made
  have z := zeros_ok rfl (by first | exact .inl sub | exact .inr sub) some_ cut made
  peel h with bs e1
  cases same e1
  unfold offsets.shared_strings_loop at h
  have small (x : Std.Usize) : (UScalar.cast .U64 x : Std.U64).val = x.val := widened64 x
  refine loop_ok (Inv := fun x => x.1.slice = shared ∧ Adds (After l.val) cuts x.2.1 ∧ Zeros l.val x.2.2.1 ∧ (x.2.2.2.val = 0 ∨ After l.val x.2.2.2.val)) (left := fun x => shared.val.length - x.1.i) (Post := Adds _ cuts) ?_ ?_ _ _ ⟨rfl,.none _,z,.inl rfl⟩ h
  · rintro ⟨it,cs,ends,start⟩ ⟨it',cs',ends',start'⟩ ⟨own,adds,z,from_⟩ run
    dsimp only at own adds z from_ ⊢
    unfold offsets.shared_strings_loop.body at run
    two run with o it1 step
    rcases take_ok step with ⟨rfl,_⟩ | ⟨b,rfl,hb,rfl⟩
    · cases same run
    have less : shared.val.length - (it.i+1) < shared.val.length - it.i := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      rw [own] at this; omega
    try dsimp only at run
    two run with o1 ends1 step1
    obtain ⟨z',found⟩ := z.next step1
    peel run with stop e2
    have stop_ : After l.val stop.val := by
      rcases found with rfl | ⟨i,rfl,low,zero,_⟩
      · cases same e2
        exact ⟨by simpa using some_,by simp,fun lt => by simp at lt⟩
      · have e2 : (offsets.shared_strings.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once () i) = ok stop := e2
        unfold offsets.shared_strings.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once at e2
        have value : stop.val = i.val + 1 := by sum e2 under (Slice.len l)
        exact ⟨by omega,by omega,fun _ => by rw [value]; exact zero⟩
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with cs1 first_
      have adds : Adds (After l.val) cuts cs1 := by
        rcases tested first_ with ⟨no,first_⟩ | ⟨_,first_⟩
        · peel first_ with i1 e3
          cases same e3
          refine adds.push first_ ?_
          rw [small]
          refine from_.resolve_left fun e => ?_
          have : start = 0#usize := UScalar.eq_of_val_eq e
          rw [this] at no; simp at no
        · cases same first_; exact adds
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with i2 e4
        cases same e4
        peel run with cs2 push
        cases same run
        exact ⟨⟨own,adds.push push (by rw [small]; exact stop_),z',.inr stop_⟩,less⟩
      · cases same run
        exact ⟨⟨own,adds,z',.inr stop_⟩,less⟩
    · cases same run
      exact ⟨⟨own,adds,z',.inr stop_⟩,less⟩
  · rintro ⟨it,cs,ends,start⟩ cs' ⟨own,adds,z,from_⟩ run
    dsimp only at own adds z from_ ⊢
    unfold offsets.shared_strings_loop.body at run
    two run with o it1 step
    rcases take_ok step with ⟨rfl,_⟩ | ⟨b,rfl,hb,rfl⟩
    · cases same run; exact adds
    exfalso
    try dsimp only at run
    two run with o1 ends1 step1
    peel run with stop e2
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with cs1 first_
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with i2 e4
        peel run with cs2 push
        cases same run
      · cases same run
    · cases same run

/-! ## One section -/

/-- An offset at the edge of a record of section `s`. -/
inductive Edge (s : MachoLink.Section) (c : Nat) : Prop
  | number {w} (kind : (s.flags % 256,w) ∈ [(3,4),(4,8),(0xe,16)]) (step : w ∣ c) (inside : c ≤ s.size)
  | string (kind : s.flags % 256 = 2) (low : 0 < c) (inside : c ≤ s.size) (ends : c < s.size → s.data.data[c-1]? = some 0)
  | object (kind : s.flags % 256 ∉ [2,3,4,0xe]) (which : stringObjects s) (step : 32 ∣ c) (inside : c ≤ s.size)

theorem Edge.proposed {h : Held} {k c : Nat} {s} (e : Edge s c) (at_ : h.sections[k]? = some s) : Proposed h k c := by
  cases e with
  | number kind step inside => exact .number at_ kind step inside
  | string kind low inside ends => exact .string at_ kind low inside ends
  | object kind which step inside => exact .object at_ kind which step inside

/-- The bytes of a string section are those that the Lean linker sees. -/
theorem contents_two {d : List Std.U8} {s : MachoSection} (good : Orderly d s) (two_ : s.flags.val % 256 = 2) :
    (sectionOf d s).data = bytes (field d s.offset.val s.size.val) ∧ s.offset.val + s.size.val ≤ d.length := by
  have flat : MachoLink.Read.zeroFilled s.flags.val = false := by unfold MachoLink.Read.zeroFilled; rw [two_]; rfl
  refine ⟨?_,good.inside.resolve_left (by rw [flat]; simp)⟩
  show MachoInput.contents d s = _
  unfold MachoInput.contents
  rw [good.strings two_,flat]; rfl

theorem byte_zero {l : List Std.U8} {i : Nat} (h : l[i]? = some 0#u8) : (bytes l).data[i]? = some 0 := by
  unfold bytes
  simp [h]
  rfl

theorem After.edge {d : List Std.U8} {s : MachoSection} (good : Orderly d s) (two_ : s.flags.val % 256 = 2) {c} (h : After (field d s.offset.val s.size.val) c) : Edge (sectionOf d s) c := by
  obtain ⟨same_,room⟩ := contents_two good two_
  obtain ⟨low,high,zero⟩ := h
  have long : (field d s.offset.val s.size.val).length = s.size.val := MachoInput.field_length room
  rw [long] at high zero
  exact .string two_ low high fun lt => by rw [same_]; exact byte_zero (zero lt)

theorem step_pow {t w : Nat} (h : (t,w) ∈ [(3,4),(4,8),(0xe,16)]) : 0 < w ∧ w ∣ 2^64 := by
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

theorem strings_ok {d : Slice Std.U8} {s : MachoSection} (good : Orderly d.val s) {shared cuts cuts'} (some_ : s.size.val ≠ 0) (h : offsets.strings d s shared cuts = ok cuts') :
    Adds (Edge (sectionOf d.val s)) cuts cuts' := by
  unfold offsets.strings at h
  peel h with t e1
  have t_ := type_is e1
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  rotate_left
  · cases same h; exact .none _
  have two_ : s.flags.val % 256 = 2 := by rw [← t_,yes,cstring_is]
  obtain ⟨_,room⟩ := contents_two good two_
  have long := MachoInput.field_length room
  peel h with i1 a1
  cases same a1
  peel h with i2 a2
  cases same a2
  peel h with i3 a3
  cases same a3
  peel h with i4 a4
  peel h with bs cut
  have size_ : (UScalar.cast .Usize s.size : Std.Usize).val = s.size.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := d.property; scalar_tac)
  have stop : i4.val = s.offset.val + s.size.val := by
    have : i4.val = (UScalar.cast .Usize s.offset : Std.Usize).val + (UScalar.cast .Usize s.size : Std.Usize).val := by
      first
        | exact plus a4
        | exact wrapped (m := Slice.len d) a4 (by rw [size_,widened]; simpa using room)
    rw [this,size_,widened]
  obtain ⟨_,_,bs_⟩ := MachoInput.cut_ok cut
  rw [stop,widened,show s.offset.val + s.size.val - s.offset.val = s.size.val by omega] at bs_
  have more : 0 < bs.val.length := by rw [bs_,long]; omega
  have done {c'} (h : Adds (After bs.val) cuts c') : Adds (Edge (sectionOf d.val s)) cuts c' := h.mono fun c m => (bs_ ▸ m : After _ c).edge good two_
  split at h
  · exact done (strings_every more h)
  · rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · exact done (strings_shared more h)
    · exact done (strings_every more h)

theorem Adds.numbers {d : List Std.U8} {s : MachoSection} {t : Std.U32} {w : Std.U64} (t_ : t.val = s.flags.val % 256) (o : number_size t = ok (some w)) :
    0 < w.val ∧ w.val ∣ 2^64 ∧ ∀ {u v}, Adds (fun c => w.val ∣ c ∧ c ≤ s.size.val) u v → Adds (Edge (sectionOf d s)) u v := by
  rcases number_is o with ⟨w',e,m⟩ | ⟨e,_⟩
  · cases e
    rw [t_] at m
    exact ⟨(step_pow m).1,(step_pow m).2,fun h => h.mono fun c p => .number m p.1 p.2⟩
  · cases e

/-- The part of `record_cuts` that Aeneas repeats. -/
macro "rest_ " h:ident objects:ident strings_:ident shared_:ident : tactic =>
  `(tactic| (peel $h with b1 n1
             rcases tested $h with ⟨_,$h:ident⟩ | ⟨_,$h:ident⟩
             · cases same $h; exact .none _
             peel $h with b2 n2
             rcases tested $h with ⟨yes,$h:ident⟩ | ⟨_,$h:ident⟩
             · exact $objects n2 yes $h
             rcases tested $h with ⟨_,$h:ident⟩ | ⟨z,$h:ident⟩
             · cases same $h; exact .none _
             peel $h with shared n3
             split at $h:ident
             · exact $strings_ z $h
             peel $h with b3 n4
             rcases tested $h with ⟨_,$h:ident⟩ | ⟨_,$h:ident⟩
             · peel $h with t n5
               peel $h with o n6
               split at $h:ident
               · exact $strings_ z $h
               · exact $shared_ n5 n6 $h
             · exact $strings_ z $h))

/-- **The cuts of a section of records are at the edges of its records.** -/
theorem records_ok {d : Slice Std.U8} {s : MachoSection} (good : Orderly d.val s) {narrow si cuts cuts'} (h : offsets.record_cuts d narrow si s cuts = ok cuts') :
    Adds (Edge (sectionOf d.val s)) cuts cuts' := by
  -- What follows once the section doesn't hold numbers that are all cut.
  have some_ (z : ¬s.size = 0#u64) : s.size.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
  have strings_ {shared cuts'} (z : ¬s.size = 0#u64) (h : offsets.strings d s shared cuts = ok cuts') := strings_ok good (some_ z) h
  have objects {b cuts'} (e : offsets.holds_string_objects s = ok b) (yes : b = true) (h : offsets.every 32#u64 s.size cuts = ok cuts') : Adds (Edge (sectionOf d.val s)) cuts cuts' := by
    have which := (objects_ok good e).mp yes
    exact (every_ok (by decide) h).mono fun c p => .object which.2 which.1 p.1 p.2
  have shared_ {t w v cuts'} (e1 : s.sect_type = ok t) (e2 : number_size t = ok (some w)) (h : offsets.shared_numbers w s.size v cuts = ok cuts') : Adds (Edge (sectionOf d.val s)) cuts cuts' := by
    obtain ⟨_,step_,all⟩ := Adds.numbers (d := d.val) (type_is e1) e2
    exact all (numbers_ok step_ h)
  unfold offsets.record_cuts at h
  try dsimp only at h
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with t e1
    peel h with o e2
    split at h
    rotate_left
    · peel h with b e3
      obtain ⟨pos,_,all⟩ := Adds.numbers (d := d.val) (type_is e1) e2
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
      · exact all (every_ok pos h)
      · cases same h; exact .none _
    rest_ h objects strings_ shared_
  · rest_ h objects strings_ shared_

#print axioms records_ok

end MachoCut
