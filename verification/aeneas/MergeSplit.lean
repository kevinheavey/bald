import MergeBucket

/-! How a section falls into strings or constants. The callback is a log, so
the proof sees every fragment that a scan reports. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_scan
variable {σ : Type} [Foreign σ]

/-- The code unit at i is zero. -/
def zeroAt (data : List Std.U8) (u i : Nat) : Prop := ∀ j < u, data[i+j]? = some 0#u8

/-- The bytes of one string or constant. A string ends at its first zero. -/
structure Piece (data : List Std.U8) (strings : Bool) (u s len : Nat) : Prop where
  some_ : 0 < len
  inside : s + len ≤ data.length
  start : s % u = 0
  length : len % u = 0
  shape : if strings then zeroAt data u (s + len - u) ∧ ∀ i, s ≤ i → i + u < s + len → i % u = 0 → ¬zeroAt data u i else len = u

/-- The hashes that a scan records. -/
def Hashed (hash2 : Bool) (bytes : List Std.U8) (f : FragStage) : Prop :=
  ∃ s : Slice Std.U8, s.val = bytes ∧ merge_hash s = ok f.h ∧ if hash2 then merge_hash2 s = ok f.h2 else f.h2 = 0#u64

/-- These fragments cover the section up to here. -/
structure Cut (data : List Std.U8) (strings : Bool) (u : Nat) (hash2 : Bool) (st : List FragStage) (upto : Nat) : Prop where
  total : startOf st st.length = upto
  pieces : ∀ (k : Nat) (f : FragStage), st[k]? = some f → Piece data strings u (startOf st k) f.len.val ∧
    Hashed hash2 ((data.drop (startOf st k)).take f.len.val) f

theorem start_append (st more : List FragStage) : ∀ k, k ≤ st.length → startOf (st ++ more) k = startOf st k
  | 0, _ => rfl
  | k+1, le => by
    simp only [startOf]
    rw [start_append st more k (by omega),List.getElem?_append_left (by omega)]

theorem Cut.push {data : List Std.U8} {strings hash2 : Bool} {u upto : Nat} {st : List FragStage}
    (h : Cut data strings u hash2 st upto) (f : FragStage) (piece : Piece data strings u upto f.len.val)
    (hashed : Hashed hash2 ((data.drop upto).take f.len.val) f) : Cut data strings u hash2 (st ++ [f]) (upto + f.len.val) := by
  have here : (st ++ [f])[st.length]? = some f := by simp
  refine ⟨?_,fun k g at_ => ?_⟩
  · rw [show (st ++ [f]).length = st.length + 1 by simp,start_step here,start_append st [f] _ (le_refl _),h.total]
  · by_cases lt : k < st.length
    · rw [List.getElem?_append_left lt] at at_
      rw [start_append st [f] k (by omega)]
      exact h.pieces k g at_
    · have : k = st.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        simp at this
        omega
      subst this
      rw [here] at at_
      cases at_
      rw [start_append st [f] _ (le_refl _),h.total]
      exact ⟨piece,hashed⟩

/-- A scan of strings that has looked at every unit before this one. -/
structure Looked (data : List Std.U8) (u : Nat) (hash2 : Bool) (st : List FragStage) (start upto : Nat) : Prop where
  cut : Cut data true u hash2 st start
  le : start ≤ upto
  even : start % u = 0 ∧ upto % u = 0
  open_ : ∀ i, start ≤ i → i < upto → i % u = 0 → ¬zeroAt data u i

theorem Looked.skip {data : List Std.U8} {hash2 : Bool} {u start upto : Nat} {st : List FragStage}
    (h : Looked data u hash2 st start upto) (some_ : 0 < u) (no : ¬zeroAt data u upto) : Looked data u hash2 st start (upto + u) := by
  refine ⟨h.cut,by have := h.le; omega,⟨h.even.1,by simp [h.even.2]⟩,fun i lo hi even => ?_⟩
  by_cases lt : i < upto
  · exact h.open_ i lo lt even
  · have : i = upto := by
      obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero even
      obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero h.even.2
      have : a < b + 1 := Nat.lt_of_mul_lt_mul_left (a := u) (by rw [Nat.mul_add]; omega)
      have : b ≤ a := Nat.le_of_mul_le_mul_left (c := u) (by omega) some_
      have : a = b := by omega
      rw [ha,hb,this]
    rwa [this]

theorem Looked.close {data : List Std.U8} {hash2 : Bool} {u start upto : Nat} {st : List FragStage}
    (h : Looked data u hash2 st start upto) (some_ : 0 < u) (zero : zeroAt data u upto) (f : FragStage)
    (len : f.len.val = upto + u - start) (hashed : Hashed hash2 ((data.drop start).take f.len.val) f) :
    Looked data u hash2 (st ++ [f]) (upto + u) (upto + u) := by
  have le := h.le
  have last := (List.getElem?_eq_some_iff.mp (zero (u-1) (by omega))).1
  have sum : start + f.len.val = upto + u := by omega
  have cut := h.cut.push f ⟨by omega,by omega,h.even.1,by
    rw [len,Nat.sub_mod_eq_zero_of_mod_eq (by simp [h.even.1,h.even.2])],by
    rw [ite_eq_left rfl,sum,Nat.add_sub_cancel]
    exact ⟨zero,fun i lo hi even => h.open_ i lo (by omega) even⟩⟩ hashed
  rw [sum] at cut
  exact ⟨cut,le_refl _,⟨by simp [h.even.2],by simp [h.even.2]⟩,fun i lo hi => absurd hi (by omega)⟩

/-- At the end of a section that ends with a zero, nothing is left open. -/
theorem Looked.done {data : List Std.U8} {hash2 : Bool} {u start : Nat} {st : List FragStage}
    (h : Looked data u hash2 st start data.length) (some_ : 0 < u) (big : u ≤ data.length)
    (zero : zeroAt data u (data.length - u)) : Cut data true u hash2 st data.length := by
  have : start = data.length := by
    by_contra no
    have le := h.le
    have even : (data.length - u) % u = 0 := by rw [Nat.sub_mod_eq_zero_of_mod_eq]; simp [h.even.2]
    refine h.open_ (data.length - u) ?_ (by omega) even zero
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero h.even.1
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero h.even.2
    have : a < b := Nat.lt_of_mul_lt_mul_left (a := u) (by omega)
    have : u * (a + 1) ≤ u * b := Nat.mul_le_mul_left u this
    rw [Nat.mul_add] at this
    omega
  exact this ▸ h.cut

/-! ## The callback -/

/-- The callback appends each fragment to its log. -/
def Logs {T : Type} (inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit) (log : T → List FragStage) : Prop :=
  ∀ t h h2 len, Gives (inst.call_mut t (h,h2,len)) fun r => log r.2 = log t ++ [⟨h,h2,len⟩]

theorem emit_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage}
    (logs : Logs inst log) (s : Slice Std.U8) (small : s.val.length < 2^32) (hash2 : Bool) (t : T) :
    Gives (emit_hashed inst s hash2 t) fun t' => ∃ f, log t' = log t ++ [f] ∧ f.len.val = s.val.length ∧ Hashed hash2 s.val f := by
  unfold emit_hashed
  refine Gives.step fun second two => Gives.step fun h one => ?_
  simp only [lift,bind_ok]
  refine Gives.step fun r sent => ?_
  have sent := logs t h second _ r sent
  obtain ⟨_,t'⟩ := r
  refine Gives.ret ⟨_,sent,?_,s,rfl,one,?_⟩
  · dsimp only
    rw [UScalar.cast_val_eq]
    have : (Slice.len s).val = s.val.length := by simp
    rw [this]
    exact Nat.mod_eq_of_lt small
  · cases hash2
    · simpa using two.symm
    · simpa using two

theorem range_cut {data : Slice Std.U8} {a b : Std.Usize} :
    Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data { start := a, «end» := b }) fun s =>
      a.val ≤ b.val ∧ b.val ≤ data.val.length ∧ s.val = (data.val.drop a.val).take (b.val - a.val) := by
  intro s ran
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · rename_i h
    have := (show _ = s by simpa using ran)
    subst this
    exact ⟨h.1,by simpa using h.2,by simp [List.slice,List.take_drop]⟩
  · simp at ran

/-! ## Constants -/

theorem constants_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage}
    (logs : Logs inst log) (data : Slice Std.U8) (hash2 : Bool) (u : Std.Usize) (some_ : 0 < u.val) (small : data.val.length < 2^32)
    (count : Std.Usize) (whole : data.val.length = u.val * count.val) (t : T) :
    Gives (split_loop1 inst ⟨0#usize,count⟩ data hash2 t u) fun t' =>
      ∃ st, log t' = log t ++ st ∧ Cut data.val false u.val hash2 st data.val.length := by
  unfold split_loop1
  refine Gives.loops (fun x : core.ops.range.Range Std.Usize × T => x.1.end = count ∧ x.1.start.val ≤ count.val ∧
    ∃ st, log x.2 = log t ++ st ∧ Cut data.val false u.val hash2 st (u.val * x.1.start.val)) ?_
    ⟨rfl,Nat.zero_le _,[],by simp,⟨rfl,fun k f at_ => by simp at at_⟩⟩
  rintro ⟨iter,t1⟩ ⟨ends,within,st,logged,cut⟩
  dsimp only at ends within logged cut
  dsimp only [uncurry]
  unfold split_loop1.body
  refine Gives.step fun x next => ?_
  obtain ⟨stop,go⟩ := next_range x next
  obtain ⟨o,iter1⟩ := x
  cases o with
  | none =>
    have : count.val ≤ iter.start.val := by rw [← ends]; exact stop rfl
    have : iter.start.val = count.val := by omega
    rw [this,← whole] at cut
    exact Gives.ret ⟨st,logged,cut⟩
  | some i =>
    obtain ⟨rfl,lt,fwd,ends'⟩ := go _ rfl
    dsimp only at fwd ends' ⊢
    rw [ends] at lt
    have upto : u.val * (iter.start.val + 1) ≤ data.val.length := by rw [whole]; exact Nat.mul_le_mul_left _ lt
    rw [Nat.mul_add,Nat.mul_one] at upto
    have most := data.property
    obtain ⟨pos,run,wraps,prod⟩ := Straight.timesSize iter.start u (by rw [Nat.mul_comm]; omega)
    have prod : pos.val = u.val * iter.start.val := by rw [prod,Nat.mul_comm]
    obtain ⟨e,run1,wraps1,sum⟩ := Straight.plusSize pos u (by omega)
    dsimp only [uncurry]
    simp only [run,wraps,run1,wraps1,lift,bind_ok]
    refine Gives.step fun s ranged => ?_
    obtain ⟨_,_,bytes⟩ := range_cut s ranged
    have len : s.val.length = u.val := by rw [bytes]; simp; omega
    refine Gives.step fun t2 sent => ?_
    obtain ⟨f,sent,size,hashed⟩ := emit_sound logs s (by omega) hash2 t1 t2 sent
    refine Gives.ret ⟨ends'.trans ends,by dsimp only; omega,st ++ [f],by dsimp only; rw [sent,logged,List.append_assoc],?_⟩
    dsimp only
    rw [fwd,Nat.mul_add,Nat.mul_one]
    have := cut.push f ⟨by omega,by omega,by simp,by rw [size,len]; exact Nat.mod_self _,by
      rw [ite_eq_right (by simp),size,len]⟩ (by
        rw [size,len,← prod]
        rw [bytes,show e.val - pos.val = u.val by omega] at hashed
        exact hashed)
    rwa [size,len] at this

/-! ## Byte strings -/

theorem zero_one {data : List Std.U8} {i : Nat} : zeroAt data 1 i ↔ data[i]? = some 0#u8 := by
  constructor
  · exact fun h => h 0 (by decide)
  · intro h j lt
    have : j = 0 := by omega
    subst this
    exact h

/-- The next byte with its position. -/
theorem next_byte {T : Type} {data : Slice T} {k : Nat} {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)}
    (place : it.iter = ⟨data,k⟩) (number : it.count.val = k) :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) fun r =>
      (r.1 = none → data.val.length ≤ k) ∧ ∀ p, r.1 = some p → p.1.val = k ∧ data.val[k]? = some p.2 ∧
        r.2.iter = ⟨data,k+1⟩ ∧ r.2.count.val = k+1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  rw [place]
  refine Gives.step fun x ran => ?_
  obtain ⟨keep,stop,go⟩ := next_element x ran
  obtain ⟨o,rest⟩ := x
  cases o with
  | none => exact Gives.ret ⟨fun _ => (stop rfl).1,fun p eq => (by cases eq)⟩
  | some y =>
    refine Gives.step fun c added => Gives.ret ⟨fun eq => (by cases eq),fun p eq => ?_⟩
    cases eq
    obtain ⟨at_,fwd⟩ := go y rfl
    have sum := UScalar.add_equiv it.count 1#usize
    rw [added] at sum
    have eq : c.val = it.count.val + 1 := by simpa using sum.2.1
    refine ⟨number,at_,?_,by dsimp only; rw [eq,number]⟩
    dsimp only at keep fwd ⊢
    cases rest
    simp_all

theorem short_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage}
    (logs : Logs inst log) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U8)) (first : it.iter = ⟨data,0⟩) (zero : it.count = 0#usize) (t : T) :
    Gives (split_loop0 inst it data hash2 t 0#usize) fun t' =>
      ∃ st, log t' = log t ++ st ∧ ∃ start, Looked data.val 1 hash2 st start data.val.length := by
  unfold split_loop0
  refine Gives.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U8) × T × Std.Usize => ∃ k, k ≤ data.val.length ∧
    x.1.iter = ⟨data,k⟩ ∧ x.1.count.val = k ∧ ∃ st, log x.2.1 = log t ++ st ∧ Looked data.val 1 hash2 st x.2.2.val k) ?_
    ⟨0,Nat.zero_le _,first,by rw [zero]; rfl,[],by simp,⟨rfl,fun k f at_ => by simp at at_⟩,le_refl _,⟨rfl,rfl⟩,fun i _ lt => absurd lt (Nat.not_lt_zero _)⟩
  rintro ⟨iter,t1,start⟩ ⟨k,within,place,number,st,logged,looked⟩
  dsimp only at place number logged looked
  dsimp only [uncurry]
  unfold split_loop0.body
  refine Gives.step fun x next => ?_
  obtain ⟨stop,go⟩ := next_byte place number x next
  obtain ⟨o,iter1⟩ := x
  cases o with
  | none =>
    obtain rfl : k = data.val.length := le_antisymm within (stop rfl)
    exact Gives.ret ⟨st,logged,_,looked⟩
  | some p =>
    obtain ⟨pos,b⟩ := p
    obtain ⟨pos_,here,place',number'⟩ := go _ rfl
    dsimp only at pos_ here place' number' ⊢
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have zero : zeroAt data.val 1 k ↔ b = 0#u8 := by rw [zero_one,here]; simp
    dsimp only [uncurry]
    split
    · rename_i is
      have most := data.property
      obtain ⟨e,run,wraps,sum⟩ := Straight.plusSize pos 1#usize (by scalar_tac)
      have sum : e.val = k + 1 := by rw [sum,pos_]; rfl
      simp only [run,wraps,lift,bind_ok]
      refine Gives.step fun s ranged => ?_
      obtain ⟨le,_,bytes⟩ := range_cut s ranged
      have back := looked.le
      have len : s.val.length = k + 1 - start.val := by rw [bytes]; simp; omega
      refine Gives.step fun t2 sent => ?_
      obtain ⟨f,sent,size,hashed⟩ := emit_sound logs s (by omega) hash2 t1 t2 sent
      refine Gives.ret ⟨k+1,lt,place',number',st ++ [f],by dsimp only; rw [sent,logged,List.append_assoc],?_⟩
      dsimp only
      rw [sum]
      refine looked.close (by decide) (zero.mpr is) f (by rw [size,len]) ?_
      rw [size,len]
      rw [bytes,sum] at hashed
      exact hashed
    · rename_i no
      exact Gives.ret ⟨k+1,lt,place',number',st,logged,looked.skip (by decide) (fun h => no (zero.mp h))⟩

theorem suffix_cut {data : Slice Std.U8} {a : Std.Usize} :
    Gives (bald_binary_read.nul_strings.NulStrings.suffix data a) fun s => a.val < data.val.length ∧ s.val = data.val.drop a.val := by
  unfold bald_binary_read.nul_strings.NulStrings.suffix
  refine Gives.step fun _ inside => Gives.step fun s ran => Gives.ret ?_
  have inside : a.val < data.val.length := by
    unfold massert at inside
    split at inside
    · rename_i lt; simpa using lt
    · simp at inside
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at ran
  split at ran <;> simp at ran
  subst ran
  exact ⟨inside,by simp⟩

/-- The first string of some bytes. -/
theorem first_sound {s : Slice Std.U8} {hash2 : Bool} :
    Gives (first_string s hash2) fun r => ∃ n, r.1.val = n + 1 ∧ s.val[n]? = some 0#u8 ∧ (∀ j < n, s.val[j]? ≠ some 0#u8) ∧
      Hashed hash2 (s.val.take (n+1)) ⟨r.2.1,r.2.2,UScalar.cast .U32 r.1⟩ := by
  have both : first_string s hash2 = scan_merge_string_hash hash2 s := by
    unfold first_string; cases hash2 <;> simp
  rw [both]
  unfold scan_merge_string_hash
  dsimp only
  split
  swap
  · intro r ran; simp at ran
  rename_i lt
  refine Gives.step fun a one => Gives.step fun b two => Gives.ret ?_
  have found := List.findIdx_getElem (w := lt)
  have small : ∀ x : Std.U8, x.val = 0 → x = 0#u8 := fun x h => (UScalar.eq_equiv _ _).mpr h
  refine ⟨s.val.findIdx (·.val = 0),rfl,?_,fun j less at_ => ?_,_,by simp,one,?_⟩
  · rw [List.getElem?_eq_getElem lt]
    exact congrArg some (small _ (by simpa using found))
  · have := List.not_of_lt_findIdx less
    obtain ⟨jl,eq⟩ := List.getElem?_eq_some_iff.mp at_
    rw [eq] at this
    simp at this
  · cases hash2
    · simpa using two.symm
    · simpa using two

theorem strings_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage}
    (logs : Logs inst log) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32) (stop : Std.Usize)
    (all : stop.val = data.val.length) (t : T) :
    Gives (scan_strings inst data ⟨0#usize,stop⟩ hash2 t) fun t' =>
      ∃ st, log t' = log t ++ st ∧ Cut data.val true 1 hash2 st data.val.length := by
  unfold scan_strings scan_strings_loop
  dsimp only
  refine Gives.loops (fun x : T × Std.Usize => x.2.val ≤ data.val.length ∧ ∃ st, log x.1 = log t ++ st ∧ Cut data.val true 1 hash2 st x.2.val) ?_
    ⟨Nat.zero_le _,[],by simp,⟨rfl,fun k f at_ => by simp at at_⟩⟩
  rintro ⟨t1,start⟩ ⟨within,st,logged,cut⟩
  dsimp only at within logged cut
  dsimp only [uncurry]
  unfold scan_strings_loop.body
  split
  swap
  · rename_i no
    have : start.val = data.val.length := by
      have : ¬start.val < stop.val := by simpa [UScalar.lt_equiv] using no
      omega
    rw [this] at cut
    exact Gives.ret ⟨st,logged,cut⟩
  refine Gives.step fun s from_ => ?_
  obtain ⟨inside,bytes⟩ := suffix_cut s from_
  refine Gives.step fun r first => ?_
  obtain ⟨n,len,zero,open_,hashed⟩ := first_sound r first
  obtain ⟨l,h,h2⟩ := r
  dsimp only at len hashed ⊢
  simp only [lift,bind_ok]
  refine Gives.step fun r sent => ?_
  have sent := logs t1 h h2 _ r sent
  obtain ⟨_,t2⟩ := r
  dsimp only at sent ⊢
  rw [bytes,List.getElem?_drop] at zero
  have lt := (List.getElem?_eq_some_iff.mp zero).1
  have most := data.property
  obtain ⟨e,run,wraps,sum⟩ := Straight.plusSize start l (by omega)
  simp only [run,wraps,bind_ok]
  have cast : (UScalar.cast .U32 l).val = n + 1 := by
    rw [UScalar.cast_val_eq,len]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) small)
  refine Gives.ret ⟨by dsimp only; omega,st ++ [_],by dsimp only; rw [sent,logged,List.append_assoc],?_⟩
  dsimp only
  have := cut.push ⟨h,h2,UScalar.cast .U32 l⟩ ⟨by dsimp only; omega,by dsimp only; omega,Nat.mod_one _,Nat.mod_one _,by
    rw [ite_eq_left rfl]
    dsimp only
    rw [cast]
    refine ⟨zero_one.mpr zero,fun i lo hi _ no => ?_⟩
    have := open_ (i - start.val) (by omega)
    rw [bytes,List.getElem?_drop,show start.val + (i - start.val) = i by omega] at this
    exact this (zero_one.mp no)⟩ (by dsimp only; rw [cast,← bytes]; exact hashed)
  rwa [cast,← len,← sum] at this

#print axioms constants_sound
#print axioms short_sound
#print axioms strings_sound
end bald_layout_bin_merge_dedup
