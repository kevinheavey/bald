import StatementOrder
import LayoutBuiltinOrder
import ParLaws
import ScriptNames
import Straight

/-! The keys by which Bald sorts the output sections of a link without a linker script, for x86-64. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order
open bald_layout_merge_types (OutputSection OutputSectionId)
namespace SectionKeys
variable {σ : Type} [Foreign σ]
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sorting by a key -/

abbrev Key := Std.U32 × Bool × Std.U8

def num (k : Key) : Nat := (k.1.val * 2 + k.2.1.toNat) * 256 + k.2.2.val

def wide (k : Std.U32 × Bool × Key) : Nat := (k.1.val * 2 + k.2.1.toNat) * 2^41 + num k.2.2

theorem num_low (k : Key) : num k < 2^41 := by
  have a : k.1.val < 2^32 := by scalar_tac
  have b : k.2.2.val < 256 := by scalar_tac
  have c : k.2.1.toNat ≤ 1 := by cases k.2.1 <;> decide
  unfold num; omega

private theorem bool_cmp (a b : Bool) : Bool.Insts.CoreCmpOrd.cmp a b = ok (compare a.toNat b.toNat) := by
  cases a <;> cases b <;> rfl

private theorem lex (a b c d m : Nat) (hc : c < m) (hd : d < m) :
    compare (a * m + c) (b * m + d) = (compare a b).then (compare c d) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by nlinarith [Nat.mul_le_mul_right m h])]; rfl
  · subst h; rw [Nat.compare_eq_eq.mpr rfl]
    rcases Nat.lt_trichotomy c d with h | h | h
    · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]; rfl
    · subst h; simp
    · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by nlinarith [Nat.mul_le_mul_right m h])]; rfl

private theorem triple {V U T : Type} (first : core.cmp.Ord V) (second : core.cmp.Ord U) (third : core.cmp.Ord T) (x y : V × U × T)
    {a b c : Ordering} (one : first.cmp x.1 y.1 = ok a) (two : second.cmp x.2.1 y.2.1 = ok b) (three : third.cmp x.2.2 y.2.2 = ok c) :
    (TupleVUT.Insts.CoreCmpOrd first second third).cmp x y = ok ((a.then b).then c) := by
  show core.tuple.OrdTriple.cmp first second third x y = _
  unfold core.tuple.OrdTriple.cmp core.tuple.OrdPair.cmp
  simp only [one,bind_ok]
  cases a <;> cases b <;> simp [two,three,Ordering.then]

theorem num_cmp (x y : Key) : (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8).cmp x y =
    ok (compare (num x) (num y)) := by
  rw [triple _ _ _ x y (a := compare x.1.val y.1.val) rfl (bool_cmp _ _) (c := compare x.2.2.val y.2.2.val) rfl]
  unfold num
  rw [lex _ _ _ _ 256 (by scalar_tac) (by scalar_tac),lex _ _ _ _ 2 (by cases x.2.1 <;> decide) (by cases y.2.1 <;> decide)]

theorem wide_cmp (x y : Std.U32 × Bool × Key) :
    (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd
      (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdU32 Bool.Insts.CoreCmpOrd core.cmp.OrdU8)).cmp x y = ok (compare (wide x) (wide y)) := by
  rw [triple _ _ _ x y (a := compare x.1.val y.1.val) rfl (bool_cmp _ _) (num_cmp _ _)]
  unfold wide
  rw [lex _ _ _ _ (2^41) (num_low _) (num_low _),lex _ _ _ _ 2 (by cases x.2.1 <;> decide) (by cases y.2.1 <;> decide)]

/-- Sorting by a key whose order is that of a number. -/
theorem keyed {T K F : Type} (inst : core.ops.function.FnMut F T K) (ord : core.cmp.Ord K) (f : F) (s : Slice T) (key : T → K) (m : K → Nat)
    (run : ∀ a ∈ s.val, inst.call_mut f a = ok (key a,f)) (law : ∀ x y, ord.cmp x y = ok (compare (m x) (m y))) :
    ∃ out, alloc.slice.Slice.sort_by_key inst ord s f = ok out ∧
      out.val = s.val.mergeSort fun a b => decide (m (key a) ≤ m (key b)) := by
  obtain ⟨out,go,is⟩ := ParLaws.stable_ok (s := s) (ParLaws.order_nat (fun a => m (key a))
    (cmp := fun a b => do let (x,_) ← inst.call_mut f a; let (y,_) ← inst.call_mut f b; ord.cmp x y)
    fun a ha b hb => by simp only [run a ha,run b hb,bind_ok,uncurry,law])
  refine ⟨out,go,is.trans ?_⟩
  congr 1
  funext a b
  rw [← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

/-- The unchecked build multiplies with wrapping. -/
theorem wraps {x y v : Std.U32} (is : v.val = x.val * y.val) : Std.U32.wrapping_mul x y = v := by
  apply UScalar.eq_of_val_eq
  rw [Std.U32.wrapping_mul_val_eq,is]
  exact Nat.mod_eq_of_lt (by rw [← is]; scalar_tac)

/-! # Flags -/

theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; rw [Straight.shl _ _ (by decide)]; rfl

theorem write_flag : bald_elf_types.SHF_WRITE = ok 1#u64 := by
  unfold bald_elf_types.SHF_WRITE; rw [Straight.shl _ _ (by decide)]; rfl

theorem exec_flag : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
  unfold bald_elf_types.SHF_EXECINSTR; rw [Straight.shl _ _ (by decide)]; rfl

theorem tls_flag : bald_elf_types.SHF_TLS = ok 1024#u64 := by
  unfold bald_elf_types.SHF_TLS; rw [Straight.shl _ _ (by decide)]; rfl

/-- The section has memory. -/
def memory (s : OutputSection) : Prop := s.flags &&& 2#u64 ≠ 0#u64

/-- `.bss` and its like: memory without bytes in the file. -/
def zeros (s : OutputSection) : Prop := memory s ∧ s.sh_type = 8#u32 ∧ s.flags &&& 1024#u64 = 0#u64

/-- `.tbss` and its like, which have no memory of their own in the image. -/
def threads (s : OutputSection) : Prop := memory s ∧ s.sh_type = 8#u32 ∧ s.flags &&& 1024#u64 ≠ 0#u64

/-- What `RankBands.bands` says of a rank. The options that move large data give 45 or 46. -/
structure Ranked (s : OutputSection) : Prop where
  last : ¬ memory s → s.rank = 100#u16
  low : memory s → s.rank.val ≤ 46
  zeros : zeros s → 34 ≤ s.rank.val
  threads : threads s → s.rank = 30#u16

/-- Zero-filled data is writable, and nothing is both writable and code. -/
structure Sound (s : OutputSection) : Prop where
  writable : memory s → s.sh_type = 8#u32 → s.flags &&& 1#u64 ≠ 0#u64
  split : memory s → s.flags &&& 1#u64 ≠ 0#u64 → s.flags &&& 4#u64 = 0#u64

/-- Where the first part of a key puts a section. -/
structure Major (s : OutputSection) (v : Nat) : Prop where
  last : ¬ memory s → v = 400
  low : memory s → v ≤ 184
  zeros : zeros s → 136 ≤ v
  threads : threads s → v ≤ 120

/-! # The keys -/

private theorem compared {β : Type} (key : Slice Std.U8) {n : Std.Usize} (x : Array Std.U8 n) (m : Std.Usize)
    (f : Std.I32 → Result β) (a : Slice.len key = m) (b : n.val = m.val) (rest : ∀ i, ∃ b, f i = ok b) :
    ∃ b, (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch key s m; f i) = ok b := by
  have a' : key.length = m.val := by rw [← a]; simp
  obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key (Array.to_slice x) m
    (by omega) (by simp [b]))
  rw [lift,bind_ok,run,bind_ok]
  exact rest i

private theorem either {β : Type} {c : Prop} [Decidable c] {x y : Result β} (yes : c → ∃ b, x = ok b) (no : ¬c → ∃ b, y = ok b) :
    ∃ b, (if c then x else y) = ok b := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem abi_total (lld : Bool) (s : OutputSection) : ∃ t, abi_tie_rank lld s = ok t := by
  unfold abi_tie_rank
  simp only [tls_flag,alloc.boxed.AsRefBox.as_ref,bind_ok]
  rw [lift,bind_ok]
  repeat' first
    | exact ⟨_,rfl⟩
    | refine either (fun _ => ?_) (fun _ => ?_)
    | refine compared _ _ _ _ (by assumption) rfl (fun i => ?_)
    | split
    | (unfold bald_output_section_bits.HostedInputs.any; simp only [lift,bind_ok])

private def Unwinds (r : Result (Option (Std.U32 × Std.U8))) : Prop := ∃ o, r = ok o ∧ ∀ r t, o = some (r,t) → r = 29#u32

private theorem none_unwinds : Unwinds (ok none) := ⟨_,rfl,fun _ _ h => by cases h⟩

private theorem some_unwinds (t : Std.U8) : Unwinds (ok (some (UNWIND,t))) :=
  ⟨_,rfl,fun _ _ h => by simp only [Option.some.injEq,Prod.mk.injEq] at h; rw [← h.1]; simp only [global_simps]⟩

/-- The read-only unwind tables have one rank. -/
theorem unwind_exact (n : Slice Std.U8) (lld : Bool) :
    ∃ o, unwind_place lld n = ok o ∧ ∀ r t, o = some (r,t) → r = 29#u32 := by
  have test : ∀ {k : Std.Usize} (x : Array Std.U8 k) (f : Bool → Result (Option (Std.U32 × Std.U8))) (_ : ∀ b, Unwinds (f b)),
      Unwinds (do let s ← lift (Array.to_slice x)
                  let b ← unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call lld n s; f b) := by
    intro k x f rest
    unfold unwind_place.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8Bool.call
    simp only [lift,bind_ok,core.slice.Slice.starts_with_u8]
    exact rest _
  have match_ : ∀ {k : Std.Usize} (x : Array Std.U8 k) (m : Std.Usize) (f : Std.I32 → Result (Option (Std.U32 × Std.U8)))
      (_ : Slice.len n = m) (_ : k.val = m.val) (_ : ∀ i, Unwinds (f i)),
      Unwinds (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch n s m; f i) := by
    intro k x m f a b rest
    have a' : n.length = m.val := by rw [← a]; simp
    obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec n (Array.to_slice x) m (by omega) (by simp [b]))
    rw [lift,bind_ok,run,bind_ok]
    exact rest i
  have either : ∀ {c : Prop} [Decidable c] {x y : Result (Option (Std.U32 × Std.U8))} (_ : c → Unwinds x) (_ : ¬c → Unwinds y),
      Unwinds (if c then x else y) := by
    intro c _ x y yes no; split
    · exact yes ‹_›
    · exact no ‹_›
  change Unwinds _
  unfold unwind_place
  repeat' first
    | exact none_unwinds
    | exact some_unwinds _
    | refine either (fun _ => ?_) (fun _ => ?_)
    | refine match_ _ _ _ (by assumption) rfl (fun i => ?_)
    | refine test _ _ (fun i => ?_)
    | split

/-- GNU ld puts `.plt.got` and `.plt.sec` beside `.plt`, whatever their flags are. -/
theorem plt_exact (n : Slice Std.U8) : ∃ o, bald_layout_default_names.plt_parts n = ok o ∧ ∀ v, o = some v → 84 ≤ v.val ∧ v.val ≤ 86 := by
  have calc_ : ∀ k : Std.U32, k.val ≤ 2 → ∃ o, (do let i ← 21#u32 * 4#u32; let j ← i + k; ok (some j)) = ok o ∧ ∀ v, o = some v → 84 ≤ v.val ∧ v.val ≤ 86 := by
    intro k low
    obtain ⟨i,a,av⟩ := Straight.result (U32.mul_spec (x := 21#u32) (y := 4#u32) (by scalar_tac))
    obtain ⟨j,b,bv⟩ := Straight.result (U32.add_spec (x := i) (y := k) (by scalar_tac))
    exact ⟨some j,by simp [a,b],fun v h => by cases h; rw [bv,av]; simp; omega⟩
  have wrapped : ∀ k : Std.U32, k.val ≤ 2 → ∃ o, (do let i ← lift (Std.U32.wrapping_mul 21#u32 4#u32); let j ← lift (Std.U32.wrapping_add i k); ok (some j)) = ok o ∧
      ∀ v, o = some v → 84 ≤ v.val ∧ v.val ≤ 86 := by
    intro k low
    refine ⟨some (Std.U32.wrapping_add (Std.U32.wrapping_mul 21#u32 4#u32) k),by simp only [lift,bind_ok],fun v h => ?_⟩
    cases h
    rw [Std.U32.wrapping_add_val_eq,Std.U32.wrapping_mul_val_eq]
    have size : UScalar.size .U32 = 4294967296 := by simp [UScalar.size,U32.size,U32.numBits]
    have a : (21#u32 : Std.U32).val = 21 := rfl
    have b : (4#u32 : Std.U32).val = 4 := rfl
    rw [size,a,b]; omega
  have none_ : ∃ o, (ok none : Result (Option Std.U32)) = ok o ∧ ∀ v, o = some v → 84 ≤ v.val ∧ v.val ≤ 86 := ⟨_,rfl,fun _ h => by cases h⟩
  have test : ∀ {k : Std.Usize} (x : Array Std.U8 k) (f : Std.I32 → Result (Option Std.U32)) (_ : Slice.len n = 8#usize) (_ : k.val = 8)
      (_ : ∀ i, ∃ o, f i = ok o ∧ ∀ v, o = some v → 84 ≤ v.val ∧ v.val ≤ 86),
      ∃ o, (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch n s 8#usize; f i) = ok o ∧
        ∀ v, o = some v → 84 ≤ v.val ∧ v.val ≤ 86 := by
    intro k x f a b rest
    have a' : n.length = 8 := by have := congrArg UScalar.val a; simpa using this
    obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec n (Array.to_slice x) 8#usize (by simp [a']) (by simp [b]))
    rw [lift,bind_ok,run,bind_ok]
    exact rest i
  unfold bald_layout_default_names.plt_parts
  split
  · rename_i len
    refine test _ _ len rfl fun i => ?_
    split
    · first | exact calc_ 1#u32 (by decide) | exact wrapped 1#u32 (by decide)
    · refine test _ _ len rfl fun i => ?_
      split
      · first | exact calc_ 2#u32 (by decide) | exact wrapped 2#u32 (by decide)
      · exact none_
  · exact none_

theorem small_lld (n : Slice Std.U8) (r : Std.U32) (low : r.val ≤ 100) :
    ∃ v, bald_layout_default_names.small_rank n 62#u16 true r = ok v ∧ v.val = r.val * 4 := by
  obtain ⟨v,run,is⟩ := Straight.result (U32.mul_spec (x := r) (y := 4#u32) (by scalar_tac))
  refine ⟨v,?_,by simpa using is⟩
  unfold bald_layout_default_names.small_rank
  split
  · rename_i h; exact absurd h (by decide)
  · simp [run,wraps is]

private theorem writes (f : Std.U64) : f &&& 3#u64 = 3#u64 → f &&& 2#u64 ≠ 0#u64 := by
  intro h e
  have : (f &&& 3#u64) &&& 2#u64 = f &&& 2#u64 := by rw [UScalar.eq_equiv_bv_eq]; show (f.bv &&& 3#64) &&& 2#64 = f.bv &&& 2#64; rw [BitVec.and_assoc]; rfl
  rw [h,e] at this; exact absurd this (by decide)

/-- The rank that LLD's order gives a section. -/
theorem lld_rank_exact (s : OutputSection) (r : Ranked s) : ∃ v, lld_rank s = ok v ∧ (¬ memory s → v.val = 100) ∧
    (memory s → v.val ≤ 46) ∧ (s.sh_type = 8#u32 → v.val = s.rank.val) := by
  have own : ∃ v, (ok (core.convert.num.FromU32U16.from s.rank) : Result Std.U32) = ok v ∧ (¬ memory s → v.val = 100) ∧
      (memory s → v.val ≤ 46) ∧ (s.sh_type = 8#u32 → v.val = s.rank.val) :=
    have same : (core.convert.num.FromU32U16.from s.rank).val = s.rank.val := by simp
    ⟨_,rfl,fun h => by rw [same,r.last h]; rfl,fun h => by rw [same]; exact r.low h,fun _ => same⟩
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  unfold lld_rank
  simp only [alloc_flag,write_flag,lift,bind_ok,mask]
  have memory_ : s.flags &&& 3#u64 = 3#u64 → memory s := writes s.flags
  split
  · rename_i h; split
    · exact ⟨_,rfl,fun n => absurd (memory_ ‹_›) n,fun _ => by decide,fun e => absurd (h.symm.trans e) (by decide)⟩
    · exact own
  · rename_i h; split
    · exact ⟨_,rfl,fun n => absurd (memory_ ‹_›) n,fun _ => by decide,fun e => absurd (h.symm.trans e) (by decide)⟩
    · exact own
  · rename_i h; split
    · exact ⟨_,rfl,fun n => absurd (memory_ ‹_›) n,fun _ => by decide,fun e => absurd (h.symm.trans e) (by decide)⟩
    · exact own
  · exact own

private theorem read_only (f : Std.U64) (h : f &&& 3#u64 = 2#u64) : f &&& 2#u64 ≠ 0#u64 ∧ f &&& 1#u64 = 0#u64 := by
  have low : ∀ m : Std.U64, 3#u64 &&& m = m → f &&& m = 2#u64 &&& m := fun m e => by
    rw [← h]; rw [UScalar.eq_equiv_bv_eq] at e ⊢
    show f.bv &&& m.bv = (f.bv &&& 3#64) &&& m.bv
    rw [BitVec.and_assoc]; exact congrArg (f.bv &&& ·) e.symm
  exact ⟨by rw [low 2#u64 (by decide)]; decide,by rw [low 1#u64 (by decide)]; decide⟩

private theorem unwind_major (s : OutputSection) (ok_ : Sound s) (ro : s.flags &&& 3#u64 = 2#u64) : Major s ((29#u32 : Std.U32).val*4) := by
  obtain ⟨mem,calm⟩ := read_only _ ro
  exact ⟨fun h => absurd mem h,fun _ => by decide,fun h => absurd calm (ok_.writable mem h.2.1),fun h => absurd calm (ok_.writable mem h.2.1)⟩

/-- What `key_for` does with the key of the rank. AArch64 has a number of its own, `slot`, for the slots of ifuncs. -/
private abbrev after (slot : Std.U8) (lld : Bool) (s : OutputSection) (first : Result Key) : Result Key := do
  let (rank, nobits, tie) ← first
  let tie1 ←
    if 62#u16 = bald_elf_types.EM_AARCH64
    then
      if rank = 34#u32
      then
        do
        let b ← ifunc_slots s.name
        if b then ok slot else ok tie
      else ok tie
    else ok tie
  let i ← bald_layout_default_names.small_rank s.name 62#u16 lld rank
  ok (i, nobits, tie1)

private theorem finish {slot : Std.U8} (lld : Bool) (s : OutputSection) (v w : Std.U32) (t : Std.U8)
    (run : bald_layout_default_names.small_rank s.name 62#u16 lld v = ok w) (m : Major s w.val) (first : Result Key)
    (is : first = ok (v,decide (s.sh_type = bald_elf_types.SHT_NOBITS),t)) : ∃ k, after slot lld s first = ok k ∧ Major s k.1.val := by
  refine ⟨(w,decide (s.sh_type = bald_elf_types.SHT_NOBITS),t),?_,m⟩
  rw [is]
  have other : ¬ (62#u16 = bald_elf_types.EM_AARCH64) := by simp only [global_simps]; decide
  simp only [bind_ok,uncurry,ite_eq_right other,run]

theorem lld_key (s : OutputSection) (r : Ranked s) (ok_ : Sound s) :
    ∃ k, key_for true s 62#u16 = ok k ∧ Major s k.1.val := by
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  have finish : ∀ {slot : Std.U8} (v : Std.U32) (t : Std.U8) (low : v.val ≤ 100) (m : Major s (v.val*4)) (first : Result Key)
      (is : first = ok (v,decide (s.sh_type = bald_elf_types.SHT_NOBITS),t)), _ := fun {slot} v t low m first is =>
    have ⟨w,run,wv⟩ := small_lld s.name v low
    finish (slot := slot) true s v w t run (wv ▸ m) first is
  obtain ⟨v,run,last,low,same⟩ := lld_rank_exact s r
  have top : v.val ≤ 100 := by by_cases m : memory s; exact (low m).trans (by decide); exact (last m).le
  have major : Major s (v.val*4) := by
    refine ⟨fun h => by rw [last h],fun h => by have := low h; omega,fun h => ?_,fun h => ?_⟩
    · have := r.zeros h; rw [same h.2.1]; omega
    · rw [same h.2.1,r.threads h]; decide
  obtain ⟨t,tie⟩ := abi_total true s
  unfold key_for key
  simp only [alloc_flag,write_flag,lift,bind_ok,mask,run,tie,↓reduceIte]
  split
  · rename_i ro
    obtain ⟨o,seek,is⟩ := unwind_exact s.name true
    rw [seek]
    cases o with
    | none => exact finish v t top major _ (by simp)
    | some p =>
      obtain ⟨r',t'⟩ := p
      cases is r' t' rfl
      exact finish 29#u32 t' (by decide) (unwind_major s ok_ ro) _ (by simp)
  · exact finish v t top major _ rfl

/-- The table of the names in GNU ld's script is a constant. Which names it has does not matter here. -/
structure Total (σ : Type) [Foreign σ] : Prop where
  table : ∃ script, bald_gnu_default_order.STATEMENTS (σ := σ) = ok script

theorem gnu_tie_total (total : Total σ) (s : OutputSection) (r : Std.U32) : ∃ t, gnu_tie s r = ok t := by
  unfold gnu_tie
  simp only [alloc_flag,alloc.boxed.AsRefBox.as_ref,bind_ok]
  rw [lift,bind_ok]
  split
  · obtain ⟨script,table⟩ := total.table
    exact (StatementOrder.tie_exact table _).imp fun _ h => h.1
  split
  · exact abi_total false s
  repeat' first
    | exact ⟨_,rfl⟩
    | refine either (fun _ => ?_) (fun _ => ?_)
    | refine compared _ _ _ _ (by assumption) rfl (fun i => ?_)
    | split

/-- No section without memory and no zero-filled one is called `.plt.got` or `.plt.sec`. GNU ld puts those beside `.plt`. -/
def Usual (s : OutputSection) : Prop := ¬ memory s ∨ zeros s → bald_layout_default_names.plt_parts s.name = ok none

theorem small_gnu (n : Slice Std.U8) (r : Std.U32) (low : r.val ≤ 100) :
    ∃ v, bald_layout_default_names.small_rank n 62#u16 false r = ok v ∧
      (v.val = r.val * 4 ∨ (r.val = 34 ∧ v.val = 148) ∨ (84 ≤ v.val ∧ v.val ≤ 86 ∧ bald_layout_default_names.plt_parts n ≠ ok none)) := by
  obtain ⟨v,run,is⟩ := Straight.result (U32.mul_spec (x := r) (y := 4#u32) (by scalar_tac))
  obtain ⟨w,run',is'⟩ := Straight.result (U32.mul_spec (x := 37#u32) (y := 4#u32) (by scalar_tac))
  obtain ⟨o,plt,small⟩ := plt_exact n
  have table : ∃ b, bald_layout_default_names.foreign_table n 62#u16 = ok b := by
    unfold bald_layout_default_names.foreign_table
    repeat' first
      | exact ⟨_,rfl⟩
      | refine either (fun _ => ?_) (fun _ => ?_)
      | refine compared _ _ _ _ (by assumption) rfl (fun i => ?_)
      | split
  obtain ⟨b,table⟩ := table
  have own : bald_layout_default_names.small_rank n 62#u16 false r = (match o with
      | none => if r = 34#u32 then if b then ok w else ok v else ok v
      | some x => ok x) := by
    unfold bald_layout_default_names.small_rank
    simp only [Bool.false_eq_true,↓reduceIte,table,run,run',wraps is,wraps is',lift,bind_ok]
    split
    · rename_i h; exact absurd h (by decide)
    split
    · rename_i h; exact absurd h (by decide)
    · simp only [plt,bind_ok]
      cases o <;> rfl
    · rename_i h; exact absurd h (by decide)
    · rename_i h _; exact absurd rfl h
  rw [own]
  cases o with
  | none =>
    by_cases e : r = 34#u32
    · cases b
      · exact ⟨v,by simp [e],Or.inl (by simpa using is)⟩
      · exact ⟨w,by simp [e],Or.inr (Or.inl ⟨by rw [e]; rfl,by simpa using is'⟩)⟩
    · exact ⟨v,by simp [e],Or.inl (by simpa using is)⟩
  | some x => exact ⟨x,rfl,Or.inr (Or.inr ⟨(small x rfl).1,(small x rfl).2,by rw [plt]; simp⟩)⟩

theorem gnu_key (total : Total σ) (s : OutputSection) (r : Ranked s) (ok_ : Sound s) (usual : Usual s) :
    ∃ k, key_for false s 62#u16 = ok k ∧ Major s k.1.val := by
  have mask : (2#u64 ||| 1#u64 : Std.U64) = 3#u64 := by decide
  have mask' : (2#u64 ||| 1024#u64 : Std.U64) = 1026#u64 := by decide
  have moved : ∀ v : Std.U32, v.val ≤ 100 → Major s (v.val*4) →
      ∃ w, bald_layout_default_names.small_rank s.name 62#u16 false v = ok w ∧ Major s w.val := fun v low m => by
    obtain ⟨w,run,cases_⟩ := small_gnu s.name v low
    refine ⟨w,run,?_⟩
    rcases cases_ with h | ⟨h,k⟩ | ⟨-,h,k⟩
    · rw [h]; exact m
    · rw [h] at m; rw [k]
      exact ⟨fun n => absurd (m.last n) (by decide),fun _ => by decide,fun _ => by decide,fun n => absurd (m.threads n) (by decide)⟩
    · have no : ¬(¬ memory s ∨ zeros s) := fun u => k (usual u)
      exact ⟨fun n => absurd (Or.inl n) no,fun _ => by omega,fun n => absurd (Or.inr n) no,fun _ => by omega⟩
  have finish : ∀ {slot : Std.U8} (v : Std.U32) (t : Std.U8) (low : v.val ≤ 100) (m : Major s (v.val*4)) (first : Result Key)
      (is : first = ok (v,decide (s.sh_type = bald_elf_types.SHT_NOBITS),t)), _ := fun {slot} v t low m first is =>
    have ⟨w,run,m'⟩ := moved v low m
    finish (slot := slot) false s v w t run m' first is
  have cast_ : (core.convert.num.FromU32U16.from s.rank).val = s.rank.val := by simp
  have top : s.rank.val ≤ 100 := by
    by_cases m : memory s
    · exact (r.low m).trans (by decide)
    · rw [r.last m]; decide
  have major : Major s ((core.convert.num.FromU32U16.from s.rank).val*4) := by
    rw [cast_]
    refine ⟨fun h => by rw [r.last h]; rfl,fun h => by have := r.low h; omega,fun h => ?_,fun h => ?_⟩
    · have := r.zeros h; omega
    · rw [r.threads h]; decide
  obtain ⟨t,tie⟩ := gnu_tie_total total s (core.convert.num.FromU32U16.from s.rank)
  obtain ⟨b,named⟩ := ScriptNames.total s.name
  have orphan : ∃ b, gnu_nobits_orphan s = ok b ∧ (b = true → Major s 160) := by
    unfold gnu_nobits_orphan
    simp only [alloc_flag,tls_flag,lift,bind_ok,mask',named]
    split
    · rename_i z; split
      · rename_i f
        have fz : s.sh_type = 8#u32 := by simpa only [global_simps] using z
        obtain ⟨mem,calm⟩ := (show s.flags &&& 2#u64 ≠ 0#u64 ∧ s.flags &&& 1024#u64 = 0#u64 by
          have low : ∀ m : Std.U64, 1026#u64 &&& m = m → s.flags &&& m = 2#u64 &&& m := fun m e => by
            rw [← f]; rw [UScalar.eq_equiv_bv_eq] at e ⊢
            show s.flags.bv &&& m.bv = (s.flags.bv &&& 1026#64) &&& m.bv
            rw [BitVec.and_assoc]; exact congrArg (s.flags.bv &&& ·) e.symm
          exact ⟨by rw [low 2#u64 (by decide)]; decide,by rw [low 1024#u64 (by decide)]; decide⟩)
        exact ⟨_,rfl,fun _ => ⟨fun h => absurd mem h,fun _ => by decide,fun _ => by decide,fun h => absurd calm h.2.2⟩⟩
      · exact ⟨_,rfl,fun h => by cases h⟩
    · exact ⟨_,rfl,fun h => by cases h⟩
  obtain ⟨o,orph,isO⟩ := orphan
  unfold key_for key
  simp only [alloc_flag,write_flag,lift,bind_ok,mask,tie,orph,Bool.false_eq_true,↓reduceIte]
  have rest : ∀ {slot : Std.U8} (first : Result Key), first = (if o = true then ok (40#u32,decide (s.sh_type = bald_elf_types.SHT_NOBITS),1#u8)
      else ok (core.convert.num.FromU32U16.from s.rank,decide (s.sh_type = bald_elf_types.SHT_NOBITS),t)) →
      ∃ k, after slot false s first = ok k ∧ Major s k.1.val := fun {slot} first is => by
    cases o with
    | true => exact finish 40#u32 1#u8 (by decide) (isO rfl) first (by simpa using is)
    | false => exact finish _ t (by rw [cast_]; exact top) major first (by simpa using is)
  split
  · rename_i ro
    obtain ⟨p,seek,is⟩ := unwind_exact s.name false
    rw [seek]
    cases p with
    | none => exact rest _ (by simp)
    | some p =>
      obtain ⟨r',t'⟩ := p
      cases is r' t' rfl
      exact finish 29#u32 t' (by decide) (unwind_major s ok_ ro) _ (by simp)
  · exact rest _ rfl

#print axioms lld_key
#print axioms gnu_key
end SectionKeys
