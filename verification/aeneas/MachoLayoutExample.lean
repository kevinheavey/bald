import MachoPlaced
import RunForward
import ParLaws

/-! Layout of three output sections that merging leaves: zeros, code and data, with an atom in each. -/
open Aeneas Aeneas.Std Result bald_macho_layout RunForward
namespace MachoLayoutExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

abbrev zeros : bald_macho_core.OutSec := ⟨"__DATA","__bss",1#u32,3#u32,⟨8#u64,0#u64⟩,0#u64,0#u32,true,0#u32,0#u32,alloc.vec.Vec.new _⟩
abbrev code : bald_macho_core.OutSec := ⟨"__TEXT","__text",0x80000000#u32,2#u32,⟨5#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩
abbrev data : bald_macho_core.OutSec := ⟨"__DATA","__data",0#u32,4#u32,⟨3#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩

theorem kinds : 1#u32 &&& bald_macho_types.SECTION_TYPE = 1#u32 ∧ 0x80000000#u32 &&& bald_macho_types.SECTION_TYPE = 0#u32 ∧
    0#u32 &&& bald_macho_types.SECTION_TYPE = 0#u32 ∧ bald_macho_types.S_THREAD_LOCAL_VARIABLES = 0x13#u32 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem adjusted : adjust (slice [zeros,code,data]) none (slice []) = ok (slice [zeros,code,data]) := by
  forward [slice,zeros,code,data,kinds,core.cmp.impls.OrdU32.max]

theorem thread (s : bald_macho_core.OutSec) : is_thread_data s = ok (decide (s.flags &&& bald_macho_types.SECTION_TYPE = 17#u32 ∨ s.flags &&& bald_macho_types.SECTION_TYPE = 18#u32)) := by
  unfold is_thread_data
  simp only [lift,bind_ok]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; rfl
  · rename_i h1 h2; rw [decide_eq_false]; rintro (h | h); exacts [h1 h,h2 h]

theorem aligned : align_threads (slice [zeros,code,data]) = ok (slice [zeros,code,data]) := by
  forward [slice,zeros,code,data,kinds,thread]

/-! ### Names -/

/-- Borrowing a name of the example. -/
theorem lent {l : String} {h} (same : MachoGroups.bytes l = (toStr l h).val) : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref l = ok (toStr l h) := by
  have fits : ∃ t, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref l = ok t := by
    have short : (MachoGroups.bytes l).length ≤ Std.Usize.max := by rw [same]; exact (toStr l h).property
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · rename_i no; exact absurd (by simpa [MachoGroups.bytes,alloc.string.String.bytes] using short) no
  obtain ⟨t,t_⟩ := fits
  rw [t_]; exact congrArg ok ((Slice.eq_iff ..).mpr ((alloc.string.String.bytes_of_borrow t_).symm.trans same))

theorem other {a b : Str} (h : a.val ≠ b.val) : (a = b) = False := eq_false fun e => h (by rw [e])

/-- The same with the code of borrowing in its place, as `forward` meets it. -/
abbrev Lent (l : String) (t : Str) : Prop :=
  (if h : (List.map (fun b => (⟨b.toBitVec⟩ : Std.U8)) l.toByteArray.data.toList).length ≤ Std.Usize.max then ok (Slice.from _ h) else fail .panic : Result Str) = ok t

theorem segments : Lent "__DATA" (toStr "__DATA") ∧ Lent "__TEXT" (toStr "__TEXT") := ⟨lent (by decide +kernel),lent (by decide +kernel)⟩

theorem places : bald_macho_core.seg_rank (toStr "__DATA") = ok 2#u32 ∧ bald_macho_core.seg_rank (toStr "__TEXT") = ok 0#u32 := by
  constructor <;> unfold bald_macho_core.seg_rank core.str.traits.PartialEqStr.eq
  · simp [other (a := toStr "__DATA") (b := toStr "__TEXT") (by decide +kernel),other (a := toStr "__DATA") (b := toStr "__DATA_CONST") (by decide +kernel)]
  · simp

theorem ranks : bald_macho_types.S_ATTR_PURE_INSTRUCTIONS = 0x80000000#u32 ∧ bald_macho_types.S_THREAD_LOCAL_ZEROFILL = 0x12#u32 ∧
    1#u32 &&& 0x80000000#u32 = 0#u32 ∧ 0x80000000#u32 &&& 0x80000000#u32 = 0x80000000#u32 ∧ 0#u32 &&& 0x80000000#u32 = 0#u32 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

def key (i : Std.U32) : MachoSorted.Key := if i = 0#u32 then (2#u32,3#u32,0#u32,0#usize,0#u8) else if i = 1#u32 then (0#u32,0#u32,0#u32,1#usize,0#u8) else (2#u32,1#u32,0#u32,2#usize,0#u8)

theorem keys : ∀ i ∈ [0#u32,1#u32,2#u32], MachoSorted.F (slice [zeros,code,data],false,none) i = ok (key i,(slice [zeros,code,data],false,none)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_⟩ <;> forward [MachoSorted.F,slice,zeros,code,data,kinds,ranks,thread,key,↓segments,places] <;> rfl

theorem ordered {h h'} : alloc.slice.Slice.sort_by_key MachoSorted.by_ MachoSorted.ord (.from [0#u32,1#u32,2#u32] h) (.from [zeros,code,data] h',false,none) =
    ok (.from [1#u32,2#u32,0#u32] (by small)) := by
  obtain ⟨t,made,perm,sorted⟩ := MachoSorted.sort_keys (secs := .from [zeros,code,data] h') (b := false) (o := none) (s := .from [0#u32,1#u32,2#u32] h) (fun i => MachoSorted.rank (key i))
    fun i m => ⟨key i,keys i (by rwa [Slice.from_val] at m),rfl⟩
  refine made.trans (congrArg ok ((Slice.eq_iff ..).mpr ?_))
  rw [Slice.from_val] at perm ⊢
  refine List.Perm.eq_of_pairwise (fun x y hx hy h1 h2 => ?_) sorted (by decide +kernel) (perm.trans (by decide +kernel))
  have one : ∀ x ∈ [0#u32,1#u32,2#u32], ∀ y ∈ [1#u32,2#u32,0#u32], MachoSorted.rank (key x) = MachoSorted.rank (key y) → x = y := by decide +kernel
  exact one x (perm.mem_iff.mp hx) y hy (le_antisymm h1 h2)

theorem sorted : order (slice [zeros,code,data]) false = ok (.from [1#u32,2#u32,0#u32] (by small)) := by
  unfold order
  refine (Straight.pass (x := none) (by forward []) _).trans ?_
  refine (Straight.pass (x := none) (by forward []) _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  refine (Straight.pass (x := .from [0#u32,1#u32,2#u32] (by small)) (by forward [slice,U32.rMax]) _).trans ?_
  refine (Straight.pass (x := (.from [0#u32,1#u32,2#u32] (by small),fun s => .from s.val s.property)) (by forward []) _).trans ?_
  refine (Straight.pass ordered _).trans ?_
  forward []

theorem apart : ((toStr "__TEXT" = toStr "__LINKEDIT") = False ∧ (toStr "__TEXT" = toStr "__PAGEZERO") = False) ∧ (toStr "__DATA" = toStr "__LINKEDIT") = False ∧
    (toStr "__DATA" = toStr "__PAGEZERO") = False ∧ (toStr "__DATA" = toStr "__TEXT") = False ∧ (toStr "__TEXT" = toStr "__DATA") = False := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> exact other (by decide +kernel)

/-- Rounding a number up. -/
theorem up {x a y : Nat} {hx ha hy} (pow : AlignUp.Power (num .U64 a ha)) (h : x ≤ y ∧ a ∣ y ∧ y < x+a) (room : x+a < 2^64) :
    bald_arithmetic.checked_align_up_pow2 (num .U64 x hx) (num .U64 a ha) = ok (some (num .U64 y hy)) := by
  obtain ⟨r,run,spec,none_⟩ := MachoStack.upward (num .U64 x hx) (num .U64 a ha) pow
  rw [UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq] at none_
  cases r with
  | none => exact absurd (none_ rfl) (by omega)
  | some p =>
  obtain ⟨h1,h2,h3⟩ := spec p rfl
  rw [UScalar.ofNatCore_val_eq] at h1 h2 h3
  rw [UScalar.ofNatCore_val_eq] at h3
  rw [run]
  refine congrArg (fun p => ok (some p)) (UScalar.eq_of_val_eq ?_)
  rw [UScalar.ofNatCore_val_eq]
  obtain ⟨⟨k,k_⟩,⟨m,m_⟩⟩ := And.intro h2 h.2.1
  have l1 : a*k < a*(m+1) := by rw [Nat.mul_add]; omega
  have l2 : a*m < a*(k+1) := by rw [Nat.mul_add]; omega
  have := Nat.lt_of_mul_lt_mul_left l1
  have := Nat.lt_of_mul_lt_mul_left l2
  rw [k_,m_,show k = m by omega]

theorem shifts : U64.checked_shl 1#u64 2#u32 = some 4#u64 ∧ U64.checked_shl 1#u64 3#u32 = some 8#u64 ∧ U64.checked_shl 1#u64 4#u32 = some 16#u64 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem ups {h1 h2 h3 h4 h5} : bald_arithmetic.checked_align_up_pow2 (num .U64 4196 h1) 4#u64 = ok (some 4196#u64) ∧ bald_arithmetic.checked_align_up_pow2 (num .U64 105 h2) 16#u64 = ok (some 112#u64) ∧
    bald_arithmetic.checked_align_up_pow2 (num .U64 4208 h3) 16#u64 = ok (some 4208#u64) ∧ bald_arithmetic.checked_align_up_pow2 (num .U64 4211 h4) 8#u64 = ok (some 4216#u64) ∧
    bald_arithmetic.checked_align_up_pow2 (num .U64 16 h5) 16#u64 = ok (some 16#u64) :=
  ⟨up ⟨2,by decide,rfl⟩ (by decide) (by decide),up ⟨4,by decide,rfl⟩ (by decide) (by decide),up ⟨4,by decide,rfl⟩ (by decide) (by decide),up ⟨3,by decide,rfl⟩ (by decide) (by decide),
    up ⟨4,by decide,rfl⟩ (by decide) (by decide)⟩

def parts : Groups := ⟨.from [1#u32] (by small),.from ["__DATA"] (by small),.from [.from [2#u32,0#u32] (by small)] (by small)⟩

theorem spelled : alloc.string.String.bytes "__TEXT" = (toStr "__TEXT").val ∧ (((toStr "__DATA").val = (toStr "__TEXT").val) = False ∧
    ((toStr "__TEXT").val = (toStr "__DATA").val) = False) ∧ alloc.string.String.bytes "__DATA" = (toStr "__DATA").val := by
  exact ⟨by decide +kernel,⟨eq_false (by decide +kernel),eq_false (by decide +kernel)⟩,by decide +kernel⟩

theorem single {α : Type} {cmp : α → α → Result Ordering} {x : α} {h} (same : cmp x x = ok .eq) : bald_par.sort.stable cmp (.from [x] h) = ok (.from [x] h) := by
  have order : bald_par.sort.Order cmp (Slice.from [x] h).val fun _ _ => false := by
    rw [Slice.from_val]
    refine ⟨fun a ha b hb => ?_,by simp,by simp⟩
    rw [List.mem_singleton.mp ha,List.mem_singleton.mp hb]
    exact ⟨_,same,by simp⟩
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok order
  rw [Slice.from_val,List.mergeSort_singleton] at is
  exact run.trans (congrArg ok ((Slice.eq_iff ..).mpr (is.trans (Slice.from_val _ _).symm)))

theorem grouped : groups (slice [zeros,code,data]) (alloc.vec.Vec.deref (.from [1#u32,2#u32,0#u32] (by small))) (slice []) = ok (.Ok parts) := by
  forward [slice,zeros,code,data,↓segments,parts,apart,spelled,single,places]

theorem placed : place (slice [zeros,code,data]) (alloc.vec.Vec.deref parts.text) (alloc.vec.Vec.deref parts.data) (0x1000#u64,100#u64) 16#u64 =
    ok (.Ok (112#u64,.from [(4208#u64,16#u64,3#u64)] (by small)),slice [{ zeros with addr := 4216#u64 },{ code with addr := 4196#u64 },{ data with addr := 4208#u64 }]) := by
  forward [slice,zeros,code,data,parts,shifts,ups]

/-- The atoms: a function, two constants of which the second needs an even address, and a variable that starts as zero. -/
def atoms : Nat → List MachoLink.Bald.Part
  | 0 => [⟨0,3,0,8,0,3⟩]
  | 1 => [⟨0,0,0,5,0,2⟩]
  | 2 => [⟨0,1,0,1,0,0⟩,⟨0,2,2,1,0,1⟩]
  | _ => []

/-- **The image**: the code comes first, then the constants, and the zeros last. -/
theorem image : MachoLink.Bald.Arranged [⟨4196,5,2,false,atoms 1⟩,⟨4208,3,4,false,atoms 2⟩,⟨4216,8,3,true,atoms 0⟩] := by
  have packed : ∀ k s, (slice [zeros,code,data]).val[k]? = some s → MachoLink.Bald.Packed (s.extent.size.val-s.extent.private_tail.val) s.align_pow2.val (atoms k) := by
    intro k s
    rw [show (slice [zeros,code,data]).val = [zeros,code,data] from Slice.from_val _ _]
    match k with
    | 0 => rintro ⟨⟩; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | 1 => rintro ⟨⟩; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | 2 => rintro ⟨⟩; exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    | k+3 => simp
  have short : MachoSorted.Short (slice [zeros,code,data]).val := by
    rw [show (slice [zeros,code,data]).val = [zeros,code,data] from Slice.from_val _ _]
    intro s hs
    have : (MachoGroups.bytes s.segname).length ≤ 6 := by revert s; decide +kernel
    exact this.trans (by scalar_tac)
  have h := (MachoPlaced.layout_is adjusted aligned MachoGrown.All.rfl sorted grouped ⟨4,by decide,rfl⟩ placed short
    (by rw [show (slice [zeros,code,data]).val = [zeros,code,data] from Slice.from_val _ _]; decide) packed).1
  simpa [MachoPlaced.bands,MachoPlaced.all,MachoSpans.ids,MachoStack.bandOf,parts,slice] using h

#print axioms image
end MachoLayoutExample
