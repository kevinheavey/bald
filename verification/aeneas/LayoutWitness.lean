import GotSizes
import PltSizes
import CopyPlaces
import LoopRounds
/-! Small links for which the theorems about the GOT, the IFUNCs, the PLT and the copies say something: every assumption holds, and Bald's code returns.
`Every` alone would also be true of code that never does. -/
open Aeneas Aeneas.Std Result bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies AllPaths PayloadSections GotSizes
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
set_option linter.unusedSimpArgs false
-- Sums, products and shifts are checked or wrap, depending on the overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LayoutWitness

/-- The run returns, and what it returns has the property. -/
def Gives {α : Type} (m : Result α) (P : α → Prop) : Prop := ∃ v, m = ok v ∧ P v

theorem Gives.value {α : Type} {P : α → Prop} {x : α} (h : P x) : Gives (ok x) P := ⟨x,rfl,h⟩

theorem Gives.anything {α : Type} {P : α → Prop} {m : Result α} (h : Gives m P) : Gives m fun _ => True := ⟨_,h.choose_spec.1,trivial⟩

theorem Gives.imp {α : Type} {P Q : α → Prop} {m : Result α} (h : Gives m P) (more : ∀ v, P v → Q v) : Gives m Q := ⟨_,h.choose_spec.1,more _ h.choose_spec.2⟩

theorem Gives.step {α β : Type} {P : β → Prop} {Q : α → Prop} {m : Result β} {k : β → Result α} (first : Gives m P) (rest : ∀ x, P x → Gives (k x) Q) : Gives (Bind.bind m k) Q := by
  obtain ⟨v,run,p⟩ := first
  obtain ⟨w,more,q⟩ := rest v p
  exact ⟨w,by rw [run]; exact (bind_tc_ok v k).trans more,q⟩

variable {σ : Type} [Foreign σ]

/-- What a number that fits becomes. -/
theorem number (i : Std.Usize) (small : i.val < 2^32) : Gives (OutputSectionId.from_usize_unchecked i) fun j => j.val = i.val := by
  have run : ∃ j, OutputSectionId.from_usize_unchecked i = ok j := by
    have le : i.val ≤ U32.rMax := by simp [U32.rMax]; omega
    have wide : U32.rMax % 2 ^ UScalarTy.Usize.numBits = U32.rMax := by
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> simp [U32.rMax,h]
    unfold OutputSectionId.from_usize_unchecked
    first
    | (exact ⟨_,rfl⟩)
    | (refine ⟨UScalar.cast .U32 i,?_⟩
       have small_ : i ≤ UScalar.cast .Usize core.num.U32.MAX := by
         show i.val ≤ (UScalar.cast .Usize core.num.U32.MAX).val
         rw [UScalar.cast_val_eq]
         show i.val ≤ U32.rMax % _
         rw [wide]; exact le
       simp only [lift,bind_ok,massert,small_,ite_true])
  obtain ⟨j,run⟩ := run
  exact ⟨j,run,PayloadSections.number small run⟩

theorem empty_ (n f t) : ∃ s, bald_layout_section_init.empty_section n f t = ok s := by
  unfold bald_layout_section_init.empty_section bald_layout_section_init.empty_section_owned
  simp only [core.convert.IntoFrom.into,bald_address_domains.Lma.new,bald_address_domains.FileOffset.new,bind_ok,BoxSlice.Insts.CoreConvertFromShared0Slice.from]
  exact ⟨_,rfl⟩

theorem push_ {T} (v : alloc.vec.Vec T) (s) (few : v.val.length < 2^32 - 1) : Gives (alloc.vec.Vec.push v s) fun w => w.val = v.val ++ [s] := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v s (by scalar_tac))
  exact ⟨w,run,is⟩

/-- The sections with one more at the end, which has this name. -/
structure Added (out : OutSecs) (n : Slice Std.U8) (r : OutputSectionId × OutSecs) : Prop where
  at_ : r.1.val = out.secs.val.length
  more : r.2.secs.val.length = out.secs.val.length + 1
  bound : r.2.by_name = (n,r.1) :: out.by_name
  mode : r.2.append_descriptions = out.append_descriptions

/-- No section has the name yet, and there are few. -/
structure Fresh (out : OutSecs) (n : Slice Std.U8) : Prop where
  mode : out.append_descriptions = false
  no : out.by_name.find? (·.1 = n) = none
  few : out.secs.val.length < 200
  named : out.by_name.length < 200

theorem bound_or {out : OutSecs} {n : Slice Std.U8} (h : Fresh out n) (f : Std.U64) (t : Std.U32) :
    Gives (out.bound_or_added n f t) fun r => r.1.2 = true ∧ Added out n (r.1.1,r.2) := by
  have few := h.few
  unfold OutSecs.bound_or_added
  refine .step (number _ (by simp; omega)) fun a at_ => ?_
  have at_ : a.val = out.secs.val.length := by simpa using at_
  refine .step (P := fun r => r = (a,(n,a) :: out.by_name)) ?_ ?_
  · unfold bald_layout_script_types.bound_or
    rw [h.no]
    exact .value rfl
  rintro _ rfl
  refine .step (P := fun b => b = true) (.value (by simp)) ?_
  rintro _ rfl
  refine .step (P := fun v => v.val.length = out.secs.val.length + 1) ?_ fun v len => .value ⟨rfl,at_,len,rfl,rfl⟩
  simp only [ite_true]
  refine .step (P := fun _ => True) ⟨_,PayloadSections.named,trivial⟩ fun m _ => .step (P := fun _ => True) (.value trivial) fun g _ => ?_
  obtain ⟨s,run⟩ := empty_ n g t
  refine .step (P := fun _ => True) ⟨s,run,trivial⟩ fun s _ => ?_
  obtain ⟨w,push,is⟩ := push_ out.secs s (by omega)
  exact ⟨w,push,by dsimp only; rw [is]; simp⟩

theorem hashed (m : List (Slice Std.U8 × OutputSectionId)) (few : m.length < 200) :
    Gives (hashbrown_1.map.HashMap.len (S := rustc_hash.FxBuildHasher) allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator m) fun i => i.val = m.length := by
  unfold hashbrown_1.map.HashMap.len
  refine .value ?_
  show (Usize.ofNatCore _ _).val = _
  rw [Usize.ofNatCore_val_eq]
  scalar_tac

theorem added {out : OutSecs} {n : Slice Std.U8} (h : Fresh out n) (default : Bool) (f : Std.U64) (t : Std.U32) (kind : Flat n t) :
    Gives (out.get_or_add default n f t) (Added out n) := by
  unfold OutSecs.get_or_add
  refine .step (P := fun _ => True) ⟨_,kind,trivial⟩ fun u _ => ?_
  refine .step (P := fun i => i.val = out.by_name.length) (hashed out.by_name h.named) fun i len => ?_
  have few := h.named
  simp only [show i < 256#usize by show i.val < 256; omega,ite_true]
  refine .step (P := fun o => o = none) (.value (by rw [h.no]; rfl)) ?_
  rintro _ rfl
  refine .step (bound_or h f u) ?_
  rintro ⟨⟨i,b⟩,out'⟩ ⟨rfl,all⟩
  exact .value all

theorem payload_ {out : OutSecs} {n : Slice Std.U8} (h : Fresh out n) (f : Std.U64) (t : Std.U32) (kind : Flat n t) : Gives (out.get_payload_sec n f t) (Added out n) := by
  unfold OutSecs.get_payload_sec OutSecs.get_sec OutSecs.get_sec_for
  simp only [h.mode,Bool.false_eq_true,ite_false]
  refine .step (P := fun o => o = none) (.value (by rw [h.no]; rfl)) ?_
  rintro _ rfl
  refine .step (P := fun b => b = false) (.value rfl) ?_
  rintro _ rfl
  exact added h false f t kind

theorem plain_ {out : OutSecs} {n : Slice Std.U8} (h : Fresh out n) (f : Std.U64) (t : Std.U32) (kind : Flat n t) : Gives (out.get_sec n f t) (Added out n) := by
  unfold OutSecs.get_sec OutSecs.get_sec_for
  simp only [h.mode,Bool.false_eq_true,ite_false]
  exact added h false f t kind

theorem default_ {out : OutSecs} {n : Slice Std.U8} (h : Fresh out n) (f : Std.U64) (t : Std.U32) (kind : Flat n t) : Gives (out.get_default_sec n f t) (Added out n) := by
  unfold OutSecs.get_default_sec
  simp only [h.mode,Bool.false_eq_true,ite_false]
  exact added h true f t kind

theorem changed_ (v : alloc.vec.Vec OutputSection) (k : OutputSectionId) (here_ : k.val < v.val.length) :
    Gives (alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut v k) fun r => ∀ y, (r.2 y).val.length = v.val.length := by
  have wide : (UScalar.cast .Usize k : Std.Usize).val = k.val := by simp
  have inside : (UScalar.cast .Usize k : Std.Usize).val < v.slice.length := by rw [wide]; exact here_
  obtain ⟨⟨y,back⟩,writes,_⟩ := Straight.result (Slice.index_mut_usize_spec v.slice (UScalar.cast .Usize k) inside)
  have ran : ∃ r, alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut v k = ok r := by
    unfold alloc.vec.VecOutputSection.Insts.CoreOpsIndexIndexMutOutputSectionIdOutputSection.index_mut
    simp only [OutputSectionId.index,bind_ok,alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut]
    rw [writes]
    exact ⟨_,bind_ok _ _⟩
  obtain ⟨⟨r,b⟩,ran⟩ := ran
  exact ⟨_,ran,fun y => by dsimp only; rw [(changed v k ran).2]; simp⟩

theorem aligned_ (s : OutputSection) (a : Std.U64) : Gives (s.set_generated_alignment a) fun _ => True := by
  unfold OutputSection.set_generated_alignment
  refine .step (P := fun _ => True) ?_ fun _ _ => .step (P := fun _ => True) (.value trivial) fun _ _ => .value trivial
  unfold bald_output_section_bits.BackendMetadata.generated bald_output_section_bits.BackendMetadata.log2_plus_one
  refine .step (P := fun _ => True) ?_ fun _ _ => .step (P := fun _ => True) (.value trivial) fun b _ => .step (P := fun _ => True) ?_ fun _ _ => .step (P := fun _ => True) (.value trivial) fun _ _ => .value trivial
  · have few : (core.num.U64.trailing_zeros a).val ≤ 64 := by
      show (a.bv.ctz.setWidth _).toNat ≤ 64
      have := BitVec.clz_le (x := a.bv.reverse)
      rw [BitVec.toNat_setWidth]
      exact (Nat.mod_le _ _).trans (by simpa [BitVec.ctz] using BitVec.le_def.mp this)
    refine .step (P := fun x => x = core.num.U64.trailing_zeros a) (.value rfl) ?_
    rintro _ rfl
    refine .step (P := fun x => x.val ≤ 64) (.value ?_) fun x small => ?_
    · rw [UScalar.cast_val_eq]; exact (Nat.mod_le _ _).trans few
    first
    | exact .value trivial
    | (obtain ⟨y,run,_⟩ := Straight.result (Std.U8.add_spec (x := x) (y := 1#u8) (by simp; scalar_tac))
       exact ⟨y,run,trivial⟩)
  · first
    | exact .value trivial
    | exact ⟨_,Straight.shl b 6#i32 (by decide),trivial⟩

/-- **`.got`**, for each table that has a word. -/
theorem got_returns {out : OutSecs} [Calls σ] {n : Slice Std.U8} (is : n.val = [46#u8,103#u8,111#u8,116#u8]) (h : Fresh out n) (got : bald_got_types.GotTable) (word : got.entries.val ≠ []) (r : bald_resolve_types.Resolution) (x86 force : Bool) :
    Gives (configure_got_section out got r (true,x86) force) fun o => ∃ k, o.1 = some k ∧ k.val = out.secs.val.length := by
  unfold configure_got_section
  simp only [allocated,writable,bytes_,either_,bind_ok,ite_true]
  refine .step (P := fun b => b = true) (.value rfl) fun _ _ => ?_
  have some_ : alloc.vec.Vec.is_empty got.entries = ok false := by simp [alloc.vec.Vec.is_empty,word]
  rw [some_]
  have same : (Array.make 4#usize [46#u8,103#u8,111#u8,116#u8]).to_slice = n := Slice.ext _ _ (is.symm ▸ rfl)
  simp only [bind_ok,Bool.false_eq_true,ite_false,same]
  refine .step (payload_ h _ _ (flat _ (by rw [is]; simp) (by rw [is]; simp))) fun ⟨k,mid⟩ a => ?_
  refine .step (changed_ mid.secs k (by rw [a.at_,a.more]; omega)) fun ⟨s,back⟩ _ => ?_
  refine .step (P := fun _ => True) (by split <;> exact .value trivial) fun _ _ => .step (P := fun _ => True) (by (repeat' split) <;> exact .value trivial) fun _ _ => ?_
  exact .step (aligned_ _ _) fun _ _ => .value ⟨k,rfl,a.at_⟩

theorem mul_ (a b : Std.U64) (small : a.val*b.val < 2^64) : Gives (a*b) fun c => c.val = a.val*b.val := by
  obtain ⟨c,run,is⟩ := Straight.result (Std.U64.mul_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c,run,is⟩

theorem add_ (a b : Std.U64) (small : a.val+b.val < 2^64) : Gives (a+b) fun c => c.val = a.val+b.val := by
  obtain ⟨c,run,is⟩ := Straight.result (Std.U64.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c,run,is⟩

theorem mulw_ (a b : Std.U64) (small : a.val*b.val < 2^64) : Gives (lift (core.num.U64.wrapping_mul a b)) fun c => c.val = a.val*b.val := by
  refine .value ?_
  simp only [core.num.U64.wrapping_mul,UScalar.wrapping_mul_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt small

theorem addw_ (a b : Std.U64) (small : a.val+b.val < 2^64) : Gives (lift (core.num.U64.wrapping_add a b)) fun c => c.val = a.val+b.val := by
  refine .value ?_
  simp only [core.num.U64.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def]
  exact Nat.mod_eq_of_lt small

/-- A product that fits, in both builds. -/
macro "times_" : tactic => `(tactic| first
  | exact ⟨_,rfl,trivial⟩
  | (refine Gives.anything (mul_ _ _ ?_); first | (simp [*]; done) | (simp [*]; omega)))

macro "sized_" : tactic => `(tactic| first
  | (refine Gives.imp (mul_ _ _ ?_) fun _ is => ?_ <;> simp [*] <;> omega)
  | (refine Gives.imp (mulw_ _ _ ?_) fun _ is => ?_ <;> simp [*] <;> omega))
macro "plus_" : tactic => `(tactic| first
  | (refine Gives.imp (add_ _ _ ?_) fun _ is => ?_ <;> simp [*] <;> omega)
  | (refine Gives.imp (addw_ _ _ ?_) fun _ is => ?_ <;> simp [*] <;> omega))
macro "sums_" : tactic => `(tactic| first
  | exact ⟨_,rfl,trivial⟩
  | (refine Gives.anything (add_ _ _ ?_); simp [*]; omega))

macro "times16_" : tactic => `(tactic| first
  | (refine Gives.imp (mul_ _ _ ?_) fun _ is => ?_ <;> simp [*])
  | (refine Gives.imp (mulw_ _ _ ?_) fun _ is => ?_ <;> simp [*]))
macro "exact_" : tactic => `(tactic| first
  | (refine Gives.imp (add_ _ _ ?_) fun _ is => ?_ <;> simp [*] <;> omega)
  | (refine Gives.imp (addw_ _ _ ?_) fun _ is => ?_ <;> simp [*] <;> omega)
  | (refine Gives.imp (add_ _ _ ?_) fun _ is => ?_ <;> simp [*])
  | (refine Gives.imp (addw_ _ _ ?_) fun _ is => ?_ <;> simp [*]))

/-- After writes to the new section, there is still no section of another name. -/
theorem Added.next {out mid : OutSecs} {n m : Slice Std.U8} {k} (a : Added out n (k,mid)) {v : alloc.vec.Vec OutputSection} (size : v.val.length = mid.secs.val.length) (h : Fresh out m) (other : n ≠ m)
    (few : out.secs.val.length < 199) (few2 : out.by_name.length < 199) : Fresh {mid with secs := v} m := by
  refine ⟨a.mode.trans h.mode,?_,by show v.val.length < _; rw [size]; have := a.more; dsimp only at this; omega,?_⟩
  · show mid.by_name.find? _ = none
    rw [a.bound,List.find?_cons]
    simp only [decide_eq_false other]
    exact h.no
  · show mid.by_name.length < _
    rw [a.bound]; simp; omega

end LayoutWitness
namespace LayoutWitness.Example

/-- A world in which nothing of the parser's types is needed. -/
inductive World : Type
instance : Foreign World := by constructor <;> exact Unit
/-- The variable of the library that the program copies: 8 bytes that it can change. -/
def source : Source := ⟨0#u32,4096#u64,8#u64,8#u64,false,false,false,false⟩
/-- The example calls none of the other functions. -/
instance : Calls World where
  function0 _ _ _ _ := fail .undef
  function1 _ _ := fail .undef
  function2 _ _ := ok (.Ok source)
  function3 _ _ := ok none
  function4 _ := fail .undef
  function5 _ _ _ _ _ := fail .undef
  function6 _ _ _ _ _ _ := fail .undef
  function7 _ := fail .undef
  function8 _ _ := fail .undef
  function9 _ _ _ := fail .undef
  function10 _ _ _ _ := fail .undef
  function11 _ _ _ _ _ := fail .undef
  function12 _ := fail .undef
  function13 _ _ _ := fail .undef
  function14 _ := fail .undef
  function15 _ _ := fail .undef
  function16 := fail .undef

/-- A file without sections. -/
def nothing : OutSecs := ⟨false,alloc.vec.Vec.new _,[],⟨[]⟩⟩

theorem mode : nothing.append_descriptions = false := rfl
theorem names : Names nothing := by
  intro n i h
  simp [bound,nothing] at h
theorem fresh (n : Slice Std.U8) : Fresh nothing n := ⟨rfl,rfl,by simp [nothing],by simp [nothing]⟩

/-- One IFUNC, the first global. -/
def iplt : bald_iplt_table.IpltTable := ⟨⟨[]⟩,.from [.Global 0#u32] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩

theorem ifunc_returns : Gives (configure_ifunc_sections nothing iplt ⟨false,false⟩ .X86_64 (false,false) false false false false) fun o => ∃ s, o.1 = some s := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := facts
  have count : iplt.keys.len = 1#usize := UScalar.eq_of_val_eq (by simp [iplt])
  have some_ : alloc.vec.Vec.is_empty iplt.keys = ok false := by simp [alloc.vec.Vec.is_empty,iplt]
  unfold configure_ifunc_sections
  simp only [allocated,writable,executable,a,b,c,d,e,f,g,h,either_,wide_,bytes_,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,ite_self,some_,count]
  have entry : bald_layout_types.IPLT_ENTRY_SIZE = 16#u64 := by unfold bald_layout_types.IPLT_ENTRY_SIZE; rfl
  rw [entry]
  have one_ : (UScalar.cast .U64 (1#usize : Std.Usize) : Std.U64).val = 1 := by simp
  generalize (UScalar.cast .U64 (1#usize : Std.Usize) : Std.U64) = one at *
  refine .step (payload_ (fresh _) _ _ (flat _ (by simp) (by simp))) fun ⟨k,mid⟩ x => ?_
  have k_ : k.val < mid.secs.val.length := by rw [x.at_,x.more]; omega
  refine .step (changed_ _ k k_) fun ⟨s0,b0⟩ l0 => ?_
  dsimp only at l0 ⊢
  refine .step (P := fun r => r.1.val.length = mid.secs.val.length) ?_ fun ⟨v,z⟩ l1 => ?_
  · refine .step (P := fun q => q = false) ⟨false,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_layout_types.IpltTail.Insts.CoreCmpPartialEqIpltTail.eq,Discriminant.read_discriminant,bald_layout_types.IpltTail.read_discriminant],rfl⟩ ?_
    rintro _ rfl
    simp only [Bool.false_eq_true,ite_false]
    refine .step (P := fun _ => True) (by times_) fun _ _ => .value (l0 _)
  dsimp only at l1 ⊢
  refine .step (changed_ _ k (by omega)) fun ⟨s1,b1⟩ l2 => ?_
  dsimp only at l2 ⊢
  refine .step (changed_ _ k (by rw [l2]; omega)) fun ⟨s2,b2⟩ l3 => ?_
  dsimp only at l3 ⊢
  refine .step (aligned_ _ _) fun s3 _ => ?_
  have second := x.next (v := b2 s3) (by rw [l3,l2,l1]) (fresh (Array.make 5#usize [46#u8,105#u8,103#u8,111#u8,116#u8]).to_slice) (by intro e; have := congrArg Slice.val e; simp at this) (by simp [nothing]) (by simp [nothing])
  refine .step (payload_ second _ _ (flat _ (by simp) (by simp))) fun ⟨j,mid2⟩ y => ?_
  have j_ : j.val < mid2.secs.val.length := by rw [y.at_,y.more]; omega
  refine .step (changed_ _ j j_) fun ⟨s4,b4⟩ l4 => ?_
  dsimp only at l4 ⊢
  first
  | (refine .step (P := fun _ => True) (by times_) fun _ _ => ?_
     refine .step (changed_ _ j (by rw [l4]; exact j_)) fun ⟨s5,b5⟩ l5 => ?_)
  | (refine .step (changed_ _ j (by rw [l4]; exact j_)) fun ⟨s5,b5⟩ l5 => ?_
     refine .step (P := fun _ => True) (by times_) fun _ _ => ?_)
  dsimp only at l5 ⊢
  refine .step (changed_ _ j (by rw [l5,l4]; exact j_)) fun ⟨s6,b6⟩ l6 => ?_
  dsimp only at l6 ⊢
  refine .step (aligned_ _ _) fun s7 _ => ?_
  refine .step (P := fun _ => True) ?_ fun ⟨_,_,_,_,_⟩ _ => .value ⟨_,rfl⟩
  have third := x.next (v := b2 s3) (by rw [l3,l2,l1]) (fresh (Array.make 10#usize [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,105#u8,112#u8,108#u8,116#u8]).to_slice)
    (by intro e; have := congrArg Slice.val e; simp at this) (by simp [nothing]) (by simp [nothing])
  have third := y.next (v := b6 s7) (by rw [l6,l5,l4]) third (by intro e; have := congrArg Slice.val e; simp at this) (by show (b2 s3).val.length < 199; rw [l3,l2,l1]; have := x.more; simp [nothing] at this; omega) (by show mid.by_name.length < 199; rw [x.bound]; simp [nothing])
  refine .step (plain_ third _ _ (flat _ (by simp) (by simp))) fun ⟨i,mid3⟩ z => ?_
  have i_ : i.val < mid3.secs.val.length := by rw [z.at_,z.more]; omega
  first
  | (refine .step (P := fun _ => True) (by times_) fun _ _ => ?_
     refine .step (changed_ _ i i_) fun ⟨s8,b8⟩ l8 => ?_)
  | (refine .step (changed_ _ i i_) fun ⟨s8,b8⟩ l8 => ?_
     refine .step (P := fun _ => True) (by times_) fun _ _ => ?_)
  dsimp only at l8 ⊢
  refine .step (changed_ _ i (by rw [l8]; exact i_)) fun ⟨s9,b9⟩ l9 => ?_
  exact .step (aligned_ _ _) fun _ _ => .value trivial

/-- A file whose only sections have these names, the last one first. -/
structure Only (out : OutSecs) (ns : List (Slice Std.U8)) : Prop where
  mode : out.append_descriptions = false
  named : out.by_name.map (·.1) = ns
  size : out.secs.val.length = ns.length

theorem Only.fresh {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 200) {n : Slice Std.U8} (no : n ∉ ns) : Fresh out n := by
  refine ⟨h.mode,?_,by rw [h.size]; exact few,by rw [← h.named,List.length_map] at few; exact few⟩
  rw [List.find?_eq_none]
  intro x mem is
  exact no (by rw [← h.named]; exact List.mem_map.mpr ⟨x,mem,of_decide_eq_true is⟩)

theorem Only.more {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) {n : Slice Std.U8} {k mid} (a : Added out n (k,mid)) {v : alloc.vec.Vec OutputSection} (size : v.val.length = mid.secs.val.length) :
    Only {mid with secs := v} (n :: ns) := by
  refine ⟨a.mode.trans h.mode,?_,by show v.val.length = _; rw [size,a.more,h.size]; rfl⟩
  show mid.by_name.map _ = _
  rw [a.bound,List.map_cons,h.named]

/-- One step of the tables for the PLT: a new section with a size and an alignment. -/
theorem relocations_ {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 200) (count : Std.U64) (_small : count.val < 1000)
    (no : (Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8]).to_slice ∉ ns) :
    Gives (relocation_table out .X86_64 count) fun r => Only r.2 ((Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8]).to_slice :: ns) := by
  obtain ⟨_,b,_,_,e,w,_,_⟩ := facts
  unfold relocation_table
  simp only [allocated,b,e,w,bytes_,bind_ok,uncurry,ite_true]
  refine .step (payload_ (h.fresh few no) _ _ (flat _ (by simp) (by simp))) fun ⟨k,mid⟩ x => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  refine .step (P := fun _ => True) (by times_) fun _ _ => .step (aligned_ _ _) fun _ _ => .value (h.more x (l _))

theorem lazy_ {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 200) (count : Std.U64) (small : count.val < 1000)
    (no : (Array.make 4#usize [46#u8,112#u8,108#u8,116#u8]).to_slice ∉ ns) :
    Gives (lazy_entries out 6#u64 count) fun r => Only r.2 ((Array.make 4#usize [46#u8,112#u8,108#u8,116#u8]).to_slice :: ns) := by
  unfold lazy_entries
  simp only [bytes_,bind_ok,uncurry]
  refine .step (payload_ (h.fresh few no) _ _ (flat _ (by simp) (by simp))) fun ⟨k,mid⟩ x => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  refine .step (P := fun v => v.val < 2^40) (by sized_) fun _ _ => .step (P := fun _ => True) (by sums_) fun _ _ => .step (aligned_ _ _) fun _ _ => .value (h.more x (l _))

theorem slots_ {out : OutSecs} {ns : List (Slice Std.U8)} (h : Only out ns) (few : ns.length < 200) (count : Std.U64) (small : count.val < 1000) (gnu : Bool)
    {n : Slice Std.U8} (kind : Flat n bald_elf_types.SHT_PROGBITS) (no : n ∉ ns) :
    Gives (slot_table out n (.X86_64,false,gnu) count) fun r => Only r.2 (n :: ns) := by
  obtain ⟨a,_,_,_,_,_,_,_⟩ := facts
  have own : bald_elf_types.Arch.got_plt_reserved .X86_64 = ok 3#u64 := by
    simp [bald_elf_types.Arch.got_plt_reserved,bald_elf_types.Arch.is_riscv,bald_elf_types.Arch.is_loongarch]
  unfold slot_table
  simp only [allocated,writable,own,a,either_,bind_ok,uncurry,Bool.false_eq_true,ite_false]
  refine .step (payload_ (h.fresh few no) _ _ kind) fun ⟨k,mid⟩ x => ?_
  refine .step (changed_ _ k (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  refine .step (P := fun _ => True) ?_ fun _ _ => .step (P := fun _ => True) ?_ fun _ _ => .step (aligned_ _ _) fun _ _ => ?_
  · unfold bald_output_section_bits.HostedInputs.set_lazy_binding_slots
    refine .step (P := fun _ => True) (.value trivial) fun _ _ => .step (P := fun _ => True) (.value trivial) fun _ _ => .step (P := fun _ => True) (.value trivial) fun b _ => .step (P := fun _ => True) ?_ fun _ _ => .step (P := fun _ => True) (.value trivial) fun _ _ => .value trivial
    first
    | exact .value trivial
    | exact ⟨_,Straight.shl b 4#i32 (by decide),trivial⟩
  · refine .step (P := fun v => v.val < 2^40) (by plus_) fun _ _ => (by times_)
  · split <;> exact .value (h.more x (l _))

/-- What the loader's tables hold for a program that calls one function of a library, the first global. -/
def metadata : bald_layout_types.DynamicMetadata (σ := World) where
  gnu_hidden_calls := none
  gnu_local_calls := alloc.vec.Vec.new _
  recovered_direct := none
  no_combreloc := false
  script_dso_definitions := alloc.vec.Vec.new _
  lld := false
  arch := .X86_64
  shared := false
  preemptible := .Sparse ⟨[]⟩
  plt_syms := .from [0#u32] (by simp; scalar_tac)
  plt_map := ⟨[(0#u32,0#u32)]⟩
  canonical_plts := .Sparse ⟨[]⟩
  glob_dat := alloc.vec.Vec.new _
  copies := alloc.vec.Vec.new _
  exports := alloc.vec.Vec.new _
  abs_imports := alloc.vec.Vec.new _
  dynsyms := .from [0#u32] (by simp; scalar_tac)
  sparc_registers := alloc.vec.Vec.new _
  unaligned_base := none
  dynsym_undef_overrides := ⟨[]⟩
  dynsym_hashes := alloc.vec.Vec.new _
  dynsym_map := .Sparse ⟨[]⟩
  dynstr := alloc.vec.Vec.new _
  dynsym_name_offs := alloc.vec.Vec.new _
  needed_off := alloc.vec.Vec.new _
  copy_aliases := alloc.vec.Vec.new _
  soname_off := none
  runpath_off := none
  legacy_rpath := false
  audit_off := none
  depaudit_off := none
  filter_offs := alloc.vec.Vec.new _
  auxiliary_offs := alloc.vec.Vec.new _
  gnu_hash_symoffset := 0#u32
  gnu_hash_nexports := 0#u32
  versym := alloc.vec.Vec.new _
  verneeds := alloc.vec.Vec.new _
  verdefs := alloc.vec.Vec.new _
  ppc64_multi_toc := false

def plt_protection : PltProtection := ⟨true,false,false,false,false,false,false,false,true,false⟩

theorem plt_returns : Gives (configure_plt_relocations metadata nothing iplt ⟨false,false⟩ .X86_64 plt_protection 0#u64) fun o => ∃ s, o.1.sections = some s := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := facts
  have sp : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Sparc64 = ok false := by simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have pp : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc32 = ok false := by simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have sh : bald_elf_types.Arch.is_sh4 .X86_64 = ok false := rfl
  have xx : bald_elf_types.Arch.is_x86_64 .X86_64 = ok true := by simp [bald_elf_types.Arch.is_x86_64,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have ar : bald_elf_types.Arch.is_arm .X86_64 = ok false := rfl
  have pure_ (l : Bool) : aarch64_purecode .X86_64 l = ok 0#u64 := by cases l <;> simp [aarch64_purecode,d]
  have permissions : (2#u64 ||| 4#u64 ||| 0#u64 ||| 0#u64 : Std.U64) = 6#u64 := rfl
  have count : metadata.plt_syms.len = 1#usize := UScalar.eq_of_val_eq (by simp [metadata])
  unfold configure_plt_relocations
  simp only [allocated,writable,executable,a,b,c,d,e,f,g,h,sp,pp,sh,xx,ar,pure_,either_,wide_,bytes_,permissions,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,ite_self,count,plt_protection,Bool.not_false]
  have one_ : (UScalar.cast .U64 (1#usize : Std.Usize) : Std.U64).val = 1 := by simp
  generalize (UScalar.cast .U64 (1#usize : Std.Usize) : Std.U64) = one at *
  have empty_ : Only nothing [] := ⟨rfl,rfl,rfl⟩
  refine .step (P := fun v => v.val = 1) (by exact_) fun i1 v1 => .step (P := fun v => v.val = 1) (by exact_) fun r vr => ?_
  have more_ : ¬ r = 0#u64 := by rintro rfl; simp at vr
  have more1 : (one != 0#u64) = true := by rw [bne_iff_ne]; rintro rfl; simp at one_
  simp only [more_,more1,ite_true,ite_false,decide_not,decide_false,Bool.not_false,bind_ok]
  refine .step (relocations_ empty_ (by simp) r (by omega) (by simp)) fun ⟨k,o1⟩ h1 => ?_
  dsimp only at h1 ⊢
  simp only [bind_ok,uncurry,ite_true]
  refine .step (P := fun r => Only r.1 [(Array.make 4#usize [46#u8,112#u8,108#u8,116#u8]).to_slice,(Array.make 9#usize [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8]).to_slice]) ?_ fun ⟨o3,z⟩ h3 => ?_
  · refine .step (lazy_ h1 (by simp) one (by omega) (by simp only [List.mem_singleton]; intro e; have := congrArg Slice.val e; simp at this)) fun ⟨_,_⟩ h => .value h
  dsimp only at h3 ⊢
  refine .step (payload_ (h3.fresh (by simp) (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; constructor <;> (intro e; have := congrArg Slice.val e; simp at this))) _ _ (flat _ (by simp) (by simp))) fun ⟨j,o4⟩ x => ?_
  refine .step (changed_ _ j (by rw [x.at_,x.more]; omega)) fun ⟨s,b⟩ l => ?_
  dsimp only at l ⊢
  refine .step (P := fun v => v = 0#u64) (by first | exact ⟨_,rfl,rfl⟩ | (obtain ⟨v,run,is⟩ := Straight.result (Std.U64.sub_spec (x := 0#u64) (y := 0#u64) (by simp)); exact ⟨v,run,UScalar.eq_of_val_eq (by simpa using is.1)⟩)) ?_
  rintro _ rfl
  refine .step (P := fun v => v.val = 16) (by times16_) fun i10 v10 => .step (P := fun v => v.val = 16) (by exact_) fun i11 v11 => .step (aligned_ _ _) fun s1 _ => ?_
  have h4 := h3.more x (l {s1 with entsize := 16#u64})
  refine .step (slots_ h4 (by simp) one (by omega) _ (flat _ (by simp) (by simp)) (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; refine ⟨?_,?_,?_⟩ <;> (intro e; have := congrArg Slice.val e; simp at this))) fun _ _ => .value ⟨_,rfl⟩

/-- One copy: a variable of 8 bytes that the program can change. -/
def slot : Slot := ⟨0#usize,.Copy 0#usize,8#u64,8#u64,false,false⟩

theorem room_returns : Gives (make_room slot nothing false) fun _ => True := by
  unfold make_room
  simp only [allocated,writable,either_,bytes_,bind_ok,slot,Bool.false_eq_true,ite_false,uncurry]
  obtain ⟨⟨k,mid⟩,run,x⟩ := default_ (fresh (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8]).to_slice) (2#u64 ||| 1#u64) bald_elf_types.SHT_NOBITS (flat _ (by simp) (by simp))
  have found : Found nothing mid (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8]).to_slice _ _ k := ordinary names (by simp [nothing]) true (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8]).to_slice (2#u64 ||| 1#u64) bald_elf_types.SHT_NOBITS (flat _ (by simp) (by simp)) _ (by
    unfold OutSecs.get_default_sec at run
    simpa only [mode,Bool.false_eq_true,ite_false] using run)
  rw [run]
  simp only [bind_ok]
  dsimp only [uncurry]
  simp only [bind_ok,uncurry]
  obtain ⟨⟨s,b⟩,write,l⟩ := changed_ mid.secs k (by rw [x.at_,x.more]; omega)
  have here_ := (changed _ _ write).1
  obtain ⟨t,t_,_,new⟩ := found.here
  have empty_ : s.size = 0#u64 := by
    rw [Option.some.inj (here_.symm.trans t_)]
    exact (new (by simp [nothing])).1
  rw [write]
  simp only [bind_ok]
  refine .step (P := fun _ => True) (.value trivial) fun _ _ => ?_
  rw [empty_]
  obtain ⟨a,run,_,small,_⟩ := CopyRooms.placed slot 0#u64 3 (by simp [slot]) (by simp [slot])
  have small : a.val < 8 := by simpa [slot] using small
  refine .step (P := fun v => v.val < 8) ⟨a,run,small⟩ fun a small => .step (P := fun _ => True) (by sums_) fun _ _ => .value trivial

theorem rooms_return : Gives (make_rooms (.from [slot] (by simp; scalar_tac)) (.from [] (by simp)) nothing false) fun _ => True := by
  obtain ⟨⟨a,after⟩,run,_⟩ := room_returns
  obtain ⟨v,pushes,_⟩ := push_ (alloc.vec.Vec.with_capacity Std.U64 (Slice.len (.from [slot] (by simp; scalar_tac)))) a (by show 0 < _; omega)
  unfold make_rooms
  refine .step (P := fun i => i = ⟨.from [slot] (by simp; scalar_tac),0⟩) (.value rfl) ?_
  rintro _ rfl
  unfold make_rooms_loop
  rw [LoopRounds.more (y := (⟨.from [slot] (by simp; scalar_tac),1⟩,.from [] (by simp),after,v)),LoopRounds.last (y := (v,.from [] (by simp),after))]
  · exact .value trivial
  · simp [make_rooms_loop.body,core.slice.iter.IteratorSliceIter.next]
  · obtain ⟨take,_,_⟩ := LoopRounds.item (.from [slot] (by simp; scalar_tac) : Slice Slot) 0 slot [] (by simp)
    simp only [make_rooms_loop.body,take,bind_ok,uncurry,run,pushes]
    rfl

/-- The one word of the GOT: the address of the first global. -/
def got : bald_got_types.GotTable := ⟨⟨[]⟩,none,.from [(.Addr (.Global 0#u32),0#u64)] (by simp; scalar_tac),8#u64,8#u64,0#u64,false,false,0#u32,none,none⟩

/-- Words that a shared library asks for: the address of a function, the offset of a thread-local variable of another file, the pair for that variable, and the
pair for its own module. -/
def threads : bald_got_types.GotTable := ⟨⟨[]⟩,none,.from [(.Addr (.Global 0#u32),0#u64),(.TpOff (.Global 1#u32),8#u64),(.TlsIndex (.Global 1#u32),16#u64),(.TlsLdIndex,32#u64)] (by simp; scalar_tac),
  48#u64,8#u64,0#u64,false,false,0#u32,none,none⟩

/-- The loader knows the second name. -/
def second : bald_got_key.GotTarget → Bool
  | .Global i => i.val == 1
  | _ => false

def dynamic : core.ops.function.Fn Unit bald_got_key.GotTarget Bool :=
  let once : core.ops.function.FnOnce Unit bald_got_key.GotTarget Bool := ⟨fun _ g => ok (second g)⟩
  let mut_ : core.ops.function.FnMut Unit bald_got_key.GotTarget Bool := ⟨once,fun s g => ok (second g,s)⟩
  ⟨mut_,fun _ g => ok (second g)⟩

end Example
open Example

/-- **The assumptions of `thread_records` hold together**: these words need four records apart from the one for the function. -/
theorem threads_hold : ∃ n, count_tls_relocations dynamic threads true true () = ok n ∧ n.val = 4 := by
  obtain ⟨n,run,value⟩ := thread_records dynamic threads true true () second (fun _ => .Global 0#u32) (fun _ _ _ _ => rfl) (by simp [threads])
    (by intro e mem a b; simp [threads] at mem; rcases mem with rfl | rfl | rfl | rfl <;> simp) (by intro no; simp [bald_got_types.GotTable.only_indexed_addresses,threads] at no)
  exact ⟨n,run,by rw [value]; simp [threads,records,second]⟩

/-- **The assumptions of `got_section` hold together**: this link gets a `.got` of 8 bytes. -/
theorem got_holds (r : bald_resolve_types.Resolution) : ∃ k out dot, configure_got_section nothing got r (true,true) false = ok (some k,out) ∧
    dot.val = [46#u8,103#u8,111#u8,116#u8] ∧ Table nothing out dot 3#u64 bald_elf_types.SHT_PROGBITS k 8#u64 8#u64 := by
  obtain ⟨⟨_,out⟩,run,k,rfl,_⟩ := got_returns (n := (Array.make 4#usize [46#u8,103#u8,111#u8,116#u8]).to_slice) (by simp) (fresh _) got (by simp [got]) r true false
  obtain ⟨dot,a,b⟩ := (got_section mode names (by simp [nothing]) got r _ _ _ run).2 k rfl
  exact ⟨k,out,dot,run,a,b⟩

/-- **The assumptions of `ifunc_sections` hold together**: a static program with one IFUNC. -/
theorem ifunc_holds : ∃ s out, configure_ifunc_sections nothing iplt ⟨false,false⟩ .X86_64 (false,false) false false false false = ok (some s,out) ∧ IfuncTables nothing out 1 false true s := by
  obtain ⟨⟨_,out⟩,run,s,rfl⟩ := ifunc_returns
  have := (ifunc_sections mode names (by simp [nothing]) iplt (by simp [iplt]) _ _ _ _ _ _ _ _ run).2 s rfl
  exact ⟨s,out,run,by simpa [iplt] using this⟩

/-- **The assumptions of `plt_sections` hold together**: a program with IBT that calls one function of a library. -/
theorem plt_holds : ∃ l out, configure_plt_relocations metadata nothing iplt ⟨false,false⟩ .X86_64 plt_protection 0#u64 = ok (l,out) ∧ PltSizes.PltTables nothing out 1 1 true false false true l := by
  obtain ⟨⟨l,out⟩,run,_⟩ := plt_returns
  have := PltSizes.plt_sections mode names (by simp [nothing]) metadata iplt ⟨false,false⟩ plt_protection 0#u64 (by simp [metadata]) (by simp [iplt]) (by simp) rfl _ run
  exact ⟨l,out,run,by simpa [metadata,plt_protection] using this⟩

/-- **The assumptions of `rooms` hold together**: a program that copies one variable of 8 bytes. -/
theorem rooms_hold : ∃ a out, make_rooms (.from [slot] (by simp; scalar_tac)) (.from [] (by simp)) nothing false = ok out ∧ out.1.val = [a] ∧
    ∃ ks, CopyPlaces.Placed false nothing out.2.2 [slot] ks [a] := by
  obtain ⟨out,run,_⟩ := rooms_return
  obtain ⟨⟨ks,placed⟩,_⟩ := CopyPlaces.rooms mode names _ _ _ (by simp [nothing]) (by simpa using ⟨3,by simp [slot]⟩) (by simp [nothing]) (by simp [CopyPlaces.need,slot]) out run
  have one : (Slice.from [slot] (by simp; scalar_tac) : Slice Slot).val = [slot] := by simp
  rw [one] at placed
  obtain ⟨a,one_⟩ := List.length_eq_one_iff.mp (show out.1.val.length = 1 from placed.many.2)
  exact ⟨a,out,run,one_,ks,one_ ▸ placed⟩

namespace Example
/-- The record of that variable, before its address is known. -/
def copy : bald_layout_types.CopyRelocation := ⟨0#u32,false,false,false,0#u64⟩

open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut) in
open core.slice.iter (IterMut) in
theorem item_ {T : Type} (s : Slice T) (i : Nat) (n : Std.Usize) (x : T) (here_ : s.val[i]? = some x) (few : n.val < 1000) :
    ∃ m restore, IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut T) ⟨⟨s,i⟩,n⟩ = ok (some (n,x),⟨⟨s,i+1⟩,m⟩,restore) ∧ m.val = n.val + 1 := by
  obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.1 here_
  obtain ⟨m,sum,m_⟩ := Straight.result (Std.Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
  suffices ∃ restore, _ = ok (_,_,restore) from ⟨m,this.choose,this.choose_spec,m_⟩
  simp only [IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next,show i < s.len.val from inside,↓reduceDIte,bind_ok,uncurry,sum]
  subst is
  exact ⟨_,rfl⟩

open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut) in
open core.slice.iter (IterMut) in
theorem ended_ {T : Type} (s : Slice T) (i : Nat) (n : Std.Usize) (out : s.val.length ≤ i) :
    ∃ restore, IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut T) ⟨⟨s,i⟩,n⟩ = ok (none,⟨⟨s,i⟩,n⟩,restore) := by
  simp only [IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next,show ¬ i < s.len.val from by simpa using out,↓reduceDIte,bind_ok,uncurry]
  exact ⟨_,rfl⟩

theorem assign_returns (sources : Sources) : ∃ slots of after, assign (.from [copy] (by simp; scalar_tac)) sources = ok ((.Ok (slots,of),after)) := by
  have object (g s) : copied_object (σ := World) g s = ok (.Ok source) := rfl
  unfold assign
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,core.slice.Slice.iter_mut,core.iter.traits.iterator.Iterator.enumerate.trait_default_mut,bind_ok,uncurry]
  unfold assign_loop
  obtain ⟨m,restore,first,_⟩ := item_ (.from [copy] (by simp; scalar_tac)) 0 0#usize copy (by simp) (by simp)
  obtain ⟨restore2,last⟩ := ended_ (.from [copy] (by simp; scalar_tac)) 1 m (by simp)
  obtain ⟨v,pushes,v_⟩ := push_ (alloc.vec.Vec.new Slot) slot (by show 0 < _; omega)
  obtain ⟨u,pushes2,u_⟩ := push_ (alloc.vec.Vec.with_capacity Std.Usize (Slice.len (.from [copy] (by simp; scalar_tac)))) 0#usize (by show 0 < _; omega)
  have start : (alloc.vec.Vec.new Slot).len = 0#usize := rfl
  have none_ : std.collections.hash.map.place (TupleVUT.Insts.CoreCmpEq bald_input_types.DsoId.Insts.CoreCmpEq core.cmp.EqU64 (core.option.Option.Insts.CoreCmpEq core.cmp.EqUsize))
      ((0#u32 : bald_input_types.DsoId),4096#u64,(none : Option Std.Usize)) ([] : List (_ × Std.Usize)) = ok none := by simp [std.collections.hash.map.place]
  have round : Gives (assign_loop.body sources sources.lld ⟨⟨.from [copy] (by simp; scalar_tac),0⟩,0#usize⟩ (fun e => e) ⟨[]⟩
      (alloc.vec.Vec.with_capacity Std.Usize (Slice.len (.from [copy] (by simp; scalar_tac)))) (alloc.vec.Vec.new Slot)) fun c => ∃ y, c = .cont (⟨⟨.from [copy] (by simp; scalar_tac),1⟩,m⟩,y) := by
    unfold assign_loop.body
    simp only [first,bind_ok,uncurry,object,core.result.Result.Insts.CoreOpsTry.branch,source,Bool.false_eq_true,ite_false,std.collections.hash.map.HashMap.entry,start]
    rw [none_]
    simp only [bind_ok,bind_tc_ok,uncurry,std.collections.hash.map.VacantEntry.insert]
    rw [show (alloc.vec.Vec.new Slot).push ⟨0#usize,.Copy 0#usize,8#u64,8#u64,false,false⟩ = ok v from pushes]
    simp only [bind_ok,bind_tc_ok,uncurry,pushes2]
    obtain ⟨⟨s,b⟩,write,_⟩ := Straight.result (Slice.index_mut_usize_spec v.slice 0#usize (by show 0 < v.val.length; rw [v_]; simp))
    refine .step (P := fun r => True) ⟨_,by simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut]; rw [write]; exact bind_ok _ _,trivial⟩ fun ⟨_,_⟩ _ => ?_
    refine .step (P := fun _ => True) (by unfold Slot.fit; split <;> exact .value trivial) fun _ _ => .value ⟨_,rfl⟩
  obtain ⟨_,round,⟨b,map,of,slots⟩,rfl⟩ := round
  rw [LoopRounds.more (by exact round),LoopRounds.last (y := (.Ok (slots,of),b (restore2 ⟨⟨.from [copy] (by simp; scalar_tac),1⟩,m⟩ none)))]
  · exact ⟨_,_,_,bind_ok _ _⟩
  · simp only [assign_loop.body,last,bind_ok,uncurry]

/-- `finish` for one copy that is alone in its room. -/
theorem finish_returns (a : Std.U64) (globals) (lld : Bool) : ∃ after, finish (.from [copy] (by simp; scalar_tac)) (.from [slot] (by simp; scalar_tac),.from [0#usize] (by simp; scalar_tac),.from [a] (by simp; scalar_tac)) globals lld = ok after := by
  unfold finish
  simp only [core.slice.Slice.iter_mut,core.iter.traits.iterator.Iterator.enumerate.trait_default_mut,bind_ok,uncurry]
  unfold finish_loop
  obtain ⟨m,restore,first,_⟩ := item_ (.from [copy] (by simp; scalar_tac)) 0 0#usize copy (by simp) (by simp)
  obtain ⟨restore2,last⟩ := ended_ (.from [copy] (by simp; scalar_tac)) 1 m (by simp)
  have read {T : Type} (x : T) : Slice.index_usize (.from [x] (by simp; scalar_tac)) 0#usize = ok x := by simp [Slice.index_usize]
  obtain ⟨b,alone_,_⟩ := CopyRooms.copied_by_exact slot 0#usize
  have l (back) : finish_loop.body globals lld (.from [slot] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) (.from [a] (by simp; scalar_tac)) ⟨⟨.from [copy] (by simp; scalar_tac),1⟩,m⟩ back =
      ok (.done (back (restore2 ⟨⟨.from [copy] (by simp; scalar_tac),1⟩,m⟩ none))) := by
    simp only [finish_loop.body,last,bind_ok,uncurry]
  have weak : copy.weak = false := rfl
  rw [LoopRounds.more (y := (⟨⟨.from [copy] (by simp; scalar_tac),1⟩,m⟩,fun e => restore e (some (0#usize,{copy with duplicate := !b,address := a}))))]
  · rw [LoopRounds.last (l _)]
    exact ⟨_,bind_ok _ _⟩
  · simp only [finish_loop.body,first,bind_ok,uncurry,read,alone_,weak,Bool.false_eq_true,ite_false]
    simp

end Example
/-- **The assumptions of `one_record` hold together**: Bald notes one copy with an address, and that copy is the record that the loader gets. -/
theorem record_holds (a : Std.U64) (sources : Sources) : ∃ slots of after done_, assign (.from [Example.copy] (by simp; scalar_tac)) sources = ok ((.Ok (slots,of),after)) ∧
    finish (.from [Example.copy] (by simp; scalar_tac)) (.from [slot] (by simp; scalar_tac),.from [0#usize] (by simp; scalar_tac),.from [a] (by simp; scalar_tac)) (.from [] (by simp)) false = ok done_ ∧
    ∃ c, done_.val[0]? = some c ∧ c.duplicate = false ∧ c.address = a := by
  obtain ⟨slots,of,after,run⟩ := assign_returns sources
  obtain ⟨done_,run2⟩ := finish_returns a (.from [] (by simp)) false
  have facts := CopyRooms.finished _ _ _ _ _ _ _ run2
  have zero {i : Nat} {T : Type} {x y : T} (h : [x][i]? = some y) : i = 0 ∧ y = x := by
    rcases i with _ | i <;> simp at h
    exact ⟨rfl,h.symm⟩
  have rooms : CopyRooms.Rooms [Example.source] [slot] [0#usize] := by
    refine ⟨rfl,fun i o h => ?_,fun i j x y h g => ?_,fun s r h => ?_⟩
    · obtain ⟨rfl,rfl⟩ := zero h
      exact ⟨0#usize,slot,rfl,rfl,Nat.le_refl _⟩
    · obtain ⟨p,rfl⟩ := zero h
      obtain ⟨q,rfl⟩ := zero g
      rw [p,q]
      exact iff_of_true rfl rfl
    · obtain ⟨rfl,rfl⟩ := zero h
      exact ⟨0#usize,rfl,rfl,fun _ _ => Nat.zero_le _,⟨Example.source,rfl,rfl,rfl,rfl⟩,0#usize,Example.source,rfl,rfl,rfl,rfl⟩
  have same {T : Type} (x : T) : (Slice.from [x] (by simp; scalar_tac) : Slice T).val = [x] := by simp
  simp only [same] at facts
  refine ⟨slots,of,after,done_,run,run2,?_⟩
  rcases CopyRooms.one_record (aliases := []) rooms rfl (fun s r h => ⟨r,h,rfl,rfl,rfl,rfl,Nat.le_refl _,.inl rfl,fun i x no => absurd no (Nat.not_lt_zero _)⟩) (copies := [Example.copy]) rfl facts.1 facts.2 (s := 0#usize) (r' := slot) rfl
      ⟨rfl,by simp [slot]⟩ with ⟨i,c,o,at_,here_,own,_⟩ | ⟨k,x,no,_⟩
  · obtain ⟨rfl,_⟩ := zero at_
    refine ⟨c,here_,own,?_⟩
    obtain ⟨c',x,told⟩ := facts.2 0 Example.copy rfl
    obtain rfl := Option.some.inj (here_.symm.trans x)
    obtain ⟨s,r,p,_,q,_⟩ := told.room
    obtain ⟨_,rfl⟩ := zero p
    exact (zero q).2
  · cases no
#print axioms threads_hold
#print axioms got_holds
#print axioms ifunc_holds
#print axioms plt_holds
#print axioms rooms_hold
#print axioms record_holds
end LayoutWitness
