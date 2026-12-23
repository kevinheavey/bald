import RelocRows
import FieldOverlap
import PcRebase

/-! When a section moves, the plan for its relocated fields is exact: there is one if and only if the records pair up,
every field stays inside both sections and no two overlap. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_patch_relocs RelocRows
namespace MovedFields
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Change := bald_elf_incr_route.Change

/-- The relocation type of a record. -/
def typeOf (r : Record) : Std.U32 := ⟨BitVec.ofNat 32 (Stub.unsigned ((r.val.drop 8).take 4))⟩

/-- The offset of a record's field. -/
def place (r : Record) : Nat := Stub.unsigned (r.val.take 8)

def word (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

theorem word_val {n : Nat} (h : n < 2 ^ 32) : (word n).val = n := Nat.mod_eq_of_lt h

theorem place_lt (r : Record) : place r < 2 ^ 64 := by
  have h := unsigned_lt (r.val.take 8)
  have len : r.val.length = 24 := r.property
  rw [List.length_take,len] at h; exact h

theorem type_val (r : Record) : (typeOf r).val = Stub.unsigned ((r.val.drop 8).take 4) := by
  have h := unsigned_lt ((r.val.drop 8).take 4)
  have len : r.val.length = 24 := r.property
  rw [List.length_take,List.length_drop,len] at h
  exact Nat.mod_eq_of_lt h

theorem need_some (a : bald_elf_types.Arch) (t : Std.U32) : ∃ n, need a t = ok n := by
  cases a <;> unfold need <;> first
    | exact ⟨_,rfl⟩
    | (dsimp only; split <;> first
       | exact ⟨_,rfl⟩
       | exact ⟨_,(Straight.pass rfl _).trans rfl⟩)

/-- What a record of this type needs, as the code tabulates it. -/
noncomputable def needs (a : bald_elf_types.Arch) (t : Std.U32) : Need := (need_some a t).choose

theorem need_total (a : bald_elf_types.Arch) (t : Std.U32) : need a t = ok (needs a t) := (need_some a t).choose_spec

def arm (a : bald_elf_types.Arch) : Bool := match a with
  | .Aarch64 => true
  | .Aarch64Be => true
  | _ => false

theorem arm_exact (a : bald_elf_types.Arch) : bald_elf_types.Arch.is_aarch64 a = ok (arm a) := by cases a <;> rfl

/-- Only AArch64 has branches to check. -/
theorem branch_arm (a : bald_elf_types.Arch) (t : Std.U32) (h : needs a t = .Branch) : arm a = true := by
  have run := need_total a t
  rw [h] at run
  cases a <;> first
    | rfl
    | (exfalso
       unfold need at run
       dsimp only at run
       first
       | (simp at run; done)
       | (split at run <;> simp at run))

/-- The bytes that a field covers. -/
def size : PatchReloc → Nat
  | .Abs .B2 | .Pc .B2 | .Fixed .B2 => 2
  | .Abs .B4 | .Pc .B4 | .Fixed .B4 | .Branch26 _ => 4
  | .Abs .B8 | .Pc .B8 | .Fixed .B8 => 8
  | .Fixed .B1 => 1

theorem size_exact (r : PatchReloc) : ∃ w, PatchReloc.width r = ok w ∧ w.val = size r := by
  cases r with
  | Abs w => cases w <;> exact ⟨_,rfl,rfl⟩
  | Pc w => cases w <;> exact ⟨_,rfl,rfl⟩
  | Fixed w => cases w <;> exact ⟨_,rfl,rfl⟩
  | Branch26 b => exact ⟨_,rfl,rfl⟩

theorem size_bounds (r : PatchReloc) : 0 < size r ∧ size r ≤ 8 := by
  cases r with
  | Abs w => cases w <;> decide
  | Pc w => cases w <;> decide
  | Fixed w => cases w <;> decide
  | Branch26 b => simp [size]

/-- The field is inside the old section's room and the new section, at 32-bit offsets. -/
def Inside (s : Section) (o n : Record) (r : PatchReloc) : Prop :=
  place o + size r ≤ s.capacity.val ∧ place n + size r ≤ s.size.val ∧ place o < 2 ^ 32 ∧ place n < 2 ^ 32

def put (o n : Record) (r : PatchReloc) : RelocTransplant := ⟨word (place o),word (place n),r⟩

/-- Type, symbol and addend agree. -/
def Same (o n : Record) : Prop := o.val.drop 8 = n.val.drop 8

/-- An x86-64 call or jump changed between PC32 and PLT32. -/
def Switch (a : bald_elf_types.Arch) (o n : Record) : Prop :=
  a = .X86_64 ∧ o.val.drop 12 = n.val.drop 12 ∧ typeOf o ≠ typeOf n ∧ (typeOf o).val ∈ [2,4] ∧ (typeOf n).val ∈ [2,4]

/-- A pair of records that lets its field move. -/
def Moves (s : Section) (o n : Record) : Prop :=
  (Same o n ∨ Switch s.arch o n) ∧ match needs s.arch (typeOf o) with
    | .Nothing => True
    | .Field r => Inside s o n r
    | _ => False

/-- The field of a pair of records. -/
noncomputable def field (s : Section) (o n : Record) : Option RelocTransplant :=
  match needs s.arch (typeOf o) with
  | .Field r => some (put o n r)
  | _ => none

def change (s : Section) (k : Nat) : Change := ⟨s.blob_offset,s.index,word k⟩

/-! ### Reading a record -/

theorem cut (r : Record) (i n : Std.Usize) (fits : i.val + n.val ≤ 24) :
    ∃ v : Slice Std.U8, bald_binary_read.slice r.to_slice i n = ok (some v) ∧ v.val = (r.val.drop i.val).take n.val := by
  have len : r.val.length = 24 := r.property
  have mx := r.to_slice.property
  rw [Array.val_to_slice] at mx
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none => rw [h] at add; simp at add; omega
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    have fit : i.val + n.val ≤ r.val.length := by omega
    simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch,core.option.FromResidual.from_residual,eq,fits,fit,len,
      core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,List.slice]

theorem read32 (r : Record) : bald_binary_read.read_u32_le r.to_slice 8#usize = ok (some (typeOf r)) := by
  obtain ⟨v,run,is⟩ := cut r 8#usize 4#usize (by decide)
  have len : r.val.length = 24 := r.property
  obtain ⟨a,try_,ia⟩ := Stub.array (n := 4#usize) v (by rw [is]; simp [len])
  have e : core.num.U32.from_le_bytes a = typeOf r := UScalar.eq_of_val_eq (by rw [Stub.word32,ia,is,type_val]; rfl)
  simp only [bald_binary_read.read_u32_le,run,core.option.Try.branch,try_,core.result.Result.ok,lift,bind_ok,bind_tc_ok,e]

theorem read64 (r : Record) : ∃ v, bald_binary_read.read_u64_le r.to_slice 0#usize = ok (some v) ∧ v.val = place r := by
  obtain ⟨v,run,is⟩ := cut r 0#usize 8#usize (by decide)
  have len : r.val.length = 24 := r.property
  obtain ⟨a,try_,ia⟩ := Stub.array (n := 8#usize) v (by rw [is]; simp [len])
  refine ⟨core.num.U64.from_le_bytes a,?_,by rw [Stub.word64,ia,is]; rfl⟩
  simp only [bald_binary_read.read_u64_le,run,core.option.Try.branch,try_,core.result.Result.ok,lift,bind_ok,bind_tc_ok]

/-- The sum of a checked addition. -/
theorem sum (x : Std.U64) (w : Std.U8) : ∃ o, Std.U64.checked_add x (core.convert.num.FromU64U8.from w) = o ∧
    match o with
    | none => 2 ^ 64 ≤ x.val + w.val
    | some z => z.val = x.val + w.val := by
  have add := Std.U64.checked_add_bv_spec x (core.convert.num.FromU64U8.from w)
  have e : (core.convert.num.FromU64U8.from w).val = w.val := by simp
  refine ⟨_,rfl,?_⟩
  cases h : Std.U64.checked_add x (core.convert.num.FromU64U8.from w) with
  | none => rw [h] at add; simp at add; simp; scalar_tac
  | some z => rw [h] at add; have := add.2.1; simp only; omega

theorem narrow (x : Std.U64) : core.convert.num.TryFromU32U64.try_from x = ok (if x.val < 2 ^ 32 then .Ok (word x.val) else .Err ()) := by
  by_cases h : x.val < 2 ^ 32
  · have small : x.val ≤ UScalar.max .U32 := by scalar_tac
    rw [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,ite_eq_left small,ite_eq_left h]
    refine congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq ?_)
    rw [UScalar.cast_val_eq,word_val h]; exact Nat.mod_eq_of_lt h
  · have large : ¬ x.val ≤ UScalar.max .U32 := by scalar_tac
    rw [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,ite_eq_right large,ite_eq_right h]

open Classical in
theorem moved_exact (s : Section) (o n : Record) (r : PatchReloc) :
    moved s o n r = ok (if Inside s o n r then some (put o n r) else none) := by
  obtain ⟨x,rx,xv⟩ := read64 o
  obtain ⟨y,ry,yv⟩ := read64 n
  obtain ⟨w,rw_,wv⟩ := size_exact r
  obtain ⟨a,ra,av⟩ := sum x w
  obtain ⟨b,rb,bv⟩ := sum y w
  have cap := s.capacity.hBounds
  have len := s.size.hBounds
  unfold moved
  simp only [lift,rx,ry,rw_,ra,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  cases a with
  | none =>
    rw [ite_eq_right]
    · simp only [bind_ok,bind_tc_ok]
    · intro h; have := h.1; simp at av; scalar_tac
  | some a =>
    simp only at av
    simp only [bind_ok,bind_tc_ok]
    by_cases c : a.val > s.capacity.val
    · rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr c),ite_eq_right (fun h => by have := h.1; omega)]
    rw [ite_eq_right (fun h => c ((UScalar.lt_equiv _ _).mp h))]
    simp only [rb,bind_ok,bind_tc_ok]
    cases b with
    | none =>
      rw [ite_eq_right]
      · simp only [bind_ok,bind_tc_ok]
      · intro h; have := h.2.1; simp at bv; scalar_tac
    | some b =>
      simp only at bv
      simp only [bind_ok,bind_tc_ok]
      by_cases d : b.val > s.size.val
      · rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr d),ite_eq_right (fun h => by have := h.2.1; omega)]
      rw [ite_eq_right (fun h => d ((UScalar.lt_equiv _ _).mp h))]
      simp only [narrow,xv,yv,core.result.Result.ok,bind_ok,bind_tc_ok]
      by_cases e : place o < 2 ^ 32
      swap
      · have h : ¬ Inside s o n r := fun h => e h.2.2.1
        simp only [e,h,ite_false,bind_ok,bind_tc_ok]
      by_cases f : place n < 2 ^ 32
      swap
      · have h : ¬ Inside s o n r := fun h => f h.2.2.2
        simp only [e,f,h,ite_true,ite_false,bind_ok,bind_tc_ok]
      have h : Inside s o n r := ⟨by omega,by omega,e,f⟩
      simp only [e,f,h,ite_true,bind_ok,bind_tc_ok,put]

/-! ### Comparing a pair -/

theorem tail (r : Record) (a : Std.Usize) (le : a.val ≤ 24) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) r ⟨a,24#usize⟩ = ok s ∧
      s.val = r.val.drop a.val := by
  obtain ⟨s,run,is⟩ := range r a 24#usize le (Nat.le_refl _)
  have len : r.val.length = 24 := r.property
  refine ⟨s,run,?_⟩
  rw [is]; exact List.take_of_length_le (by rw [List.length_drop,len]; exact Nat.le_refl _)

open Classical in
theorem differ (o n : Record) (a b : Slice Std.U8) (ha : a.val = o.val.drop 8) (hb : b.val = n.val.drop 8) :
    core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (decide (¬ Same o n)) := by
  simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,slices_eq,ha,hb,bind_ok,bind_tc_ok,Same]
  by_cases h : o.val.drop 8 = n.val.drop 8 <;> simp [h]

theorem kind_read (r : Record) :
    bald_elf_incr_route.equivalent.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU824U32.call () r = ok (typeOf r) := by
  obtain ⟨v,run,is⟩ := range r 8#usize 12#usize (by decide) (by decide)
  have len : r.val.length = 24 := r.property
  obtain ⟨a,try_,ia⟩ := Stub.array (n := 4#usize) v (by rw [is]; simp [len])
  have e : core.num.U32.from_le_bytes a = typeOf r := UScalar.eq_of_val_eq (by rw [Stub.word32,ia,is,type_val]; rfl)
  simp only [bald_elf_incr_route.equivalent.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU824U32.call,run,try_,
    core.result.Result.expect,bind_ok,bind_tc_ok,e]

theorem route (v : Std.U32) : (match v with
      | 2#uscalar => ok true
      | 4#uscalar => ok true
      | _ => ok false) = ok (decide (v.val ∈ [2,4])) := by
  split <;> first
    | rfl
    | (rename_i h2 h4
       refine congrArg ok (decide_eq_false ?_).symm
       intro k
       simp only [List.mem_cons,List.not_mem_nil,or_false] at k
       rcases k with k | k
       · exact h2 (UScalar.eq_of_val_eq k)
       · exact h4 (UScalar.eq_of_val_eq k))

theorem arch_eq (a : bald_elf_types.Arch) :
    bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq a .X86_64 = ok (match a with | .X86_64 => true | _ => false) := by
  cases a <;> simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]

open Classical in
theorem equivalent_exact (a : bald_elf_types.Arch) (o n : Record) : bald_elf_incr_route.equivalent a o n = ok (decide (Switch a o n)) := by
  obtain ⟨s,cs,is⟩ := tail o 12#usize (by decide)
  obtain ⟨t,ct,it⟩ := tail n 12#usize (by decide)
  have is : s.val = o.val.drop 12 := is
  have it : t.val = n.val.drop 12 := it
  unfold bald_elf_incr_route.equivalent
  simp only [arch_eq,bind_ok,bind_tc_ok]
  by_cases x : a = .X86_64
  swap
  · rw [decide_eq_false (fun h => x h.1)]
    cases a <;> first | rfl | exact absurd rfl x
  subst x
  simp only [ite_true,cs,ct,slices_eq,is,it,bind_ok,bind_tc_ok]
  by_cases p : o.val.drop 12 = n.val.drop 12
  swap
  · have h : ¬ Switch .X86_64 o n := fun h => p h.2.1
    simp only [p,h,decide_false,Bool.false_eq_true,ite_false]
  simp only [p,decide_true,ite_true,kind_read,bind_ok,bind_tc_ok]
  by_cases q : typeOf o = typeOf n
  · have h : ¬ Switch .X86_64 o n := fun h => h.2.2.1 q
    simp only [q,h,decide_false,bne_self_eq_false,Bool.false_eq_true,ite_false]
  have q' : (typeOf o != typeOf n) = true := bne_iff_ne.mpr q
  simp only [q',ite_true]
  refine (Straight.pass (route _) _).trans ?_
  by_cases u : (typeOf o).val ∈ [2,4]
  swap
  · rw [decide_eq_false u,decide_eq_false (fun h => u h.2.2.2.1)]; rfl
  rw [decide_eq_true u]
  refine Eq.trans (b := ok (decide ((typeOf n).val ∈ [2,4]))) (route _) ?_
  refine congrArg ok (decide_eq_decide.mpr ⟨fun h => ⟨rfl,p,q,u,h⟩,fun h => h.2.2.2.2⟩)

/-! ### One step of the scan -/

theorem ordinal (k : Std.Usize) : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from k =
    ok (if k.val < 2 ^ 32 then .Ok (word k.val) else .Err ()) := by
  by_cases h : k.val < 2 ^ 32
  · have small : k.val ≤ UScalar.max .U32 := by scalar_tac
    rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,ite_eq_left small,ite_eq_left h]
    refine congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq ?_)
    rw [UScalar.cast_val_eq,word_val h]; exact Nat.mod_eq_of_lt h
  · have large : ¬ k.val ≤ UScalar.max .U32 := by scalar_tac
    rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,ite_eq_right large,ite_eq_right h]

abbrev Step := ControlFlow (Rows × alloc.vec.Vec Change × alloc.vec.Vec RelocTransplant) (Option (Option Plan))

/-- What the loop does with a pair once its symbol and addend agree. -/
def record (s : Section) (body : Option (Slice Std.U8)) (it : Rows) (rc : alloc.vec.Vec Change) (ts : alloc.vec.Vec RelocTransplant)
    (o n : Record) : Result Step := do
  let s2 ← lift (Array.to_slice o)
  let o2 ← bald_binary_read.read_u32_le s2 8#usize
  let cf ← core.option.Try.branch o2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n1 ← need s.arch val
    match n1 with
    | Need.Nothing => ok (cont (it, rc, ts))
    | Need.Field field =>
      let o3 ← moved s o n field
      let cf1 ← core.option.Try.branch o3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let transplants1 ← alloc.vec.Vec.push ts val1
        ok (cont (it, rc, transplants1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o4 ← core.option.FromResidual.from_residual (Option Plan) residual
        ok (done o4)
    | Need.Branch =>
      let field ← branch s o n body
      match field with
      | none =>
        let b1 ← bald_elf_types.Arch.is_aarch64 s.arch
        let o3 ← core.bool.Bool.then_some b1 none
        ok (done o3)
      | some field1 =>
        let o3 ← moved s o n field1
        let cf1 ← core.option.Try.branch o3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let transplants1 ← alloc.vec.Vec.push ts val1
          ok (cont (it, rc, transplants1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o4 ← core.option.FromResidual.from_residual (Option Plan) residual
          ok (done o4)
    | Need.Window =>
      let b1 ← bald_elf_types.Arch.is_aarch64 s.arch
      let o3 ← core.bool.Bool.then_some b1 none
      ok (done o3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o3 ← core.option.FromResidual.from_residual (Option Plan) residual
    ok (done o3)

/-- On AArch64, a pair that needs neither a branch nor an instruction window. -/
def Scalar (s : Section) (o : Record) : Prop :=
  arm s.arch = true → needs s.arch (typeOf o) ≠ .Branch ∧ needs s.arch (typeOf o) ≠ .Window

/-- The type lets the field move. -/
def Fits (s : Section) (o n : Record) : Prop :=
  match needs s.arch (typeOf o) with
  | .Nothing => True
  | .Field r => Inside s o n r
  | _ => False

theorem record_exact (s : Section) (body : Option (Slice Std.U8)) (it : Rows) (rc : alloc.vec.Vec Change) (ts : alloc.vec.Vec RelocTransplant)
    (o n : Record) (scalar : Scalar s o) (room : ts.val.length < Std.Usize.max) :
    ∃ out, record s body it rc ts o n = ok out ∧ match out with
      | .done r => r = none ∧ ¬ Fits s o n
      | .cont (it',rc',ts') => it' = it ∧ rc' = rc ∧ Fits s o n ∧ ts'.val = ts.val ++ (field s o n).toList := by
  unfold record
  simp only [lift,read32,need_total,moved_exact,arm_exact,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  unfold Fits field
  cases h : needs s.arch (typeOf o) with
  | Nothing => exact ⟨_,rfl,rfl,rfl,trivial,by simp⟩
  | Field r =>
    simp only
    by_cases i : Inside s o n r
    · obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec ts (put o n r) room)
      simp only [i,ite_true,push,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,rfl,rfl,trivial,by simp [is]⟩
    · simp only [i,ite_false,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,rfl,not_false⟩
  | Branch => exact absurd h (scalar (branch_arm _ _ h)).1
  | Window =>
    have a : arm s.arch = false := by
      cases a : arm s.arch
      · rfl
      · exact absurd h (scalar a).2
    simp only [a]
    exact ⟨.done none,(Straight.pass rfl _).trans rfl,rfl,not_false⟩

theorem step_exact (s : Section) (body : Option (Slice Std.U8)) (olds news : Slice Record) (k : Std.Usize) (rc : alloc.vec.Vec Change)
    (ts : alloc.vec.Vec RelocTransplant) (ho : k.val < olds.val.length) (hn : k.val < news.val.length)
    (scalar : Scalar s olds.val[k.val]) (rt : ts.val.length ≤ k.val) (rr : rc.val.length ≤ k.val) :
    ∃ j out, j.val = k.val + 1 ∧ scalar_plan_loop.body s body (at_ olds news k) rc ts = ok out ∧ match out with
      | .done r => r = none ∧ ¬ (Moves s olds.val[k.val] news.val[k.val] ∧ (Same olds.val[k.val] news.val[k.val] ∨ k.val < 2 ^ 32))
      | .cont (it,rc',ts') => it = at_ olds news j ∧ Moves s olds.val[k.val] news.val[k.val] ∧
          (Same olds.val[k.val] news.val[k.val] ∨ k.val < 2 ^ 32) ∧
          (∃ c, (Same olds.val[k.val] news.val[k.val] ∧ c = [] ∨ ¬ Same olds.val[k.val] news.val[k.val] ∧ c = [change s k.val]) ∧ rc'.val = rc.val ++ c) ∧
          ts'.val = ts.val ++ (field s olds.val[k.val] news.val[k.val]).toList := by
  obtain ⟨j,ij,next⟩ := next_row olds news k ho hn
  have cap := olds.property
  generalize olds.val[k.val] = o at next scalar ⊢
  generalize news.val[k.val] = n at next ⊢
  obtain ⟨a,ca,ia⟩ := tail o 8#usize (by decide)
  obtain ⟨b,cb,ib⟩ := tail n 8#usize (by decide)
  have ne := differ o n a b ia ib
  refine ⟨j,?_⟩
  by_cases same : Same o n
  · obtain ⟨out,run,is⟩ := record_exact s body (at_ olds news j) rc ts o n scalar (by omega)
    refine ⟨out,ij,?_,?_⟩
    · unfold scalar_plan_loop.body
      simp only [next,uncurry,ca,cb,ne,same,not_true,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
      exact run
    · cases out with
      | done r => exact ⟨is.1,fun h => is.2 h.1.2⟩
      | cont x => exact ⟨is.1,⟨.inl same,is.2.2.1⟩,.inl same,⟨[],.inl ⟨same,rfl⟩,by simp [is.2.1]⟩,is.2.2.2⟩
  by_cases sw : Switch s.arch o n
  swap
  · refine ⟨.done none,ij,?_,rfl,fun h => h.1.1.elim same sw⟩
    unfold scalar_plan_loop.body
    simp only [next,uncurry,ca,cb,ne,same,not_false_iff,decide_true,ite_true,equivalent_exact,sw,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  by_cases small : k.val < 2 ^ 32
  swap
  · refine ⟨.done none,ij,?_,rfl,fun h => h.2.elim same small⟩
    unfold scalar_plan_loop.body
    simp only [next,uncurry,ca,cb,ne,same,not_false_iff,decide_true,ite_true,equivalent_exact,sw,ordinal,small,ite_false,
      core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
  obtain ⟨v,push,iv⟩ := Straight.result (alloc.vec.Vec.push_spec rc (change s k.val) (by omega))
  obtain ⟨out,run,is⟩ := record_exact s body (at_ olds news j) v ts o n scalar (by omega)
  refine ⟨out,ij,?_,?_⟩
  · unfold scalar_plan_loop.body
    simp only [next,uncurry,ca,cb,ne,same,not_false_iff,decide_true,ite_true,equivalent_exact,sw,ordinal,small,
      core.result.Result.ok,core.option.Try.branch,bind_ok,bind_tc_ok]
    exact (Straight.pass push _).trans run
  · cases out with
    | done r => exact ⟨is.1,fun h => is.2 h.1.2⟩
    | cont x => exact ⟨is.1,⟨.inr sw,is.2.2.1⟩,.inr small,⟨[change s k.val],.inr ⟨same,rfl⟩,by simp [is.2.1,iv]⟩,is.2.2.2⟩

/-! ### Overlap -/

def ClearAt (at_ : RelocTransplant → Std.U32) (a b : RelocTransplant) : Prop :=
  (at_ a).val + size a.reloc ≤ (at_ b).val ∨ (at_ b).val + size b.reloc ≤ (at_ a).val

/-- No two fields overlap, at their old or at their new offsets. -/
def Apart (l : List RelocTransplant) : Prop := l.Pairwise (ClearAt (·.old_offset)) ∧ l.Pairwise (ClearAt (·.new_offset))

/-- A field as the overlap test sees it. -/
noncomputable def range_ (at_ : RelocTransplant → Std.U32) (t : RelocTransplant) : FieldOverlap.Field :=
  (core.convert.num.FromU64U32.from (at_ t),core.convert.num.FromU64U8.from (size_exact t.reloc).choose)

theorem range_vals (at_ : RelocTransplant → Std.U32) (t : RelocTransplant) :
    (range_ at_ t).1.val = (at_ t).val ∧ (range_ at_ t).2.val = size t.reloc := by
  have h := (size_exact t.reloc).choose_spec.2
  constructor
  · simp [range_]
  · simp [range_,h]

open Classical in
theorem apart_at (at_ : RelocTransplant → Std.U32) (F : core.ops.function.FnMut Unit RelocTransplant (Std.U64 × Std.U64)) (cl : core.clone.Clone Unit)
    (call : ∀ t, F.call_mut () t = ok (range_ at_ t,())) (copy : cl.clone () = ok ()) (s : Slice RelocTransplant) :
    bald_input_cache_fingerprint.fields.independent
      (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter RelocTransplant) F)
      (core.clone.CloneMap (core.clone.CloneSliceIter RelocTransplant) cl) ⟨⟨s,0⟩,()⟩ = ok (decide (s.val.Pairwise (ClearAt at_))) := by
  have walk := (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0).map F () (range_ at_) (fun t _ => call t)
  rw [FieldOverlap.overlap_exact _ _ _ _ walk (by simp)
    (fun a m => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
      rw [(range_vals at_ t).2]; exact (size_bounds _).1)
    (fun a m => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
      rw [(range_vals at_ t).1,(range_vals at_ t).2]
      have := (size_bounds t.reloc).2
      have := (at_ t).hBounds
      scalar_tac)
    (core.iter.adapters.map.Map.clone_eq _ _ _ rfl copy)]
  refine congrArg ok (decide_eq_decide.mpr ?_)
  rw [List.drop_zero,List.pairwise_map]
  have e : ∀ a b, FieldOverlap.Clear (range_ at_ a) (range_ at_ b) ↔ ClearAt at_ a b := fun a b => by
    simp only [FieldOverlap.Clear,ClearAt,range_vals]
  simp only [e]

open Classical in
theorem separate_exact (s : Slice RelocTransplant) : separate s = ok (decide (Apart s.val)) := by
  have call (at_ : RelocTransplant → Std.U32) (t : RelocTransplant) : PatchReloc.width t.reloc = ok (size_exact t.reloc).choose :=
    (size_exact t.reloc).choose_spec.1
  have a := apart_at (·.old_offset) separate.closure.Insts.CoreOpsFunctionFnMutTupleShared1RelocTransplantPairU64U64 separate.closure.Insts.CoreCloneClone
    (fun t => (Straight.pass rfl _).trans ((Straight.pass (call (·.old_offset) t) _).trans ((Straight.pass rfl _).trans rfl))) rfl s
  have b := apart_at (·.new_offset) separate.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1RelocTransplantPairU64U64 separate.closure_1.Insts.CoreCloneClone
    (fun t => (Straight.pass rfl _).trans ((Straight.pass (call (·.new_offset) t) _).trans ((Straight.pass rfl _).trans rfl))) rfl s
  unfold separate
  refine (Straight.pass (x := (⟨s,0⟩ : core.slice.iter.Iter RelocTransplant)) rfl _).trans ((Straight.pass (x := (⟨⟨s,0⟩,()⟩ : core.iter.adapters.map.Map (core.slice.iter.Iter RelocTransplant) Unit)) rfl _).trans ((Straight.pass a _).trans ?_))
  by_cases p : s.val.Pairwise (ClearAt (·.old_offset))
  · rw [ite_eq_left (decide_eq_true p)]
    refine (Straight.pass (x := (⟨⟨s,0⟩,()⟩ : core.iter.adapters.map.Map (core.slice.iter.Iter RelocTransplant) Unit)) rfl _).trans (b.trans (congrArg ok (decide_eq_decide.mpr ⟨fun h => ⟨p,h⟩,fun h => h.2⟩)))
  · rw [ite_eq_right (by simpa using p)]
    exact congrArg ok (decide_eq_false (fun h => p h.1)).symm

/-! ### The whole plan -/

/-- The fields of the pairs that have one. -/
noncomputable def fields (s : Section) (rows : List (Record × Record)) : List RelocTransplant := rows.filterMap fun p => field s p.1 p.2

open Classical in
/-- A change of route for each pair whose types differ, with its number. -/
noncomputable def changes (s : Section) : Nat → List (Record × Record) → List Change
  | _, [] => []
  | k, p :: rest => (if Same p.1 p.2 then [] else [change s k]) ++ changes s (k + 1) rest

/-- Every number of a change fits 32 bits. -/
def Numbered : Nat → List (Record × Record) → Prop
  | _, [] => True
  | k, p :: rest => (Same p.1 p.2 ∨ k < 2 ^ 32) ∧ Numbered (k + 1) rest

/-- The plan for these pairs after the ones before them, or none. -/
def Right (s : Section) (k : Nat) (rows : List (Record × Record)) (rc : List Change) (ts : List RelocTransplant) : Option (Option Plan) → Prop
  | none => ¬ ((∀ p ∈ rows, Moves s p.1 p.2) ∧ Numbered k rows ∧ Apart (ts ++ fields s rows))
  | some none => False
  | some (some p) => (∀ p ∈ rows, Moves s p.1 p.2) ∧ Numbered k rows ∧ Apart (ts ++ fields s rows) ∧
      p.transplants.val = ts ++ fields s rows ∧ p.route_changes.val = rc ++ changes s k rows

theorem scan (s : Section) (body : Option (Slice Std.U8)) (olds news : Slice Record) (same : olds.val.length = news.val.length)
    (scalar : ∀ o ∈ olds.val, Scalar s o) (left : Nat) : ∀ (k : Std.Usize) (rc : alloc.vec.Vec Change) (ts : alloc.vec.Vec RelocTransplant),
      olds.val.length - k.val = left → rc.val.length ≤ k.val → ts.val.length ≤ k.val →
      ∃ r, scalar_plan_loop (at_ olds news k) s body rc ts = ok r ∧ Right s k.val ((olds.val.zip news.val).drop k.val) rc.val ts.val r := by
  induction left with
  | zero =>
    intro k rc ts left _ _
    have past : ¬ k.val < olds.val.length := by omega
    have none_ : (olds.val.zip news.val).drop k.val = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
    rw [none_]
    have sep := separate_exact (alloc.vec.Vec.deref ts)
    have e : (alloc.vec.Vec.deref ts).val = ts.val := by simp [alloc.vec.Vec.deref]
    rw [e] at sep
    unfold scalar_plan_loop
    rw [loop.eq_def]
    by_cases ap : Apart ts.val
    · have step : scalar_plan_loop.body s body (at_ olds news k) rc ts = ok (.done (some (some ⟨ts,rc⟩))) := by
        unfold scalar_plan_loop.body
        simp only [next_end olds news k past,uncurry,sep,ap,decide_true,ite_true,bind_ok,bind_tc_ok]
      refine ⟨some (some ⟨ts,rc⟩),by simp only [step,bind_ok],?_⟩
      simp [Right,Numbered,fields,changes,ap]
    · have step : scalar_plan_loop.body s body (at_ olds news k) rc ts = ok (.done none) := by
        unfold scalar_plan_loop.body
        simp only [next_end olds news k past,uncurry,sep,ap,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
      refine ⟨none,by simp only [step,bind_ok],?_⟩
      simp [Right,Numbered,fields,ap]
  | succ left ih =>
    intro k rc ts hl hrc hts
    have ho : k.val < olds.val.length := by omega
    have hn : k.val < news.val.length := by omega
    have rows : (olds.val.zip news.val).drop k.val = (olds.val[k.val],news.val[k.val]) :: (olds.val.zip news.val).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega),List.getElem_zip]
    obtain ⟨j,out,ij,step,is⟩ := step_exact s body olds news k rc ts ho hn (scalar _ (List.getElem_mem ho)) hts hrc
    rw [rows]
    generalize olds.val[k.val] = o at is ⊢
    generalize news.val[k.val] = n at is ⊢
    unfold scalar_plan_loop
    rw [loop.eq_def]
    cases out with
    | done r =>
      refine ⟨r,by simp only [step,bind_ok],?_⟩
      obtain ⟨rfl,bad⟩ := is
      exact fun h => bad ⟨h.1 (o,n) (by simp),h.2.1.1⟩
    | cont x =>
      obtain ⟨it,rc',ts'⟩ := x
      obtain ⟨rfl,moves,num,⟨c,hc,irc⟩,its⟩ := is
      have c1 : c.length ≤ 1 := by rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
      have f1 : (field s o n).toList.length ≤ 1 := by cases field s o n <;> simp
      obtain ⟨r,run,right⟩ := ih j rc' ts' (by omega) (by rw [irc,List.length_append]; omega) (by rw [its,List.length_append]; omega)
      refine ⟨r,by simp only [step,bind_ok]; exact run,?_⟩
      have hf : ts'.val ++ fields s ((olds.val.zip news.val).drop (k.val + 1)) =
          ts.val ++ fields s ((o,n) :: (olds.val.zip news.val).drop (k.val + 1)) := by
        rw [its,List.append_assoc]
        refine congrArg (ts.val ++ ·) ?_
        cases h : field s o n <;> simp [fields,h]
      have hc' : rc'.val ++ changes s (k.val + 1) ((olds.val.zip news.val).drop (k.val + 1)) =
          rc.val ++ changes s k.val ((o,n) :: (olds.val.zip news.val).drop (k.val + 1)) := by
        rw [irc,List.append_assoc,changes]
        rcases hc with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> simp [h]
      rw [ij] at right
      cases r with
      | none =>
        intro h
        exact right ⟨fun p m => h.1 p (List.mem_cons_of_mem _ m),h.2.1.2,hf ▸ h.2.2⟩
      | some r =>
        cases r with
        | none => exact right
        | some p =>
          obtain ⟨a,b,c,d,e⟩ := right
          refine ⟨fun p m => ?_,⟨num,b⟩,hf ▸ c,hf ▸ d,hc' ▸ e⟩
          rcases List.mem_cons.mp m with rfl | m
          · exact moves
          · exact a p m

/-- For tables of any size, there is a plan exactly when each pair of records lets its field move, the changed ones can be
numbered, and no two fields overlap. It holds each field with its old and new offsets, and each change of route. On AArch64
this is for tables without branches and instruction windows. -/
theorem plan_exact (s : Section) (body : Option (Slice Std.U8)) (old new : Slice Std.U8) (olds news : Slice Record)
    (ho : old.val = olds.val.flatMap (·.val)) (hn : new.val = news.val.flatMap (·.val)) (same : olds.val.length = news.val.length)
    (scalar : ∀ o ∈ olds.val, Scalar s o) :
    ∃ r, scalar_plan s old new body = ok r ∧ Right s 0 (olds.val.zip news.val) [] [] r := by
  have length (xs : List Record) : (xs.flatMap (·.val)).length = 24 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have : x.val.length = 24 := x.property
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,this]; omega
  have lo : old.val.length = 24 * olds.val.length := by rw [ho,length]
  have ln : new.val.length = 24 * news.val.length := by rw [hn,length]
  obtain ⟨r,run,is⟩ := scan s body olds news same scalar _ 0#usize (alloc.vec.Vec.new Change) (alloc.vec.Vec.new RelocTransplant) rfl
    (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨r,?_,is⟩
  have lens : (Slice.len old != Slice.len new) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq; change old.val.length = new.val.length; omega
  have whole : core.num.Usize.is_multiple_of (Slice.len old) 24#usize = ok true := by
    change ok (old.val.length % 24 == 0) = _; rw [lo]; simp
  have iter : core.slice.Slice.iter olds = ok ⟨olds,0⟩ := rfl
  have zip : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter Record)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Record) ⟨olds,0⟩ news = ok ⟨⟨olds,0⟩,⟨news,0⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have count : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter Record) (core.iter.traits.iterator.IteratorSliceIter Record)) ⟨⟨olds,0⟩,⟨news,0⟩⟩ =
      ok (at_ olds news 0#usize) := rfl
  have big : 24 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨q,div,_⟩ : ∃ q, (Slice.len old / 24#usize : Result Std.Usize) = ok q ∧ True := by
    obtain ⟨q,h,_⟩ := Straight.result (Std.Usize.div_spec (Slice.len old) (y := 24#usize) (by decide))
    exact ⟨q,h,trivial⟩
  unfold scalar_plan
  simp only [lens,whole,iter,zip,count,div,Bool.false_eq_true,ite_false,ite_true,core.slice.Slice.as_chunks.exact 24#usize old olds (by decide) ho,
    core.slice.Slice.as_chunks.exact 24#usize new news (by decide) hn,uncurry,bind_ok,bind_tc_ok]
  exact run

/-- Tables of unequal length or with part of a record have no plan. -/
theorem plan_refused (s : Section) (body : Option (Slice Std.U8)) (old new : Slice Std.U8)
    (bad : old.val.length ≠ new.val.length ∨ old.val.length % 24 ≠ 0) : scalar_plan s old new body = ok none := by
  unfold scalar_plan
  by_cases l : old.val.length = new.val.length
  swap
  · have lens : (Slice.len old != Slice.len new) = true := bne_iff_ne.mpr fun h => l (congrArg UScalar.val h)
    simp only [lens,ite_true]
  · have lens : (Slice.len old != Slice.len new) = false := by
      rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq l
    have whole : core.num.Usize.is_multiple_of (Slice.len old) 24#usize = ok false := by
      change ok (old.val.length % 24 == 0) = _
      rw [beq_eq_false_iff_ne.mpr (bad.resolve_left (fun h => h l))]
    simp only [lens,whole,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]

/-- The x86-64 types whose field moves, and how. A branch or call is PC-relative like its data twin. -/
theorem x86_64_needs (t : Std.U32) : needs .X86_64 t =
    if t.val = 0 then .Nothing
    else if t.val = 1 then .Field (.Abs .B8)
    else if t.val ∈ [10,11] then .Field (.Abs .B4)
    else if t.val ∈ [2,4] then .Field (.Pc .B4)
    else if t.val = 24 then .Field (.Pc .B8)
    else .Window := by
  have run := need_total .X86_64 t
  unfold need at run
  dsimp only at run
  split at run <;> first
    | (simp at run; rw [← run]; rfl)
    | (rename_i h0 h1 h10 h11 h2 h4 h24
       simp at run
       have ne {n : Nat} (u : Std.U32) (e : u.val = n) (h : t = u → False) : ¬ t.val = n := fun k => h (UScalar.eq_of_val_eq (k.trans e.symm))
       rw [← run]
       simp only [ne (n := 0) 0#u32 rfl h0,ne (n := 1) 1#u32 rfl h1,ne (n := 10) 10#u32 rfl h10,ne (n := 11) 11#u32 rfl h11,ne (n := 2) 2#u32 rfl h2,ne (n := 4) 4#u32 rfl h4,ne (n := 24) 24#u32 rfl h24,
         List.mem_cons,List.not_mem_nil,or_false,ite_false])

#print axioms plan_exact
#print axioms plan_refused
#print axioms x86_64_needs
end MovedFields
