import EhFrameCollect
import FrameGather
import LoopRounds
import Straight

/-! Which records of one input section the collector gets: its CIE, and in order each FDE whose function stays. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_collect
namespace FrameParse
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {I O C K : Type}

theorem thin {v : Std.Usize} (h : v.val < 2^32) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok (.Ok (UScalar.cast .U32 v)) ∧
      (UScalar.cast .U32 v : Std.U32).val = v.val := by
  have le : v.val ≤ Std.U32.max := by scalar_tac
  obtain ⟨r,run,fits,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec v)
  obtain ⟨x,rfl,is⟩ := fits le
  have same : (UScalar.cast .U32 v : Std.U32).val = v.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  exact ⟨by rw [run,UScalar.eq_of_val_eq (is.trans same.symm)],same⟩

theorem thin64 {v : Std.U64} (h : v.val < 2^32) :
    core.convert.num.TryFromU32U64.try_from v = ok (.Ok (UScalar.cast .U32 v)) ∧ (UScalar.cast .U32 v : Std.U32).val = v.val := by
  have le : v.val ≤ Std.U32.max := by scalar_tac
  obtain ⟨r,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  obtain ⟨x,rfl,is⟩ := fits le
  have same : (UScalar.cast .U32 v : Std.U32).val = v.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  exact ⟨by rw [run,UScalar.eq_of_val_eq (is.trans same.symm)],same⟩

/-- The record from `start` to `stop`. -/
def record (start stop : Std.Usize) (key : CieIndex) (enc : Std.U8) (kind : RecKind) : Rec :=
  ⟨UScalar.cast .U32 start,UScalar.ofNatCore (ty := .U32) ((stop.val-start.val) % 2^32) (Nat.mod_lt _ (by decide)),key,enc,kind⟩

/-- What the walk finds out about an FDE of the CIE `c`: whether it stays. If it does, the walk shows the observer an FDE with `shown`. -/
inductive Verdict (inst : walk.Input I K) (input : I) (data : Slice Std.U8) (fmt : walk.Format) (p : bald_eh_frame_policy.Policy)
    (c : CachedCie) (shown : walk.Fde → Prop) (start first next : Std.Usize) (live : bald_eh_frame_runs.live.Last) : Bool → bald_eh_frame_runs.live.Last → Prop
  /-- It describes no code. -/
  | empty {x} : walk.extent data start c.encoding fmt p = ok x →
      walk.empty inst input x start c.encoding fmt.elf32 first next = ok true → Verdict inst input data fmt p c shown start first next live false live
  /-- The relocation at its code address names the function. -/
  | target {x r at_ k live'} : walk.extent data start c.encoding fmt p = ok x →
      walk.empty inst input x start c.encoding fmt.elf32 first next = ok false → at_.val = start.val+8 →
      walk.at_offset inst input first next at_ = ok (some r) → walk.stays inst input live r fmt p = ok (k,live') →
      (∃ b, walk.without_code inst input data start c.encoding r fmt = ok b) → shown ⟨at_,c.encoding,c.relative,some r,first,next,x⟩ →
      Verdict inst input data fmt p c shown start first next live k live'

/-- An FDE of the section and its answer. -/
structure Item where
  start : Std.Usize
  stop : Std.Usize
  stays : Bool

/-- The rest of a section whose only CIE, `c`, is at its start: FDEs up to the end. -/
inductive Fdes (inst : walk.Input I K) (input : I) (data : Slice Std.U8) (fmt : walk.Format) (p : bald_eh_frame_policy.Policy)
    (c : CachedCie) (shown : walk.Fde → Prop) : bald_eh_frame_read.Records → Std.Usize → Std.Usize → bald_eh_frame_runs.live.Last → List Item → Std.Usize → Std.Usize → Prop
  | done {e e' at_ row live} : walk.step e = ok (.Ok none,e') → Fdes inst input data fmt p c shown e at_ row live [] at_ row
  | more {e e' at_ row live s next k live' is last rows} : walk.step e = ok (.Ok (some s),e') → s.id.val = s.start.val+4 →
      s.start.val+8 ≤ s.end.val → s.end.val < 2^32-16 →
      bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next →
      inst.prefetch input next = ok () → Verdict inst input data fmt p c shown s.start row next live k live' →
      Fdes inst input data fmt p c shown e' s.end next live' is last rows →
      Fdes inst input data fmt p c shown e at_ row live (⟨s.start,s.end,k⟩ :: is) last rows

/-- The records of the FDEs that stay. -/
def kept (c : CachedCie) (is : List Item) : List Rec :=
  (is.filter (·.stays)).map fun i => record i.start i.stop c.key c.encoding .Fde

variable {inst : walk.Input I K} {watch : walk.Observer O C} {ctx : C} {input : I} {data : Slice Std.U8} {fmt : walk.Format}
  {p : bald_eh_frame_policy.Policy} {c : CachedCie} {shown : walk.Fde → Prop} {Held : Nat → O → Prop}

/-- The observer takes each FDE that it is shown. `Held n o` says what is known about it after `n` of them. -/
def Takes (watch : walk.Observer O C) (ctx : C) (shown : walk.Fde → Prop) (Held : Nat → O → Prop) : Prop :=
  ∀ n o x, n < 4294967295 → Held n o → shown x → ∃ o', watch.fde o ctx x = ok o' ∧ Held (n+1) o'

theorem pushed {T : Type} (v : alloc.vec.Vec T) (x : T) (room : v.val.length < 4294967295) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨w,run,is⟩

theorem own (pos pointer : Std.U32) (h : pointer.val = pos.val+4) : bald_eh_frame_runs.cies.owner pos pointer = ok (some 0#u64) := by
  have wide (x : Std.U32) : (UScalar.cast .U64 x : Std.U64).val = x.val := by simp
  obtain ⟨field,plus,wrap,is⟩ := Straight.plus64 (UScalar.cast .U64 pos) 4#u64 (by rw [wide]; scalar_tac)
  have is : field.val = pos.val+4 := by rw [is,wide]; rfl
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  obtain ⟨zero,sub,wrap',left⟩ := Straight.minus64 field (UScalar.cast .U64 pointer) (by rw [wide]; omega)
  have left : zero = 0#u64 := UScalar.eq_of_val_eq (by rw [left,wide]; simp; omega)
  subst left
  have both := And.intro (And.intro plus wrap) (And.intro (And.intro sub wrap') @pure_)
  have yes : (UScalar.cast .U64 pointer : Std.U64) ≤ field := by rw [UScalar.le_equiv,wide]; omega
  simp only [bald_eh_frame_runs.cies.owner,both,bind_ok,yes,ite_true]

/-- The walk leaves what `found` says about broken order, converted pointers and sections kept whole. -/
def Same (before after : Found) : Prop :=
  after.unsorted = before.unsorted ∧ after.relative = before.relative ∧ after.opaque = before.opaque

theorem Same.trans {a b c : Found} (x : Same a b) (y : Same b c) : Same a c := ⟨y.1.trans x.1,y.2.1.trans x.2.1,y.2.2.trans x.2.2⟩

/-- One FDE, whose CIE `c` the tables have at `o`. -/
theorem round_at {e e' : bald_eh_frame_read.Records} {s : walk.Span} {row next at_ : Std.Usize} {k : Bool}
    {live live' : bald_eh_frame_runs.live.Last} (read : walk.step e = ok (.Ok (some s),e')) (named : 0 < s.id.val ∧ s.id.val < 2^32)
    (order : s.start.val+8 ≤ s.end.val) (small : s.end.val < 2^32-16)
    (rows : bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next)
    (fetch : inst.prefetch input next = ok ()) (verdict : Verdict inst input data fmt p c shown s.start row next live k live')
    (seen : Takes watch ctx shown Held) {n : Nat} (few : n < 4294967295)
    (o : O) (held : Held n o) (found : Found) (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K) (table : std.collections.hash.map.HashMap Std.U32 RecordIndex)
    (near : bald_eh_frame_runs.cies.Near CachedCie) {wide : Std.U64} {off : Std.U32}
    (owner : bald_eh_frame_runs.cies.owner (UScalar.cast .U32 s.start) (UScalar.cast .U32 s.id) = ok (some wide))
    (back : core.convert.num.TryFromU32U64.try_from wide = ok (.Ok off))
    (cie : walk.cie_at near (alloc.vec.Vec.deref out) table off = ok (some c)) (dropped : Bool)
    (room : out.val.length < 4294967295) :
    ∃ o' found' out', walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
        data o found at_ out keys table near row live dropped e =
          ok (cont (o',found',s.end,out',keys,table,near,next,live',dropped || !k,e')) ∧
      out'.val = out.val ++ (if k then [record s.start s.end c.key c.encoding .Fde] else []) ∧ Same found found' ∧ Held (n + if k then 1 else 0) o' := by
  obtain ⟨elf32,big,glob⟩ := fmt
  obtain ⟨lld,pic,header,implied⟩ := p
  obtain ⟨start,stop,id⟩ := s
  simp only at named order small rows fetch verdict owner ⊢
  obtain ⟨into,is⟩ := thin (v := start) (by omega)
  obtain ⟨size_,sub,wrap,size⟩ := Straight.minusSize stop start (by omega)
  obtain ⟨len,is⟩ := thin (v := size_) (by omega)
  have len : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from size_ =
      ok (.Ok (UScalar.ofNatCore (ty := .U32) ((stop.val-start.val) % 2^32) (Nat.mod_lt _ (by decide)))) := by
    rw [len]
    refine congrArg (fun x => ok (core.result.Result.Ok x)) (UScalar.eq_of_val_eq ?_)
    rw [is,UScalar.ofNatCore_val_eq,size,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨into',is'⟩ := thin64 (v := id) (by omega)
  have fde : ¬(UScalar.cast .U32 id : Std.U32) = 0#u32 := fun h => by
    have := congrArg UScalar.val h; rw [is'] at this; simp at this; omega
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro sub wrap) @pure_
  unfold walk.records_loop.body
  simp only [read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,into,core.result.Result.map_err,both,len,
    into',rows,fetch,fde,ite_false,owner,back,cie]
  cases verdict with
  | empty ext gone =>
    simp only [ext,gone,bind_ok,ite_true]
    exact ⟨o,found,out,by simp,by simp,⟨rfl,rfl,rfl⟩,held⟩
  | @target x r at_ k live' ext gone here named stays code told =>
    obtain ⟨b,code⟩ := code
    have eight : Std.Usize.checked_add start 8#usize = some at_ := by
      have sum := Std.Usize.checked_add_bv_spec start 8#usize
      cases h : Std.Usize.checked_add start 8#usize with
      | none => rw [h] at sum; have : Std.Usize.max < start.val+8 := sum; scalar_tac
      | some z => rw [h] at sum; exact congrArg some (UScalar.eq_of_val_eq (by have : z.val = start.val+8 := sum.2.1; omega))
    simp only [ext,gone,bind_ok,Bool.false_eq_true,ite_false,eight,core.option.Option.ok_or_else,named,stays,uncurry_apply_pair]
    cases k with
    | false => exact ⟨o,found,out,by simp,by simp,⟨rfl,rfl,rfl⟩,held⟩
    | true =>
      obtain ⟨o',tells,held⟩ := seen n o ⟨at_,c.encoding,c.relative,some r,row,next,x⟩ few held told
      obtain ⟨out',push,is⟩ := pushed out (record start stop c.key c.encoding .Fde) room
      simp only [record] at push
      simp only [tells,push,ite_true]
      cases empty_ : found.empty_target <;> cases lld <;> cases header <;>
        simp only [code,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_true,ite_false] <;>
        refine ⟨_,_,_,by simp; exact ⟨rfl,rfl⟩,by simpa using is,?_,held⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- One FDE of the CIE at the start of the section. -/
theorem round {e e' : bald_eh_frame_read.Records} {s : walk.Span} {row next at_ : Std.Usize} {k : Bool}
    {live live' : bald_eh_frame_runs.live.Last} (read : walk.step e = ok (.Ok (some s),e')) (names : s.id.val = s.start.val+4)
    (order : s.start.val+8 ≤ s.end.val) (small : s.end.val < 2^32-16)
    (rows : bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input row s.start s.end = ok next)
    (fetch : inst.prefetch input next = ok ()) (verdict : Verdict inst input data fmt p c shown s.start row next live k live')
    (seen : Takes watch ctx shown Held) {n : Nat} (few : n < 4294967295)
    (o : O) (held : Held n o) (found : Found) (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K) (table : std.collections.hash.map.HashMap Std.U32 RecordIndex)
    (near : bald_eh_frame_runs.cies.Near CachedCie) (first : near.first = some (0#u32,c)) (dropped : Bool)
    (room : out.val.length < 4294967295) :
    ∃ o' found' out', walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
        data o found at_ out keys table near row live dropped e =
          ok (cont (o',found',s.end,out',keys,table,near,next,live',dropped || !k,e')) ∧
      out'.val = out.val ++ (if k then [record s.start s.end c.key c.encoding .Fde] else []) ∧ Same found found' ∧ Held (n + if k then 1 else 0) o' := by
  have start := (thin (v := s.start) (by omega)).2
  have id := (thin64 (v := s.id) (by omega)).2
  have back : core.convert.num.TryFromU32U64.try_from 0#u64 = ok (.Ok 0#u32) := by
    obtain ⟨a,b⟩ := thin64 (v := 0#u64) (by simp)
    rw [a]; rfl
  refine round_at read ⟨by omega,by omega⟩ order small rows fetch verdict seen few o held found out keys table near (own _ _ (by omega)) back ?_ dropped room
  unfold walk.cie_at bald_eh_frame_runs.cies.Near.find
  rw [first]; simp only [uncurry_apply_pair,ite_true]

open FrameGather (isFde)

/-- What the walk returns if FDEs went: a CIE without an FDE is not needed. -/
def left {T : Type} (gone : Bool) (rs : List Rec) (ts : List T) : List T := if gone ∧ ∀ r ∈ rs, isFde r = false then [] else ts

theorem prune_exact (rs : alloc.vec.Vec Rec) (ks : alloc.vec.Vec K) (one : ks.val.length ≤ 1) :
    ∃ rs' ks', walk.prune rs ks p = ok (rs',ks') ∧ rs'.val = left true rs.val rs.val ∧ ks'.val = left true rs.val ks.val := by
  have few : ¬alloc.vec.Vec.len ks > 1#usize := by scalar_tac
  have all := core.slice.iter.IteratorSliceIter.all_eq P.Insts.CoreOpsFunctionFnMutTupleShared0RecBool Rec.is_cie (fun r => !isFde r)
    (fun r => by simp only [P.Insts.CoreOpsFunctionFnMutTupleShared0RecBool.call_mut,FrameGather.is_cie_exact,bind_ok]) (alloc.vec.Vec.deref rs) 0
  have start : core.slice.Slice.iter (alloc.vec.Vec.deref rs) = ok ⟨alloc.vec.Vec.deref rs,0⟩ := rfl
  have here : (alloc.vec.Vec.deref rs).val = rs.val := by simp [alloc.vec.Vec.deref]
  simp only [walk.prune,start,all,bind_ok,uncurry_apply_pair,here,List.drop_zero]
  have same : rs.val.all (fun r => !isFde r) = true ↔ ∀ r ∈ rs.val, isFde r = false := by simp
  by_cases none_ : ∀ r ∈ rs.val, isFde r = false
  · simp only [same.mpr none_,ite_true]
    exact ⟨alloc.vec.Vec.new Rec,alloc.vec.Vec.new K,by simp [alloc.vec.Vec.clear],(ite_eq_left ⟨rfl,none_⟩).symm,(ite_eq_left ⟨rfl,none_⟩).symm⟩
  · simp only [Bool.eq_false_of_ne_true (mt same.mp none_),Bool.false_eq_true,ite_false,few]
    exact ⟨rs,ks,by cases p.lld <;> rfl,by simp only [left,none_,and_false,ite_false],by simp only [left,none_,and_false,ite_false]⟩

theorem walked (seen : Takes watch ctx shown Held) : ∀ {e : bald_eh_frame_read.Records} {row at_ last rows : Std.Usize}
    {live : bald_eh_frame_runs.live.Last} {is : List Item}, Fdes inst input data fmt p c shown e at_ row live is last rows →
    bald_eh_frame_runs.relocs.ordered_after inst.bald_eh_frame_runsrelocsOffsetsInst input rows last = ok true →
    ∀ (o : O) (found : Found) (out : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K) (table : std.collections.hash.map.HashMap Std.U32 RecordIndex)
      (near : bald_eh_frame_runs.cies.Near CachedCie) (dropped : Bool), near.first = some (0#u32,c) → keys.val.length ≤ 1 →
      out.val.length+is.length < 4294967295 →
      ∀ n, n ≤ out.val.length → Held n o → ∃ w o' found', walk.records_loop inst watch input ctx o fmt.elf32 fmt.big_endian fmt.first_global
        p.lld p.pic p.header p.implied found data at_ out keys table near row live dropped e = ok (.Ok (some w),o',found') ∧
      let all := out.val ++ kept c is
      let gone := dropped || is.any (!·.stays)
      w.records.val = left gone all all ∧ w.keys.val = left gone all keys.val ∧ w.rows = rows ∧ Same found found' ∧ Held (n+(kept c is).length) o' := by
  intro e row at_ last rows live is fdes
  induction fdes with
  | @done e e' at_ row live read =>
    intro order o found out keys table near dropped _ one _ n _ held
    have empty_ : ∃ b, alloc.vec.Vec.is_empty out = ok b := ⟨_,rfl⟩
    obtain ⟨b,empty_⟩ := empty_
    cases dropped with
    | false =>
      have last : ∃ f, walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
          data o found at_ out keys table near row live false e = ok (done (.Ok (some ⟨out,keys,row⟩),o,f)) ∧ Same found f := by
        simp only [walk.records_loop.body,read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,order,ite_true,empty_,Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,rfl,rfl,rfl⟩
      obtain ⟨f,last,same⟩ := last
      exact ⟨⟨out,keys,row⟩,o,f,LoopRounds.last last,by simp [left,kept],by simp [left],rfl,same,by simpa [kept] using held⟩
    | true =>
      obtain ⟨rs,ks,run,a,b_⟩ := prune_exact (p := p) out keys one
      have last : ∃ f, walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
          data o found at_ out keys table near row live true e = ok (done (.Ok (some ⟨rs,ks,row⟩),o,f)) ∧ Same found f := by
        simp only [walk.records_loop.body,read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,order,ite_true,empty_,run]
        exact ⟨_,rfl,rfl,rfl,rfl⟩
      obtain ⟨f,last,same⟩ := last
      exact ⟨⟨rs,ks,row⟩,o,f,LoopRounds.last last,by simpa [kept] using a,by simpa [kept] using b_,rfl,same,by simpa [kept] using held⟩
  | @more e e' at_ row live s next k live' is last rows read names order small inside fetch verdict _ ih =>
    intro ends o found out keys table near dropped first one room n upto held
    simp only [List.length_cons] at room
    obtain ⟨o',found',out',run,is_,same,held'⟩ := round (at_ := at_) read names order small inside fetch verdict seen (n := n) (by omega) o held found out keys table near first dropped (by omega)
    have grown : out'.val.length ≤ out.val.length+1 := by rw [is_]; cases k <;> simp
    obtain ⟨w,o2,found2,rest,a,b,c_,same',held2⟩ := ih ends o' found' out' keys table near (dropped || !k) first one (by omega) _
      (by rw [is_]; cases k <;> simp <;> omega) held'
    have all : out'.val ++ kept c is = out.val ++ kept c (⟨s.start,s.end,k⟩ :: is) := by
      rw [is_]; cases k <;> simp [kept]
    have gone : (dropped || !k || is.any (!·.stays)) = (dropped || (⟨s.start,s.end,k⟩ :: is : List Item).any (!·.stays)) := by
      simp [Bool.or_assoc]
    refine ⟨w,o2,found2,(LoopRounds.more run).trans rest,?_,?_,c_,same.trans same',?_⟩
    · rw [a,all,gone]
    · rw [b,all,gone]
    · have : (n + if k then 1 else 0)+(kept c is).length = n+(kept c (⟨s.start,s.end,k⟩ :: is)).length := by
        cases k <;> simp [kept]; omega
      rw [← this]; exact held2

/-- The first record is a CIE. -/
structure Starts (inst : walk.Input I K) (input : I) (data : Slice Std.U8) (fmt : walk.Format) (p : bald_eh_frame_policy.Policy)
    (c : CachedCie) (key : K) (stop row : Std.Usize) (after : bald_eh_frame_read.Records) : Prop where
  bytes : inst.data input = ok data
  read : ∃ e, bald_eh_frame_read.records data (if fmt.big_endian then .Big else .Little) = ok e ∧ walk.step e = ok (.Ok (some ⟨0#usize,stop,0#u64⟩),after)
  size : stop.val < 2^32-16 ∧ stop.val ≤ data.val.length
  inside : bald_eh_frame_runs.relocs.inside inst.bald_eh_frame_runsrelocsOffsetsInst input 0#usize 0#usize stop = ok row
  fetch : inst.prefetch input row = ok ()
  number : c.key = 0#u32
  /-- What it says about the code addresses of its FDEs. -/
  encoding : ∀ b : Slice Std.U8, b.val = data.val.take stop.val → ∀ found, ∃ found', walk.pointers b fmt p found = ok (.Ok (c.encoding,c.relative),found') ∧ Same found found'
  key : inst.key input 0#usize stop 0#usize row = ok (.Ok key)

/-- The record of the CIE. -/
def cie (c : CachedCie) (stop : Std.Usize) : Rec := record 0#usize stop c.key c.encoding (if c.relative then .RelativeCie else .Cie)

theorem begins {key : K} {stop row : Std.Usize} {after e : bald_eh_frame_read.Records}
    (starts : Starts inst input data fmt p c key stop row after) (read : walk.step e = ok (.Ok (some ⟨0#usize,stop,0#u64⟩),after))
    (o : O) (found : Found) : ∃ found' out keys table near,
      walk.records_loop.body inst watch input ctx fmt.elf32 fmt.big_endian fmt.first_global p.lld p.pic p.header p.implied
        data o found 0#usize (alloc.vec.Vec.new Rec) (alloc.vec.Vec.new K) ⟨[]⟩ ⟨none,none⟩ 0#usize none false e =
          ok (cont (o,found',stop,out,keys,table,near,row,none,false,after)) ∧
      out.val = [cie c stop] ∧ keys.val = [key] ∧ near.first = some (0#u32,c) ∧ Same found found' := by
  obtain ⟨small,within⟩ := starts.size
  have zero : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from 0#usize = ok (.Ok 0#u32) := by
    obtain ⟨a,b⟩ := thin (v := 0#usize) (by simp)
    rw [a,show (UScalar.cast .U32 0#usize : Std.U32) = 0#u32 from UScalar.eq_of_val_eq (by rw [b]; simp)]
  have zero64 : core.convert.num.TryFromU32U64.try_from 0#u64 = ok (.Ok 0#u32) := by
    obtain ⟨a,_⟩ := thin64 (v := 0#u64) (by simp)
    rw [a]; rfl
  obtain ⟨n,sub,wrap,size⟩ := Straight.minusSize stop 0#usize (by simp)
  obtain ⟨len,is⟩ := thin (v := n) (by simp at size; omega)
  obtain ⟨b,cut,bytes⟩ : ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨0#usize,stop⟩ = ok b ∧
      b.val = data.val.take stop.val := by
    obtain ⟨b,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨0#usize,stop⟩ data (by simp) (by simpa using within))
    exact ⟨b,run,by simpa [List.slice] using is⟩
  obtain ⟨found',tells,same_⟩ := starts.encoding b bytes found
  obtain ⟨keys,push,ks⟩ := pushed (alloc.vec.Vec.new K) key (by simp)
  obtain ⟨out,push',rs⟩ := pushed (alloc.vec.Vec.new Rec) (cie c stop) (by simp)
  have none_ : alloc.vec.Vec.len (alloc.vec.Vec.new K) = 0#usize ∧ alloc.vec.Vec.len (alloc.vec.Vec.new Rec) = 0#usize := ⟨rfl,rfl⟩
  obtain ⟨elf32,big,glob⟩ := fmt
  obtain ⟨lld,pic,header,implied⟩ := p
  obtain ⟨num,enc,rel⟩ := c
  have number : num = 0#u32 := starts.number
  subst number
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro sub wrap) @pure_
  have key_ := starts.key
  have inside := starts.inside
  have fetch := starts.fetch
  unfold walk.records_loop.body
  simp only [read,bind_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,zero,core.result.Result.map_err,both,len,
    zero64,inside,fetch,ite_true,cut,tells,key_,none_,push]
  have kind : (if rel = true then ok RecKind.RelativeCie else ok RecKind.Cie) = ok (if rel then RecKind.RelativeCie else RecKind.Cie) := by
    cases rel <;> rfl
  have same : (⟨0#u32,UScalar.cast .U32 n,0#u32,enc,if rel then .RelativeCie else .Cie⟩ : Rec) = cie ⟨0#u32,enc,rel⟩ stop := by
    refine Rec.mk.injEq .. ▸ ⟨UScalar.eq_of_val_eq (by simp),UScalar.eq_of_val_eq ?_,rfl,rfl,rfl⟩
    rw [is,UScalar.ofNatCore_val_eq,size,Nat.mod_eq_of_lt (by simp; omega)]
  obtain ⟨old,table,insert⟩ : ∃ old table, std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (⟨[]⟩ : std.collections.hash.map.HashMap Std.U32 RecordIndex) 0#u32 0#u32 = ok (old,table) :=
    ⟨none,⟨[(0#u32,0#u32)]⟩,by simp only [std.collections.hash.map.HashMap.insert,std.collections.hash.map.search,bind_ok]⟩
  simp only [kind,bind_ok,same,push',insert,uncurry_apply_pair,bald_eh_frame_runs.cies.Near.add]
  exact ⟨found',out,keys,table,⟨some (0#u32,⟨0#u32,enc,rel⟩),some (0#u32,⟨0#u32,enc,rel⟩)⟩,by simp,by simpa using rs,by simpa using ks,rfl,same_⟩

/-- **The collector gets the section's CIE and, in order, exactly the FDEs that stay**, and nothing if none of its FDEs stays. -/
theorem parsed (seen : Takes watch ctx shown Held) {key : K} {stop row last rows : Std.Usize} {after : bald_eh_frame_read.Records}
    {is : List Item} (starts : Starts inst input data fmt p c key stop row after)
    (fdes : Fdes inst input data fmt p c shown after stop row none is last rows)
    (order : bald_eh_frame_runs.relocs.ordered_after inst.bald_eh_frame_runsrelocsOffsetsInst input rows last = ok true)
    (few : is.length < 4294967294) (o : O) (held : Held 0 o) (found : Found) :
    ∃ w o' found', walk.records inst watch input ctx o fmt p found = ok (.Ok (some w),o',found') ∧ w.rows = rows ∧ Same found found' ∧ Held (kept c is).length o' ∧
      if is ≠ [] ∧ kept c is = [] then w.records.val = [] ∧ w.keys.val = [] else w.records.val = cie c stop :: kept c is ∧ w.keys.val = [key] := by
  obtain ⟨e,made,read⟩ := starts.read
  obtain ⟨small,within⟩ := starts.size
  have bytes := starts.bytes
  obtain ⟨g,gate⟩ : ∃ g, (if p.lld = true then ok false else do let i := Slice.len data; ok (decide (i > 8#usize))) = ok g := by
    cases p.lld <;> exact ⟨_,rfl⟩
  have endian : (if fmt.big_endian = true then ok bald_binary_read.endian.Endian.Big else ok bald_binary_read.endian.Endian.Little) =
      ok (if fmt.big_endian then .Big else .Little) := by cases fmt.big_endian <;> rfl
  obtain ⟨a,div,third⟩ := UScalar.div_spec (Slice.len data) (y := 32#usize) (by simp)
  obtain ⟨b,add,wrap,_⟩ := Straight.plusSize a 1#usize (by simp at third; scalar_tac)
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro add wrap) @pure_
  obtain ⟨found1,out,keys,table,near,run,rs,ks,first,same⟩ := begins (watch := watch) (ctx := ctx) starts read o { found with cfi := found.cfi || g }
  obtain ⟨w,o',found2,rest,x,y,z,same',held'⟩ := walked seen fdes order o found1 out keys table near false first (by simp [ks]) (by simp [rs]; omega) 0 (by omega) held
  have all : walk.records inst watch input ctx o fmt p found = ok (.Ok (some w),o',found2) := by
    have table_ : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Std.U32 RecordIndex
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩ := rfl
    have live_ : bald_eh_frame_runs.live.Last.Insts.CoreDefaultDefault.default = ok none := by
      simp [bald_eh_frame_runs.live.Last.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default]
    simp only [walk.records,bytes,bind_ok,gate,div,both,endian,made,table_,live_]
    unfold walk.records_loop at rest ⊢
    refine Eq.trans (LoopRounds.more ?_) rest
    exact run
  refine ⟨w,o',found2,all,z,Same.trans same same',by simpa using held',?_⟩
  have head : isFde (cie c stop) = false := by unfold cie record isFde; cases c.relative <;> rfl
  have rest_ : (∀ r ∈ cie c stop :: kept c is, isFde r = false) ↔ kept c is = [] := by
    refine ⟨fun h => ?_,fun h => by simp [h,head]⟩
    cases k : kept c is with
    | nil => rfl
    | cons r rs =>
      have member : r ∈ kept c is := by rw [k]; exact List.mem_cons_self
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      have := h _ (List.mem_cons_of_mem _ member)
      simp [isFde,record] at this
  have some_ : kept c is = [] → (is.any (!·.stays) = true ↔ is ≠ []) := fun h => by
    cases is with
    | nil => simp
    | cons i is =>
      have : i.stays = false := by
        have := List.map_eq_nil_iff.mp h
        simpa using (List.filter_eq_nil_iff.mp this) i List.mem_cons_self
      simp [this]
  simp only [rs,ks,List.singleton_append,Bool.false_or,left,rest_] at x y
  by_cases none_ : kept c is = []
  · by_cases some' : is = []
    · simp only [some',ne_eq,not_true_eq_false,false_and,ite_false,List.any_nil,Bool.false_eq_true] at x y ⊢
      exact ⟨x,y⟩
    · have yes := (some_ none_).mpr some'
      simp only [yes,none_,and_self,ite_true,ne_eq,some',not_false_eq_true] at x y ⊢
      exact ⟨x,y⟩
  · simp only [none_,and_false,ite_false] at x y ⊢
    exact ⟨x,y⟩

#print axioms parsed
end FrameParse
