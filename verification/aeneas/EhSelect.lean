import EhRows
import MessageText

/-! The unwind records that an object keeps. Each live function keeps its FDEs with their relocations, and each FDE finds one
copy of its CIE. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhSelect
open EhField EhRows RelativeWord
set_option linter.unusedSimpArgs false

abbrev Rela := bald_elf_replace_elf.Rela

/-- A relocation of the bytes from `start` up to `stop`. -/
def inside (start stop : Nat) (r : Rela) : Bool := decide (start ≤ r.offset.val ∧ r.offset.val < stop)

def Sorted (l : List Rela) : Prop := l.Pairwise fun a b => a.offset.val ≤ b.offset.val

/-- In offset order, those below a bound come first. -/
theorem below (l : List Rela) (sorted : Sorted l) (bound : Nat) :
    ∃ cut ≤ l.length, (∀ i (h : i < l.length), decide (l[i].offset.val < bound) = decide (i < cut)) ∧
      l.take cut = l.filter (fun r => decide (r.offset.val < bound)) ∧ l.drop cut = l.filter (fun r => decide (bound ≤ r.offset.val)) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons r l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    by_cases h : r.offset.val < bound
    · obtain ⟨cut,le,at_,a,b⟩ := ih rest
      refine ⟨cut+1,by simp; omega,?_,?_,?_⟩
      · intro i hi
        cases i with
        | zero => simp [h]
        | succ i => simpa using at_ i (by simpa using hi)
      · simp [h,a]
      · simp [h,b]
    · have all : ∀ x ∈ l, bound ≤ x.offset.val := fun x m => by have := first x m; omega
      refine ⟨0,by simp,?_,?_,?_⟩
      · intro i hi
        cases i with
        | zero => simp; omega
        | succ i =>
          have := all _ (List.getElem_mem (show i < l.length by simpa using hi))
          simpa using this
      · have : l.filter (fun r => decide (r.offset.val < bound)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x m; have := all x m; simp; omega
        simp [h,this]
      · have : l.filter (fun r => decide (bound ≤ r.offset.val)) = l := by
          rw [List.filter_eq_self]; intro x m; simpa using all x m
        simp only [List.drop_zero,List.filter_cons,this]
        rw [ite_eq_left (by simp; omega)]

theorem within_ok (s : Slice Rela) (sorted : Sorted s.val) (start stop : Std.Usize) :
    ∃ w, within s start stop = ok w ∧ w.val = s.val.filter (inside start.val stop.val) := by
  have cast (x : Std.Usize) : (UScalar.cast .U64 x : Std.U64).val = x.val := by simp
  obtain ⟨cut,le,at_,_,rest⟩ := below s.val sorted start.val
  obtain ⟨p,run,rfl⟩ := Straight.result (core.slice.Slice.partition_point.spec
    within.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool s start cut le (fun i h => by
      simp only [within.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool.call_mut,lift,bind_ok,UScalar.lt_equiv,cast]
      rw [at_ i h]))
  have tail : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Rela) s ⟨p⟩ = ok (s.drop p) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,le]
  have left : (s.drop p).val = s.val.drop p.val := by simp
  have sorted' : Sorted (s.drop p).val := left ▸ sorted.sublist (List.drop_sublist ..)
  obtain ⟨cut',le',at',front,_⟩ := below (s.drop p).val sorted' stop.val
  obtain ⟨p',run',rfl⟩ := Straight.result (core.slice.Slice.partition_point.spec
    within.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool (s.drop p) stop cut' le' (fun i h => by
      simp only [within.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool.call_mut,lift,bind_ok,UScalar.lt_equiv,cast]
      rw [at' i h]))
  have room : p'.val ≤ s.val.length - p.val := by simpa using le'
  let w : Slice Rela := .from ((s.drop p).val.slice 0 p'.val) (by have := (s.drop p).property; simp [List.slice]; omega)
  have head : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Rela) (s.drop p) ⟨p'⟩ = ok w := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,room,w]
  refine ⟨w,by simp only [within,run,bind_ok,tail,run',head],?_⟩
  have val : w.val = (s.drop p).val.take p'.val := by simp [w,List.slice]
  rw [val,front,left,rest,List.filter_filter]
  apply List.filter_congr
  intro r _
  simp [inside,Bool.and_comm]

/-- The relocation of the byte at an offset, the first in the table if it has several. -/
def relocated (l : List Rela) (at_ : Nat) : Option Rela := (l.filter (inside at_ (at_ + 1))).head?

theorem first_ok (s : Slice Rela) (sorted : Sorted s.val) (at_ : Std.Usize) (lt : at_.val < Std.Usize.max) :
    first_at s at_ = ok (relocated s.val at_.val) := by
  obtain ⟨n,a,b,v⟩ := Straight.plusSize at_ 1#usize (by scalar_tac)
  obtain ⟨w,run,is⟩ := within_ok s sorted at_ n
  have first : core.slice.Slice.first w = ok w.val.head? := by
    simp [core.slice.Slice.first,List.head?_eq_getElem?]
  have copied (o : Option Rela) : core.option.Option.copied bald_elf_replace_elf.Rela.Insts.CoreMarkerCopy o = ok o := by
    cases o <;> rfl
  simp only [first_at,a,b,lift,bind_ok,run,first,copied]
  rw [is,v]; rfl

/-- The pure view of what is selected so far. -/
structure Out where
  bytes : List Std.U8
  relocations : List (Nat × Std.U32 × Std.U32 × Std.I64)
  functions : List Nat
  tables : List Nat

/-- A relocation in a record that was at `start` and now is at `at_`. -/
def moved (start at_ : Nat) (r : Rela) : Nat × Std.U32 × Std.U32 × Std.I64 := (r.offset.val - start + at_,r.sym,r.kind,r.addend)

def view (s : Selected) : Out :=
  ⟨s.bytes.val,s.relocations.val.map fun r => (r.offset.val,r.sym,r.kind,r.addend),s.functions.val.map (·.val),s.lsdas.val.map (·.val)⟩

def record (data : List Std.U8) (start stop : Nat) : List Std.U8 := (data.drop start).take (stop - start)

def Out.copy (o : Out) (data : List Std.U8) (relocations : List Rela) (start stop : Nat) : Out :=
  { o with bytes := o.bytes ++ record data start stop
           relocations := o.relocations ++ (relocations.filter (inside start stop)).map (moved start o.bytes.length) }

theorem relocations_copied (start at_ : Std.Usize) (w : Slice Rela) (n i : Nat) (left : w.val.length - i = n)
    (from_ : ∀ r ∈ w.val, start.val ≤ r.offset.val ∧ r.offset.val - start.val + at_.val ≤ Std.U64.max) :
    ∀ v : alloc.vec.Vec Rela, v.val.length + n ≤ Std.Usize.max →
    ∃ out, Selected.copy_loop ⟨w,i⟩ v start at_ = ok out ∧
      out.val.map (fun r => (r.offset.val,r.sym,r.kind,r.addend)) =
        v.val.map (fun r => (r.offset.val,r.sym,r.kind,r.addend)) ++ (w.val.drop i).map (moved start.val at_.val) := by
  induction n generalizing i with
  | zero =>
    intro v _
    have stop : core.slice.iter.IteratorSliceIter.next ⟨w,i⟩ = ok (none,⟨w,i⟩) :=
      dite_eq_right (show ¬i < w.val.length by omega)
    refine ⟨v,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    rw [Selected.copy_loop,loop.eq_1]
    simp only [Selected.copy_loop.body,uncurry,stop,bind_ok]
  | succ n ih =>
    intro v room
    have lt : i < w.val.length := by omega
    have adv : core.slice.iter.IteratorSliceIter.next ⟨w,i⟩ = ok (some w.val[i],⟨w,i+1⟩) :=
      dite_eq_left (show i < w.val.length from lt)
    obtain ⟨lo,hi⟩ := from_ _ (List.getElem_mem lt)
    rw [List.drop_eq_getElem_cons lt]
    generalize w.val[i] = r at adv lo hi
    have cast (x : Std.Usize) : (UScalar.cast .U64 x : Std.U64).val = x.val := by simp
    obtain ⟨a,a1,a2,av⟩ := Straight.minus64 r.offset (UScalar.cast .U64 start) (by rw [cast]; exact lo)
    obtain ⟨b,b1,b2,bv⟩ := Straight.plus64 a (UScalar.cast .U64 at_) (by rw [av,cast,cast]; exact hi)
    obtain ⟨v',push,grown⟩ := Straight.result (alloc.vec.Vec.push_spec v { r with offset := b } (by scalar_tac))
    have step : Selected.copy_loop.body start at_ ⟨w,i⟩ v = ok (.cont (⟨w,i+1⟩,v')) := by
      simp only [Selected.copy_loop.body,uncurry,adv,bind_ok,lift,a1,a2,b1,b2,push]
    obtain ⟨out,run,is⟩ := ih (i+1) (by omega) v' (by rw [grown]; simp; omega)
    refine ⟨out,?_,?_⟩
    · rw [Selected.copy_loop,loop.eq_1]; simp only [step,bind_ok]; exact run
    · rw [is,grown]
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,moved]
      rw [bv,av,cast,cast]

/-- There is room to copy a record: vectors hold at most `usize::MAX` items. -/
def Roomy (o : Out) (size relocations : Nat) : Prop :=
  o.bytes.length + size ≤ Std.Usize.max ∧ o.relocations.length + relocations ≤ Std.Usize.max

theorem copy_ok (s : Selected) (data : Slice Std.U8) (l : Slice Rela) (sorted : Sorted l.val) (start stop : Std.Usize)
    (order : start.val ≤ stop.val) (inner : stop.val ≤ data.val.length) (room : Roomy (view s) (stop.val - start.val) l.val.length) :
    ∃ s', Selected.copy s data l start stop = ok (alloc.vec.Vec.len s.bytes,s') ∧
      view s' = (view s).copy data.val l.val start.val stop.val := by
  obtain ⟨r,cut,is⟩ := Stub.middle data start stop order inner
  have len : r.val.length = stop.val - start.val := by rw [is]; simp; omega
  obtain ⟨v,grown,gv⟩ := grow s.bytes r (by rw [len]; exact room.1)
  obtain ⟨w,found,fw⟩ := within_ok l sorted start stop
  have few : w.val.length ≤ l.val.length := by rw [fw]; exact List.length_filter_le ..
  have width : Std.Usize.max ≤ Std.U64.max := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h,Std.U64.max,Std.U64.numBits]
  have total := room.1
  have there : (alloc.vec.Vec.len s.bytes).val = s.bytes.val.length := by simp
  obtain ⟨out,run,io⟩ := relocations_copied start (alloc.vec.Vec.len s.bytes) w _ 0 rfl (by
    intro x m
    rw [fw] at m
    have := (List.mem_filter.mp m).2
    simp only [inside,decide_eq_true_iff] at this
    simp only [view] at total
    exact ⟨this.1,by rw [there]; omega⟩) s.relocations (by
      have := room.2; simp only [view,List.length_map] at this; omega)
  refine ⟨{ s with bytes := v, relocations := out },?_,?_⟩
  · have cut' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,stop⟩ = ok r := cut
    have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter w = ok ⟨w,0⟩ := rfl
    simp only [Selected.copy,cut',grown,found,into,run,bind_ok]
  · simp only [view,Out.copy,Out.mk.injEq,and_self,and_true]
    refine ⟨by rw [gv,is]; rfl,?_⟩
    rw [io,List.drop_zero,fw,there]

/-- The distance from an FDE's second field back to its CIE. -/
def pointer (place home : Nat) : Option Std.U32 :=
  if h : home ≤ place ∧ place + 4 - home < 2^32 then some (UScalar.ofNatCore (place + 4 - home) h.2) else none

def Out.copyFde (o : Out) (data : List Std.U8) (relocations : List Rela) (fde : Fde) (home : Nat) : Option Out :=
  (pointer o.bytes.length home).map fun p => { o.copy data relocations fde.start.val fde.end.val with
    bytes := LeFields.set (o.bytes ++ record data fde.start.val fde.end.val) (o.bytes.length + 4) p }

theorem copy_fde_ok (s : Selected) (data : Slice Std.U8) (l : Slice Rela) (sorted : Sorted l.val) (fde : Fde) (cie : Std.Usize)
    (order : fde.start.val + 8 ≤ fde.end.val) (inner : fde.end.val ≤ data.val.length)
    (room : Roomy (view s) (fde.end.val - fde.start.val) l.val.length) :
    ∃ o s', Selected.copy_fde s data l fde cie = ok (o,s') ∧
      (view s).copyFde data.val l.val fde cie.val = o.map fun _ => view s' := by
  obtain ⟨m,copied,vm⟩ := copy_ok s data l sorted fde.start fde.end (by omega) inner room
  have there : (alloc.vec.Vec.len s.bytes).val = s.bytes.val.length := by simp
  obtain ⟨o,run,is⟩ := cie_pointer_exact (alloc.vec.Vec.len s.bytes) cie
  rw [there] at is
  split at is <;> rename_i fits
  · obtain ⟨x,rfl⟩ : ∃ x, o = some x := by cases o <;> simp_all
    simp only [Option.map_some,Option.some.injEq] at is
    have mb : m.bytes.val = s.bytes.val ++ record data.val fde.start.val fde.end.val := congrArg Out.bytes vm
    have size : (record data.val fde.start.val fde.end.val).length = fde.end.val - fde.start.val := by simp [record]; omega
    have whole : s.bytes.val.length + 8 ≤ m.bytes.val.length := by rw [mb,List.length_append,size]; omega
    have most := m.bytes.property
    obtain ⟨a,a1,a2,av⟩ := Straight.plusSize (alloc.vec.Vec.len s.bytes) 4#usize (by rw [there]; scalar_tac)
    obtain ⟨b,b1,b2,bv⟩ := Straight.plusSize (alloc.vec.Vec.len s.bytes) 8#usize (by rw [there]; scalar_tac)
    rw [there] at av bv
    replace av : a.val = s.bytes.val.length + 4 := av
    replace bv : b.val = s.bytes.val.length + 8 := bv
    obtain ⟨n,hole,back,out,n1,_,cut,put,result,io⟩ := LeFields.put m.bytes.slice a x (by
      change a.val + 4 ≤ m.bytes.val.length; omega)
    have same : n = b := by
      obtain ⟨n',e1,_,e2⟩ := Straight.plusSize a 4#usize (by scalar_tac)
      obtain rfl : n = n' := by simpa using n1.symm.trans e1
      exact UScalar.eq_of_val_eq (by rw [e2,av,bv]; rfl)
    subst same
    have borrow : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) m.bytes ⟨a,n⟩ =
        ok (hole,fun s' => ⟨back s'⟩) := by
      have cut' : core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a,n⟩ m.bytes.slice = ok (hole,back) := cut
      simp only [alloc.vec.Vec.index_mut,cut',pure_tc_eq]; exact bind_ok ..
    have four : (LeFields.bytes x).val.length = 4 := LeFields.bytes_length x
    refine ⟨some (),{ m with bytes := ⟨out⟩ },?_,?_⟩
    · have wire : Array.to_slice (core.num.U32.to_le_bytes x) = LeFields.bytes x := rfl
      simp only [Selected.copy_fde,copied,bind_ok,uncurry,run,core.option.Try.branch,a1,a2,b1,b2,lift,borrow,wire,put,result]
    · have found : pointer s.bytes.val.length cie.val = some x := by
        rw [pointer,dite_eq_left fits]
        exact congrArg some (UScalar.eq_of_val_eq (by rw [is]; exact UScalar.ofNatCore_val_eq _))
      simp only [Out.copyFde,Option.map_some]
      rw [show (view s).bytes.length = s.bytes.val.length from rfl,found,Option.map_some,← vm]
      simp only [view,Option.some.injEq,Out.mk.injEq,and_self,and_true]
      rw [← mb]; exact (io.trans (by rw [av]; rfl)).symm
  · obtain rfl : o = none := by cases o <;> simp_all
    refine ⟨none,m,?_,?_⟩
    · simp only [Selected.copy_fde,copied,bind_ok,uncurry,run,core.option.Try.branch,core.option.FromResidual.from_residual]
    · rw [Out.copyFde,show (view s).bytes.length = s.bytes.val.length from rfl,pointer,dite_eq_right fits]; rfl

/-- Where the CIEs are. The first use of one copies it to the end of what is selected, and later uses find it there. -/
structure Places {T : Type} (inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) CiePlacement) (stop : Nat → Nat)
    (at_ : T → Nat → Option Nat) : Prop where
  found : ∀ t (cie next : Std.Usize) a, at_ t cie.val = some a → ∃ p t', inst.call_mut t (cie,next) = ok (.Placed p,t') ∧
    p.val = a ∧ at_ t' = at_ t
  first : ∀ t (cie next : Std.Usize), at_ t cie.val = none → ∃ e t', inst.call_mut t (cie,next) = ok (.CopyThrough e,t') ∧
    e.val = stop cie.val ∧ at_ t' = fun c => if c = cie.val then some next.val else at_ t c

/-- What decides which records stay. -/
structure Input where
  data : List Std.U8
  relocations : List Rela
  /-- Whether the image is position-independent. -/
  pic : Bool
  /-- The section of a relocation's symbol, unless it is discarded. -/
  owner : Rela → Option Std.Usize
  live : Std.Usize → Bool
  /-- The end of the CIE at an offset. -/
  stop : Nat → Nat

/-- The live section that an FDE describes. `none` refuses the FDE. -/
def Input.function (x : Input) (fde : Fde) : Option (Option Std.Usize) :=
  if x.pic = true ∧ fde.encoding.val / 16 % 8 = 0 then none
  else (relocated x.relocations fde.begin.val).map fun r => (x.owner r).filter x.live

/-- The section of an FDE's exception table. -/
def Input.table (x : Input) (fde : Fde) : Option Std.Usize :=
  fde.lsda.bind fun p => (relocated x.relocations p.1.val).bind x.owner

/-- Keep an FDE, and its CIE if it is not there yet. -/
def Input.keep (x : Input) (fde : Fde) (function : Std.Usize) (at_ : Nat → Option Nat) (o : Out) :
    Option ((Nat → Option Nat) × Out) :=
  let (home,m,at') := match at_ fde.cie.val with
    | some home => (home,o,at_)
    | none => (o.bytes.length,o.copy x.data x.relocations fde.cie.val (x.stop fde.cie.val),
        fun c => if c = fde.cie.val then some o.bytes.length else at_ c)
  (m.copyFde x.data x.relocations fde home).map fun m =>
    (at',{ m with functions := m.functions ++ [function.val], tables := m.tables ++ ((x.table fde).map (·.val)).toList })

/-- Keep the FDEs of live functions, in order. -/
def Input.run (x : Input) : List Fde → (Nat → Option Nat) → Out → Option Out
  | [],_,o => some o
  | fde :: fs,at_,o => match x.function fde with
    | none => none
    | some none => x.run fs at_ o
    | some (some f) => match x.keep fde f at_ o with
      | none => none
      | some (at',o') => x.run fs at' o'

/-- The records of an FDE are in the data. -/
structure Inside (x : Input) (fde : Fde) : Prop where
  size : fde.start.val + 8 ≤ fde.end.val
  inner : fde.end.val ≤ x.data.length
  begin : fde.begin.val < x.data.length
  lsda : ∀ p ∈ fde.lsda, p.1.val < x.data.length
  cie : fde.cie.val ≤ x.stop fde.cie.val ∧ x.stop fde.cie.val ≤ x.data.length

/-- There is room for `n` more FDEs, each with a CIE. -/
def Input.Room (x : Input) (o : Out) (n : Nat) : Prop :=
  o.bytes.length + n * (2 * x.data.length) ≤ Std.Usize.max ∧ o.relocations.length + n * (2 * x.relocations.length) ≤ Std.Usize.max ∧
  o.functions.length + n ≤ Std.Usize.max ∧ o.tables.length + n ≤ Std.Usize.max

theorem copy_size (o : Out) (data : List Std.U8) (l : List Rela) (start stop : Nat) :
    (o.copy data l start stop).bytes.length ≤ o.bytes.length + data.length ∧
    (o.copy data l start stop).relocations.length ≤ o.relocations.length + l.length := by
  have := List.length_filter_le (inside start stop) l
  simp only [Out.copy,record,List.length_append,List.length_take,List.length_drop,List.length_map]
  omega

theorem copy_fde_size {o m : Out} {data : List Std.U8} {l : List Rela} {fde : Fde} {home : Nat}
    (h : o.copyFde data l fde home = some m) : m.bytes.length ≤ o.bytes.length + data.length ∧
    m.relocations.length ≤ o.relocations.length + l.length ∧ m.functions = o.functions ∧ m.tables = o.tables := by
  simp only [Out.copyFde,Option.map_eq_some_iff] at h
  obtain ⟨p,_,rfl⟩ := h
  have := copy_size o data l fde.start.val fde.end.val
  exact ⟨by rw [LeFields.set_length]; exact this.1,this.2,rfl,rfl⟩

theorem keep_room {x : Input} {fde : Fde} {f : Std.Usize} {at_ at' : Nat → Option Nat} {o m : Out} {n : Nat}
    (h : x.keep fde f at_ o = some (at',m)) (room : x.Room o (n+1)) : x.Room m n := by
  obtain ⟨a,b,c,d⟩ := room
  have e1 : (n+1) * (2 * x.data.length) = n * (2 * x.data.length) + 2 * x.data.length := by ring
  have e2 : (n+1) * (2 * x.relocations.length) = n * (2 * x.relocations.length) + 2 * x.relocations.length := by ring
  have one : ((x.table fde).map (·.val)).toList.length ≤ 1 := by cases x.table fde <;> simp
  unfold Input.keep at h
  cases known : at_ fde.cie.val with
  | some home =>
    simp only [known,Option.map_eq_some_iff,Prod.mk.injEq] at h
    obtain ⟨k,copied,_,rfl⟩ := h
    obtain ⟨p,q,r,s⟩ := copy_fde_size copied
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [List.length_append,List.length_singleton,r,s] <;> omega
  | none =>
    simp only [known,Option.map_eq_some_iff,Prod.mk.injEq] at h
    obtain ⟨k,copied,_,rfl⟩ := h
    obtain ⟨p,q,r,s⟩ := copy_fde_size copied
    have := copy_size o x.data x.relocations fde.cie.val (x.stop fde.cie.val)
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [List.length_append,List.length_singleton,r,s,Out.copy] at * <;> omega

/-- What the caller's functions compute. -/
structure Agrees {T0 T1 T2 : Type} (sections : core.ops.function.Fn T0 Rela (Option Std.Usize))
    (lives : core.ops.function.Fn T1 Std.Usize Bool)
    (places : core.ops.function.FnMut T2 (Std.Usize × Std.Usize) CiePlacement)
    (x : Input) (section_of : T0) (live : T1) (at_ : T2 → Nat → Option Nat) : Prop where
  owner : ∀ r, sections.call section_of r = ok (x.owner r)
  live : ∀ f, lives.call live f = ok (x.live f)
  places : Places places x.stop at_

section
variable {T0 T1 T2 : Type} {sections : core.ops.function.Fn T0 Rela (Option Std.Usize)}
  {lives : core.ops.function.Fn T1 Std.Usize Bool} {places : core.ops.function.FnMut T2 (Std.Usize × Std.Usize) CiePlacement}
  {x : Input} {section_of : T0} {live : T1} {at_ : T2 → Nat → Option Nat}
  {data : Slice Std.U8} {l : Slice Rela}

theorem table_ok (agrees : Agrees sections lives places x section_of live at_) (ld : data.val = x.data)
    (ll : l.val = x.relocations) (sorted : Sorted l.val) (fde : Fde) (fits : Inside x fde) :
    lsda_of sections l fde section_of = ok (x.table fde) := by
  have most := data.property
  cases h : fde.lsda with
  | none => simp [lsda_of,Input.table,h,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some p =>
    obtain ⟨p,e⟩ := p
    have lt := fits.lsda (p,e) h
    have first := first_ok l sorted p (by rw [ld] at most; simp only at lt; scalar_tac)
    rw [ll] at first
    cases r : relocated x.relocations p.val with
    | none =>
      simp [lsda_of,Input.table,h,first,r,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some r' =>
      simp [lsda_of,Input.table,h,first,r,core.option.Try.branch,agrees.owner]

/-- The record itself, after its CIE. -/
theorem tail_ok (agrees : Agrees sections lives places x section_of live at_) (ld : data.val = x.data)
    (ll : l.val = x.relocations) (sorted : Sorted l.val) (fde : Fde) (fits : Inside x fde) (f : Std.Usize) (s : Selected)
    (c : Std.Usize) (room : Roomy (view s) (fde.end.val - fde.start.val) l.val.length)
    (few : s.functions.val.length + 1 ≤ Std.Usize.max ∧ s.lsdas.val.length + 1 ≤ Std.Usize.max) :
    ((view s).copyFde x.data x.relocations fde c.val = none ∧ ∃ s', Selected.copy_fde s data l fde c = ok (none,s')) ∨
    ∃ s' functions tables m, Selected.copy_fde s data l fde c = ok (some (),s') ∧ alloc.vec.Vec.push s'.functions f = ok functions ∧
      lsda_of sections l fde section_of = ok (x.table fde) ∧
      (x.table fde = none ∧ tables = s'.lsdas ∨ ∃ d, x.table fde = some d ∧ alloc.vec.Vec.push s'.lsdas d = ok tables) ∧
      (view s).copyFde x.data x.relocations fde c.val = some m ∧
      view ⟨s'.bytes,s'.relocations,functions,tables⟩ =
        { m with functions := m.functions ++ [f.val], tables := m.tables ++ ((x.table fde).map (·.val)).toList } := by
  obtain ⟨o,s',run,is⟩ := copy_fde_ok s data l sorted fde c fits.size (by rw [ld]; exact fits.inner) room
  rw [ld,ll] at is
  cases o with
  | none => exact .inl ⟨is,s',run⟩
  | some u =>
    right
    simp only [Option.map_some] at is
    obtain ⟨_,_,sf,st⟩ := copy_fde_size is
    replace sf : s'.functions.val.length = s.functions.val.length := by simpa [view] using congrArg List.length sf
    replace st : s'.lsdas.val.length = s.lsdas.val.length := by simpa [view] using congrArg List.length st
    obtain ⟨functions,push,grown⟩ := Straight.result (alloc.vec.Vec.push_spec s'.functions f (by scalar_tac))
    have found := table_ok agrees ld ll sorted fde fits
    cases d : x.table fde with
    | none =>
      exact ⟨s',functions,s'.lsdas,view s',run,push,by rw [found,d],.inl ⟨rfl,rfl⟩,is,by simp [view,grown]⟩
    | some d' =>
      obtain ⟨tables,push',grown'⟩ := Straight.result (alloc.vec.Vec.push_spec s'.lsdas d' (by scalar_tac))
      exact ⟨s',functions,tables,view s',run,push,by rw [found,d],.inr ⟨d',rfl,push'⟩,is,by simp [view,grown,grown']⟩

/-- One FDE. -/
theorem body_ok (agrees : Agrees sections lives places x section_of live at_) (ld : data.val = x.data)
    (ll : l.val = x.relocations) (sorted : Sorted l.val) (w : Slice Fde) (i : Nat) (lt : i < w.val.length)
    (fits : Inside x w.val[i]) (t : T2) (s : Selected) (n : Nat) (room : x.Room (view s) (n+1)) :
    let body := select_fdes_loop.body sections lives places data l section_of live x.pic ⟨w,i⟩ t s.bytes s.relocations s.functions s.lsdas
    match x.function w.val[i] with
    | none => ∃ m, body = ok (.done (.Err m))
    | some none => body = ok (.cont (⟨w,i+1⟩,t,s.bytes,s.relocations,s.functions,s.lsdas))
    | some (some f) => match x.keep w.val[i] f (at_ t) (view s) with
      | none => ∃ m, body = ok (.done (.Err m))
      | some (at',o) => ∃ t' s', body = ok (.cont (⟨w,i+1⟩,t',s'.bytes,s'.relocations,s'.functions,s'.lsdas)) ∧
          at_ t' = at' ∧ view s' = o := by
  intro body
  have adv : core.slice.iter.IteratorSliceIter.next ⟨w,i⟩ = ok (some w.val[i],⟨w,i+1⟩) :=
    dite_eq_left (show i < w.val.length from lt)
  generalize w.val[i] = fde at fits adv ⊢
  have most := data.property
  rw [ld] at most
  have form : fde.encoding &&& 112#u8 = 0#u8 ↔ fde.encoding.val / 16 % 8 = 0 := by
    have all : ∀ b : BitVec 8, b &&& 112#8 = 0#8 ↔ b.toNat / 16 % 8 = 0 := by decide
    rw [UScalar.eq_equiv_bv_eq]; exact all fde.encoding.bv
  have owned (m : String) (h) := MessageText.owned m h
  have first := first_ok l sorted fde.begin (by have := fits.begin; scalar_tac)
  rw [ll] at first
  by_cases absolute : x.pic = true ∧ fde.encoding.val / 16 % 8 = 0
  · simp only [Input.function,ite_eq_left absolute]
    exact ⟨"absolute FDE conversion requires a full PIC layout",by simp only [body,select_fdes_loop.body,adv,bind_ok,lift,absolute.1,Bool.true_and,decide_eq_true (form.mpr absolute.2),uncurry,ite_true,
      core.convert.IntoFrom.into,owned]⟩
  have go : (x.pic && decide (fde.encoding &&& 112#u8 = 0#u8)) = false := by
    simp only [form]; simpa using absolute
  simp only [Input.function,ite_eq_right absolute]
  cases r : relocated x.relocations fde.begin.val with
  | none =>
    exact ⟨"an FDE's initial location is not relocated",by simp only [body,select_fdes_loop.body,adv,bind_ok,uncurry,lift,go,Bool.false_eq_true,ite_false,first,r,
      core.convert.IntoFrom.into,owned]⟩
  | some rela =>
    simp only [Option.map_some]
    cases o : x.owner rela with
    | none =>
      simp only [Option.filter_none,body,select_fdes_loop.body,adv,bind_ok,uncurry,lift,go,Bool.false_eq_true,ite_false,first,r,agrees.owner,o]
    | some f =>
      cases b : x.live f with
      | false =>
        simp only [Option.filter_some,b,Bool.false_eq_true,body,select_fdes_loop.body,adv,bind_ok,uncurry,lift,go,ite_false,first,r,agrees.owner,o,
          agrees.live]
      | true =>
        simp only [Option.filter_some,b,ite_true]
        obtain ⟨r1,r2,r3,r4⟩ := room
        have e1 : (n+1) * (2 * x.data.length) = n * (2 * x.data.length) + 2 * x.data.length := by ring
        have e2 : (n+1) * (2 * x.relocations.length) = n * (2 * x.relocations.length) + 2 * x.relocations.length := by ring
        have inner := fits.inner
        have lengths : x.relocations.length = l.val.length := by rw [ll]
        simp only [view,List.length_map] at r1 r2 r3 r4
        cases known : at_ t fde.cie.val with
        | some home =>
          obtain ⟨p,t',call,pv,kept⟩ := agrees.places.found t fde.cie (alloc.vec.Vec.len s.bytes) home known
          simp only [Input.keep,known]
          rcases tail_ok agrees ld ll sorted fde fits f s p ⟨by simp only [view]; omega,by simp only [view,List.length_map]; omega⟩
            ⟨by omega,by omega⟩ with ⟨bad,s',run⟩ | ⟨s',functions,tables,m,run,push,found,last,good,is⟩
          · rw [← pv,bad]
            exact ⟨"a selected FDE cannot reach its CIE",by simp only [body,select_fdes_loop.body,adv,lift,go,first,r,agrees.owner,o,agrees.live,b,ite_true,ite_false,Bool.false_eq_true,
                call,bind_ok,uncurry,run,core.option.Option.is_none,Option.isNone_none,Option.isNone_some,ite_true,core.convert.IntoFrom.into,owned]⟩
          · rw [← pv,good]
            refine ⟨t',⟨s'.bytes,s'.relocations,functions,tables⟩,?_,kept,is⟩
            rcases last with ⟨no,rfl⟩ | ⟨d,yes,push'⟩
            · simp only [body,select_fdes_loop.body,adv,lift,go,first,r,agrees.owner,o,agrees.live,b,ite_true,ite_false,Bool.false_eq_true,
                call,bind_ok,uncurry,run,core.option.Option.is_none,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,push,found,no]
            · simp only [body,select_fdes_loop.body,adv,lift,go,first,r,agrees.owner,o,agrees.live,b,ite_true,ite_false,Bool.false_eq_true,
                call,bind_ok,uncurry,run,core.option.Option.is_none,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,push,found,yes,push']
        | none =>
          obtain ⟨e,t',call,ev,kept⟩ := agrees.places.first t fde.cie (alloc.vec.Vec.len s.bytes) known
          have there : (alloc.vec.Vec.len s.bytes).val = s.bytes.val.length := by simp
          obtain ⟨c1,c2⟩ := fits.cie
          obtain ⟨s1,copied,vs⟩ := copy_ok s data l sorted fde.cie e (by omega) (by rw [ld]; omega)
            ⟨by simp only [view]; omega,by simp only [view,List.length_map]; omega⟩
          rw [ld,ll,ev] at vs
          have grew := copy_size (view s) x.data x.relocations fde.cie.val (x.stop fde.cie.val)
          rw [← vs] at grew
          simp only [view,List.length_map] at grew
          have sf : s1.functions.val.length = s.functions.val.length := by
            simpa [view,Out.copy] using congrArg (fun o => o.functions.length) vs
          have st : s1.lsdas.val.length = s.lsdas.val.length := by
            simpa [view,Out.copy] using congrArg (fun o => o.tables.length) vs
          simp only [Input.keep,known]
          rw [← vs,show (view s).bytes.length = (alloc.vec.Vec.len s.bytes).val from there.symm]
          rcases tail_ok agrees ld ll sorted fde fits f s1 (alloc.vec.Vec.len s.bytes)
            ⟨by simp only [view]; omega,by simp only [view,List.length_map]; omega⟩ ⟨by omega,by omega⟩ with
            ⟨bad,s',run⟩ | ⟨s',functions,tables,m,run,push,found,last,good,is⟩
          · rw [bad]
            exact ⟨"a selected FDE cannot reach its CIE",by simp only [body,select_fdes_loop.body,adv,lift,go,first,r,agrees.owner,o,agrees.live,b,ite_true,ite_false,Bool.false_eq_true,
                call,bind_ok,uncurry,copied,run,core.option.Option.is_none,Option.isNone_none,Option.isNone_some,ite_true,
              core.convert.IntoFrom.into,owned]⟩
          · rw [good]
            refine ⟨t',⟨s'.bytes,s'.relocations,functions,tables⟩,?_,kept,is⟩
            rcases last with ⟨no,rfl⟩ | ⟨d,yes,push'⟩
            · simp only [body,select_fdes_loop.body,adv,lift,go,first,r,agrees.owner,o,agrees.live,b,ite_true,ite_false,Bool.false_eq_true,
                call,bind_ok,uncurry,copied,run,core.option.Option.is_none,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,push,found,no]
            · simp only [body,select_fdes_loop.body,adv,lift,go,first,r,agrees.owner,o,agrees.live,b,ite_true,ite_false,Bool.false_eq_true,
                call,bind_ok,uncurry,copied,run,core.option.Option.is_none,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,push,found,yes,push']

theorem loop_ok (agrees : Agrees sections lives places x section_of live at_) (ld : data.val = x.data)
    (ll : l.val = x.relocations) (sorted : Sorted l.val) (w : Slice Fde) (fits : ∀ fde ∈ w.val, Inside x fde) (n : Nat) :
    ∀ (i : Nat) (t : T2) (s : Selected), w.val.length - i = n → x.Room (view s) n →
    ∃ r, select_fdes_loop sections lives places ⟨w,i⟩ data l section_of live x.pic t s.bytes s.relocations s.functions s.lsdas = ok r ∧
      match x.run (w.val.drop i) (at_ t) (view s) with
      | none => ∃ m, r = .Err m
      | some o => ∃ s', r = .Ok s' ∧ view s' = o := by
  induction n with
  | zero =>
    intro i t s left _
    have stop : core.slice.iter.IteratorSliceIter.next ⟨w,i⟩ = ok (none,⟨w,i⟩) :=
      dite_eq_right (show ¬i < w.val.length by omega)
    rw [List.drop_eq_nil_of_le (by omega)]
    refine ⟨.Ok s,?_,s,rfl,rfl⟩
    rw [select_fdes_loop,loop.eq_1]
    simp only [select_fdes_loop.body,uncurry,stop,bind_ok]
  | succ n ih =>
    intro i t s left room
    have lt : i < w.val.length := by omega
    have one := body_ok agrees ld ll sorted w i lt (fits _ (List.getElem_mem lt)) t s n room
    rw [List.drop_eq_getElem_cons lt]
    rw [select_fdes_loop,loop.eq_1]
    simp only [Input.run]
    cases c : x.function w.val[i] with
    | none =>
      simp only [c] at one ⊢
      obtain ⟨m,step⟩ := one
      exact ⟨.Err m,by simp only [step,bind_ok],m,rfl⟩
    | some o =>
      cases o with
      | none =>
        simp only [c] at one ⊢
        have room' : x.Room (view s) n := by
          obtain ⟨a,b,c,d⟩ := room
          have e1 : (n+1) * (2 * x.data.length) = n * (2 * x.data.length) + 2 * x.data.length := by ring
          have e2 : (n+1) * (2 * x.relocations.length) = n * (2 * x.relocations.length) + 2 * x.relocations.length := by ring
          exact ⟨by omega,by omega,by omega,by omega⟩
        obtain ⟨r,run,is⟩ := ih (i+1) t s (by omega) room'
        exact ⟨r,by simp only [one,bind_ok]; exact run,is⟩
      | some f =>
        simp only [c] at one ⊢
        cases k : x.keep w.val[i] f (at_ t) (view s) with
        | none =>
          simp only [k] at one ⊢
          obtain ⟨m,step⟩ := one
          exact ⟨.Err m,by simp only [step,bind_ok],m,rfl⟩
        | some p =>
          obtain ⟨at',o⟩ := p
          simp only [k] at one ⊢
          obtain ⟨t',s',step,rfl,rfl⟩ := one
          obtain ⟨r,run,is⟩ := ih (i+1) t' s' (by omega) (keep_room k room)
          exact ⟨r,by simp only [step,bind_ok]; exact run,is⟩

/-- `select_fdes` keeps exactly what `Input.run` keeps, and refuses exactly what it refuses. -/
theorem select_exact (agrees : Agrees sections lives places x section_of live at_) (ld : data.val = x.data)
    (ll : l.val = x.relocations) (sorted : Sorted l.val) (fdes : Slice Fde) (fits : ∀ fde ∈ fdes.val, Inside x fde)
    (room : x.Room ⟨[],[],[],[]⟩ fdes.val.length) (t : T2) :
    ∃ r, select_fdes sections lives places data fdes l section_of live x.pic t = ok r ∧
      match x.run fdes.val (at_ t) ⟨[],[],[],[]⟩ with
      | none => ∃ m, r = .Err m
      | some o => ∃ s, r = .Ok s ∧ view s = o := by
  have all := loop_ok agrees ld ll sorted fdes fits _ 0 t
    ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ rfl room
  rw [List.drop_zero] at all
  obtain ⟨r,run,is⟩ := all
  have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter fdes = ok ⟨fdes,0⟩ := rfl
  exact ⟨r,by simp only [select_fdes,into,bind_ok]; exact run,is⟩
end

/-- The bytes of a record from `start` up to `stop` are at `place`. -/
def Copied (bytes : List Std.U8) (place : Nat) (data : List Std.U8) (start stop : Nat) : Prop :=
  ∀ i, start + i < stop → bytes[place+i]? = data[start+i]?

/-- The relocations of that range are exactly the record's, at their new offsets. -/
def Moves (o : Out) (place : Nat) (l : List Rela) (start stop : Nat) : Prop :=
  o.relocations.filter (fun r => decide (place ≤ r.1 ∧ r.1 < place + (stop - start))) = (l.filter (inside start stop)).map (moved start place)

/-- Every relocation is of a byte that is there. -/
def Tidy (o : Out) : Prop := ∀ r ∈ o.relocations, r.1 < o.bytes.length

/-- What was there stays, and new relocations are of new bytes. -/
def Grown (o m : Out) : Prop :=
  (∃ b, m.bytes = o.bytes ++ b) ∧ ∃ r, m.relocations = o.relocations ++ r ∧ ∀ q ∈ r, o.bytes.length ≤ q.1

theorem Grown.refl (o : Out) : Grown o o := ⟨⟨[],by simp⟩,[],by simp⟩

theorem Grown.trans {o m n : Out} (a : Grown o m) (b : Grown m n) : Grown o n := by
  obtain ⟨⟨b1,e1⟩,r1,f1,g1⟩ := a
  obtain ⟨⟨b2,e2⟩,r2,f2,g2⟩ := b
  refine ⟨⟨b1 ++ b2,by rw [e2,e1,List.append_assoc]⟩,r1 ++ r2,by rw [f2,f1,List.append_assoc],?_⟩
  intro q m
  rcases List.mem_append.mp m with m | m
  · exact g1 q m
  · have := g2 q m; rw [e1,List.length_append] at this; omega

theorem Grown.length {o m : Out} (g : Grown o m) : o.bytes.length ≤ m.bytes.length := by
  obtain ⟨⟨b,e⟩,_⟩ := g; rw [e]; simp

theorem Grown.byte {o m : Out} (g : Grown o m) {i : Nat} (lt : i < o.bytes.length) : m.bytes[i]? = o.bytes[i]? := by
  obtain ⟨⟨b,e⟩,_⟩ := g; rw [e,List.getElem?_append_left lt]

theorem Grown.word {o m : Out} (g : Grown o m) {i : Nat} (le : i + 4 ≤ o.bytes.length) :
    LeFields.word m.bytes i = LeFields.word o.bytes i := by
  obtain ⟨⟨b,e⟩,_⟩ := g
  rw [LeFields.word,LeFields.word,e,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]

theorem Grown.moves {o m : Out} (g : Grown o m) {place start stop : Nat} {l : List Rela} (le : place + (stop - start) ≤ o.bytes.length)
    (h : Moves o place l start stop) : Moves m place l start stop := by
  obtain ⟨_,r,e,far⟩ := g
  have none : r.filter (fun r => decide (place ≤ r.1 ∧ r.1 < place + (stop - start))) = [] := by
    rw [List.filter_eq_nil_iff]; intro q m; have := far q m; simp; omega
  rw [Moves,e,List.filter_append,none,List.append_nil]; exact h

theorem copy_placed {o : Out} (tidy : Tidy o) {data : List Std.U8} {l : List Rela} {start stop : Nat} (order : start ≤ stop)
    (inner : stop ≤ data.length) :
    let m := o.copy data l start stop
    Tidy m ∧ Grown o m ∧ m.bytes.length = o.bytes.length + (stop - start) ∧ Copied m.bytes o.bytes.length data start stop ∧
      Moves m o.bytes.length l start stop := by
  intro m
  have size : (record data start stop).length = stop - start := by simp [record]; omega
  have total : m.bytes.length = o.bytes.length + (stop - start) := by simp [m,Out.copy,size]
  have new : ∀ q ∈ (l.filter (inside start stop)).map (moved start o.bytes.length),
      o.bytes.length ≤ q.1 ∧ q.1 < o.bytes.length + (stop - start) := by
    intro q h
    obtain ⟨r,from_,rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp from_).2
    simp only [inside,decide_eq_true_iff] at this
    simp only [moved]; omega
  refine ⟨?_,⟨⟨_,rfl⟩,_,rfl,fun q h => (new q h).1⟩,total,?_,?_⟩
  · intro q h
    rw [total]
    rcases List.mem_append.mp h with h | h
    · have := tidy q h; omega
    · exact (new q h).2
  · intro i lt
    simp only [m,Out.copy]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,record,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  · have old : o.relocations.filter (fun r => decide (o.bytes.length ≤ r.1 ∧ r.1 < o.bytes.length + (stop - start))) = [] := by
      rw [List.filter_eq_nil_iff]; intro q h; have := tidy q h; simp; omega
    simp only [Moves,m,Out.copy]
    rw [List.filter_append,old,List.nil_append,List.filter_eq_self]
    intro q h; simpa using new q h

/-- A kept FDE: its bytes but for the second field, which leads to its CIE, and its relocations. -/
structure Kept (x : Input) (out : Out) (fde : Fde) (place home : Nat) : Prop where
  bytes : ∀ i, fde.start.val + i < fde.end.val → i < 4 ∨ 8 ≤ i → out.bytes[place+i]? = x.data[fde.start.val+i]?
  inside : place + (fde.end.val - fde.start.val) ≤ out.bytes.length
  before : home ≤ place
  link : LeFields.word out.bytes (place + 4) = place + 4 - home
  relocations : Moves out place x.relocations fde.start.val fde.end.val

/-- A kept CIE: its bytes and its relocations. -/
structure Home (x : Input) (out : Out) (cie home : Nat) : Prop where
  bytes : Copied out.bytes home x.data cie (x.stop cie)
  inside : home + (x.stop cie - cie) ≤ out.bytes.length
  relocations : Moves out home x.relocations cie (x.stop cie)

theorem Kept.later {x : Input} {o m : Out} {fde : Fde} {place home : Nat} (k : Kept x o fde place home)
    (size : fde.start.val + 8 ≤ fde.end.val) (g : Grown o m) : Kept x m fde place home := by
  have := k.inside
  exact ⟨fun i lt out => (g.byte (by omega)).trans (k.bytes i lt out),this.trans g.length,k.before,
    (g.word (by omega)).trans k.link,g.moves this k.relocations⟩

theorem Home.later {x : Input} {o m : Out} {cie home : Nat} (k : Home x o cie home) (g : Grown o m) : Home x m cie home := by
  have := k.inside
  exact ⟨fun i lt => (g.byte (by omega)).trans (k.bytes i lt),this.trans g.length,g.moves this k.relocations⟩

theorem fde_placed {x : Input} {o m : Out} (tidy : Tidy o) {fde : Fde} (fits : Inside x fde) {home : Nat}
    (h : o.copyFde x.data x.relocations fde home = some m) : Tidy m ∧ Grown o m ∧ Kept x m fde o.bytes.length home := by
  simp only [Out.copyFde,Option.map_eq_some_iff] at h
  obtain ⟨p,near,rfl⟩ := h
  have order := fits.size
  obtain ⟨a,⟨⟨b,eb⟩,r⟩,c,d,e⟩ := copy_placed tidy (l := x.relocations) (show fde.start.val ≤ fde.end.val by omega) fits.inner
  have total : (o.bytes ++ record x.data fde.start.val fde.end.val).length = o.bytes.length + (fde.end.val - fde.start.val) := c
  have room : o.bytes.length + 4 + 4 ≤ (o.bytes ++ record x.data fde.start.val fde.end.val).length := by rw [total]; omega
  rw [pointer] at near
  split at near
  · rename_i reach
    have value : p.val = o.bytes.length + 4 - home := by
      rw [← Option.some.inj near]; exact UScalar.ofNatCore_val_eq _
    refine ⟨?_,⟨⟨(LeFields.set (o.bytes ++ record x.data fde.start.val fde.end.val) (o.bytes.length + 4) p).drop o.bytes.length,?_⟩,r⟩,
      ?_,?_,reach.1,?_,e⟩
    · intro q h; have := a q h; simp only [LeFields.set_length]; exact this
    · refine (List.take_append_drop o.bytes.length _).symm.trans (congrArg (· ++ _) ?_)
      apply List.ext_getElem?
      intro i
      by_cases lt : i < o.bytes.length
      · rw [List.getElem?_take_of_lt lt,LeFields.set_other _ _ _ _ room (.inl (by omega)),List.getElem?_append_left lt]
      · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
    · intro i lt out
      exact (LeFields.set_other _ _ _ _ room (by omega)).trans (d i lt)
    · simp only [LeFields.set_length]; omega
    · exact (LeFields.word_self _ _ _ room).trans value
  · cases near

/-- The functions of the FDEs that stay. -/
def Input.functions (x : Input) (fs : List Fde) : List Nat := (fs.filterMap fun fde => (x.function fde).join).map (·.val)

/-- The exception tables of the FDEs that stay. -/
def Input.tables (x : Input) (fs : List Fde) : List Nat :=
  ((fs.filter fun fde => (x.function fde).join.isSome).filterMap x.table).map (·.val)

/-- Each live function's FDE is there, and those that share a CIE share its one copy. -/
theorem records_kept (x : Input) (fs : List Fde) (fits : ∀ fde ∈ fs, Inside x fde) :
    ∀ (at_ : Nat → Option Nat) (o out : Out), Tidy o → (∀ c h, at_ c = some h → Home x o c h) → x.run fs at_ o = some out →
    Tidy out ∧ Grown o out ∧ out.functions = o.functions ++ x.functions fs ∧ out.tables = o.tables ++ x.tables fs ∧
    ∃ home : Nat → Nat, (∀ c h, at_ c = some h → home c = h) ∧
      ∀ fde ∈ fs, (∃ f, x.function fde = some (some f)) →
        Home x out fde.cie.val (home fde.cie.val) ∧ ∃ place, Kept x out fde place (home fde.cie.val) := by
  induction fs with
  | nil =>
    intro at_ o out tidy _ run
    obtain rfl : o = out := Option.some.inj run
    exact ⟨tidy,.refl _,by simp [Input.functions],by simp [Input.tables],fun c => (at_ c).getD 0,fun c h e => by simp [e],by simp⟩
  | cons fde fs ih =>
    intro at_ o out tidy homes run
    have fit := fits fde (by simp)
    replace ih := ih fun f m => fits f (by simp [m])
    simp only [Input.run] at run
    cases c : x.function fde with
    | none => simp [c] at run
    | some g =>
      cases g with
      | none =>
        simp only [c] at run
        obtain ⟨a,b,f,t,home,known,kept⟩ := ih at_ o out tidy homes run
        refine ⟨a,b,by rw [f]; simp [Input.functions,c],by rw [t]; simp [Input.tables,c],home,known,?_⟩
        intro f' m live
        rcases List.mem_cons.mp m with rfl | m
        · obtain ⟨f,e⟩ := live; rw [c] at e; simp at e
        · exact kept f' m live
      | some f =>
        simp only [c] at run
        cases k : x.keep fde f at_ o with
        | none => simp [k] at run
        | some p =>
          obtain ⟨at',m⟩ := p
          simp only [k] at run
          have one : ∃ home, at' fde.cie.val = some home ∧ (∀ c h, at_ c = some h → at' c = some h) ∧ Tidy m ∧ Grown o m ∧
              (∀ c h, at' c = some h → Home x m c h) ∧ (∃ place, Kept x m fde place home) ∧
              m.functions = o.functions ++ [f.val] ∧ m.tables = o.tables ++ ((x.table fde).map (·.val)).toList := by
            unfold Input.keep at k
            cases known : at_ fde.cie.val with
            | some home =>
              simp only [known,Option.map_eq_some_iff,Prod.mk.injEq] at k
              obtain ⟨n,copied,rfl,rfl⟩ := k
              obtain ⟨a,b,d⟩ := fde_placed tidy fit copied
              obtain ⟨_,_,sf,st⟩ := copy_fde_size copied
              refine ⟨home,known,fun _ _ h => h,a,b,fun c h e => ?_,⟨_,d.bytes,d.inside,d.before,d.link,d.relocations⟩,by rw [sf],by rw [st]⟩
              have := (homes c h e).later b
              exact ⟨this.bytes,this.inside,this.relocations⟩
            | none =>
              simp only [known,Option.map_eq_some_iff,Prod.mk.injEq] at k
              obtain ⟨n,copied,rfl,rfl⟩ := k
              obtain ⟨a1,b1,l1,d1,e1⟩ := copy_placed tidy (l := x.relocations) fit.cie.1 fit.cie.2
              obtain ⟨a,b,d⟩ := fde_placed a1 fit copied
              obtain ⟨_,_,sf,st⟩ := copy_fde_size copied
              have first : Home x n fde.cie.val o.bytes.length := Home.later ⟨d1,l1.ge,e1⟩ b
              refine ⟨o.bytes.length,by simp,?_,a,b1.trans b,fun c h e => ?_,⟨_,d.bytes,d.inside,d.before,d.link,d.relocations⟩,
                by rw [sf]; rfl,by rw [st]; rfl⟩
              · intro c h e
                have : c ≠ fde.cie.val := by rintro rfl; rw [known] at e; cases e
                simp [this,e]
              · by_cases same : c = fde.cie.val
                · subst same
                  obtain rfl : o.bytes.length = h := by simpa using e
                  exact ⟨first.bytes,first.inside,first.relocations⟩
                · have := (homes c h (by simpa [same] using e)).later (b1.trans b)
                  exact ⟨this.bytes,this.inside,this.relocations⟩
          obtain ⟨h0,at0,keeps,tidy',grown,homes',⟨place,here⟩,ff,ft⟩ := one
          obtain ⟨a,b,g,t,home,known,kept⟩ := ih at' m out tidy' homes' run
          refine ⟨a,grown.trans b,by rw [g,ff]; simp [Input.functions,c],?_,home,fun c h e => known c h (keeps c h e),?_⟩
          · rw [t,ft]; cases d : x.table fde <;> simp [Input.tables,c,d]
          · intro f' mem live
            rcases List.mem_cons.mp mem with rfl | mem
            · rw [known _ _ at0]
              exact ⟨(homes' _ _ at0).later b,place,here.later fit.size b⟩
            · exact kept f' mem live

/-- From the start: the selection of an object's records. -/
theorem selection (x : Input) (fs : List Fde) (fits : ∀ fde ∈ fs, Inside x fde) (out : Out)
    (run : x.run fs (fun _ => none) ⟨[],[],[],[]⟩ = some out) :
    out.functions = x.functions fs ∧ out.tables = x.tables fs ∧ Tidy out ∧
    ∃ home : Nat → Nat, ∀ fde ∈ fs, (∃ f, x.function fde = some (some f)) →
      Home x out fde.cie.val (home fde.cie.val) ∧ ∃ place, Kept x out fde place (home fde.cie.val) := by
  obtain ⟨a,_,f,t,home,_,kept⟩ := records_kept x fs fits _ _ out (by simp [Tidy]) (by simp) run
  exact ⟨f,t,a,home,kept⟩

#print axioms within_ok
#print axioms select_exact
#print axioms selection

end EhSelect
