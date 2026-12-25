import AnyOrder
import ElfReplacePlaced
import ScanOn
import YieldLoop

/-! What a patch puts at addresses is in the file at the places that they have. The new bytes of a segment are gathered first, and
written in one piece at the end. The file is the one that writing each in turn would give. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_placed
open PartialLoop (Gives)
open AnyOrder (W put Apart)
open bald_elf_replace_elf.copies (blit blit_get blit_length)
namespace PutBytes
set_option linter.unusedSimpArgs false

abbrev Write := Std.U64 × alloc.vec.Vec Std.U8
abbrev Bytes := List Std.U8
def plain (w : Write) : W Std.U8 := (w.1.val,w.2.val)
/-- What a room writes. -/
def Room.all (r : Room) : W Std.U8 := (r.offset.val,r.bytes.val)

/-- The file `f` with the writes so far, and with the rooms as they are now. -/
def now (f : Bytes) (writes : List Write) (rooms : List Room) : Bytes := (rooms.map Room.all).foldl put ((writes.map plain).foldl put f)

variable {F : Type} (inst : core.ops.function.Fn F Std.U64 (core.result.Result Std.U64 String)) (offset_of : F)

/-- The address `a` is in the room. -/
def Holds (r : Room) (a : Std.U64) : Prop := r.start.val ≤ a.val ∧ a.val - r.start.val < r.bytes.val.length

/-- Byte `k` of the file is the one at address `a`: as the first room that holds the address says, or else the image. -/
def Home (rooms : List Room) (a : Std.U64) (k : Nat) : Prop :=
  (∃ before r after, rooms = before ++ r :: after ∧ (∀ q ∈ before, ¬Holds q a) ∧ Holds r a ∧ k = r.offset.val + (a.val - r.start.val)) ∨
    (∀ q ∈ rooms, ¬Holds q a) ∧ ∃ o, inst.call offset_of a = ok (.Ok o) ∧ k = o.val

/-- The rooms are where they were, with as many bytes. -/
def Same (rooms after : List Room) : Prop := List.Forall₂ (fun r q => q.start = r.start ∧ q.offset = r.offset ∧ q.bytes.val.length = r.bytes.val.length) rooms after

private theorem commute {f : Bytes} {v w : W Std.U8} (fv : v.1 + v.2.length ≤ f.length) (fw : w.1 + w.2.length ≤ f.length) (apart : Apart v w) :
    put (put f v) w = put (put f w) v := by
  apply List.ext_getElem?
  intro i
  have lv : (put f v).length = f.length := blit_length fv
  have lw : (put f w).length = f.length := blit_length fw
  unfold AnyOrder.put at *
  rw [blit_get (image := blit f v.1 v.2) (by omega),blit_get (image := blit f w.1 w.2) (by omega),blit_get fv,blit_get fw]
  unfold Apart at apart
  split <;> split <;> first | rfl | omega

/-- A write into a room. -/
private theorem inside {f : Bytes} {s k : Nat} {all bytes : Bytes} (fits : s + all.length ≤ f.length) (room : k + bytes.length ≤ all.length) :
    put f (s,put all (k,bytes)) = put (put f (s,all)) (s + k,bytes) := by
  have l : (blit all k bytes).length = all.length := blit_length room
  have l2 : (blit f s all).length = f.length := blit_length fits
  apply List.ext_getElem?
  intro i
  unfold AnyOrder.put
  dsimp only
  rw [blit_get (image := f) (by omega),blit_get (image := blit f s all) (by omega),blit_get fits,l]
  by_cases h : s ≤ i ∧ i < s + all.length
  · rw [ite_eq_left h,blit_get room]
    by_cases g : k ≤ i - s ∧ i - s < k + bytes.length
    · rw [ite_eq_left g,ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right g,ite_eq_right (by omega),ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right (by omega),ite_eq_right h]

/-- A write can go before others that it does not meet. -/
private theorem earlier {f : Bytes} {w : W Std.U8} {vs : List (W Std.U8)} (fw : w.1 + w.2.length ≤ f.length)
    (fits : ∀ v ∈ vs, v.1 + v.2.length ≤ f.length) (apart : ∀ v ∈ vs, Apart v w) : vs.foldl put (put f w) = put (vs.foldl put f) w := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    have lv : (put f v).length = f.length := blit_length (fits v (by simp))
    rw [List.foldl_cons,List.foldl_cons,← commute (fits v (by simp)) fw (apart v (by simp))]
    exact ih (by omega) (fun u m => by rw [lv]; exact fits u (by simp [m])) fun u m => apart u (by simp [m])

/-- The rooms are in the file, apart from each other. -/
structure Good (length : Nat) (rooms : List Room) : Prop where
  fits : ∀ r ∈ rooms, r.offset.val + r.bytes.val.length ≤ length
  apart : rooms.Pairwise fun r q => Apart (Room.all r) (Room.all q)

instance (r : Room) (a : Std.U64) : Decidable (Holds r a) := inferInstanceAs (Decidable (_ ∧ _))

private theorem minus {x y : Std.U64} (h : y.val ≤ x.val) : ∃ d, x - y = ok d ∧ Std.U64.wrapping_sub x y = d ∧ d.val = x.val - y.val := by
  obtain ⟨d,run,val,_⟩ := Straight.result (UScalar.sub_spec (x := x) (y := y) h)
  refine ⟨d,run,UScalar.eq_of_val_eq ?_,by omega⟩
  rw [Std.U64.wrapping_sub_val_eq]
  have : x.val < 2^64 := x.bv.isLt
  have size : UScalar.size .U64 = 2^64 := by simp [UScalar.size,U64.size,U64.numBits]
  rw [size,show x.val + (2^64 - y.val) = (x.val - y.val) + 2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem holds_exact (r : Room) (a : Std.U64) (small : r.bytes.val.length < 2^64) : Room.holds r a = ok (decide (Holds r a)) := by
  unfold Room.holds Holds
  have len : (alloc.vec.Vec.len r.bytes).val = r.bytes.val.length := by simp
  have wide : (UScalar.cast .U64 (alloc.vec.Vec.len r.bytes)).val = r.bytes.val.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt small
  by_cases h : r.start ≤ a
  · have h' : r.start.val ≤ a.val := h
    obtain ⟨d,run,wrap,val⟩ := minus h'
    have lt : (d < UScalar.cast .U64 (alloc.vec.Vec.len r.bytes)) ↔ a.val - r.start.val < r.bytes.val.length := by
      show d.val < _ ↔ _; rw [val,wide]
    simp [h,h',run,wrap,lift,val]
  · have h' : ¬ r.start.val ≤ a.val := h
    simp [h,h']

private theorem put_writes {w : bald_elf_replace_elf.Writes} {k : Std.U64} {v : alloc.vec.Vec Std.U8} :
    Gives (bald_elf_replace_elf.Writes.put w k v) fun r => r.copies = w.copies ∧ r.bytes.val = w.bytes.val ++ (if v.val = [] then [] else [(k,v)]) := by
  unfold bald_elf_replace_elf.Writes.put
  by_cases h : v.val = []
  · have : alloc.vec.Vec.is_empty v = ok true := by simp [alloc.vec.Vec.is_empty,h]
    simp only [this,bind_ok,ite_true,h]
    exact Gives.ret (by simp)
  · have : alloc.vec.Vec.is_empty v = ok false := by simp [alloc.vec.Vec.is_empty,h]
    simp only [this,bind_ok,Bool.false_eq_true,ite_false,h]
    exact Gives.step fun r put => by
      obtain ⟨u,push,is⟩ := PartialLoop.bound put
      obtain rfl := YieldLoop.same_value is
      exact Gives.ret ⟨rfl,PartialLoop.pushed _ push⟩

private theorem small {n : Nat} (h : n ≤ Std.Usize.max) : n < 2^64 := by
  have : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
  rcases System.Platform.numBits_eq with b | b <;> rw [this,b] at h <;> omega

theorem put_exact (rooms : Slice Room) (writes : bald_elf_replace_elf.Writes) (a : Std.U64) (bytes : Slice Std.U8) :
    Gives (bald_elf_replace_placed.put inst rooms offset_of writes a bytes) fun r => r.1 = .Ok () →
      r.2.2.copies = writes.copies ∧ Same rooms.val r.2.1.val ∧ (bytes.val = [] ∧ r.2 = (rooms,writes) ∨ ∃ k, Home inst offset_of rooms.val a k ∧
        (∀ w ∈ r.2.2.bytes.val, w ∈ writes.bytes.val ∨ w.1.val = k ∧ w.2.val = bytes.val) ∧ ∀ f : Bytes, (∀ w ∈ writes.bytes.val, w.1.val + w.2.val.length ≤ f.length) → Good f.length rooms.val → k + bytes.val.length ≤ f.length →
          ((∀ q ∈ rooms.val, ¬Holds q a) → ∀ q ∈ rooms.val, Apart (Room.all q) (k,bytes.val)) →
          now f r.2.2.bytes.val r.2.1.val = put (now f writes.bytes.val rooms.val) (k,bytes.val)) := by
  unfold bald_elf_replace_placed.put
  refine Gives.step fun b is => ?_
  have is : b = decide (bytes.val = []) := by
    have : core.slice.Slice.is_empty bytes = ok (decide (bytes.val = [])) := by
      simp [core.slice.Slice.is_empty]
    exact YieldLoop.same_value (is.symm.trans this)
  subst is
  have still : Same rooms.val rooms.val := List.forall₂_same.mpr fun _ _ => ⟨rfl,rfl,rfl⟩
  by_cases none_ : bytes.val = []
  · rw [ite_eq_left (by simpa using none_)]
    exact Gives.ret fun _ => ⟨rfl,still,.inl ⟨none_,rfl⟩⟩
  rw [ite_eq_right (by simpa using none_)]
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨rooms,0⟩ : core.slice.iter.Iter Room) = it := by simpa [core.slice.Slice.iter] using start
  refine Gives.step fun ⟨o,j⟩ found => ?_
  obtain ⟨o',j',run,are⟩ := ScanOn.position (put.closure.Insts.CoreOpsFunctionFnMutTupleShared3RoomBool inst) a (fun r => decide (Holds r a)) rooms
    (by
      intro r _
      simp only [put.closure.Insts.CoreOpsFunctionFnMutTupleShared3RoomBool,put.closure.Insts.CoreOpsFunctionFnMutTupleShared3RoomBool.call_mut]
      rw [holds_exact r a (by have := r.bytes.property; exact small this)]; simp)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value (run.symm.trans found))
  cases o' with
  | none =>
    refine Gives.step fun r at_ => Gives.step fun cf is => ?_
    cases r with
    | Err e =>
      obtain rfl := YieldLoop.same_value is
      refine Gives.step fun r1 h => Gives.ret fun e => ?_
      obtain ⟨_,_,h⟩ := PartialLoop.bound ((show r1 = core.result.Result.Ok () from e) ▸ h)
      cases YieldLoop.same_value h
    | Ok k =>
      obtain rfl := YieldLoop.same_value is
      obtain ⟨v,copied,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 bytes (fun _ _ => rfl))
      have full : v.val = bytes.val := by change v.slice.val = _; rw [← same]
      simp only [copied,bind_ok]
      refine Gives.step fun after put => Gives.ret fun _ => ?_
      obtain ⟨c,b⟩ := put_writes _ put
      have away : ∀ q ∈ rooms.val, ¬Holds q a := fun q m => by simpa using are q m
      refine ⟨c,still,.inr ⟨k.val,.inr ⟨away,k,at_,rfl⟩,fun w m => ?_,fun f fits good room apart => ?_⟩⟩
      · dsimp only at m
        rw [b,ite_eq_right (by rw [full]; exact none_)] at m
        rcases List.mem_append.mp m with m | m
        · exact .inl m
        · obtain rfl := List.mem_singleton.mp m; exact .inr ⟨rfl,full⟩
      dsimp only
      rw [b,full,ite_eq_right none_]
      unfold now
      rw [List.map_append,List.foldl_append]
      have l : ((writes.bytes.val.map plain).foldl AnyOrder.put f).length = f.length := AnyOrder.put_length (by
        intro w m; obtain ⟨u,mem,rfl⟩ : ∃ u ∈ writes.bytes.val, plain u = w := List.mem_map.mp m
        exact fits u mem)
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,plain,full]
      refine earlier (w := (k.val,bytes.val)) (by rw [l]; exact room) (fun w m => ?_) (fun w m => ?_)
      · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m; rw [l]; exact good.fits q mem
      · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m; exact apart away q mem
  | some n =>
    obtain ⟨before,x,later,shape,pos,miss,yes⟩ := are
    have yes : Holds x a := by simpa using yes
    have holds := yes
    obtain ⟨low,high⟩ := yes
    refine Gives.step fun ⟨y,back⟩ borrow => ?_
    obtain ⟨here,set⟩ : rooms.val[n.val]? = some y ∧ ∀ z, (back z).val = rooms.val.set n.val z := by
      unfold Slice.index_mut_usize at borrow
      obtain ⟨y',ran,is⟩ := PartialLoop.bound borrow
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (YieldLoop.same_value is)
      refine ⟨?_,fun z => by simp⟩
      unfold Slice.index_usize at ran
      split at ran
      · simp at ran
      · rename_i z eq
        have eq : rooms.val[n.val]? = some z := eq
        rw [eq]; exact congrArg some (YieldLoop.same_value ran)
    obtain rfl : x = y := by
      rw [shape,pos,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at here; exact Option.some.inj here
    obtain ⟨d,run,wrap,val⟩ := minus low
    have most := x.bytes.property
    obtain ⟨r',conv,fine,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec d)
    obtain ⟨k,rfl,same⟩ := fine (by omega)
    dsimp only
    simp only [uncurry,run,wrap,lift,bind_ok,conv,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
    have add := Std.Usize.checked_add_bv_spec k (Slice.len bytes)
    have count : (Slice.len bytes).val = bytes.val.length := by simp
    have failed {α : Type} (e : Str) (g : core.result.Result Unit String → Result α) (p : α → Prop) (stop : ∀ x, x ≠ .Ok () → Gives (g x) p) :
        Gives (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit alloc.string.String.Insts.CoreConvertFromShared0Str
          (.Err e) >>= g) p := by
      refine Gives.step fun r3 h => stop r3 fun e => ?_
      obtain ⟨_,_,h⟩ := PartialLoop.bound (e ▸ h)
      cases YieldLoop.same_value h
    cases sum : Std.Usize.checked_add k (Slice.len bytes) with
    | none =>
      simp only [core.option.Option.filter,bind_ok,core.option.Option.ok_or]
      refine failed _ _ _ fun x no => ?_
      exact Gives.ret fun h => (no h).elim
    | some stop =>
    rw [sum] at add
    have stops : stop.val = k.val + bytes.val.length := by rw [← count]; exact add.2.1
    have total : (alloc.vec.Vec.len x.bytes).val = x.bytes.val.length := by simp
    simp only [core.option.Option.filter,put.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4UsizeBool,
      put.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4UsizeBool.call_once,bind_ok]
    by_cases room : stop ≤ alloc.vec.Vec.len x.bytes
    case neg =>
      simp only [room,decide_false,Bool.false_eq_true,ite_false,core.option.Option.ok_or,bind_ok]
      refine failed _ _ _ fun x no => ?_
      exact Gives.ret fun h => (no h).elim
    have room' : k.val + bytes.val.length ≤ x.bytes.val.length := by rw [← stops,← total]; exact room
    obtain ⟨⟨old,over⟩,cut,_,len,over_⟩ := Straight.result (alloc.vec.Vec.index_mut_Range_spec x.bytes ⟨k,stop⟩
      (by change k.val ≤ stop.val; omega) (by change stop.val ≤ x.bytes.val.length; omega))
    obtain ⟨c,copy,rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 old bytes
      (len.trans (by change stop.val - k.val = bytes.val.length; omega)))
    simp only [room,decide_true,ite_true,core.option.Option.ok_or,bind_ok,cut,copy,uncurry]
    refine Gives.ret fun _ => ?_
    have bytes' : (over c).val = AnyOrder.put x.bytes.val (k.val,c.val) := by
      have : min c.val.length (x.bytes.val.length - k.val) = c.val.length := by omega
      rw [over_]
      change (x.bytes.slice.setSlice! k.val c).val = _
      rw [Slice.setSlice!_val]
      simp only [List.setSlice!,AnyOrder.put,blit]
      rw [show min c.val.length (x.bytes.slice.val.length - k.val) = c.val.length from this,List.take_length]; rfl
    have l : (over c).val.length = x.bytes.val.length := by rw [bytes']; exact blit_length room'
    have now_ : (back { x with bytes := over c }).val = before ++ { x with bytes := over c } :: later := by
      rw [set,shape,pos,List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self]; rfl
    refine ⟨rfl,?_,.inr ⟨x.offset.val + (a.val - x.start.val),.inl ⟨before,x,later,shape,fun q m => by simpa using miss q m,holds,rfl⟩,
      fun w m => .inl m,fun f fits good fit _ => ?_⟩⟩
    · dsimp only
      rw [now_,shape]
      exact List.rel_append (List.forall₂_same.mpr fun _ _ => ⟨rfl,rfl,rfl⟩) (.cons ⟨rfl,rfl,l⟩ (List.forall₂_same.mpr fun _ _ => ⟨rfl,rfl,rfl⟩))
    · dsimp only
      rw [now_,shape]
      rw [shape] at good
      unfold now
      generalize e : (writes.bytes.val.map plain).foldl AnyOrder.put f = g
      have g_ : g.length = f.length := by
        rw [← e]; exact AnyOrder.put_length (by
          intro w m; obtain ⟨u,mem,rfl⟩ : ∃ u ∈ writes.bytes.val, plain u = w := List.mem_map.mp m
          exact fits u mem)
      rw [List.map_append,List.map_append,List.map_cons,List.map_cons,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_cons]
      generalize e' : (before.map Room.all).foldl AnyOrder.put g = h
      have h_ : h.length = f.length := by
        rw [← e',← g_]; exact AnyOrder.put_length (by
          intro w m; obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m; rw [g_]; exact good.fits u (by simp [mem]))
      have xf := good.fits x (by simp)
      have whole : AnyOrder.put h (Room.all { x with bytes := over c }) = AnyOrder.put (AnyOrder.put h (Room.all x)) (x.offset.val + k.val,c.val) := by
        change AnyOrder.put h (x.offset.val,(over c).val) = _
        rw [bytes']; exact inside (by omega) room'
      rw [whole,same,val]
      have px : (AnyOrder.put h (Room.all x)).length = f.length := (blit_length (by rw [h_]; exact xf)).trans h_
      refine earlier (w := (x.offset.val + (a.val - x.start.val),c.val)) (by rw [px]; exact fit) (fun w m => ?_) fun w m => ?_
      · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m; rw [px]; exact good.fits u (by simp [mem])
      · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
        have := (List.pairwise_cons.mp (List.pairwise_append.mp good.apart).2.1).1 u mem
        unfold Apart Room.all at *
        dsimp only at *
        omega


/-- The new rooms are written after everything else. -/
theorem finish_exact (rooms : alloc.vec.Vec Room) (writes : bald_elf_replace_elf.Writes) :
    Gives (finish rooms writes) fun r => r.copies = writes.copies ∧ ∀ f : Bytes, (r.bytes.val.map plain).foldl put f = now f writes.bytes.val rooms.val := by
  unfold finish
  refine Gives.step fun it start => ?_
  obtain rfl := YieldLoop.same_value start
  unfold finish_loop
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofVec rooms) (fun i (now : bald_elf_replace_elf.Writes) => (i,now))
    (fun before after => after.copies = writes.copies ∧ ∀ f : Bytes, (after.bytes.val.map plain).foldl put f = now f writes.bytes.val before)
    ?_ ?_ ⟨rfl,fun f => rfl⟩
  · rintro i j r at_ before next _ ⟨copies,same⟩
    unfold finish_loop.body
    refine Gives.step fun x got => ?_
    obtain rfl := YieldLoop.same_value (next.symm.trans got)
    refine Gives.step fun after put => Gives.ret ?_
    obtain ⟨c,b⟩ := put_writes _ put
    refine ⟨_,rfl,c.trans copies,fun f => ?_⟩
    rw [b,List.map_append,List.foldl_append,same f]
    unfold now
    rw [List.map_append,List.foldl_append]
    split
    · rename_i e
      simp [Room.all,AnyOrder.put,blit,e]
    · rfl
  · rintro i j after stop all_
    unfold finish_loop.body
    refine Gives.step fun x got => ?_
    obtain rfl := YieldLoop.same_value (stop.symm.trans got)
    exact Gives.ret all_

/-- What a patch puts, one after the other, and what it has then. -/
inductive Puts : List (Std.U64 × Slice Std.U8) → List Room × bald_elf_replace_elf.Writes → List Room × bald_elf_replace_elf.Writes → Prop
  | nil {s} : Puts [] s s
  | cons {a bytes ps rooms writes rooms' writes' s} (one : bald_elf_replace_placed.put inst rooms offset_of writes a bytes = ok (.Ok (),rooms',writes'))
      (rest : Puts ps (rooms'.val,writes') s) : Puts ((a,bytes) :: ps) (rooms.val,writes) s

/-- Rooms in one place. -/
def Alike (r q : Room) : Prop := q.start = r.start ∧ q.offset = r.offset ∧ q.bytes.val.length = r.bytes.val.length

theorem Alike.holds {r q : Room} (e : Alike r q) (a : Std.U64) : Holds q a ↔ Holds r a := by unfold Holds; rw [e.1,e.2.2]

theorem Alike.apart {r q : Room} (e : Alike r q) {w : W Std.U8} (h : Apart (Room.all r) w) : Apart (Room.all q) w := by
  unfold Apart Room.all at *; rw [e.2.1,e.2.2]; exact h

theorem Same.of {rooms after : List Room} (same : Same rooms after) : ∀ q ∈ after, ∃ r ∈ rooms, Alike r q := by
  induction same with
  | nil => simp
  | cons e _ ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,by simp,e⟩
    · obtain ⟨r,m,e⟩ := ih q m; exact ⟨r,by simp [m],e⟩

theorem Same.away {rooms after : List Room} (same : Same rooms after) {a : Std.U64} (h : ∀ q ∈ after, ¬Holds q a) : ∀ r ∈ rooms, ¬Holds r a := by
  induction same with
  | nil => simp
  | cons e _ ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl | m
    · exact fun x => h _ (by simp) ((Alike.holds e a).mpr x)
    · exact ih (fun q m => h q (by simp [m])) r m

theorem Same.home {rooms after : List Room} (same : Same rooms after) {a : Std.U64} {k : Nat} (h : Home inst offset_of after a k) :
    Home inst offset_of rooms a k := by
  rcases h with ⟨before,q,later,rfl,miss,yes,is⟩ | ⟨away,o,call,is⟩
  · induction before generalizing rooms with
    | nil =>
      cases same with
      | cons e s => exact .inl ⟨[],_,_,rfl,by simp,(Alike.holds e a).mp yes,by rw [is,e.1,e.2.1]⟩
    | cons p before ih =>
      cases same with
      | @cons r _ _ _ e s =>
        have no : ¬Holds r a := fun x => miss p (by simp) ((Alike.holds e a).mpr x)
        rcases ih s (fun q m => miss q (by simp [m])) with ⟨b,x,l,rfl,m',y,is⟩ | ⟨out,rest⟩
        · exact .inl ⟨r :: b,x,l,rfl,fun q m => by
            rcases List.mem_cons.mp m with rfl | m
            · exact no
            · exact m' q m,y,is⟩
        · exact .inr ⟨fun q m => by
            rcases List.mem_cons.mp m with rfl | m
            · exact no
            · exact out q m,rest⟩
  · exact .inr ⟨same.away away,o,call,is⟩

theorem Same.good {rooms after : List Room} (same : Same rooms after) {n : Nat} (h : Good n rooms) : Good n after := by
  induction same with
  | nil => exact h
  | @cons r q rs qs e s ih =>
    have p := List.pairwise_cons.mp h.apart
    have rest := ih ⟨fun r m => h.fits r (by simp [m]),p.2⟩
    refine ⟨fun x m => ?_,List.pairwise_cons.mpr ⟨fun x m => ?_,rest.apart⟩⟩
    · rcases List.mem_cons.mp m with rfl | m
      · rw [e.2.1,e.2.2]; exact h.fits r (by simp)
      · exact rest.fits x m
    · obtain ⟨y,my,ey⟩ := Same.of s x m
      exact Alike.apart e ((ey.apart (p.1 y my).symm).symm)

/-- **What a patch puts at addresses.** Each piece of bytes is in the file at the place of its address, as if they were written one after the
other over the file with the empty rooms. (The rooms are in the file, and apart from each other and from what the image has.) -/
theorem files_exact {ps : List (Std.U64 × Slice Std.U8)} {rooms rooms' : List Room} {writes writes' : bald_elf_replace_elf.Writes}
    (puts : Puts inst offset_of ps (rooms,writes) (rooms',writes')) {f : Bytes} (fits : ∀ w ∈ writes.bytes.val, w.1.val + w.2.val.length ≤ f.length)
    (good : Good f.length rooms) (room : ∀ p ∈ ps, ∀ k, Home inst offset_of rooms p.1 k → k + p.2.val.length ≤ f.length)
    (apart : ∀ p ∈ ps, (∀ q ∈ rooms, ¬Holds q p.1) → ∀ k, Home inst offset_of rooms p.1 k → ∀ q ∈ rooms, Apart (Room.all q) (k,p.2.val)) :
    ∃ ws : List (W Std.U8), List.Forall₂ (fun p w => w.2 = p.2.val ∧ (p.2.val = [] ∨ Home inst offset_of rooms p.1 w.1)) ps ws ∧
      now f writes'.bytes.val rooms' = ws.foldl AnyOrder.put (now f writes.bytes.val rooms) := by
  generalize e : (rooms,writes) = s at puts
  generalize e' : (rooms',writes') = t at puts
  induction puts generalizing rooms writes with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.trans e'.symm)
    exact ⟨[],.nil,rfl⟩
  | @cons a bytes ps rooms1 writes1 rooms2 writes2 s one rest ih =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨_,same,what⟩ := put_exact inst offset_of _ _ _ _ _ one rfl
    dsimp only at same what
    have fits' : ∀ w ∈ writes2.bytes.val, w.1.val + w.2.val.length ≤ f.length := by
      rcases what with ⟨_,is⟩ | ⟨k,home,just,_⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj is; exact fits
      · intro w m
        rcases just w m with m | ⟨x,y⟩
        · exact fits w m
        · rw [x,y]; exact room (a,bytes) (by simp) k home
    obtain ⟨ws,each,is⟩ := ih fits' (same.good good) (fun p m k h => room p (by simp [m]) k (same.home inst offset_of h))
      (fun p m out k h q mq => by
        obtain ⟨r,mr,e⟩ := same.of q mq
        exact e.apart (apart p (by simp [m]) (same.away out) k (same.home inst offset_of h) r mr)) rfl e'
    have each : List.Forall₂ (fun p (w : W Std.U8) => w.2 = p.2.val ∧ (p.2.val = [] ∨ Home inst offset_of rooms1.val p.1 w.1)) ps ws :=
      each.imp fun _ _ h => ⟨h.1,h.2.imp id (same.home inst offset_of)⟩
    rcases what with ⟨none_,same2⟩ | ⟨k,home,_,put⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same2
      exact ⟨(0,[]) :: ws,.cons ⟨none_.symm,.inl none_⟩ each,by rw [is]; simp [AnyOrder.put,blit]⟩
    · refine ⟨(k,bytes.val) :: ws,.cons ⟨rfl,.inr home⟩ each,?_⟩
      rw [is,List.foldl_cons,put f fits good (room (a,bytes) (by simp) k home) fun out => apart (a,bytes) (by simp) out k home]

#print axioms files_exact
#print axioms put_exact
#print axioms finish_exact

end PutBytes
