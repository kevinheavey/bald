import ParPicks
import MachoFinishDyld

/-! What Bald asks of dyld for the slots that the linker makes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open PartialLoop ParFold
namespace MachoSlotRows
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

abbrev Segment := bald_macho_core.SegOut

/-- The address at an offset in a segment. Those for data come after the one with the code. Bald numbers them in the order of the file, and dyld
counts the same way. -/
def spot (s : SlotSegments) (seg off : Nat) : Option Nat :=
  if s.text.val < seg then (s.data.val[seg-(s.text.val+1)]?).bind fun s => if off < s.vmsize.val then some (s.vmaddr.val+off) else none else none

/-- What layout says of the segments for data. -/
structure Laid (s : SlotSegments) : Prop where
  few : s.text.val+1+s.data.val.length < 256
  ends : ∀ d ∈ s.data.val, d.vmaddr.val+d.vmsize.val < 2^64

/-- An address is in a segment for data. -/
def Inside (s : SlotSegments) (z : Nat) : Prop := ∃ d ∈ s.data.val, d.vmaddr.val ≤ z ∧ z < d.vmaddr.val+d.vmsize.val

theorem difference {x y z : Std.U64} (le : y.val ≤ x.val) (h : (x - y : Result Std.U64) = ok z ∨ (lift (Std.U64.wrapping_sub x y) : Result Std.U64) = ok z) :
    z.val = x.val-y.val := by
  obtain ⟨w,checked,wraps,is⟩ := Straight.minus64 x y le
  rcases h with h | h
  · rw [← is,same (h.symm.trans checked)]
  · rw [← is,← same h,wraps]

/-- **Where a slot is.** -/
theorem find_is {s : SlotSegments} (laid : Laid s) {z : Std.U64} (inside : Inside s z.val) {seg off}
    (run : SlotSegments.find s z = ok (.Ok (seg,off))) : spot s seg.val off.val = some z.val := by
  unfold SlotSegments.find at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  obtain ⟨xs,yields,are,has⟩ := PartialPicks.enumerated s.data 0#usize _ rfl
  unfold SlotSegments.find_loop at run
  obtain ⟨d,mem,lo,hi⟩ := inside
  obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨p,there,_,is⟩ := has n d (Nat.zero_le _) at_
  refine PartialPicks.sweeps (S := Unit) (pack := fun i _ => i) (fun rest _ => (∀ p ∈ rest, s.data.val[p.1.val]? = some p.2) ∧ ∃ p ∈ rest, p.2 = d)
    (fun r => ∀ seg off, r = .Ok (seg,off) → spot s seg.val off.val = some z.val) ?_ ?_ yields (s := ()) ⟨are,p,there,is⟩ run _ _ rfl
  · rintro i j ⟨k,g⟩ rest _ r next ⟨are,p,there,is⟩ h
    unfold SlotSegments.find_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    have at_ := are _ List.mem_cons_self
    have small := laid.ends g (List.mem_of_getElem? at_)
    obtain ⟨e,checked,wraps,is_⟩ := Straight.plus64 g.vmaddr g.vmsize (by scalar_tac)
    simp only [checked,wraps,lift,bind_ok,uncurry_apply_pair] at h
    -- The segment that holds the address isn't passed over.
    have on (no : ¬ (g.vmaddr.val ≤ z.val ∧ z.val < e.val)) : (∀ p ∈ rest, s.data.val[p.1.val]? = some p.2) ∧ ∃ p ∈ rest, p.2 = d := by
      refine ⟨fun p m => are p (List.mem_cons_of_mem _ m),?_⟩
      rcases List.mem_cons.mp there with rfl | m
      · exact absurd ⟨by rw [show g = d from is]; exact lo,by rw [is_,show g = d from is]; exact hi⟩ no
      · exact ⟨p,m,is⟩
    split at h
    · rename_i lo'
      split at h
      · rename_i hi'
        refine .inr ?_
        have few := laid.few
        have lt := (List.getElem?_eq_some_iff.mp at_).1
        have wide8 (x : Std.U8) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
          rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
        have w := wide8 s.text
        obtain ⟨a,s1,w1,v1⟩ := Straight.plusSize (UScalar.cast .Usize s.text) 1#usize (by rw [w]; scalar_tac)
        obtain ⟨b,s2,w2,v2⟩ := Straight.plusSize a k (by rw [v1,w]; have : (1#usize : Std.Usize).val = 1 := rfl; scalar_tac)
        have finish {osi : bald_macho_ids.OutputSegmentId} {off : Std.U64} (h2 : bald_macho_ids.OutputSegmentId.from_usize_unchecked b = ok osi)
            (sub : (z - g.vmaddr : Result Std.U64) = ok off ∨ (lift (Std.U64.wrapping_sub z g.vmaddr) : Result Std.U64) = ok off) :
            spot s osi.val off.val = some z.val := by
          have num : osi.val = s.text.val+1+k.val := by
            have one : (1#usize : Std.Usize).val = 1 := rfl
            have v : b.val = s.text.val+1+k.val := by rw [v2,v1,w,one]
            unfold bald_macho_ids.OutputSegmentId.from_usize_unchecked at h2
            simp only [lift,bind_ok] at h2
            have done (h : (UScalar.cast .U8 b : Std.U8) = osi) : osi.val = s.text.val+1+k.val := by
              rw [← h,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by rw [v]; exact Nat.lt_trans (Nat.add_lt_add_left lt _) few),v]
            -- Only a build with assertions compares the number.
            first
              | exact done (same h2)
              | (obtain ⟨_,_,h2⟩ := bound h2; exact done (same h2))
          have le : g.vmaddr.val ≤ z.val := lo'
          unfold spot
          rw [num,ite_eq_left (by omega),show s.text.val+1+k.val-(s.text.val+1) = k.val by omega,at_,difference le sub]
          have hi : z.val < e.val := hi'
          rw [is_] at hi
          simp only [Option.bind_some,show z.val-g.vmaddr.val < g.vmsize.val by omega,ite_true,Option.some.injEq]
          omega
        split at h
        on_goal 1 => split at h
        on_goal 1 =>
          obtain ⟨_,_,h⟩ := bound h
          exact ⟨_,(same h).symm,nofun⟩
        all_goals
          obtain ⟨_,h1,h⟩ := bound h
          cases same h1
          simp only [s1,w1,s2,w2,bind_ok] at h
          obtain ⟨osi,h2,h⟩ := bound h
          first
          | exact ⟨_,(same h).symm,by rintro _ _ ⟨⟩; exact finish h2 (.inr rfl)⟩
          | (obtain ⟨off,sub,h⟩ := bound h
             exact ⟨_,(same h).symm,by rintro _ _ ⟨⟩; exact finish h2 (.inl sub)⟩)
      · rename_i hi'
        exact .inl ⟨(),(same h).symm,on fun x => hi' x.2⟩
    · rename_i lo'
      exact .inl ⟨(),(same h).symm,on fun x => lo' x.1⟩
  · rintro i j _ r _ ⟨_,p,m,_⟩
    cases m
#print axioms find_is

theorem held {s : std.collections.hash.set.HashSet Std.U64} {z : Std.U64} {b : Bool}
    (h : std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.U64) core.cmp.EqU64 s z = ok b) : b = true ↔ z ∈ s.keys := by
  have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.U64) core.cmp.EqU64 s z id (fun _ _ => rfl) (fun _ => rfl)
  rw [this] at h
  rw [← same h]; simp

/-- A question mark goes on only with a value. -/
theorem tried {T E X : Type} {r : core.result.Result T E} {go : core.ops.control_flow.ControlFlow (core.result.Result Never E) T → Result X} {y : X}
    (h : (core.result.Result.Insts.CoreOpsTry.branch r >>= go) = ok y) : (∃ v, r = .Ok v ∧ go (.Continue v) = ok y) ∨ ∃ e, r = .Err e ∧ go (.Break (.Err e)) = ok y := by
  cases r with
  | Ok v => exact .inl ⟨v,rfl,(Straight.pass (r := core.result.Result.Insts.CoreOpsTry.branch (.Ok v)) (x := .Continue v) rfl go).symm.trans h⟩
  | Err e => exact .inr ⟨e,rfl,(Straight.pass (r := core.result.Result.Insts.CoreOpsTry.branch (.Err e)) (x := .Break (.Err e)) rfl go).symm.trans h⟩

/-- The way out of an error. -/
macro "leaves" h:ident : tactic => `(tactic| (try simp only [uncurry_apply_pair] at $h:ident; obtain ⟨_,one,$h⟩ := bound $h; obtain ⟨_,_,one⟩ := bound one; cases same one))

/-- A pointer has a signature only if its slot is one of those that are signed. -/
def Signs (slots : Slots) (a : Option SharedTypes.bald_macho_chain_encoding.Auth) : Prop := slots.signed.keys = [] → a = none

theorem auth_is {self : Slots} {z a} (run : Slots.auth self z = ok a) : Signs self a := by
  intro none_
  unfold Slots.auth at run
  obtain ⟨b,h,run⟩ := bound run
  have is := held h
  rw [none_] at is
  cases b with
  | true => cases is.mp rfl
  | false => exact (same run).symm

/-- A row that moves the pointer in a slot with the image. -/
structure Slides (slots : Slots) (z : Std.U64) (r : bald_macho_opcodes.Rebase) : Prop where
  spot : Inside slots.segments z.val → spot slots.segments r.seg.val r.seg_off.val = some z.val
  sign : Signs slots r.auth

theorem rebase_is {self : Slots} (laid : Laid self.segments) {z : Std.U64} {shared} {v w} (run : Slots.rebase self z shared v = ok (.Ok (),w)) :
    (z ∈ shared.keys ∧ w = v) ∨ z ∉ shared.keys ∧ ∃ r, w.val = v.val++[r] ∧ Slides self z r := by
  unfold Slots.rebase at run
  obtain ⟨b,h,run⟩ := bound run
  have is := held h
  cases b with
  | true => exact .inl ⟨is.mp rfl,(congrArg Prod.snd (same run)).symm⟩
  | false =>
    refine .inr ⟨fun m => (Bool.false_ne_true (is.mpr m)).elim,?_⟩
    simp only [Bool.false_eq_true,ite_false] at run
    obtain ⟨_,found,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨⟨seg,off⟩,rfl,run⟩ | ⟨e,rfl,run⟩
    · simp only [uncurry_apply_pair] at run
      obtain ⟨_,sign,run⟩ := bound run
      obtain ⟨_,push,run⟩ := bound run
      cases same run
      exact ⟨_,pushed _ push,fun inside => find_is laid inside found,auth_is sign⟩
    · leaves run
      cases same run

/-- What `slide` adds to `v` for the slots `zs`. -/
def Slid (self : Slots) (shared : std.collections.hash.set.HashSet Std.U64) (zs : List Std.U64) (v w : List bald_macho_opcodes.Rebase) : Prop :=
  ∃ rs, w = v++rs ∧ List.Forall₂ (Slides self)
    (zs.filter (· ∉ shared.keys)) rs

theorem Slid.more {self : Slots} (laid : Laid self.segments) {shared zs v} {w u : alloc.vec.Vec bald_macho_opcodes.Rebase} {z} (h : Slid self shared zs v w.val)
    (run : Slots.rebase self z shared w = ok (.Ok (),u)) : Slid self shared (zs++[z]) v u.val := by
  obtain ⟨rs,is,all⟩ := h
  rcases rebase_is laid run with ⟨m,rfl⟩ | ⟨m,r,is',at_⟩
  · exact ⟨rs,is,by simpa [m] using all⟩
  · refine ⟨rs++[r],by rw [is',is,List.append_assoc],?_⟩
    rw [List.filter_append]
    refine List.rel_append all ?_
    simpa [m] using at_

theorem slide_is {self : Slots} (laid : Laid self.segments) {zs : Slice Std.U64} {shared v w} (run : Slots.slide self zs shared v = ok (.Ok (),w)) :
    Slid self shared zs.val v.val w.val := by
  unfold Slots.slide at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold Slots.slide_loop at run
  refine PartialPicks.sweeps (pack := Prod.mk) (fun rest w => ∃ before, zs.val = before++rest ∧ Slid self shared before v.val w.val)
    (fun r => r.1 = .Ok () → Slid self shared zs.val v.val r.2.val) ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice zs 0) (s := v)
    ⟨[],rfl,[],by simp,.nil⟩ run rfl
  · rintro i j z rest w r next ⟨before,split_,here_⟩ h
    have h : Slots.slide_loop.body self self.segments.text self.segments.base shared i w = ok r := h
    unfold Slots.slide_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨⟨_,u⟩,step,h⟩ := bound h
    simp only [uncurry_apply_pair] at h
    replace h := tried h
    rcases h with ⟨_,rfl,h⟩ | ⟨e,rfl,h⟩
    · exact .inl ⟨u,(same h).symm,before++[z],by simp [split_],here_.more laid step⟩
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j w r next ⟨before,split_,here_⟩ h
    have h : Slots.slide_loop.body self self.segments.text self.segments.base shared i w = ok r := h
    unfold Slots.slide_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_

theorem slide_threads_is {self : Slots} (laid : Laid self.segments) {zs : Slice (Std.U64 × Std.U64)} {shared v w}
    (run : Slots.slide_threads self zs shared v = ok (.Ok (),w)) : Slid self shared (zs.val.map (·.2)) v.val w.val := by
  unfold Slots.slide_threads at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold Slots.slide_threads_loop at run
  refine PartialPicks.sweeps (pack := Prod.mk) (fun rest w => ∃ before, zs.val = before++rest ∧ Slid self shared (before.map (·.2)) v.val w.val)
    (fun r => r.1 = .Ok () → Slid self shared (zs.val.map (·.2)) v.val r.2.val) ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice zs 0) (s := v)
    ⟨[],rfl,[],by simp,.nil⟩ run rfl
  · rintro i j ⟨a,z⟩ rest w r next ⟨before,split_,here_⟩ h
    have h : Slots.slide_threads_loop.body self self.segments.text self.segments.base shared i w = ok r := h
    unfold Slots.slide_threads_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨⟨_,u⟩,step,h⟩ := bound h
    simp only [uncurry_apply_pair] at h
    replace h := tried h
    rcases h with ⟨_,rfl,h⟩ | ⟨e,rfl,h⟩
    · exact .inl ⟨u,(same h).symm,before++[(a,z)],by simp [split_],by rw [List.map_append]; exact here_.more laid step⟩
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j w r next ⟨before,split_,here_⟩ h
    have h : Slots.slide_threads_loop.body self self.segments.text self.segments.base shared i w = ok r := h
    unfold Slots.slide_threads_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms slide_threads_is
end MachoSlotRows
