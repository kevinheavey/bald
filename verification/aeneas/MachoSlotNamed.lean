import MachoSlotRows

/-! The requests of Bald for slots that dyld finds by name. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open PartialLoop ParFold MachoSlotRows
namespace MachoSlotNamed
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

theorem copied {s : Slice Std.U8} {v : alloc.vec.Vec Std.U8} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  rw [← same (run.symm.trans h),is]; rfl

/-- `text` is the name that the table holds for `n`. -/
def Called (t : bald_macho_names.NameTable) (n : bald_macho_names.NameId) (text : List Std.U8) : Prop :=
  ∃ c, bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index t n = ok c ∧ text = c.val

open Classical in
/-- Whether a name is in the set. -/
noncomputable def among (s : bald_macho_name_map.NameSet) (n : bald_macho_names.NameId) : Bool := decide (bald_macho_name_map.NameSet.contains s n = ok true)

theorem among_is {s n b} (h : bald_macho_name_map.NameSet.contains s n = ok b) : among s n = b := by
  cases b <;> simp [among,h]

/-- The request for a definition of this image that others may replace. -/
structure Shares (slots : Slots) (p : bald_macho_names.NameId × Std.U64) (r : bald_macho_opcodes.WeakBind) : Prop where
  spot : Inside slots.segments p.2.val → spot slots.segments r.seg.val r.seg_off.val = some p.2.val
  text : Called slots.names p.1 r.name.val
  addend : r.addend.val = 0
  sign : Signs slots r.auth

/-- What `share` does for the slots `ps`. -/
def Shared (self : Slots) (weak : bald_macho_name_map.NameSet) (ps : List (bald_macho_names.NameId × Std.U64)) (s t : std.collections.hash.set.HashSet Std.U64)
    (v w : List bald_macho_opcodes.WeakBind) : Prop :=
  (∀ z, z ∈ t.keys ↔ z ∈ s.keys ∨ ∃ p ∈ ps, among weak p.1 = true ∧ p.2 = z) ∧
    ∃ rs, w = v++rs ∧ List.Forall₂ (Shares self) (ps.filter (among weak ·.1)) rs

theorem inserted {s t : std.collections.hash.set.HashSet Std.U64} {z : Std.U64} {b} (h : std.collections.hash.set.HashSet.insert core.cmp.EqU64 s z = ok (b,t)) :
    ∀ y, y ∈ t.keys ↔ y ∈ s.keys ∨ z = y := by
  rw [std.collections.hash.set.HashSet.insert.spec core.cmp.EqU64 s z (fun _ => rfl)] at h
  cases same h
  intro y
  split
  · rename_i m
    exact ⟨.inl,fun h => h.elim id fun e => e ▸ m⟩
  · simp [or_comm,eq_comm]

theorem share_is {self : Slots} (laid : Laid self.segments) {ps : Slice (bald_macho_names.NameId × Std.U64)} {weak s v t w}
    (run : Slots.share self ps weak s v = ok (.Ok (),t,w)) : Shared self weak ps.val s t v.val w.val := by
  unfold Slots.share at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold Slots.share_loop at run
  refine PartialPicks.sweeps (S := _ × _) (pack := Prod.mk) (fun rest x => ∃ before, ps.val = before++rest ∧ Shared self weak before s x.1 v.val x.2.val)
    (fun r => r.1 = .Ok () → Shared self weak ps.val s r.2.1 v.val r.2.2.val) ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice ps 0) (s := (s,v))
    ⟨[],rfl,by simp,[],by simp,.nil⟩ run rfl
  · rintro i j ⟨n,z⟩ rest ⟨t,w⟩ r next ⟨before,split_,keys,rs,is,all⟩ h
    have h : Slots.share_loop.body self self.segments.text self.segments.base weak i t w = ok r := h
    unfold Slots.share_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨b,asked,h⟩ := bound h
    have asked := among_is asked
    have all_split : ps.val = (before++[(n,z)])++rest := by simp [split_]
    cases b with
    | false =>
      refine .inl ⟨(t,w),(same h).symm,_,all_split,fun y => ?_,rs,is,by simpa [asked] using all⟩
      rw [keys y]; simp [asked]
    | true =>
      obtain ⟨⟨_,t'⟩,put,h⟩ := bound h
      obtain ⟨_,found,h⟩ := bound h
      replace h := tried h
      rcases h with ⟨⟨seg,off⟩,rfl,h⟩ | ⟨e,rfl,h⟩
      · obtain ⟨_,sign,h⟩ := bound h
        obtain ⟨c,called,h⟩ := bound h
        obtain ⟨text,copy,h⟩ := bound h
        obtain ⟨u,push,h⟩ := bound h
        refine .inl ⟨(t',u),(same h).symm,_,all_split,fun y => ?_,_,by rw [pushed _ push,is,List.append_assoc],?_⟩
        · rw [inserted put y,keys y]
          simp [asked,or_assoc,or_and_right,exists_or]
        · rw [List.filter_append]
          refine List.rel_append all ?_
          simp only [List.filter_cons,asked,ite_true,List.filter_nil,List.forall₂_cons,List.Forall₂.nil,and_true]
          exact ⟨fun inside => find_is laid inside found,⟨c,called,copied copy⟩,rfl,auth_is sign⟩
      · leaves h
        exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j ⟨t,w⟩ r next ⟨before,split_,here_⟩ h
    have h : Slots.share_loop.body self self.segments.text self.segments.base weak i t w = ok r := h
    unfold Slots.share_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms share_is

/-- The request for a definition of another image, at `z`. -/
structure Binds (slots : Slots) (z : Nat) (n : bald_macho_names.NameId) (r : bald_macho_opcodes.Bind) : Prop where
  spot : Inside slots.segments z → spot slots.segments r.seg.val r.seg_off.val = some z
  text : Called slots.names n r.name.val
  addend : r.addend.val = 0
  library : ∃ o, bald_macho_name_map.NameMap.get slots.imports n = ok o ∧ r.dylib_ordinal = o.getD bald_macho_ids.DylibOrdinal.SELF
  optional : bald_macho_name_map.NameSet.contains slots.weak_imports n = ok r.weak
  sign : Signs slots r.auth

theorem bind_is {self : Slots} (laid : Laid self.segments) {n} {z : Std.U64} {r} (run : Slots.bind self n z = ok (.Ok r)) : Binds self z.val n r := by
  unfold Slots.bind at run
  obtain ⟨_,found,run⟩ := bound run
  replace run := tried run
  rcases run with ⟨⟨seg,off⟩,rfl,run⟩ | ⟨e,rfl,run⟩
  · obtain ⟨_,sign,run⟩ := bound run
    obtain ⟨o,get,run⟩ := bound run
    obtain ⟨o2,copy,run⟩ := bound run
    obtain ⟨_,h,run⟩ := bound run
    cases same h
    obtain ⟨c,called,run⟩ := bound run
    obtain ⟨text,text_,run⟩ := bound run
    obtain ⟨b,weak,run⟩ := bound run
    cases same run
    refine ⟨fun inside => find_is laid inside found,⟨c,called,copied text_⟩,rfl,⟨o,get,?_⟩,weak,auth_is sign⟩
    cases o <;> cases same copy <;> rfl
  · obtain ⟨_,_,run⟩ := bound run
    cases same run
#print axioms bind_is

/-- What `globals` adds: one request for each name, in slots of `size` bytes. -/
theorem globals_is {self : Slots} (laid : Laid self.segments) {names : Slice bald_macho_names.NameId} {start size : Std.U64} {used used' v w}
    (room : start.val+names.val.length*size.val < 2^64) (run : Slots.globals self names start size used v = ok (.Ok (),used',w)) :
    ∃ rs, w.val = v.val++rs ∧ List.Forall₂ (fun (n : bald_macho_names.NameId × Nat) r => Binds self (start.val+n.2*size.val) n.1 r) names.val.zipIdx rs := by
  unfold Slots.globals at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold Slots.globals_loop at run
  refine PartialPicks.sweeps (S := _ × _ × _) (pack := Prod.mk) (fun rest x => ∃ before, names.val = before++rest ∧
      (rest ≠ [] → x.2.2.val = start.val+before.length*size.val) ∧ ∃ rs, x.2.1.val = v.val++rs ∧
        List.Forall₂ (fun (n : bald_macho_names.NameId × Nat) r => Binds self (start.val+n.2*size.val) n.1 r) before.zipIdx rs)
    (fun r => r.1 = .Ok () → ∃ rs, r.2.2.val = v.val++rs ∧
      List.Forall₂ (fun (n : bald_macho_names.NameId × Nat) r => Binds self (start.val+n.2*size.val) n.1 r) names.val.zipIdx rs)
    ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice names 0) (s := (used,v,start)) ⟨[],rfl,by simp,[],by simp,.nil⟩ run rfl
  · rintro i j n rest ⟨used,w,address⟩ r next ⟨before,split_,place,rs,is,all⟩ h
    have h : Slots.globals_loop.body self self.segments.text self.segments.base size i used w address = ok r := h
    unfold Slots.globals_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨used1,_,h⟩ := bound h
    obtain ⟨_,one,h⟩ := bound h
    have place := place (by simp)
    dsimp only at place is
    replace h := tried h
    rcases h with ⟨q,rfl,h⟩ | ⟨e,rfl,h⟩
    · obtain ⟨u,push,h⟩ := bound h
      obtain ⟨address1,sum,h⟩ := bound h
      refine .inl ⟨(used1,u,address1),(same h).symm,before++[n],by simp [split_],fun more => ?_,_,by dsimp only; rw [pushed _ push,is,List.append_assoc],?_⟩
      · have len : before.length+2 ≤ names.val.length := by
          rw [split_]; cases rest with
          | nil => exact absurd rfl more
          | cons => simp
        have : (before.length+2)*size.val ≤ names.val.length*size.val := Nat.mul_le_mul_right _ len
        have small : address.val+size.val < 2^64 := by rw [place]; rw [Nat.add_mul] at this; omega
        obtain ⟨y,checked,wraps,value⟩ := Straight.plus64 address size (by scalar_tac)
        have : address1 = y := by first
          | exact same (sum.symm.trans checked)
          | exact (same sum).symm.trans wraps
        rw [show ((used1,u,address1).2.2 : Std.U64) = address1 from rfl,this,value,place,List.length_append,List.length_singleton,Nat.add_mul]
        omega
      · rw [List.zipIdx_append]
        refine List.rel_append all ?_
        simpa using place ▸ bind_is laid one
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j ⟨used,w,address⟩ r next ⟨before,split_,_,here_⟩ h
    have h : Slots.globals_loop.body self self.segments.text self.segments.base size i used w address = ok r := h
    unfold Slots.globals_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms globals_is

/-- The same for the slots of variables of threads, which come with their numbers. -/
theorem threads_is {self : Slots} (laid : Laid self.segments) {ps : Slice (bald_macho_ids.TlvpSlotId × bald_macho_names.NameId)} {start : Std.U64} {used used' v w}
    (room : ∀ p ∈ ps.val, start.val+p.1.val*8 < 2^64 ∧ p.1.val*8 ≤ Std.Usize.max) (run : Slots.threads self ps start used v = ok (.Ok (),used',w)) :
    ∃ rs, w.val = v.val++rs ∧ List.Forall₂ (fun p r => Binds self (start.val+p.1.val*8) p.2 r) ps.val rs := by
  unfold Slots.threads at run
  obtain ⟨_,h,run⟩ := bound run
  cases same h
  unfold Slots.threads_loop at run
  refine PartialPicks.sweeps (S := _ × _) (pack := Prod.mk) (fun rest x => ∃ before, ps.val = before++rest ∧ ∃ rs, x.2.val = v.val++rs ∧
        List.Forall₂ (fun p r => Binds self (start.val+p.1.val*8) p.2 r) before rs)
    (fun r => r.1 = .Ok () → ∃ rs, r.2.2.val = v.val++rs ∧ List.Forall₂ (fun p r => Binds self (start.val+p.1.val*8) p.2 r) ps.val rs)
    ?_ ?_ (core.iter.traits.iterator.Iterator.Yields.ofSlice ps 0) (s := (used,v)) ⟨[],rfl,[],by simp,.nil⟩ run rfl
  · rintro i j ⟨k,n⟩ rest ⟨used,w⟩ r next ⟨before,split_,rs,is,all⟩ h
    have h : Slots.threads_loop.body self self.segments.text self.segments.base start i used w = ok r := h
    unfold Slots.threads_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    obtain ⟨used1,_,h⟩ := bound h
    obtain ⟨_,h1,h⟩ := bound h
    cases same h1
    obtain ⟨a,times,h⟩ := bound h
    obtain ⟨_,h1,h⟩ := bound h
    cases same h1
    obtain ⟨z,sum,h⟩ := bound h
    obtain ⟨_,one,h⟩ := bound h
    have small := room (k,n) (by rw [split_]; simp)
    have at_ : z.val = start.val+k.val*8 := by
      have wide : (UScalar.cast .Usize k : Std.Usize).val = k.val := by
        rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
      obtain ⟨b,checked,wraps,value⟩ := Straight.timesSize (UScalar.cast .Usize k) 8#usize (by rw [wide]; exact small.2)
      have ab : a = b := by first
        | exact same (times.symm.trans checked)
        | exact (same times).symm.trans wraps
      have va : (UScalar.cast .U64 a : Std.U64).val = k.val*8 := by
        rw [UScalar.cast_val_eq,ab,value,wide]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) small.1)
      obtain ⟨y,checked,wraps,value⟩ := Straight.plus64 start (UScalar.cast .U64 a) (by rw [va]; have := small.1; scalar_tac)
      have : z = y := by first
        | exact same (sum.symm.trans checked)
        | exact (same sum).symm.trans wraps
      rw [this,value,va]
    replace h := tried h
    rcases h with ⟨q,rfl,h⟩ | ⟨e,rfl,h⟩
    · obtain ⟨u,push,h⟩ := bound h
      refine .inl ⟨(used1,u),(same h).symm,before++[(k,n)],by simp [split_],_,by dsimp only at is ⊢; rw [pushed _ push,is,List.append_assoc],?_⟩
      refine List.rel_append all ?_
      simpa using at_ ▸ bind_is laid one
    · leaves h
      exact .inr ⟨_,(same h).symm,nofun⟩
  · rintro i j ⟨used,w⟩ r next ⟨before,split_,here_⟩ h
    have h : Slots.threads_loop.body self self.segments.text self.segments.base start i used w = ok r := h
    unfold Slots.threads_loop.body at h
    obtain ⟨_,one,h⟩ := bound h
    obtain rfl := same (one.symm.trans next)
    refine ⟨_,(same h).symm,fun _ => ?_⟩
    rw [split_,List.append_nil]; exact here_
#print axioms threads_is
end MachoSlotNamed
