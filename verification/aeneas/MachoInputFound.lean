import MachoInputSlots

/-! Relocations for all pointers of a section. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_types (RelocationInfo)
open bald_macho_indirect_slots (Object Slots find_slots slot_relocation)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- What the search says about slot `k`, given the places that have a relocation. -/
def Searched (σ : Type) [Foreign σ] [Calls σ] (o : Object) (sc : bald_macho_indirect_slots.Section) (own : List Std.I32) (k : Nat) (x : MachoLink.Bald.Found) : Prop :=
  ∃ (slot : Std.Usize) (offset : Std.I32) (r : Option (Std.U32 × Bool)), slot.val = k ∧ offset.val = 8*k ∧
    slot_relocation (σ := σ) o sc 8#u64 slot (decide (offset ∈ own)) = ok (.Ok r) ∧ x = r.map fun x => (recordOf ⟨offset,x.1⟩,x.2)

/-- What has been found before slot `k`. -/
structure Found (σ : Type) [Foreign σ] [Calls σ] (o : Object) (sc : bald_macho_indirect_slots.Section) (own : List Std.I32) (k : Nat) (added : List RelocationInfo) (gone : List Std.I32)
    (found : List MachoLink.Bald.Found) : Prop where
  count : found.length = k
  each : ∀ i x, found[i]? = some x → Searched σ o sc own i x
  adds : added.map recordOf = MachoLink.Bald.recordsOf found
  goes : gone.map (·.val.toNat) = MachoLink.Bald.replacedOf found
  low : ∀ a ∈ gone, 0 ≤ a.val ∧ a.val < 8*k
  places : ∀ a ∈ added, 0 ≤ a.r_address.val

theorem Found.more {o sc} {own : List Std.I32} {k : Nat} {added : List RelocationInfo} {gone : List Std.I32} {found} (at_ : Found σ o sc own k added gone found) {x} {added' : List RelocationInfo} {gone' : List Std.I32} (one : Searched σ o sc own k x)
    (a : added'.map recordOf = added.map recordOf ++ MachoLink.Bald.recordsOf [x]) (g : gone'.map (·.val.toNat) = gone.map (·.val.toNat) ++ MachoLink.Bald.replacedOf [x])
    (low : ∀ a ∈ gone', a ∈ gone ∨ a.val = 8*k) (places : ∀ a ∈ added', a ∈ added ∨ a.r_address.val = 8*k) : Found σ o sc own (k+1) added' gone' (found ++ [x]) := by
  obtain ⟨count,each,ha,hg,hl,hp⟩ := at_
  refine ⟨by simp [count],fun i y e => ?_,by rw [a,ha]; simp [MachoLink.Bald.recordsOf],by rw [g,hg]; simp [MachoLink.Bald.replacedOf,List.filterMap_append],
    fun a m => ?_,fun a m => ?_⟩
  · by_cases lt : i < k
    · rw [List.getElem?_append_left (by omega)] at e; exact each i y e
    · have : i = k := by have := (List.getElem?_eq_some_iff.mp e).1; simp [count] at this; omega
      subst this
      rw [← count] at e
      simp at e
      rw [← e]; exact one
  · rcases low a m with m | m
    · have := hl a m; omega
    · omega
  · rcases places a m with m | m
    · exact hp a m
    · omega

theorem i32_ok {i : Std.Usize} {r : core.result.Result Std.I32 core.num.error.TryFromIntError} {v} (h : I32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i = ok r) (e : r = .Ok v) : v.val = i.val := by
  unfold I32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from at h
  have h := same h
  subst h
  split at e
  · cases e; simp
  · cases e

theorem reason_ok {α ε C : Type} {i1 i2} {r : core.result.Result α ε} {c : C} {x : α}
    (h : core.result.Result.Insts.AnyhowContext.context i1 i2 r c = ok (.Ok x)) : r = .Ok x := by
  cases r with
  | Ok a => simpa [core.result.Result.Insts.AnyhowContext.context] using h
  | Err e => simp [core.result.Result.Insts.AnyhowContext.context] at h

theorem eight : (UScalar.cast .Usize (8#u64 : Std.U64) : Std.Usize) = 8#usize := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h])

@[simp] theorem vec_val {α : Type} (s : Slice α) : ({ slice := s } : alloc.vec.Vec α).val = s.val := rfl

theorem seen {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem dropped {α : Type} (s : Slice α) (i : Std.Usize) : (s.drop i).val = s.val.drop i.val := by simp [Slice.drop]

theorem slots_loop {o : Object} {sc : bald_macho_indirect_slots.Section} {own : alloc.vec.Vec Std.I32} (sorted : own.deref.val.Pairwise fun a b => a.val ≤ b.val) {n : Nat}
    (_room : 8*n ≤ Std.Usize.max) {it : core.ops.range.Range Std.Usize} {v v1 r} (last : it.end.val = n) (first : it.start.val ≤ n) {found} (at_ : Found σ o sc own.deref.val it.start.val v.val v1.val found)
    (h : bald_macho_indirect_slots.find_slots_loop (σ := σ) o sc it o.is32 o.indirect o.symbol_count sc.flags sc.size sc.offset sc.reserved1 8#u64 own v v1 = ok (.Ok r)) :
    ∃ found, Found σ o sc own.deref.val n r.added.val r.superseded.val found := by
  unfold bald_macho_indirect_slots.find_slots_loop at h
  refine loop_ok (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ ∃ found, Found σ o sc own.deref.val x.1.start.val x.2.1.val x.2.2.val found) (fun x => n - x.1.start.val)
    (fun y => ∀ r, y = .Ok r → ∃ found, Found σ o sc own.deref.val n r.added.val r.superseded.val found) ?_ ?_ _ _ ⟨last,first,found,at_⟩ h r rfl
  · rintro ⟨it,v,v1⟩ ⟨it',w,w1⟩ ⟨last,first,found,at_⟩ step
    dsimp only at *
    unfold bald_macho_indirect_slots.find_slots_loop.body at step
    peel step with x next
    obtain ⟨x,it1⟩ := x
    rcases ParseRun.range_ok next with ⟨rfl,_⟩ | ⟨rfl,lt,e1,e2⟩
    · cases same step
    peel step with w8 is
    obtain rfl := same is
    rw [eight] at step
    peel step with i6 prod
    have prod : i6.val = it.start.val * 8 := by
      have : i6.val = it.start.val * (8#usize : Std.Usize).val := by
        first | exact ParseRun.times prod | exact ParseRun.scaled prod (by simp; omega)
      simpa using this
    peel step with r0 tried
    peel step with r1 is
    pass step with val e
    subst e
    have offset := i32_ok tried (reason_ok is)
    peel step with r2 search
    peel step with covered test
    have test := search_ok (v := own.deref) sorted search test
    subst test
    peel step with r3 go
    pass step with info e
    subst e
    have one : Searched σ o sc own.deref.val it.start.val (info.map fun x => (recordOf ⟨val,x.1⟩,x.2)) := ⟨it.start,val,info,rfl,by omega,go,rfl⟩
    cases info with
    | none =>
      cases same step
      refine ⟨⟨by rw [e1]; exact last,by omega,found ++ [none],?_⟩,by omega⟩
      rw [e2]
      exact at_.more one (by simp [MachoLink.Bald.recordsOf]) (by simp [MachoLink.Bald.replacedOf]) (fun a m => .inl m) (fun a m => .inl m)
    | some info =>
      obtain ⟨i7,b1⟩ := info
      dsimp only at step
      peel step with v2 push
      have push := pushed push
      split at step
      · rename_i yes
        peel step with v3 push1
        have push1 := pushed push1
        cases same step
        subst yes
        refine ⟨⟨by rw [e1]; exact last,by omega,found ++ [Option.map (fun x => (recordOf ⟨val,x.1⟩,x.2)) (some (i7,true))],?_⟩,by omega⟩
        rw [e2]
        refine at_.more one (by simp [MachoLink.Bald.recordsOf,push]) (by simp [MachoLink.Bald.replacedOf,push1,recordOf]) (fun a m => ?_) (fun a m => ?_)
        · rw [push1] at m; simp at m; rcases m with m | rfl; exacts [.inl m,.inr (by omega)]
        · rw [push] at m; simp at m; rcases m with m | rfl; exacts [.inl m,.inr (by dsimp only; omega)]
      · rename_i no
        cases same step
        obtain rfl : b1 = false := by simpa using no
        refine ⟨⟨by rw [e1]; exact last,by omega,found ++ [Option.map (fun x => (recordOf ⟨val,x.1⟩,x.2)) (some (i7,false))],?_⟩,by omega⟩
        rw [e2]
        refine at_.more one (by simp [MachoLink.Bald.recordsOf,push]) (by simp [MachoLink.Bald.replacedOf]) (fun a m => .inl m) (fun a m => ?_)
        rw [push] at m; simp at m; rcases m with m | rfl; exacts [.inl m,.inr (by dsimp only; omega)]
  · rintro ⟨it,v,v1⟩ z ⟨last,first,found,at_⟩ step r rfl
    dsimp only at *
    unfold bald_macho_indirect_slots.find_slots_loop.body at step
    peel step with x next
    obtain ⟨x,it1⟩ := x
    rcases ParseRun.range_ok next with ⟨rfl,_⟩ | ⟨rfl,lt,e1,e2⟩
    · cases same step
      exact ⟨found,by rwa [show n = it.start.val by omega]⟩
    exfalso
    peel step with w8 is
    peel step with i6 prod
    peel step with r0 tried
    peel step with r1 is1
    peel step with cf go
    rcases branched.mp go with ⟨val,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · peel step with r2 search
      peel step with covered test
      peel step with r3 is3
      peel step with cf1 go1
      rcases branched.mp go1 with ⟨info,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · cases info with
        | none => cases same step
        | some info =>
          obtain ⟨i7,b1⟩ := info
          dsimp only at step
          peel step with v2 push
          split at step
          · peel step with v3 push1
            cases same step
          · cases same step
      · peel step with r4 back
        cases same step
        exact residual back
    · peel step with r2 back
      cases same step
      exact residual back

theorem find_ok {o : Object} {sc : bald_macho_indirect_slots.Section} {relocs : Slice RelocationInfo} {r} (room : sc.size.val ≤ Std.Usize.max)
    (h : find_slots (σ := σ) o sc 8#u64 relocs = ok (.Ok r)) :
    ∃ own found, (∀ a, a ∈ own ↔ ∃ x ∈ relocs.val, x.r_address = a) ∧ Found σ o sc own (sc.size.val/8) r.added.val r.superseded.val found := by
  unfold find_slots at h
  peel h with i is
  cases same is
  peel h with m is
  cases same is
  peel h with places all
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice relocs 0).map
    (fn := bald_macho_indirect_slots.find_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared5RelocationInfoI32) (f := ()) (g := (·.r_address)) (fun _ _ => rfl)
  obtain ⟨w,made,vals⟩ := yields.collect (by simp)
  obtain rfl := same (made.symm.trans all)
  peel h with x is
  cases same is
  peel h with s1 sort
  obtain ⟨perm,sorted⟩ := sorted_ok sort
  peel h with n8 quotient
  have quotient : n8.val = sc.size.val/8 := by
    obtain ⟨z,made,z_⟩ := Straight.result (Std.U64.div_spec sc.size (y := 8#u64) (by simp))
    cases same (made.symm.trans quotient)
    simpa using z_
  peel h with n is
  obtain rfl := same is
  have cast : (UScalar.cast .Usize n8 : Std.Usize).val = sc.size.val/8 := by
    rw [UScalar.cast_val_eq,← quotient]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (m := Std.Usize.max) (by omega) (by simp only [Std.Usize.max,Std.Usize.numBits_def]; have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega))
  have room' : 8*(sc.size.val/8) ≤ Std.Usize.max := Nat.le_trans (Nat.mul_div_le _ _) room
  obtain ⟨found,at_⟩ := slots_loop (n := sc.size.val/8) (own := w.deref_mut.2 s1) (found := []) (by simpa [alloc.vec.Vec.deref_mut,alloc.vec.Vec.deref] using sorted) room' (by exact cast) (Nat.zero_le _) ⟨rfl,by simp,rfl,rfl,by simp,by simp⟩ h
  refine ⟨_,found,fun a => ?_,at_⟩
  have : ∀ a, a ∈ s1.val ↔ ∃ x ∈ relocs.val, x.r_address = a := by
    intro a
    rw [perm.mem_iff]
    show a ∈ w.val ↔ _
    rw [vals]; simp
  simpa [alloc.vec.Vec.deref_mut,alloc.vec.Vec.deref] using this a

/-! ## The contents without the initial values -/

theorem edited {α : Type} (l x : List α) (a n : Nat) :
    (l.setSlice! a x)[n]? = if a ≤ n ∧ n < a + x.length ∧ n < l.length then x[n - a]? else l[n]? := by
  unfold List.setSlice!
  simp only [List.getElem?_append,List.length_append,List.length_take,List.getElem?_take,List.getElem?_drop]
  by_cases inside : n < l.length
  · split_ifs <;> first | omega | rfl | (congr 1; omega)
  · rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega : l.length ≤ n)]
    split_ifs <;> first | omega | (apply List.getElem?_eq_none; omega)

/-- Eight bytes set to zero. -/
theorem cleared {v w : List Std.U8} {p : Nat} (room : p + 8 ≤ v.length) (e : w = v.setSlice! p ((v.drop p).setSlice! 0 (List.replicate 8 0#u8))) :
    bytes w = MachoLink.Read.clearSlot (bytes v) p := by
  have long : w.length = v.length := by rw [e,List.length_setSlice!]
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro k
  have left : (bytes w).data[k]? = w[k]?.map raw := by simp [bytes]
  have right : (bytes v).data[k]? = v[k]?.map raw := by simp [bytes]
  by_cases inside : k < (bytes v).size
  · have : k < v.length := by simpa [bytes,ByteArray.size] using inside
    rw [MachoLink.Bald.clear_get _ _ _ inside,left,right,e,edited,edited]
    simp only [List.length_setSlice!,List.length_drop,List.length_replicate,List.getElem?_drop]
    have low (h : p ≤ k) : p + (k - p) = k := by omega
    split_ifs
    all_goals first
      | omega
      | rfl
      | (rw [List.getElem?_replicate,ite_eq_left (by omega)]; rfl)
      | (rw [low (by omega)])
  · have small : v.length ≤ k := by simpa [bytes,ByteArray.size] using inside
    rw [left,List.getElem?_eq_none (by omega),Array.getElem?_eq_none]
    · rfl
    · have := MachoLink.Bald.clear_size (bytes v) p
      simp only [ByteArray.size] at this inside
      omega

theorem fill_loop {l : List Std.I32} : ∀ {it : core.slice.iter.Iter Std.I32} {v w : alloc.vec.Vec Std.U8}, it.slice.val.drop it.i = l → (∀ a ∈ l, 0 ≤ a.val) →
    bald_macho_indirect_slots.synthesize_loop it 8#u64 v = ok w → bytes w.val = (l.map (·.val.toNat)).foldl MachoLink.Read.clearSlot (bytes v.val) := by
  induction l with
  | nil =>
    intro it v w rest _ h
    unfold bald_macho_indirect_slots.synthesize_loop at h
    rw [loop] at h
    peel h with r step
    unfold bald_macho_indirect_slots.synthesize_loop.body at step
    peel step with x next
    obtain ⟨x,it'⟩ := x
    rcases take_ok next with ⟨rfl,_⟩ | ⟨y,rfl,at_,rfl⟩
    · cases same step
      cases same h
      rfl
    · rw [← List.head?_drop,rest] at at_
      cases at_
  | cons a l ih =>
    intro it v w rest low h
    unfold bald_macho_indirect_slots.synthesize_loop at h
    rw [loop] at h
    peel h with r step
    unfold bald_macho_indirect_slots.synthesize_loop.body at step
    peel step with x next
    obtain ⟨x,it'⟩ := x
    rcases take_ok next with ⟨rfl,done⟩ | ⟨y,rfl,at_,rfl⟩
    · rw [List.drop_eq_nil_of_le done] at rest; cases rest
    rw [← List.head?_drop,rest] at at_
    cases at_
    peel step with i is
    obtain rfl := same is
    peel step with x is
    obtain ⟨s,back⟩ := x
    peel step with w8 is8
    obtain rfl := same is8
    rw [eight] at step
    peel step with y is1
    obtain ⟨s1,back1⟩ := y
    peel step with s2 fill
    cases same step
    dsimp only at h
    have number : (IScalar.hcast .Usize a : Std.Usize).val = a.val.toNat := by
      have low := low a (by simp)
      have high := a.hBounds
      rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt low]
      simp only [IScalarTy.numBits,UScalarTy.numBits] at high ⊢
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
    simp only [alloc.vec.Vec.index_mut] at is
    peel is with y cut
    cases same is
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut] at cut
    split at cut
    case isFalse => exact (failed cut).elim
    rename_i in1
    cases same cut
    simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at is1
    split at is1
    case isFalse => exact (failed is1).elim
    rename_i in2
    cases same is1
    have zeros : s2.val = List.replicate 8 0#u8 := by
      obtain ⟨z,made,_,zeros⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 _ 0#u8 (by simp [core.clone.CloneU8]))
      cases same (made.symm.trans fill)
      rw [zeros]
      congr 1
      simp only [Slice.length] at in2
      simp only [Slice.length,Slice.from_val,List.slice,List.drop_zero,List.length_take]
      exact Nat.min_eq_left in2
    have here : bytes ((v.slice.val.setSlice! (IScalar.hcast .Usize a : Std.Usize).val ((v.slice.val.drop (IScalar.hcast .Usize a : Std.Usize).val).setSlice! 0 s2.val))) =
        MachoLink.Read.clearSlot (bytes v.val) a.val.toNat := by
      refine cleared ?_ (by rw [zeros,number]; rfl)
      simp only [Slice.length,dropped,List.length_drop] at in1 in2
      rw [number] at in1 in2
      have in2 : 8 ≤ v.slice.val.length - a.val.toNat := in2
      show _ ≤ v.slice.val.length
      omega
    rw [List.map_cons,List.foldl_cons,← here]
    refine (ih (by rw [← List.drop_drop,rest]; rfl) (fun x m => low x (List.mem_cons_of_mem _ m)) h).trans ?_
    congr 2
    simp only [vec_val,Slice.from_val,dropped]

theorem listed_in (s : Slice Std.I32) (x : Std.I32) : core.slice.Slice.contains core.cmp.PartialEqI32 s x = ok (decide (x ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons a l ih =>
    rw [List.anyM]
    have : core.cmp.PartialEqI32.eq x a = ok (decide (x = a)) := by simp [core.cmp.PartialEqI32]
    rw [this]
    by_cases e : x = a
    · simp [e]; rfl
    · simp [e,ih]

theorem appended {α A : Type} {v w u u' : alloc.vec.Vec α} (h : alloc.vec.Vec.append A v w = ok (u,u')) : u.val = v.val ++ w.val := by
  unfold alloc.vec.Vec.append at h
  split at h
  · cases same h; simp
  · exact (failed h).elim

/-- The records, and the contents if they changed. -/
theorem synthesize_ok {o : Object} {sc : bald_macho_indirect_slots.Section} {relocs relocs' : alloc.vec.Vec RelocationInfo} {r back} (wide : o.is32 = false)
    (room : sc.offset.val + sc.size.val ≤ o.data.val.length) (h : bald_macho_indirect_slots.synthesize (σ := σ) o sc relocs none = ok (.Ok r,relocs',back)) :
    ∃ (own gone : List Std.I32) (added : List RelocationInfo) (found : List MachoLink.Bald.Found), (∀ a, a ∈ own ↔ ∃ x ∈ relocs.val, x.r_address = a) ∧ Found σ o sc own (sc.size.val/8) added gone found ∧
      sc.size.val % 8 = 0 ∧ back = none ∧ relocs'.val = relocs.val.filter (fun x => !decide (x.r_address ∈ gone)) ++ added ∧
      ((gone = [] ∧ r = none) ∨ ∃ w, r = some w ∧
        bytes w.val = (gone.map (·.val.toNat)).foldl MachoLink.Read.clearSlot (bytes (field o.data.val sc.offset.val sc.size.val))) := by
  unfold bald_macho_indirect_slots.synthesize at h
  peel h with w8 is
  rw [wide] at is
  cases same is
  peel h with b whole
  have whole := same whole
  obtain ⟨rfl,h⟩ | ⟨_,h⟩ := ParseRun.tested h
  case' inr =>
    exfalso
    repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    cases same h
  peel h with r1 look
  have cap := o.data.property
  peel h with cf tried
  rcases branched.mp tried with ⟨val,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  · obtain ⟨own,found,own_,at_⟩ := find_ok (by omega) look
    refine ⟨own,val.superseded.val,val.added.val,found,(by simpa only [seen] using own_),at_,by simpa using whole,?_⟩
    dsimp only at h
    peel h with y skip
    obtain ⟨o1,fb⟩ := y
    cases same skip
    peel h with y skip
    cases same skip
    peel h with b1 empty
    have empty := same empty
    split at h
    · rename_i yes
      rw [yes] at empty
      have none_ : val.superseded.val = [] := by simpa using empty
      peel h with y join
      obtain ⟨u,u'⟩ := y
      have join := appended join
      cases same h
      exact ⟨rfl,by rw [join,none_]; simp,.inl ⟨none_,rfl⟩⟩
    · peel h with u keep
      rw [alloc.vec.Vec.retain_filter _ _ _ (fun x => !decide (x.r_address ∈ val.superseded.val)) (by
        intro x
        unfold bald_macho_indirect_slots.synthesize.closure_2.Insts.CoreOpsFunctionFnMutTupleShared7RelocationInfoBool
        dsimp only [bald_macho_indirect_slots.synthesize.closure_2.Insts.CoreOpsFunctionFnMutTupleShared7RelocationInfoBool.call_mut]
        rw [listed_in]; simp only [Std.bind_ok,seen]
        first | rfl | (simp; done))] at keep
      cases same keep
      peel h with y join
      obtain ⟨u,u'⟩ := y
      have join := appended join
      peel h with start is
      obtain rfl := same is
      peel h with long is
      obtain rfl := same is
      peel h with stop sum
      peel h with s1 cut
      peel h with v copy
      peel h with it is
      cases same is
      peel h with w fill
      cases same h
      refine ⟨rfl,by rw [join]; simp,.inr ⟨w,rfl,?_⟩⟩
      rw [fill_loop (l := val.superseded.val) (by simp only [List.drop_zero,seen]) (fun a m => (at_.low a m).1) fill]
      have copy : v.val = s1.val := by
        obtain ⟨z,made,e⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s1 (by simp [core.clone.CloneU8]))
        cases same (made.symm.trans copy)
        rw [e]; rfl
      have offset := widened sc.offset
      have size : (UScalar.cast .Usize sc.size : Std.Usize).val = sc.size.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (m := Std.Usize.max) (by omega) (by simp only [Std.Usize.max,Std.Usize.numBits_def]; have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega))
      have sum : stop.val = (UScalar.cast .Usize sc.offset : Std.Usize).val + (UScalar.cast .Usize sc.size : Std.Usize).val := by
        first
        | exact ParseRun.plus sum
        | exact ParseRun.wrapped (m := o.data.len) sum (by rw [offset,size]; simpa using room)
      obtain ⟨_,_,cut⟩ := cut_ok cut
      rw [copy,cut,show stop.val - (UScalar.cast .Usize sc.offset : Std.Usize).val = sc.size.val by omega,offset]
  · peel h with r2 back_
    cases same h
    exact (residual back_).elim

/-- **A section of pointers has the Lean linker's records and contents.** -/
theorem pointers_ok (pods : Pods σ) {o : Object} {sc : bald_macho_indirect_slots.Section} {s p : MachoLink.Section} {places table numbers} (at_ : Pointed o sc s places table numbers)
    {relocs relocs' : alloc.vec.Vec RelocationInfo} {r back arch} (plain : ∀ x ∈ relocs.val, 0 ≤ x.r_address.val) (kind : [6,7,0x14].contains (s.flags % 256) = true)
    (before : MachoLink.Bald.joined arch (·.target places.size numbers) none ((relocs.val.map recordOf).map MachoLink.Bald.raw) = .ok s.fixups.toList)
    (h : bald_macho_indirect_slots.synthesize (σ := σ) o sc relocs none = ok (.Ok r,relocs',back)) (lean : MachoLink.Read.addSlots s places table numbers = .ok p) :
    back = none ∧ (∀ x ∈ relocs'.val, 0 ≤ x.r_address.val) ∧
    MachoLink.Bald.joined arch (·.target places.size numbers) none ((relocs'.val.map recordOf).map MachoLink.Bald.raw) = .ok p.fixups.toList ∧
    p = { s with data := p.data, fixups := p.fixups } ∧ ((r = none ∧ p.data = s.data) ∨ ∃ w, r = some w ∧ p.data = bytes w.val) := by
  obtain ⟨own,gone,added,found,own_,all,whole,back_,rows,contents⟩ := synthesize_ok at_.wide at_.room h
  have covers (i : Nat) (offset : Std.I32) (e : offset.val = 8*i) : decide (offset ∈ own) = decide (∃ r ∈ relocs.val.map recordOf, r.offset = 8*i) := by
    congr 1
    rw [own_]
    apply propext
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨_,List.mem_map_of_mem m,by simp only [recordOf]; omega⟩
    · rintro ⟨_,m,at_⟩
      obtain ⟨x,m',rfl⟩ := List.mem_map.mp m
      have := plain x m'
      simp only [recordOf] at at_
      exact ⟨x,m',IScalar.eq_of_val_eq (by omega)⟩
  obtain ⟨_,joined_,data,shape⟩ := MachoLink.Bald.slots_same (found := found) kind lean before (by rw [all.count,at_.size]) (fun i x t hx ht => by
    obtain ⟨slot,offset,r,rfl,e,run,rfl⟩ := all.each i x hx
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [all.count] at lt
    rw [← covers _ offset e] at ht ⊢
    exact relocation_ok pods at_ (by omega) e run ht)
  refine ⟨back_,fun x m => ?_,?_,shape,?_⟩
  · rw [rows] at m
    rcases List.mem_append.mp m with m | m
    · exact plain x (List.mem_filter.mp m).1
    · exact all.places x m
  · rw [← joined_,rows,List.map_append,all.adds]
    congr 3
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x m
    simp only [Function.comp,← all.goes]
    congr 1
    rw [Bool.eq_iff_iff,decide_eq_true_eq,List.contains_iff_mem,List.mem_map]
    refine ⟨fun g => ⟨_,g,rfl⟩,fun ⟨a,g,e⟩ => ?_⟩
    have := plain x m
    have := all.low a g
    simp only [recordOf] at e
    rwa [← IScalar.eq_of_val_eq (show a.val = x.r_address.val by omega)]
  · rw [data,← all.goes]
    rcases contents with ⟨rfl,rfl⟩ | ⟨w,rfl,e⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨w,rfl,by rw [e,at_.data]⟩

#print axioms pointers_ok

end MachoInput
