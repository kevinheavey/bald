import LayoutUnloaded
import LoopRun

/-! Where the sections go in the file that a link does not load: after the loaded ones, one after the other. -/
open Aeneas Aeneas.Std Result bald_layout_unloaded
namespace FilePlaces
-- The two builds of the crate count in different ways, so each needs other steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Section := bald_layout_merge_types.OutputSection
abbrev Id := bald_layout_merge_types.OutputSectionId

def number (id : Id) : Nat := UScalar.val (ty := .U32) id
def pos (s : Section) : Nat := UScalar.val (ty := .U64) s.offset

/-- The program sees the section in memory. -/
def Loaded (s : Section) : Prop := s.flags.val.testBit 1

/-- A loaded section without bytes in the file lies past `z`. -/
def Past (z : Nat) (s : Section) : Prop :=
  z < pos s ∧ Loaded s ∧ (s.size.val = 0 ∨ s.sh_type.val = 8 ∧ s.flags.val.testBit 10)

theorem bit {f m : Std.U64} (k : Nat) (is : m.val = 2^k) : f &&& m = 0#u64 ↔ f.val.testBit k = false := by
  have e : (f &&& m).val = 2^k * (f.val.testBit k).toNat := by rw [UScalar.val_and,is,Nat.and_two_pow,Nat.mul_comm]
  rw [UScalar.eq_equiv,e]
  cases f.val.testBit k <;> simp

theorem alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  rw [bald_elf_types.SHF_ALLOC]; exact Straight.shl _ _ (by decide)
theorem tls : bald_elf_types.SHF_TLS = ok 1024#u64 := by
  rw [bald_elf_types.SHF_TLS]; exact Straight.shl _ _ (by decide)

theorem nobits (s : Section) : ∃ b, bald_layout_merge_types.OutputSection.is_nobits s = ok b ∧ (b = true ↔ s.sh_type.val = 8) := by
  refine ⟨_,rfl,?_⟩
  simp [UScalar.eq_equiv,bald_elf_types.SHT_NOBITS]

theorem empty (s : Section) (z : Std.U64) : ∃ b, empty_past s z = ok b ∧ (b = true ↔ Past z.val s) := by
  obtain ⟨n,run,isN⟩ := nobits s
  have l := bit (f := s.flags) 1 (m := 2#u64) rfl
  have t := bit (f := s.flags) 10 (m := 1024#u64) rfl
  unfold empty_past Past Loaded pos
  simp only [bald_address_domains.FileOffset.get,alloc,tls,run,lift,bind_ok]
  by_cases a : s.offset > z
  swap
  · exact ⟨false,by rw [ite_eq_right a],by simp only [Bool.false_eq_true,false_iff]; exact fun h => a h.1⟩
  rw [ite_eq_left a]
  have a' : z.val < UScalar.val (ty := .U64) s.offset := a
  cases b : s.flags.val.testBit 1 with
  | false => exact ⟨false,by simp [l.mpr b],by simp⟩
  | true =>
    have b' : ¬s.flags &&& 2#u64 = 0#u64 := by rw [l,b]; simp
    by_cases c : s.size = 0#u64
    · exact ⟨true,by simp [b',c],by simp [a',c]⟩
    have c' : s.size.val ≠ 0 := fun h => c ((UScalar.eq_equiv _ _).mpr h)
    cases n with
    | false => exact ⟨false,by simp [b',c],by simp at isN; simp [c',isN]⟩
    | true =>
      refine ⟨s.flags &&& 1024#u64 != 0#u64,by simp [b',c],?_⟩
      rw [bne_iff_ne,ne_eq,t]
      simp [a',c',isN.mp rfl]

/-- The order names sections, each once. -/
structure Order (outs : Slice Section) (order : Slice Id) : Prop where
  once : (order.val.map number).Nodup
  valid : ∀ id ∈ order.val, number id < outs.val.length

/-- The section at a position of the order. -/
def At (outs : Slice Section) (order : Slice Id) (k : Nat) (s : Section) : Prop :=
  ∃ id, order.val[k]? = some id ∧ outs.val[number id]? = some s

theorem At.same {outs order k s t} (x : At outs order k s) (y : At outs order k t) : s = t := by
  obtain ⟨a,b,c⟩ := x; obtain ⟨d,e,f⟩ := y
  obtain rfl := Option.some.inj (b.symm.trans e)
  exact Option.some.inj (c.symm.trans f)

theorem Order.fetch {outs order} (o : Order outs order) {i : Std.Usize} (h : i.val < order.val.length) :
    ∃ id j s, Slice.index_usize order i = ok id ∧ order.val[i.val]? = some id ∧
      bald_layout_merge_types.OutputSectionId.index id = ok j ∧ j.val = number id ∧ outs.val[j.val]? = some s := by
  have here := List.getElem?_eq_getElem h
  have wide : (UScalar.cast .Usize (order.val[i.val] : Std.U32)).val = number order.val[i.val] := by simp [number]
  have lt := o.valid _ (List.getElem_mem h)
  exact ⟨_,_,_,LoopRun.peek here,here,rfl,wide,by rw [wide]; exact List.getElem?_eq_getElem lt⟩

/-- Writing the section at one position keeps the others. -/
theorem Order.write {outs order} (o : Order outs order) {k : Nat} {id : Id} {j : Std.Usize} (y : Section)
    (at_ : order.val[k]? = some id) (is : j.val = number id) :
    Order (outs.set j y) order ∧ At (outs.set j y) order k y ∧ (∀ n s, n ≠ k → (At (outs.set j y) order n s ↔ At outs order n s)) ∧
      ∀ n, n ≠ number id → (outs.set j y).val[n]? = outs.val[n]? := by
  have after : (outs.set j y).val = outs.val.set (number id) y := by simp [is]
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have room := o.valid id (List.mem_of_getElem? at_)
  refine ⟨⟨o.once,by rw [after,List.length_set]; exact o.valid⟩,⟨id,at_,by rw [after,List.getElem?_set_self room]⟩,fun n s ne => ?_,
    fun n ne => by rw [after,List.getElem?_set_ne (Ne.symm ne)]⟩
  refine exists_congr fun i => and_congr_right fun f => ?_
  rw [after,List.getElem?_set_ne]
  intro clash
  have a : (order.val.map number)[k]? = some (number id) := by simp [at_]
  have b : (order.val.map number)[n]? = some (number id) := by simp [f,clash]
  exact ne ((List.Nodup.getElem?_inj (by simpa using lt) o.once).mp (a.trans b.symm)).symm

/-- Only sections of the order differ. -/
def Others (order : Slice Id) (outs outs' : Slice Section) : Prop :=
  outs'.val.length = outs.val.length ∧ ∀ n, n ∉ order.val.map number → outs'.val[n]? = outs.val[n]?

theorem Others.write {order : Slice Id} {a b : Slice Section} (x : Others order a b) {k : Nat} {id : Id} {j : Std.Usize} (y : Section)
    (at_ : order.val[k]? = some id) (is : j.val = number id) : Others order a (b.set j y) := by
  have after : (b.set j y).val = b.val.set (number id) y := by simp [is]
  refine ⟨by rw [after,List.length_set]; exact x.1,fun n no => ?_⟩
  rw [after,List.getElem?_set_ne]
  · exact x.2 n no
  · rintro rfl; exact no (List.mem_map_of_mem (List.mem_of_getElem? at_))

/-- A section goes back to the offset `p` if it lies past `z`. -/
def Back (z : Nat) (s s' : Section) : Prop :=
  (¬Past z s → s' = s) ∧ (Past z s → s' = { s with offset := s'.offset } ∧ pos s' ≤ z ∧
    ((∃ e, s.align.val = 2^e) → pos s' % s.align.val = 0))

theorem kept_in {outs : Slice Section} {order : Slice Id} (o : Order outs order) (z : Std.U64)
    (aligns : ∀ k s, At outs order k s → Past z.val s → ∃ e, s.align.val = 2^e) :
    ∃ outs', keep_in_file outs order z = ok outs' ∧ Order outs' order ∧ Others order outs outs' ∧
      ∀ k s, At outs order k s → ∃ s', At outs' order k s' ∧ Back z.val s s' := by
  have short := order.property
  have len : (Slice.len order).val = order.val.length := by simp
  -- The widest alignment.
  obtain ⟨widest,run,⟨e,isE⟩,most⟩ : ∃ w, keep_in_file_loop0 outs order z 1#u64 0#usize = ok w ∧ (∃ e, w.val = 2^e) ∧
      ∀ k s, At outs order k s → Past z.val s → s.align.val ∣ w.val := by
    unfold keep_in_file_loop0
    refine LoopRun.run (fun (a : Std.U64 × Std.Usize) => keep_in_file_loop0.body outs order z a.1 a.2) order.val.length
      (fun n a => a.2.val = n ∧ n ≤ order.val.length ∧ (∃ e, a.1.val = 2^e) ∧
        ∀ k s, k < n → At outs order k s → Past z.val s → s.align.val ∣ a.1.val)
      (fun (w : Std.U64) => (∃ e, w.val = 2^e) ∧ ∀ k s, At outs order k s → Past z.val s → s.align.val ∣ w.val) ?_ 0 _
      ⟨rfl,Nat.zero_le _,⟨0,rfl⟩,fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    rintro n ⟨a,k⟩ ⟨rfl,le,⟨e,isE⟩,all_⟩
    simp only at isE all_ le ⊢
    unfold keep_in_file_loop0.body
    by_cases more : k.val < order.val.length
    swap
    · refine .inr ⟨a,by rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)],⟨e,isE⟩,fun j s at_ p => all_ j s ?_ at_ p⟩
      obtain ⟨id,f,-⟩ := at_
      have := (List.getElem?_eq_some_iff.mp f).1; omega
    obtain ⟨id,j,s,g₁,g₂,g₃,g₄,g₅⟩ := o.fetch more
    obtain ⟨b,test,isB⟩ := empty s z
    obtain ⟨k',u₁,u₂,u₃⟩ := LoopRun.up k (by omega)
    have here : At outs order k.val s := ⟨id,g₂,by rw [← g₄]; exact g₅⟩
    rw [ite_eq_left (by rw [UScalar.lt_equiv,len]; exact more)]
    simp only [g₁,g₃,LoopRun.peek g₅,test,bind_ok]
    cases b with
    | false =>
      refine .inl ⟨(a,k'),by simp [u₁,u₂,lift],more,u₃,by omega,⟨e,isE⟩,fun i t lt at_ p => ?_⟩
      by_cases q : i = k.val
      · subst q; rw [← here.same at_] at p; exact absurd (isB.mpr p) (by simp)
      · exact all_ i t (by omega) at_ p
    | true =>
      obtain ⟨d,isD⟩ := aligns _ s here (isB.mp rfl)
      have top : (core.cmp.impls.OrdU64.max a s.align).val = 2^(max e d) := by
        have : (core.cmp.impls.OrdU64.max a s.align).val = max a.val s.align.val := by simp
        rw [this,isE,isD]
        rcases Nat.le_total e d with h|h
        · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_right (by decide) h)]
        · rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_right (by decide) h)]
      refine .inl ⟨(core.cmp.impls.OrdU64.max a s.align,k'),by simp [u₁,u₂,lift],more,u₃,by omega,⟨_,top⟩,fun i t lt at_ p => ?_⟩
      show t.align.val ∣ (core.cmp.impls.OrdU64.max a s.align).val
      rw [top]
      by_cases q : i = k.val
      · subst q; rw [← here.same at_,isD]; exact Nat.pow_dvd_pow 2 (Nat.le_max_right _ _)
      · have := all_ i t (by omega) at_ p
        rw [isE] at this; exact this.trans (Nat.pow_dvd_pow 2 (Nat.le_max_left _ _))
  have some_ : 0 < widest.val := by rw [isE]; exact Nat.two_pow_pos e
  obtain ⟨r,rem,isR⟩ := Straight.result (UScalar.rem_spec z (y := widest) (by omega))
  obtain ⟨start,sub₁,sub₂,isS⟩ := Straight.minus64 z r (by rw [isR]; exact Nat.mod_le _ _)
  have low : start.val ≤ z.val := by omega
  have even : widest.val ∣ start.val := by
    rw [isS,isR]; exact Nat.dvd_sub_mod _
  unfold keep_in_file
  simp only [run,rem,bind_ok,sub₁,sub₂,lift]
  unfold keep_in_file_loop1
  obtain ⟨outs',go,q⟩ := LoopRun.run (fun (a : Slice Section × Std.Usize) => keep_in_file_loop1.body order z start a.1 a.2)
    order.val.length
    (fun n a => a.2.val = n ∧ n ≤ order.val.length ∧ Order a.1 order ∧ Others order outs a.1 ∧
      ∀ k s, At outs order k s → (k < n → ∃ s', At a.1 order k s' ∧ Back z.val s s') ∧ (n ≤ k → At a.1 order k s))
    (fun outs' => Order outs' order ∧ Others order outs outs' ∧
      ∀ k s, At outs order k s → ∃ s', At outs' order k s' ∧ Back z.val s s') (by
    rintro n ⟨outs₁,k⟩ ⟨rfl,le,o₁,others,all_⟩
    simp only at o₁ others all_ le ⊢
    unfold keep_in_file_loop1.body
    by_cases more : k.val < order.val.length
    swap
    · refine .inr ⟨outs₁,by rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)],o₁,others,fun j s at_ => (all_ j s at_).1 ?_⟩
      obtain ⟨id,f,-⟩ := at_
      have := (List.getElem?_eq_some_iff.mp f).1; omega
    obtain ⟨id,j,s,g₁,g₂,g₃,g₄,g₅⟩ := o₁.fetch more
    obtain ⟨b,test,isB⟩ := empty s z
    obtain ⟨k',u₁,u₂,u₃⟩ := LoopRun.up k (by omega)
    have here : At outs₁ order k.val s := ⟨id,g₂,by rw [← g₄]; exact g₅⟩
    -- The section that this step changes.
    let s' : Section := if b = true then { s with offset := start } else s
    have back : Back z.val s s' := by
      refine ⟨fun no => ?_,fun yes => ?_⟩
      · have : b = false := by cases b; rfl; exact absurd (isB.mp rfl) no
        simp [s',this]
      · have t : b = true := isB.mpr yes
        have is : s' = { s with offset := start } := by simp [s',t]
        rw [is]
        refine ⟨rfl,low,fun _ => Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ?_ even)⟩
        obtain ⟨u,atU⟩ : ∃ u, At outs order k.val u :=
          ⟨_,id,g₂,List.getElem?_eq_getElem (o.valid id (List.mem_of_getElem? g₂))⟩
        obtain rfl := here.same ((all_ _ u atU).2 le_rfl)
        exact most _ _ atU yes
    obtain ⟨o₂,new,rest,-⟩ := o₁.write s' g₂ g₄
    refine .inl ⟨(outs₁.set j s',k'),?_,more,u₃,by omega,o₂,others.write s' g₂ g₄,fun i t at_ => ⟨fun lt => ?_,fun ge => ?_⟩⟩
    · rw [ite_eq_left (by rw [UScalar.lt_equiv,len]; exact more)]
      simp only [g₁,g₃,LoopRun.slot g₅,test,bind_ok]
      cases b <;> simp [u₁,u₂,lift,s',test,bald_address_domains.FileOffset.new]
    · by_cases q : i = k.val
      · subst q
        obtain rfl := here.same ((all_ _ t at_).2 le_rfl)
        exact ⟨s',new,back⟩
      · obtain ⟨t',f,g⟩ := (all_ i t at_).1 (by omega)
        exact ⟨t',(rest i t' q).mpr f,g⟩
    · exact (rest i t (by omega)).mpr ((all_ i t at_).2 (by omega))) 0 (outs,0#usize)
    ⟨rfl,Nat.zero_le _,o,⟨rfl,fun _ _ => rfl⟩,fun k s at_ => ⟨fun h => absurd h (Nat.not_lt_zero _),fun _ => at_⟩⟩
  exact ⟨outs',go,q⟩

/-- What a section takes in the file. -/
def room (s : Section) : Nat := if s.sh_type.val = 8 then 0 else s.size.val

/-- A section that a link does not load has its place between `z` and `off`. -/
structure Filed (z off : Nat) (s s' : Section) : Prop where
  same : s' = { s with offset := s'.offset }
  within : z ≤ pos s' ∧ pos s' + room s ≤ off
  even : s.sh_type.val ≠ 8 → pos s' % max s.align.val 1 = 0

/-- Between `z` and `off` lie the sections that a link does not load, in their order. The others keep their places, or
go back to the end of the loaded ones if they have no bytes. -/
structure Placed (outs outs' : Slice Section) (order : Slice Id) (z off : Nat) : Prop where
  row : Order outs' order
  others : Others order outs outs'
  grows : z ≤ off
  each : ∀ k s, At outs order k s → ∃ s', At outs' order k s' ∧ (Loaded s → Back z s s') ∧ (¬Loaded s → Filed z off s s')
  apart : ∀ i j s t, i < j → At outs' order i s → At outs' order j t → ¬Loaded s → ¬Loaded t → pos s + room s ≤ pos t

theorem room_same {s s' : Section} (h : s' = { s with offset := s'.offset }) : room s' = room s ∧ (Loaded s' ↔ Loaded s) := by
  rw [h]; exact ⟨rfl,Iff.rfl⟩

theorem extent_exact (s : Section) (z : Std.U64) : ∃ r, extent s z = ok r ∧ ∀ a b, r = some (a,b) →
    z.val ≤ a.val ∧ a.val + room s = b.val ∧ (s.sh_type.val ≠ 8 → a.val % max s.align.val 1 = 0) := by
  obtain ⟨n,run,isN⟩ := nobits s
  unfold extent room
  simp only [run,bind_ok]
  cases n with
  | true =>
    refine ⟨some (z,z),by simp,?_⟩
    rintro a b h
    obtain ⟨rfl,rfl⟩ : z = a ∧ z = b := by simpa using h
    have := isN.mp rfl
    exact ⟨le_rfl,by simp [this],fun no => absurd this no⟩
  | false =>
    have no : s.sh_type.val ≠ 8 := fun h => by simpa using isN.mpr h
    have wide : (core.cmp.impls.OrdU64.max s.align 1#u64).val = max s.align.val 1 := by simp
    simp only [Bool.false_eq_true,ite_false,lift,bind_ok]
    have spec := UScalar.checked_next_multiple_of_spec z (core.cmp.impls.OrdU64.max s.align 1#u64)
    cases n : UScalar.checked_next_multiple_of z (core.cmp.impls.OrdU64.max s.align 1#u64) with
    | none => exact ⟨none,by simp [U64.checked_next_multiple_of,n,core.option.FromResidual.from_residual],by simp⟩
    | some a =>
      rw [n] at spec
      obtain ⟨-,isA⟩ := spec
      have add := U64.checked_add_bv_spec a s.size
      cases m : U64.checked_add a s.size with
      | none => exact ⟨none,by simp [U64.checked_next_multiple_of,n,m,core.option.FromResidual.from_residual],by simp⟩
      | some c =>
        rw [m] at add
        refine ⟨some (a,c),by simp [U64.checked_next_multiple_of,n,m],?_⟩
        rintro x y h
        obtain ⟨rfl,rfl⟩ : a = x ∧ c = y := by simpa using h
        rw [wide] at isA
        have up := UScalar.roundUp_spec z.val (max s.align.val 1) (by omega)
        exact ⟨by rw [isA]; exact up.1,by simp [no]; omega,fun _ => by rw [isA]; exact Nat.mod_eq_zero_of_dvd up.2.1⟩

theorem placed {outs : Slice Section} {order : Slice Id} (o : Order outs order) (z : Std.U64)
    (aligns : ∀ k s, At outs order k s → Past z.val s → ∃ e, s.align.val = 2^e) :
    ∃ r outs' off, place outs order z = ok (r,outs',off) ∧ (r = .Ok () → Placed outs outs' order z.val off.val) := by
  have short := order.property
  have len : (Slice.len order).val = order.val.length := by simp
  unfold place place_loop
  suffices h : ∃ b : core.result.Result Unit Std.Usize × Slice Section × Std.U64, loop _ (outs,z,false,0#usize) = ok b ∧ (b.1 = .Ok () → Placed outs b.2.1 order z.val b.2.2.val) by
    obtain ⟨⟨r,outs',off⟩,run,q⟩ := h
    exact ⟨r,outs',off,run,q⟩
  refine LoopRun.run (fun (a : Slice Section × Std.U64 × Bool × Std.Usize) =>
      place_loop.body order z a.1 a.2.1 a.2.2.1 a.2.2.2) order.val.length
    (fun n a => a.2.2.2.val = n ∧ n ≤ order.val.length ∧ Order a.1 order ∧ Others order outs a.1 ∧ z.val ≤ a.2.1.val ∧
      (a.2.2.1 = false → ∀ k s, k < n → At outs order k s → ¬Past z.val s) ∧
      (∀ k s, At outs order k s → (n ≤ k → At a.1 order k s) ∧ (k < n → ∃ s', At a.1 order k s' ∧ (Loaded s → s' = s) ∧
        (¬Loaded s → Filed z.val a.2.1.val s s'))) ∧
      ∀ i j s t, i < j → j < n → At a.1 order i s → At a.1 order j t → ¬Loaded s → ¬Loaded t → pos s + room s ≤ pos t)
    (fun b => b.1 = .Ok () → Placed outs b.2.1 order z.val b.2.2.val) ?_ 0 (outs,z,false,0#usize)
    ⟨rfl,Nat.zero_le _,o,⟨rfl,fun _ _ => rfl⟩,le_rfl,fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun k s at_ => ⟨fun _ => at_,fun h => absurd h (Nat.not_lt_zero _)⟩,fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro n ⟨outs₁,off,past,k⟩ ⟨rfl,le,o₁,others,above,calm,each,apart⟩
  simp only at o₁ others above calm each apart le ⊢
  unfold place_loop.body
  have inside {a : Slice Section} {i s} (at_ : At a order i s) : i < order.val.length := by
    obtain ⟨id,f,-⟩ := at_; exact (List.getElem?_eq_some_iff.mp f).1
  by_cases more : k.val < order.val.length
  swap
  · -- All have places. Sections past the end go back.
    rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)]
    have full {a : Slice Section} {i s} (at_ : At a order i s) : i < k.val := by have := inside at_; omega
    cases past with
    | false =>
      refine .inr ⟨(.Ok (),outs₁,off),by simp,fun _ => ⟨o₁,others,above,fun i s at_ => ?_,fun i j s t lt a b => apart i j s t lt (full b) a b⟩⟩
      obtain ⟨s',f,g,h⟩ := (each i s at_).2 (full at_)
      exact ⟨s',f,fun l => ⟨fun _ => g l,fun p => absurd p (calm rfl i s (full at_) at_)⟩,h⟩
    | true =>
      have old {i s} (at_ : At outs₁ order i s) : ∃ u, At outs order i u ∧ (Loaded u → s = u) ∧ (¬Loaded u → Filed z.val off.val u s) := by
        obtain ⟨id,f,-⟩ := id at_
        have atU : At outs order i _ := ⟨id,f,List.getElem?_eq_getElem (o.valid id (List.mem_of_getElem? f))⟩
        obtain ⟨s',a,b,c⟩ := (each i _ atU).2 (full at_)
        obtain rfl := at_.same a
        exact ⟨_,atU,b,c⟩
      obtain ⟨outs₂,run,o₂,others₂,back⟩ := kept_in o₁ z (fun i s at_ p => by
        obtain ⟨u,atU,b,c⟩ := old at_
        by_cases l : Loaded u
        · obtain rfl := b l; exact aligns i _ atU p
        · exact absurd ((room_same (c l).same).2.mp p.2.1) l)
      -- Sections without a load do not move again.
      have still {i s} (at_ : At outs₁ order i s) (l : ¬Loaded s) : At outs₂ order i s := by
        obtain ⟨s',a,b⟩ := back i s at_
        rw [b.1 fun p => l p.2.1] at a; exact a
      have was {i s} (at_ : At outs₂ order i s) (l : ¬Loaded s) : At outs₁ order i s := by
        obtain ⟨id,f,-⟩ := id at_
        have atU : At outs₁ order i _ := ⟨id,f,List.getElem?_eq_getElem (o₁.valid id (List.mem_of_getElem? f))⟩
        obtain ⟨s',a,b⟩ := back i _ atU
        obtain rfl := at_.same a
        by_cases p : Past z.val (outs₁.val[number id]'(o₁.valid id (List.mem_of_getElem? f)))
        · exact absurd ((room_same (b.2 p).1).2.mpr p.2.1) l
        · rw [b.1 p]; exact atU
      refine .inr ⟨(.Ok (),outs₂,off),by simp [run],fun _ => ⟨o₂,?_,above,fun i s at_ => ?_,fun i j s t lt a b l m =>
        apart i j s t lt (full b) (was a l) (was b m) l m⟩⟩
      · exact ⟨others₂.1.trans others.1,fun i no => (others₂.2 i no).trans (others.2 i no)⟩
      obtain ⟨s',f,g,h⟩ := (each i s at_).2 (full at_)
      by_cases l : Loaded s
      · obtain rfl := g l
        obtain ⟨s₂,a,b⟩ := back i _ f
        exact ⟨s₂,a,fun _ => b,fun no => absurd l no⟩
      · exact ⟨s',still f (fun x => l ((room_same (h l).same).2.mp x)),fun x => absurd x l,h⟩
  obtain ⟨id,j,s,g₁,g₂,g₃,g₄,g₅⟩ := o₁.fetch more
  obtain ⟨b,test,isB⟩ := empty s z
  obtain ⟨k',u₁,u₂,u₃⟩ := LoopRun.up k (by omega)
  have here : At outs₁ order k.val s := ⟨id,g₂,by rw [← g₄]; exact g₅⟩
  obtain ⟨u,atU⟩ : ∃ u, At outs order k.val u := ⟨_,id,g₂,List.getElem?_eq_getElem (o.valid id (List.mem_of_getElem? g₂))⟩
  obtain rfl := here.same ((each _ u atU).1 le_rfl)
  have l := bit (f := s.flags) 1 (m := 2#u64) rfl
  obtain ⟨r,ext,isR⟩ := extent_exact s off
  rw [ite_eq_left (by rw [UScalar.lt_equiv,len]; exact more)]
  simp only [g₁,g₃,LoopRun.slot g₅,bind_ok,uncurry_apply_pair,test,alloc,lift]
  -- The next state, after this section became `s'` and the file ends at `off'`.
  have next (s' : Section) (off' : Std.U64) (up : off.val ≤ off'.val) (one : Loaded s → s' = s) (two : ¬Loaded s → Filed z.val off'.val s s')
      (after : ¬Loaded s → off.val ≤ pos s') :
      k'.val = k.val + 1 ∧ k.val + 1 ≤ order.val.length ∧ Order (outs₁.set j s') order ∧ Others order outs (outs₁.set j s') ∧ z.val ≤ off'.val ∧
      ((past || b) = false → ∀ i t, i < k.val + 1 → At outs order i t → ¬Past z.val t) ∧
      (∀ i t, At outs order i t → (k.val + 1 ≤ i → At (outs₁.set j s') order i t) ∧ (i < k.val + 1 → ∃ t', At (outs₁.set j s') order i t' ∧
        (Loaded t → t' = t) ∧ (¬Loaded t → Filed z.val off'.val t t'))) ∧
      ∀ i n t v, i < n → n < k.val + 1 → At (outs₁.set j s') order i t → At (outs₁.set j s') order n v → ¬Loaded t → ¬Loaded v → pos t + room t ≤ pos v := by
    obtain ⟨o₂,new,rest,-⟩ := o₁.write s' g₂ g₄
    refine ⟨u₃,by omega,o₂,others.write s' g₂ g₄,above.trans up,fun no i t lt at_ => ?_,fun i t at_ => ⟨fun ge => ?_,fun lt => ?_⟩,
      fun i n t v lt low x y a c => ?_⟩
    · rw [Bool.or_eq_false_iff] at no
      by_cases q : i = k.val
      · subst q; rw [at_.same atU]; exact fun p => by simpa [no.2] using isB.mpr p
      · exact calm no.1 i t (by omega) at_
    · exact (rest i t (by omega)).mpr ((each i t at_).1 (by omega))
    · by_cases q : i = k.val
      · subst q; rw [at_.same atU]; exact ⟨s',new,one,two⟩
      · obtain ⟨t',f,g,h⟩ := (each i t at_).2 (by omega)
        exact ⟨t',(rest i t' q).mpr f,g,fun n => ⟨(h n).same,⟨(h n).within.1,(h n).within.2.trans up⟩,(h n).even⟩⟩
    · have x' := (rest i t (by omega)).mp x
      by_cases q : n = k.val
      · subst q
        obtain rfl := y.same new
        have unl : ¬Loaded s := fun h => c (by rw [one h]; exact h)
        obtain ⟨id',f',-⟩ := x'
        have atT : At outs order i _ := ⟨id',f',List.getElem?_eq_getElem (o.valid id' (List.mem_of_getElem? f'))⟩
        obtain ⟨t',f,g,h⟩ := (each i _ atT).2 (by omega)
        obtain rfl := f.same ((rest i t (by omega)).mp x)
        have h := h fun m => a (by rw [g m]; exact m)
        have := h.within.2; have := after unl
        rw [(room_same h.same).1]; omega
      · exact apart i n t v lt (by omega) x' ((rest n v q).mp y) a c
  by_cases m : s.flags &&& 2#u64 = 0#u64
  · have unl : ¬Loaded s := by unfold Loaded; rw [l.mp m]; simp
    simp only [m,ite_true,ext,bind_ok]
    cases r with
    | none => exact .inr ⟨_,rfl,by simp⟩
    | some p =>
      obtain ⟨a,c⟩ := p
      obtain ⟨p₁,p₂,p₃⟩ := isR a c rfl
      exact .inl ⟨(outs₁.set j { s with offset := a },c,past || b,k'),by
        simp [u₁,u₂,bald_address_domains.FileOffset.new],more,next _ c (by omega) (fun h => absurd h unl) (fun _ =>
          ⟨rfl,⟨above.trans p₁,p₂.le⟩,p₃⟩) (fun _ => p₁)⟩
  · have yes : Loaded s := by
      unfold Loaded; cases h : s.flags.val.testBit 1 with
      | true => rfl
      | false => exact absurd (l.mpr h) m
    exact .inl ⟨(outs₁.set j s,off,past || b,k'),by simp [u₁,u₂,m],more,next s off le_rfl (fun _ => rfl) (fun h => absurd yes h) (fun h => absurd yes h)⟩

#print axioms placed
end FilePlaces
