import FilePlaces

/-! Success and the exact final cursor of bald-layout-unloaded::place.
FilePlaces.placed already supplies separation, but allows a Rust Err.
Use a natural-number cursor at each order position to discharge both
checked operations, including alignment padding. -/
open Aeneas Aeneas.Std Result bald_layout_unloaded FilePlaces
namespace DriverProductionExtent

def advance (s : Section) (n : Nat) : Nat :=
  if s.flags.val.testBit 1 || decide (s.sh_type.val = 8) then n
  else UScalar.roundUp n (max s.align.val 1) + s.size.val

theorem step (s : Section) (off : Std.U64) (unloaded : ¬Loaded s)
    (fits : advance s off.val < 2^64) :
    ∃ a c, bald_layout_unloaded.extent s off = ok (some (a,c)) ∧ c.val = advance s off.val := by
  obtain ⟨n,run,isN⟩ := nobits s
  have flag : s.flags.val.testBit 1 = false := Bool.eq_false_iff.mpr unloaded
  unfold bald_layout_unloaded.extent
  simp only [run,bind_ok]
  cases n with
  | true => exact ⟨off,off,by simp,by simp [advance,isN.mp rfl]⟩
  | false =>
    have no : s.sh_type.val ≠ 8 := fun h => by simpa using isN.mpr h
    simp only [advance,flag,no,decide_false,Bool.or_self,Bool.false_eq_true,ite_false] at fits ⊢
    have wide : (core.cmp.impls.OrdU64.max s.align 1#u64).val = max s.align.val 1 := by simp
    have round := UScalar.checked_next_multiple_of_spec off (core.cmp.impls.OrdU64.max s.align 1#u64)
    cases e : UScalar.checked_next_multiple_of off (core.cmp.impls.OrdU64.max s.align 1#u64) with
    | none =>
      rw [e] at round
      change _ = 0 ∨ UScalar.max .U64 < _ at round
      rw [wide,show UScalar.max .U64 = 2^64-1 by simp [U64.max_eq]] at round
      omega
    | some a =>
      rw [e] at round
      obtain ⟨-,va⟩ := round
      rw [wide] at va
      have add := U64.checked_add_bv_spec a s.size
      cases m : U64.checked_add a s.size with
      | none =>
        rw [m] at add
        change Std.U64.max < a.val + s.size.val at add
        rw [Std.U64.max_eq] at add
        omega
      | some c =>
        rw [m] at add
        exact ⟨a,c,by simp [U64.checked_next_multiple_of,e,m,lift],by rw [add.2.1,va]⟩

/-- No machine casts in this specification. Loaded sections and NOBITS
consume no extra bytes. Only the next cursor must fit, not a pessimistic
sum of every alignment. -/
structure Cursor (xs : Slice Section) (order : Slice Id) (z : Std.U64) (atByte : Nat → Nat) : Prop where
  ordered : Order xs order
  aligns : ∀ k s, At xs order k s → Past z.val s → ∃ e, s.align.val = 2^e
  start : atByte 0 = z.val
  next : ∀ k s, At xs order k s → atByte (k+1) = advance s (atByte k)
  room : ∀ k, k < order.val.length → atByte (k+1) < 2^64

-- The loop increment is checked in only one build.
set_option linter.unusedSimpArgs false in
theorem place {xs : Slice Section} {order : Slice Id} {z : Std.U64} {atByte}
    (h : Cursor xs order z atByte) :
    ∃ ys off, bald_layout_unloaded.place xs order z = ok (.Ok (),ys,off) ∧
      off.val = atByte order.val.length ∧ Placed xs ys order z.val off.val := by
  have len : (Slice.len order).val = order.val.length := by simp
  have short := order.property
  obtain ⟨ans,run,success,exactEnd⟩ : ∃ b : core.result.Result Unit Std.Usize × Slice Section × Std.U64,
      bald_layout_unloaded.place xs order z = ok b ∧ b.1 = .Ok () ∧ b.2.2.val = atByte order.val.length := by
    unfold bald_layout_unloaded.place place_loop
    refine LoopRun.run (fun (a : Slice Section × Std.U64 × Bool × Std.Usize) =>
        place_loop.body order z a.1 a.2.1 a.2.2.1 a.2.2.2) order.val.length
      (fun n a => a.2.2.2.val = n ∧ n ≤ order.val.length ∧ Order a.1 order ∧ a.2.1.val = atByte n ∧
        (∀ i s, n ≤ i → At xs order i s → At a.1 order i s) ∧
        ∀ i s, At a.1 order i s → Past z.val s → ∃ e, s.align.val = 2^e)
      (fun b => b.1 = .Ok () ∧ b.2.2.val = atByte order.val.length) ?_ 0 (xs,z,false,0#usize)
      ⟨rfl,Nat.zero_le _,h.ordered,h.start.symm,fun _ _ _ q => q,h.aligns⟩
    rintro _ ⟨ys,off,past,k⟩ ⟨rfl,le,o,v,rest,power⟩
    simp only at le o v rest power ⊢
    unfold place_loop.body
    by_cases more : k.val < order.val.length
    swap
    · rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)]
      have stop : off.val = atByte order.val.length := by rw [v,show k.val = order.val.length by omega]
      cases past with
      | false => exact .inr ⟨(.Ok (),ys,off),by simp,rfl,stop⟩
      | true =>
        obtain ⟨out,kept,-⟩ := kept_in o z power
        exact .inr ⟨(.Ok (),out,off),by simp [kept],rfl,stop⟩
    obtain ⟨id,j,s,g₁,g₂,g₃,g₄,g₅⟩ := o.fetch more
    have here : At ys order k.val s := ⟨id,g₂,by rw [← g₄]; exact g₅⟩
    obtain ⟨u,old⟩ : ∃ u, At xs order k.val u :=
      ⟨_,id,g₂,List.getElem?_eq_getElem (h.ordered.valid id (List.mem_of_getElem? g₂))⟩
    obtain rfl := here.same (rest _ _ le_rfl old)
    have next : atByte (k.val+1) = advance s off.val := by rw [v,h.next _ _ old]
    obtain ⟨b,test,-⟩ := empty s z
    obtain ⟨k',u₁,u₂,u₃⟩ := LoopRun.up k (by omega)
    rw [ite_eq_left (by rw [UScalar.lt_equiv,len]; exact more)]
    simp only [g₁,g₃,LoopRun.slot g₅,bind_ok,uncurry_apply_pair,test,alloc,lift]
    have keep (s' : Section) (same : s' = s ∨ ¬Loaded s') :
        Order (ys.set j s') order ∧
        (∀ i t, k.val + 1 ≤ i → At xs order i t → At (ys.set j s') order i t) ∧
        ∀ i t, At (ys.set j s') order i t → Past z.val t → ∃ e, t.align.val = 2^e := by
      obtain ⟨ord,now,other,-⟩ := o.write s' g₂ g₄
      refine ⟨ord,fun i t later q => (other i t (by omega)).mpr (rest i t (by omega) q),?_⟩
      intro i t ht p
      by_cases eq : i = k.val
      · subst i
        rw [ht.same now] at p ⊢
        rcases same with eq | no
        · rw [eq] at p ⊢; exact power _ _ here p
        · exact absurd p.2.1 no
      · exact power i t ((other i t eq).mp ht) p
    have l := bit (f := s.flags) 1 (m := 2#u64) rfl
    by_cases m : s.flags &&& 2#u64 = 0#u64
    · have unl : ¬Loaded s := by unfold Loaded; rw [l.mp m]; simp
      obtain ⟨a,c,ext,vc⟩ := step s off unl (by rw [← next]; exact h.room _ more)
      have kept := keep { s with offset := a } (.inr unl)
      exact .inl ⟨(ys.set j { s with offset := a },c,past || b,k'),by
        simp [m,ext,u₁,u₂,bald_address_domains.FileOffset.new],more,u₃,more,kept.1,vc.trans next.symm,kept.2⟩
    · have yes : s.flags.val.testBit 1 = true := by
        cases e : s.flags.val.testBit 1 with
        | true => rfl
        | false => exact absurd (l.mpr e) m
      have kept := keep s (.inl rfl)
      exact .inl ⟨(ys.set j s,off,past || b,k'),by simp [u₁,u₂,m],more,u₃,more,kept.1,
        by rw [next]; simp [advance,yes],kept.2⟩
  obtain ⟨r,ys,off,again,placed⟩ := FilePlaces.placed h.ordered z h.aligns
  obtain rfl := Result.ok_injective (run.symm.trans again)
  exact ⟨ys,off,by rw [again]; exact congrArg (fun e => ok (e,ys,off)) success,exactEnd,placed success⟩

#print axioms step
#print axioms place
end DriverProductionExtent
