import FilePlaces

/-! The final file pass of ordinary address assignment. -/
open Aeneas Aeneas.Std Result bald_layout_unloaded
namespace DriverPcWritable
open FilePlaces

-- Checked and wrapping builds use different increment equations.
set_option linter.unusedSimpArgs false in
/-- All ordered sections are allocated. Empty sections can require
a second pass to move their offsets back inside the file, but no pass
needs to append any bytes. -/
theorem fileUnchanged {outs : Slice Section} {order : Slice Id} (o : Order outs order) (z : Std.U64)
    (live : ∀ k s, At outs order k s → Loaded s ∧ ∃ e, s.align.val = 2^e) :
    ∃ ys, place outs order z = ok (.Ok (),ys,z) := by
  have short := order.property
  have len : (Slice.len order).val = order.val.length := by simp
  unfold place place_loop
  obtain ⟨_,run,ys,rfl⟩ := LoopRun.run
    (fun (a : Slice Section × Std.U64 × Bool × Std.Usize) =>
      place_loop.body order z a.1 a.2.1 a.2.2.1 a.2.2.2) order.val.length
    (fun n a => ∃ (past : Bool) (k : Std.Usize), a = (outs,z,past,k) ∧ k.val = n)
    (fun b => ∃ ys, b = (.Ok (),ys,z)) (by
      rintro n _ ⟨past,k,rfl,rfl⟩
      simp only
      unfold place_loop.body
      by_cases more : k.val < order.val.length
      swap
      · rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)]
        cases past with
        | false => exact .inr ⟨(.Ok (),outs,z),by simp,outs,rfl⟩
        | true =>
          obtain ⟨ys,kept,_⟩ := kept_in o z fun i s f _ => (live i s f).2
          exact .inr ⟨(.Ok (),ys,z),by simp [kept],ys,rfl⟩
      obtain ⟨id,j,s,get,atId,index,num,atSection⟩ := o.fetch more
      obtain ⟨loaded,_⟩ := live _ s ⟨id,atId,by rw [← num]; exact atSection⟩
      have mask : s.flags &&& 2#u64 ≠ 0#u64 := by
        rw [ne_eq,bit 1 rfl,show s.flags.val.testBit 1 = true from loaded]
        decide
      obtain ⟨b,test,_⟩ := empty s z
      have same : outs.set j s = outs := by
        obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp atSection
        apply Slice.ext
        rw [Slice.set_val_eq,← e,List.set_getElem_self]
      obtain ⟨k',checked,wrapped,next⟩ := LoopRun.up k (by omega)
      rw [ite_eq_left (by rw [UScalar.lt_equiv,len]; exact more)]
      simp only [get,index,LoopRun.slot atSection,bind_ok,uncurry_apply_pair,test,alloc,lift]
      refine .inl ⟨(outs,z,past || b,k'),?_,more,past || b,k',rfl,next⟩
      simp [mask,same,checked,wrapped]) 0 (outs,z,false,0#usize) ⟨false,_,rfl,rfl⟩
  exact ⟨ys,run⟩

#print axioms fileUnchanged
end DriverPcWritable
