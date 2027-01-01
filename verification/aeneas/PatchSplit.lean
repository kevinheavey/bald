import PatchSaved

/-! The window proofs behind a patch blob: they are found from its end, whatever is in front. -/
open Aeneas Aeneas.Std Result
namespace PatchSplit
open CacheImage CacheFields CacheWrites CacheBytes CacheEncode PatchRows PatchSnapshots PatchLayout PatchPlan PatchSaved
open bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_window_proof
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem less_exact {a b c : Std.Usize} (h : Std.Usize.checked_sub a b = some c) : b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have spec := Std.Usize.checked_sub_bv_spec a b
  rw [h] at spec; exact ⟨spec.1,spec.2.1⟩
theorem less_ok (a b : Std.Usize) (h : b.val ≤ a.val) : ∃ c, Std.Usize.checked_sub a b = some c ∧ c.val = a.val - b.val := by
  have spec := Std.Usize.checked_sub_bv_spec a b
  cases e : Std.Usize.checked_sub a b with
  | none => rw [e] at spec; have : a.val < b.val := spec; omega
  | some c => rw [e] at spec; exact ⟨c,rfl,spec.2.1⟩
theorem get_from (s : Slice Std.U8) (n : Std.Usize) (i : n ≤ s.length) :
    ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨n⟩ = ok (some r) ∧ r.val = s.val.drop n.val := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,i,ite_true]
  exact ⟨_,rfl,by simp⟩
theorem index_to (s : Slice Std.U8) (n : Std.Usize) (i : n ≤ s.length) :
    ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨n⟩ = ok r ∧ r.val = s.val.take n.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,i,ite_true]
  exact ⟨_,rfl,by simp [List.slice]⟩

theorem read64' (s : Slice Std.U8) (k : Std.Usize) (room : k.val + 8 ≤ s.val.length) : bald_binary_read.read_u64_le s k = ok (some (w64 s k.val)) := CacheFields.read64 s k room

private theorem part_behind (a q : Bytes) (k n : Nat) : part (a ++ q) (a.length + k) n = part q k n := by
  simp only [part,Stub.field]
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),Nat.add_sub_cancel_left,List.nil_append]

/-- **The split goes by the end alone.** -/
theorem split_suffix {d q : Slice Std.U8} {a : Bytes} (is : d.val = a ++ q.val) {n : Std.Usize} {z : Slice Std.U8} {w : WindowProofs} (run : WindowProofs.split (σ := σ) q n = ok (some (z,w))) :
    ∃ b, WindowProofs.split (σ := σ) d n = ok (some (b,w)) ∧ b.val = a ++ z.val ∧ w.entries.val.length + 16 + z.val.length = q.val.length := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  have dl : d.val.length = a.length + q.val.length := by rw [is,List.length_append]
  unfold WindowProofs.split at run
  simp only [lift,bind_ok,bind_tc_ok] at run
  obtain ⟨f,e1,run⟩ := went run (by simp only [none_out])
  obtain ⟨f1,f2⟩ := less_exact e1
  have ql : (Slice.len q).val = q.val.length := by simp
  simp only [ql,UScalar.ofNatCore_val_eq] at f1 f2
  obtain ⟨g,plus,wrap,gv⟩ := Straight.plusSize f 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at gv
  obtain ⟨t,cut,tv⟩ := get_from q g (by change g.val ≤ q.val.length; omega)
  simp only [plus,wrap,cut,some_try,bind_ok,bind_tc_ok] at run
  obtain ⟨m,magic,run⟩ := bound run
  obtain ⟨diff,ne,run⟩ := bound run
  cases diff
  swap
  · simp at run
  simp only [Bool.false_eq_true,↓reduceIte,read64' q f (by omega),some_try,bind_ok,bind_tc_ok] at run
  obtain ⟨r,conv,run⟩ := bound run
  obtain ⟨len,held,run⟩ := was run (by simp only [none_out])
  dsimp only at run
  split at run
  · simp at run
  rename_i some_
  obtain ⟨en,entry,run⟩ := bound run
  obtain ⟨whole,multiple,run⟩ := bound run
  cases whole
  · simp at run
  simp only [↓reduceIte] at run
  obtain ⟨count,div,run⟩ := bound run
  obtain ⟨li,limit,run⟩ := bound run
  split at run
  · simp at run
  rename_i few
  obtain ⟨s,e2,run⟩ := went run (by simp only [none_out])
  obtain ⟨s1,s2⟩ := less_exact e2
  obtain ⟨v,cut2,run⟩ := was run (by simp only [none_out])
  obtain ⟨r1,checked,run⟩ := bound run
  obtain ⟨u,order,run⟩ := was run (by simp only [none_out])
  obtain ⟨p,cut3,run⟩ := bound run
  obtain ⟨rfl,rfl⟩ : p = z ∧ ({ entries := v } : WindowProofs) = w := by simpa using run
  have len_le : len.val ≤ f.val := s1
  -- the same steps on the longer bytes
  have dl' : (Slice.len d).val = d.val.length := by simp
  obtain ⟨f',e1',f2'⟩ := less_ok (Slice.len d) 16#usize (by simp only [dl',UScalar.ofNatCore_val_eq]; omega)
  simp only [dl',UScalar.ofNatCore_val_eq] at f2'
  have ff : f'.val = a.length + f.val := by omega
  obtain ⟨g',plus',wrap',gv'⟩ := Straight.plusSize f' 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at gv'
  obtain ⟨t',cut',tv'⟩ := get_from d g' (by change g'.val ≤ d.val.length; omega)
  obtain rfl : t' = t := Slice.ext _ _ (by
    rw [tv',tv,is,show g'.val = a.length + g.val by omega,List.drop_append,List.drop_eq_nil_of_le (by omega),Nat.add_sub_cancel_left,List.nil_append])
  have word : w64 d f'.val = w64 q f.val := UScalar.eq_of_val_eq (by rw [w64_val,w64_val,num,num,is,ff,part_behind])
  have read := read64' d f' (by omega)
  rw [word] at read
  obtain ⟨s',e2',s2'⟩ := less_ok f' len (by omega)
  obtain ⟨v',cut2',vv'⟩ := range_get d s' f' (by omega) (by omega)
  obtain ⟨v1,cut1,vv⟩ := range_get q s f (by omega) (by omega)
  obtain rfl : v1 = v := by simpa using cut1.symm.trans cut2
  obtain rfl : v' = v1 := Slice.ext _ _ (by rw [vv',vv,is,show s'.val = a.length + s.val by omega,part_behind,show f'.val - (a.length + s.val) = f.val - s.val by omega])
  obtain ⟨b,cut3',bv⟩ := index_to d s' (by change s'.val ≤ d.val.length; omega)
  obtain ⟨p1,cut4,pv⟩ := index_to q s (by change s.val ≤ q.val.length; omega)
  obtain rfl : p1 = p := ok_injective (cut4.symm.trans cut3)
  refine ⟨b,?_,by rw [bv,pv,is,show s'.val = a.length + s.val by omega,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left],?_⟩
  · unfold WindowProofs.split
    have none_ : ¬ len = 0#usize := some_
    simp only [lift,bind_ok,bind_tc_ok,e1',some_try,plus',wrap',cut',magic,ne,Bool.false_eq_true,↓reduceIte,read,conv,held,none_,entry,multiple,div,limit,few,e2',cut2',checked,order,cut3']
  · change v'.val.length + 16 + p1.val.length = _
    rw [vv,pv,part_length _ _ _ (by omega),List.length_take]; omega

#print axioms split_suffix
