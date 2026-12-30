import HeaderFields

/-! The DOS program before the PE header and the section headers after it. Neither touches the fields between them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore
namespace HeaderRest
set_option linter.unusedSimpArgs false

/-- Bytes after a range that is written stay. -/
theorem past_set (l s : List Std.U8) {k i : Nat} (h : k + s.length ≤ i) : (l.setSlice! k s)[i]? = l[i]? := by
  simp only [List.setSlice!]
  by_cases fits : k + s.length ≤ l.length
  · rw [show min s.length (l.length-k) = s.length by omega,List.getElem?_append_right (by simp; omega),List.getElem?_drop]
    congr 1
    simp; omega
  · rw [List.getElem?_eq_none (l := l) (by omega),List.getElem?_eq_none (by simp; omega)]

/-- Copying over a range keeps the length and what is around it. -/
private theorem copied (file data : Slice Std.U8) (a b : Std.Usize) (size : a.val + data.val.length = b.val) (room : b.val ≤ file.val.length) :
    ∃ s back r, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := a, «end» := b} = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s data = ok data ∧ back data = r ∧ r.val.length = file.val.length ∧
      ∀ i, i < a.val ∨ b.val ≤ i → r.val[i]? = file.val[i]? := by
  obtain ⟨⟨s,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,b⟩ file (by change a.val ≤ b.val; omega) (by change b.val ≤ file.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s data (by
    change s.val.length = data.val.length
    have : s.val.length = b.val - a.val := len
    omega))
  subst same
  refine ⟨s,back,_,cut,copy,rfl,by rw [put]; simp,fun i out => ?_⟩
  rw [put,Slice.setSlice!_val]
  rcases out with lt | past
  swap
  · exact past_set _ _ (by change a.val+c.val.length ≤ i; omega)
  simp only [List.setSlice!]
  rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt lt]

/-- Where the DOS program ends: the PE header follows it, aligned to eight bytes if the program is the user's. -/
def Before (stub : Option (Slice Std.U8)) (gnu : Bool) (pe : Nat) : Prop :=
  match stub with
  | none => pe = if gnu then 128 else 120
  | some s => s.val.length ≤ pe

theorem dos_run (file : Slice Std.U8) (stub : Option (Slice Std.U8)) (gnu : Bool) (pe : Std.Usize) (is : Before stub gnu pe.val) (room : pe.val ≤ file.val.length) :
    ∃ r, write_dos file stub gnu pe = ok r ∧ r.val.length = file.val.length ∧ ∀ i, pe.val ≤ i → r.val[i]? = file.val[i]? := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  cases stub with
  | some s =>
    change s.val.length ≤ pe.val at is
    obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len s } file (by
      change s.val.length ≤ file.val.length; omega))
    obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a s (by rw [len]; rfl))
    subst same
    have l1 : (back c).val.length = file.val.length := by rw [put]; simp
    obtain ⟨⟨b,back'⟩,cut',_,bl,put'⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨Slice.len c,pe⟩ (back c)
      (by change c.val.length ≤ pe.val; omega) (by change pe.val ≤ (back c).val.length; omega))
    obtain ⟨z,fill,zl⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 b 0#u8 (by simp))
    have cut0 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) file { «end» := Slice.len c } = ok (a,back) := cut
    have cut1 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) (back c) { start := Slice.len c, «end» := pe } = ok (b,back') := cut'
    exact ⟨back' z,by simp only [write_dos,cut0,copy,cut1,fill,bind_ok,bind_tc_ok,uncurry],by rw [put']; simpa using l1,fun i past => by
      have zl : z.val.length = pe.val-c.val.length := zl.1.trans bl
      rw [put',Slice.setSlice!_val,past_set _ _ (by change c.val.length+z.val.length ≤ i; omega),put,past_set _ _ (by omega)]⟩
  | none =>
    change pe.val = if gnu then 128 else 120 at is
    have wide : 120 ≤ pe.val := by rw [is]; split <;> omega
    obtain ⟨g1,p1,s1⟩ := set_at file 0#usize 77#u8 0 0 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l1 := s1.length
    obtain ⟨⟨old,back⟩,p2,_,put⟩ := Straight.result (Slice.index_mut_usize_spec g1 1#usize (by simp only [UScalar.ofNatCore_val_eq]; change 1 < g1.val.length; omega))
    have l2 : (back 90#u8).val.length = file.val.length := by rw [put]; simpa using l1
    let stub : Slice Std.U8 := if gnu then Array.to_slice DOS_STUB else Array.to_slice LLD_DOS_STUB
    have size : stub.val.length = if gnu then 64 else 56 := by simp only [stub]; cases gnu <;> simp [Array.to_slice]
    have pick : (if gnu then ok (Array.to_slice DOS_STUB) else ok (Array.to_slice LLD_DOS_STUB) : Result (Slice Std.U8)) = ok stub := by simp only [stub]; cases gnu <;> rfl
    obtain ⟨all,add,wadd,av⟩ := Straight.plusSize 64#usize (Slice.len stub) (by simp only [UScalar.ofNatCore_val_eq]; change 64 + stub.val.length ≤ _; rw [size]; split <;> scalar_tac)
    have av : all.val = pe.val := by rw [av]; change 64 + stub.val.length = _; rw [size,is]; split <;> rfl
    have b2 : ∀ i, pe.val ≤ i → (back 90#u8).val[i]? = file.val[i]? := fun i past => by
      rw [put,Slice.set_val_eq,List.getElem?_set_ne (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      exact s1.rest i fun f m => by obtain rfl := List.mem_singleton.mp m; exact .inr (by dsimp only; omega)
    have later : ∀ {x y : Slice Std.U8} {o n v : Nat}, Adds 0 [(o,n,v)] x y → o+n ≤ 120 → ∀ i, pe.val ≤ i → y.val[i]? = x.val[i]? := fun h le i past =>
      h.rest i fun f m => by obtain rfl := List.mem_singleton.mp m; exact .inr (by dsimp only; omega)
    obtain ⟨g3,p3,l3,b3⟩ : ∃ g3, (if gnu then do
          let file4 ← put16 (back 90#u8) 2#usize 144#u16
          let file5 ← put16 file4 4#usize 3#u16
          let file6 ← put16 file5 12#usize 65535#u16
          put16 file6 16#usize 184#u16
        else do
          let i1 ← all % 512#usize
          let file4 ← put16 (back 90#u8) 2#usize (UScalar.cast .U16 i1)
          let i3 ← core.num.Usize.div_ceil all 512#usize
          put16 file4 4#usize (UScalar.cast .U16 i3)) = ok g3 ∧ g3.val.length = file.val.length ∧ ∀ i, pe.val ≤ i → g3.val[i]? = file.val[i]? := by
      cases gnu with
      | true =>
        obtain ⟨g4,p4,s4⟩ := put16_at (back 90#u8) 2#usize 144#u16 0 2 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have l4 := s4.length
        obtain ⟨g5,p5,s5⟩ := put16_at g4 4#usize 3#u16 0 4 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have l5 := s5.length
        obtain ⟨g6,p6,s6⟩ := put16_at g5 12#usize 65535#u16 0 12 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have l6 := s6.length
        obtain ⟨g7,p7,s7⟩ := put16_at g6 16#usize 184#u16 0 16 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have l7 := s7.length
        exact ⟨g7,by simp only [ite_true,p4,p5,p6,p7,bind_ok,bind_tc_ok],by omega,fun i past => by
          rw [later s7 (by omega) i past,later s6 (by omega) i past,later s5 (by omega) i past,later s4 (by omega) i past,b2 i past]⟩
      | false =>
        obtain ⟨i1,rem,_⟩ := Straight.result (UScalar.rem_spec all (y := 512#usize) (by simp))
        obtain ⟨i3,div,_⟩ := Straight.result (UScalar.div_ceil.spec all 512#usize (by simp))
        obtain ⟨g4,p4,s4⟩ := put16_at (back 90#u8) 2#usize (UScalar.cast .U16 i1) 0 2 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have l4 := s4.length
        obtain ⟨g5,p5,s5⟩ := put16_at g4 4#usize (UScalar.cast .U16 i3) 0 4 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have l5 := s5.length
        exact ⟨g5,by simp only [Bool.false_eq_true,ite_false,rem,div,core.num.Usize.div_ceil,p4,p5,bind_ok,bind_tc_ok],by omega,fun i past => by
          rw [later s5 (by omega) i past,later s4 (by omega) i past,b2 i past]⟩
    obtain ⟨g8,p8,s8⟩ := put16_at g3 8#usize 4#u16 0 8 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l8 := s8.length
    obtain ⟨g9,p9,s9⟩ := put16_at g8 24#usize 64#u16 0 24 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have l9 := s9.length
    obtain ⟨s2,back2,r,cut,copy,put2,len,keeps⟩ := copied g9 stub 64#usize all (by simp only [UScalar.ofNatCore_val_eq]; rw [av,is,size]; split <;> rfl) (by omega)
    refine ⟨r,?_,by omega,fun i past => by rw [keeps i (.inr (by omega)),later s9 (by omega) i past,later s8 (by omega) i past,b3 i past]⟩
    simp only [write_dos,p1,p2,pick,lift,bind_ok,bind_tc_ok,uncurry,add,wadd,p3,p8,p9,cut,copy,put2]

/-- What the header says of a section's memory is what the plan says. These bits are above those for its contents and alignment. -/
def SameAccess (v chars : Nat) : Prop := ∀ i, 25 ≤ i → i < 32 → v.testBit i = chars.testBit i

/-- The section header at `at_` has the numbers of `e`. -/
def Numbers (file : List Std.U8) (at_ : Nat) (e : EncodedSection) : Prop :=
  num file (at_+8) 4 = e.virtual_size.val ∧ num file (at_+12) 4 = e.rva.val ∧ num file (at_+16) 4 = e.raw_size.val ∧ num file (at_+20) 4 = e.file_offset.val

private theorem flags_run (os : bald_pe_write_plan.OutSec) : ∃ v, section_flags os = ok v ∧ SameAccess v.val os.chars.val := by
  have bits : ∀ v : Std.U32, (∀ i ∈ [25,26,27,28,29,30,31], v.bv.getLsbD i = os.chars.bv.getLsbD i) → SameAccess v.val os.chars.val := by
    intro v h i lo hi
    exact h i (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  simp only [section_flags,section_characteristics,lift,bind_ok,bind_tc_ok]
  split <;> simp only [bind_ok,bind_tc_ok] <;> split <;> refine ⟨_,Straight.pass rfl _,bits _ ?_⟩ <;>
    simp [bald_coff_types.IMAGE_SCN_CNT_CODE,bald_coff_types.IMAGE_SCN_CNT_UNINITIALIZED_DATA,bald_coff_types.IMAGE_SCN_CNT_INITIALIZED_DATA]

/-- The name's first eight bytes, padded with zeros. -/
private theorem name_run (v : alloc.vec.Vec Std.U8) :
    ∃ (s : Slice Std.U8) (back : Slice Std.U8 → Std.Array Std.U8 8#usize) (s1 : Slice Std.U8) (nm : Std.Array Std.U8 8#usize), core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (Array.repeat 8#usize 0#u8)
        { «end» := core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len v) 8#usize } = ok (s,back) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v { «end» := core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len v) 8#usize } = ok s1 ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 ∧ back s1 = nm := by
  have m : (core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len v) 8#usize).val = min v.val.length 8 := by
    rw [core.cmp.impls.OrdUsize.min_val]; simp
  obtain ⟨⟨s,back⟩,cut,are⟩ := Straight.result (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 8#usize 0#u8)
    { «end» := core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len v) 8#usize } (by simp only [m]; simp))
  obtain ⟨s1,get,_,len⟩ := Straight.result (alloc.vec.Vec.index_RangeTo_spec v { «end» := core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len v) 8#usize } (by
    simp only [m]; simp [alloc.vec.Vec.length]))
  have sl : s.length = (core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len v) 8#usize).val := are.2.1
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by rw [sl,len]))
  subst same
  exact ⟨s,back,_,_,cut,get,copy,rfl⟩

private theorem keeps {sh j off n v : Nat} {x y : Slice Std.U8} (out : j < sh ∨ sh+40 ≤ j) (a : Adds sh [(off,n,v)] x y) (in_ : off+n ≤ 40) : y.val[j]? = x.val[j]? :=
  a.rest j (by intro f m; obtain rfl := List.mem_singleton.mp m; dsimp only; omega)

/-- One section header. -/
private theorem one (outsecs : Slice bald_pe_write_plan.OutSec) (e : EncodedSection) (known : e.output_index.val < outsecs.val.length) (file : Slice Std.U8)
    (s : Slice EncodedSection) (i : Nat) (next : s.val[i]? = some e) (sh : Std.Usize) (room : sh.val + 40 ≤ file.val.length) :
    ∃ r sh', write_sections_loop.body outsecs ⟨s,i⟩ file sh = ok (cont (⟨s,i+1⟩,r,sh')) ∧ sh'.val = sh.val + 40 ∧ r.val.length = file.val.length ∧
      (∀ i, i < sh.val ∨ sh.val + 40 ≤ i → r.val[i]? = file.val[i]?) ∧
      ∃ os, outsecs.val[e.output_index.val]? = some os ∧ SameAccess (num r.val (sh.val + 36) 4) os.chars.val ∧ Numbers r.val sh.val e := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp next
  have step : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some e,⟨s,i+1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,lt]
    exact is
  have number : (UScalar.cast .Usize e.output_index : Std.Usize).val = e.output_index.val := by simp
  obtain ⟨os,get,isos⟩ := Straight.result (Slice.index_usize_spec outsecs (UScalar.cast .Usize e.output_index) (by rw [number]; exact known))
  obtain ⟨fl,flags,same⟩ := flags_run os
  obtain ⟨n1,nb,n2,nm,q1,q2,q3,q4⟩ := name_run os.name
  obtain ⟨k1,a1,w1,e1⟩ := Straight.plusSize sh 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e1
  obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize sh 12#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e2
  obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize sh 16#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e3
  obtain ⟨k4,a4,w4,e4⟩ := Straight.plusSize sh 20#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e4
  obtain ⟨k5,a5,w5,e5⟩ := Straight.plusSize sh 24#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e5
  obtain ⟨k6,a6,w6,e6⟩ := Straight.plusSize sh 28#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e6
  obtain ⟨k7,a7,w7,e7⟩ := Straight.plusSize sh 32#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e7
  obtain ⟨k8,a8,w8,e8⟩ := Straight.plusSize sh 34#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e8
  obtain ⟨k9,a9,w9,e9⟩ := Straight.plusSize sh 36#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e9
  obtain ⟨k10,a10,w10,e10⟩ := Straight.plusSize sh 40#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e10
  obtain ⟨s3,back,f0,cut,copy,put,l0,before⟩ := copied file (Array.to_slice nm) sh k1 (by simp [Array.to_slice,e1]) (by omega)
  obtain ⟨f1,p1,s1⟩ := put32_at f0 k1 e.virtual_size sh.val 8 e1 (by omega)
  have l1 := s1.length
  obtain ⟨f2,p2,s2⟩ := put32_at f1 k2 e.rva sh.val 12 e2 (by omega)
  have l2 := s2.length
  obtain ⟨f3,p3,s3⟩ := put32_at f2 k3 e.raw_size sh.val 16 e3 (by omega)
  have l3 := s3.length
  obtain ⟨f4,p4,s4⟩ := put32_at f3 k4 e.file_offset sh.val 20 e4 (by omega)
  have l4 := s4.length
  obtain ⟨f5,p5,s5⟩ := put32_at f4 k5 0#u32 sh.val 24 e5 (by omega)
  have l5 := s5.length
  obtain ⟨f6,p6,s6⟩ := put32_at f5 k6 0#u32 sh.val 28 e6 (by omega)
  have l6 := s6.length
  obtain ⟨f7,p7,s7⟩ := put16_at f6 k7 0#u16 sh.val 32 e7 (by omega)
  have l7 := s7.length
  obtain ⟨f8,p8,s8⟩ := put16_at f7 k8 0#u16 sh.val 34 e8 (by omega)
  have l8 := s8.length
  obtain ⟨f9,p9,s9⟩ := put32_at f8 k9 fl sh.val 36 e9 (by omega)
  have l9 := s9.length
  refine ⟨f9,k10,?_,e10,by omega,fun j low => ?_,os,?_,?_,?_⟩
  · simp only [write_sections_loop.body,step,bald_pe_write_types.OutputSectionId.index,lift,bind_ok,bind_tc_ok,uncurry,get,flags,q1,q2,q3,q4,cut,copy,put,a1,w1,a2,w2,a3,w3,a4,w4,a5,w5,a6,w6,a7,w7,a8,w8,a9,w9,a10,w10,p1,p2,p3,p4,p5,p6,p7,p8,p9]
  · rw [keeps low s9 (by decide),keeps low s8 (by decide),keeps low s7 (by decide),keeps low s6 (by decide),keeps low s5 (by decide),keeps low s4 (by decide),keeps low s3 (by decide),keeps low s2 (by decide),keeps low s1 (by decide),before j (low.imp id fun h => e1 ▸ Nat.le_trans (Nat.add_le_add_left (by decide) _) h)]
  · rw [isos,List.getElem?_eq_getElem known]; simp [number]
  · rw [s9.has _ (List.mem_singleton_self _)]; exact same
  · have keep : ∀ {off n v} {x y : Slice Std.U8}, Adds sh.val [(off,n,v)] x y → ∀ p, p+4 ≤ off → num y.val (sh.val+p) 4 = num x.val (sh.val+p) 4 := fun a p le =>
      num_same fun j lo hi => a.rest j (by intro f m; obtain rfl := List.mem_singleton.mp m; dsimp only; omega)
    have late : ∀ p, p+4 ≤ 24 → num f9.val (sh.val+p) 4 = num f4.val (sh.val+p) 4 := fun p le => by
      rw [keep s9 p (by omega),keep s8 p (by omega),keep s7 p (by omega),keep s6 p (by omega),keep s5 p le]
    refine ⟨?_,?_,?_,?_⟩
    · rw [late 8 (by omega),keep s4 8 (by omega),keep s3 8 (by omega),keep s2 8 (by omega)]; exact s1.has _ (List.mem_singleton_self _)
    · rw [late 12 (by omega),keep s4 12 (by omega),keep s3 12 (by omega)]; exact s2.has _ (List.mem_singleton_self _)
    · rw [late 16 (by omega),keep s4 16 (by omega)]; exact s3.has _ (List.mem_singleton_self _)
    · rw [late 20 (by omega)]; exact s4.has _ (List.mem_singleton_self _)

theorem sections_run (outsecs : Slice bald_pe_write_plan.OutSec) (sections : Slice EncodedSection) (known : ∀ e ∈ sections.val, e.output_index.val < outsecs.val.length)
    (file : Slice Std.U8) (at_ : Std.Usize) (room : at_.val + 40 * sections.val.length ≤ file.val.length) :
    ∃ r, write_sections file at_ outsecs sections = ok r ∧ r.val.length = file.val.length ∧ (∀ i, i < at_.val ∨ at_.val + 40 * sections.val.length ≤ i → r.val[i]? = file.val[i]?) ∧
      ∀ k e, sections.val[k]? = some e → ∃ os, outsecs.val[e.output_index.val]? = some os ∧ SameAccess (num r.val (at_.val + 40*k + 36) 4) os.chars.val ∧ Numbers r.val (at_.val + 40*k) e := by
  have main : ∀ n i (file : Slice Std.U8) (sh : Std.Usize), sections.val.length - i = n → sh.val + 40 * n ≤ file.val.length →
      ∃ r, write_sections_loop ⟨sections,i⟩ file outsecs sh = ok r ∧ r.val.length = file.val.length ∧ (∀ i, i < sh.val ∨ sh.val + 40 * n ≤ i → r.val[i]? = file.val[i]?) ∧
        ∀ k e, sections.val[i+k]? = some e → ∃ os, outsecs.val[e.output_index.val]? = some os ∧ SameAccess (num r.val (sh.val + 40*k + 36) 4) os.chars.val ∧ Numbers r.val (sh.val + 40*k) e := by
    intro n
    induction n with
    | zero =>
      intro i file sh left _
      refine ⟨file,?_,rfl,fun _ _ => rfl,fun k e h => by rw [List.getElem?_eq_none (by omega)] at h; cases h⟩
      unfold write_sections_loop
      rw [loop.eq_def]
      simp [write_sections_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < sections.val.length by omega]
    | succ n ih =>
      intro i file sh left room
      have lt : i < sections.val.length := by omega
      obtain ⟨f,sh',step,shv,len,before,row⟩ := one outsecs sections.val[i] (known _ (List.getElem_mem lt)) file sections i (List.getElem?_eq_getElem lt) sh (by omega)
      obtain ⟨r,go,len',before',rows⟩ := ih (i+1) f sh' (by omega) (by omega)
      refine ⟨r,?_,len'.trans len,fun j h => (before' j (by omega)).trans (before j (by omega)),fun k e he => ?_⟩
      unfold write_sections_loop at go ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
      cases k with
      | zero =>
        rw [Nat.add_zero,List.getElem?_eq_getElem lt] at he
        cases he
        obtain ⟨os,at_,same,said⟩ := row
        refine ⟨os,at_,by rwa [Nat.mul_zero,Nat.add_zero,num_same fun j _ hi => before' j (by omega)],?_⟩
        unfold Numbers at said ⊢
        rw [Nat.mul_zero,Nat.add_zero,num_same fun j _ hi => before' j (by omega),num_same fun j _ hi => before' j (by omega),
          num_same fun j _ hi => before' j (by omega),num_same fun j _ hi => before' j (by omega)]
        exact said
      | succ k =>
        obtain ⟨os,at_,same,said⟩ := rows k e (by rwa [show i+1+k = i+(k+1) by omega])
        exact ⟨os,at_,by rwa [show sh.val+40*(k+1)+36 = sh'.val+40*k+36 by omega],by rwa [show sh.val+40*(k+1) = sh'.val+40*k by omega]⟩
  obtain ⟨r,go,are⟩ := main _ 0 file at_ rfl (by simpa using room)
  obtain ⟨len,before,rows⟩ := are
  refine ⟨r,by simp only [write_sections,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]; exact go,len,before,fun k e h => rows k e (by rwa [Nat.zero_add])⟩

#print axioms sections_run

end HeaderRest
