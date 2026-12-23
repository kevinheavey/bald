import MsfCopy
import PageMaps

/-! What a PDB file has before its streams: the header, the free-page maps and the list of the directory's pages. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pdb_msf_write MsfImage
namespace MsfFront
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Byte `q` is in a page of a free-page map. -/
def InMap (size q : Nat) : Prop := q / size % size = 1 ∨ q / size % size = 2
instance (size q : Nat) : Decidable (InMap size q) := inferInstanceAs (Decidable (_ ∨ _))

theorem put_run (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r : Slice Std.U8, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      r.val = LeFields.set out.val k.val v := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.put out k v room
  have cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut {start := k, «end» := n} out = ok (a,back) := cut
  refine ⟨r,?_,are⟩
  have data : (Slice.from (core.num.U32.to_le_bytes v).val (by scalar_tac)) = LeFields.bytes v := by
    apply Slice.ext; simp [LeFields.bytes,Array.to_slice]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,
    add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice,cut,uncurry,pure,data,copy,put]

/-- Filling the range from `k` to `n` with ones. -/
private theorem ones (out : Slice Std.U8) (k n : Std.Usize) (le : k.val ≤ n.val) (room : n.val ≤ out.val.length) :
    ∃ a back z r, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out {start := k, «end» := n} = ok (a,back) ∧
      core.slice.Slice.fill core.clone.CloneU8 a 255#u8 = ok z ∧ back z = r ∧ r.val.length = out.val.length ∧
      ∀ p, r.val[p]? = if k.val ≤ p ∧ p < n.val then some 255#u8 else out.val[p]? := by
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out le room)
  obtain ⟨z,fill,zl,are⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 a 255#u8 (by simp))
  have wide : a.val.length = n.val - k.val := len
  have zl : z.val.length = n.val - k.val := by have : z.val.length = a.val.length := zl; omega
  refine ⟨a,back,z,_,cut,fill,rfl,by rw [put,Slice.setSlice!_val,List.length_setSlice!],fun p => ?_⟩
  rw [put,Slice.setSlice!_val,MsfCopy.splice _ _ _ (by change k.val + _ ≤ _; omega)]
  have iff : (k.val ≤ p ∧ p < k.val + z.val.length) ↔ (k.val ≤ p ∧ p < n.val) := by omega
  change (if k.val ≤ p ∧ p < k.val + z.val.length then z.val[p - k.val]? else out.val[p]?) = _
  simp only [iff]
  split_ifs with h
  · rw [are]
    exact List.getElem?_replicate_of_lt (by change _ < a.val.length; omega)
  · rfl

/-- One page of a map, if the file has it. -/
private theorem slot_run (out : Slice Std.U8) (count size at_ slot : Std.Usize) (rest : List Std.Usize) (pos : 3 ≤ size.val) (whole : out.val.length = count.val * size.val)
    (small : at_.val + slot.val + 1 ≤ Std.Usize.max) :
    ∃ r : Slice Std.U8, write.mark_maps_free_loop0_loop0.body count size at_ ⟨slot :: rest⟩ out = ok (cont (⟨rest⟩,r)) ∧ r.val.length = out.val.length ∧
      ∀ q, r.val[q]? = if q / size.val = at_.val + slot.val ∧ q < out.val.length then some 255#u8 else out.val[q]? := by
  have bound : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨b,add,wadd,bv⟩ := Straight.plusSize at_ slot (by omega)
  by_cases h : b.val < count.val
  · have le := Nat.mul_le_mul_right size.val (show b.val + 1 ≤ count.val from h)
    have wider : count.val ≤ count.val * size.val := Nat.le_mul_of_pos_right _ (by omega)
    have up := Nat.add_mul b.val 1 size.val
    obtain ⟨k,mul,wmul,kv⟩ := Straight.timesSize b size (by omega)
    obtain ⟨b1,add1,wadd1,b1v⟩ := Straight.plusSize b 1#usize (by change b.val + 1 ≤ _; omega)
    have b1v : b1.val = b.val + 1 := b1v
    obtain ⟨n,mul2,wmul2,nv⟩ := Straight.timesSize b1 size (by rw [b1v]; omega)
    rw [b1v] at nv
    obtain ⟨a,back,z,r,cut,fill,put,len,are⟩ := ones out k n (by omega) (by omega)
    refine ⟨r,?_,len,fun q => ?_⟩
    · have h : b < count := h
      simp only [write.mark_maps_free_loop0_loop0.body,core.array.iter.IntoIter.next,add,wadd,h,ite_true,mul,wmul,add1,wadd1,mul2,wmul2,cut,fill,put,lift,uncurry,bind_ok,bind_tc_ok]
    · rw [are]
      have same : (k.val ≤ q ∧ q < n.val) ↔ (q / size.val = at_.val + slot.val ∧ q < out.val.length) := by
        rw [← bv,kv,nv]
        constructor
        · rintro ⟨lo,hi⟩
          have a := (Nat.le_div_iff_mul_le (by omega)).mpr lo
          have b := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
          exact ⟨by omega,by omega⟩
        · rintro ⟨e,_⟩
          exact ⟨(Nat.le_div_iff_mul_le (by omega)).mp (by omega),(Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)⟩
      simp only [same]
  · refine ⟨out,?_,rfl,fun q => ?_⟩
    · have h : ¬ b < count := h
      simp only [write.mark_maps_free_loop0_loop0.body,core.array.iter.IntoIter.next,add,wadd,h,ite_false,lift,uncurry,bind_ok,bind_tc_ok]
    · rw [ite_eq_right]
      rintro ⟨e,lt⟩
      have := (Nat.div_lt_iff_lt_mul (show 0 < size.val by omega)).mpr (whole ▸ lt)
      omega

/-- Every bit of the maps is set, and nothing else changes. -/
theorem free_run (out : Slice Std.U8) (count size : Std.Usize) (pos : 3 ≤ size.val) (two : 2 ≤ count.val) (whole : out.val.length = count.val * size.val) :
    ∃ r : Slice Std.U8, write.mark_maps_free out count size = ok r ∧ r.val.length = out.val.length ∧
      ∀ q, r.val[q]? = if InMap size.val q ∧ q < out.val.length then some 255#u8 else out.val[q]? := by
  have bound : out.val.length ≤ Std.Usize.max := out.property
  have fits : count.val + size.val ≤ count.val * size.val := by
    obtain ⟨a,ha⟩ : ∃ a, count.val = a + 2 := ⟨count.val - 2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, size.val = b + 3 := ⟨size.val - 3,by omega⟩
    rw [ha,hb]; nlinarith [Nat.zero_le (a*b)]
  have main : ∀ n i (cur : Slice Std.U8) (at_ : Std.Usize), count.val - at_.val = n → at_.val = i * size.val → cur.val.length = out.val.length →
      (∀ q, cur.val[q]? = if InMap size.val q ∧ q < out.val.length ∧ q / size.val < at_.val then some 255#u8 else out.val[q]?) →
      ∃ r : Slice Std.U8, write.mark_maps_free_loop0 cur count size at_ = ok r ∧ r.val.length = out.val.length ∧
        ∀ q, r.val[q]? = if InMap size.val q ∧ q < out.val.length then some 255#u8 else out.val[q]? := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i cur at_ e av len are
    by_cases more : at_.val < count.val
    swap
    · have over : ¬ at_ < count := more
      refine ⟨cur,?_,len,fun q => ?_⟩
      · unfold write.mark_maps_free_loop0
        rw [loop.eq_def]
        simp only [write.mark_maps_free_loop0.body,over,ite_false,bind_ok]
      · rw [are]
        have : q < out.val.length → q / size.val < at_.val := fun lt => by
          have := (Nat.div_lt_iff_lt_mul (show 0 < size.val by omega)).mpr (whole ▸ lt); omega
        by_cases h : InMap size.val q ∧ q < out.val.length
        · rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2,this h.2⟩]
        · rw [ite_eq_right h,ite_eq_right (fun g => h ⟨g.1,g.2.1⟩)]
    obtain ⟨a,r1,l1,a1⟩ := slot_run cur count size at_ 1#usize [2#usize] pos (len.trans whole) (by change at_.val + 1 + 1 ≤ _; omega)
    obtain ⟨b,r2,l2,a2⟩ := slot_run a count size at_ 2#usize [] pos (l1.trans (len.trans whole)) (by change at_.val + 2 + 1 ≤ _; omega)
    have inner : write.mark_maps_free_loop0_loop0 ⟨[1#usize,2#usize]⟩ cur count size at_ = ok b := by
      unfold write.mark_maps_free_loop0_loop0
      rw [loop.eq_def]
      simp only [r1,bind_ok]
      rw [loop.eq_def]
      simp only [r2,bind_ok]
      rw [loop.eq_def]
      simp only [write.mark_maps_free_loop0_loop0.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry]
    obtain ⟨at',add,wadd,atv⟩ := Straight.plusSize at_ size (by omega)
    have step : write.mark_maps_free_loop0.body count size cur at_ = ok (cont (b,at')) := by
      have go : at_ < count := more
      have make : (Array.make 2#usize [1#usize,2#usize]).val = [1#usize,2#usize] := rfl
      simp only [write.mark_maps_free_loop0.body,go,ite_true,core.array.iter.IntoIter.into_iter,make,inner,add,wadd,lift,bind_ok,bind_tc_ok]
    obtain ⟨r,go,is⟩ := ih _ (by omega) (i+1) b at' rfl (by rw [atv,av,Nat.succ_mul]) (by omega) (fun q => by
      rw [a2,a1,are,l1,len]
      change (if q / size.val = at_.val + 2 ∧ _ then _ else if q / size.val = at_.val + 1 ∧ _ then _ else _) = _
      rw [atv]
      by_cases lt : q < out.val.length
      swap
      · simp only [lt,and_false,false_and,ite_false]
      simp only [lt,and_true,true_and]
      -- The maps of an interval are its second and third page.
      have here : at_.val ≤ q / size.val → q / size.val < at_.val + size.val → (InMap size.val q ↔ q / size.val = at_.val + 1 ∨ q / size.val = at_.val + 2) := by
        intro lo hi
        have m : q / size.val % size.val = q / size.val - at_.val := by
          have : q / size.val = (q / size.val - at_.val) + size.val * i := by rw [Nat.mul_comm size.val,← av]; omega
          rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]; omega
        unfold InMap
        rw [m]; omega
      by_cases old : q / size.val < at_.val
      · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        simp only [old,show q / size.val < at_.val + size.val by omega]
      · by_cases new : q / size.val < at_.val + size.val
        · have iff := here (by omega) new
          by_cases h2 : q / size.val = at_.val + 2
          · rw [ite_eq_left h2,ite_eq_left ⟨iff.mpr (.inr h2),new⟩]
          · by_cases h1 : q / size.val = at_.val + 1
            · rw [ite_eq_right h2,ite_eq_left h1,ite_eq_left ⟨iff.mpr (.inl h1),new⟩]
            · rw [ite_eq_right h2,ite_eq_right h1,ite_eq_right (fun h => old h.2),ite_eq_right (fun h => by have := iff.mp h.1; omega)]
        · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (fun h => old h.2),ite_eq_right (fun h => new h.2)])
    refine ⟨r,?_,is⟩
    unfold write.mark_maps_free_loop0 at go ⊢
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact go
  exact main _ 0 out 0#usize rfl (by simp) rfl (fun q => by rw [ite_eq_right (fun h => absurd h.2.2 (Nat.not_lt_zero _))])

theorem word_same {l l' : List Std.U8} {k : Nat} (h : ∀ q, k ≤ q → q < k + 4 → l'[q]? = l[q]?) : word l' k = word l k := by
  unfold LeFields.word
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_take]
  split_ifs with lt
  · rw [List.getElem?_drop,List.getElem?_drop]; exact h _ (by omega) (by omega)
  · rfl

theorem head_same {l l' : List Std.U8} {n : Nat} (h : ∀ q, q < n → l'[q]? = l[q]?) : l'.take n = l.take n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_take]
  split_ifs with lt
  · exact h i lt
  · rfl

/-- The list of the directory's pages. -/
private theorem listed_run (listed : Slice Std.U32) (size : Std.Usize) (n : Nat) : ∀ (i : Std.Usize) (out : Slice Std.U8), listed.val.length - i.val = n →
    3 * size.val + 4 * listed.val.length ≤ out.val.length →
    ∃ r : Slice Std.U8, write.write_front_loop ⟨⟨listed,i.val⟩,i⟩ out size = ok r ∧ r.val.length = out.val.length ∧
      (∀ j p, i.val ≤ j → listed.val[j]? = some p → word r.val (3 * size.val + 4 * j) = p.val) ∧
      ∀ q, q < 3 * size.val + 4 * i.val ∨ 3 * size.val + 4 * listed.val.length ≤ q → r.val[q]? = out.val[q]? := by
  induction n with
  | zero =>
    intro i out e _
    have over : ¬ i.val < listed.val.length := by omega
    refine ⟨out,?_,rfl,fun j p le h => ?_,fun _ _ => rfl⟩
    · unfold write.write_front_loop
      rw [loop.eq_def]
      simp [write.write_front_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,over]
    · have := (List.getElem?_eq_some_iff.mp h).1; omega
  | succ n ih =>
    intro i out e room
    have bound : out.val.length ≤ Std.Usize.max := out.property
    have lt : i.val < listed.val.length := by omega
    obtain ⟨i1,addi,waddi,i1v⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    have i1v : i1.val = i.val + 1 := i1v
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨⟨listed,i.val⟩,i⟩ =
        ok (some (i,listed.val[i.val]),⟨⟨listed,i.val+1⟩,i1⟩) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,lt,addi]; rfl
    have at_ : listed.val[i.val]? = some listed.val[i.val] := List.getElem?_eq_getElem lt
    generalize listed.val[i.val] = p at next at_
    obtain ⟨a,mul,wmul,av⟩ := Straight.timesSize 3#usize size (by change 3 * size.val ≤ _; omega)
    have av : a.val = 3 * size.val := av
    obtain ⟨b,mul2,wmul2,bv⟩ := Straight.timesSize i 4#usize (by change i.val * 4 ≤ _; omega)
    have bv : b.val = i.val * 4 := bv
    obtain ⟨k,add,wadd,kv⟩ := Straight.plusSize a b (by omega)
    obtain ⟨m,put,mv⟩ := put_run out k p (by omega)
    have ml : m.val.length = out.val.length := by rw [mv]; exact LeFields.set_length ..
    have step : write.write_front_loop.body size ⟨⟨listed,i.val⟩,i⟩ out = ok (cont (⟨⟨listed,i1.val⟩,i1⟩,m)) := by
      rw [i1v]
      simp only [write.write_front_loop.body,next,mul,wmul,mul2,wmul2,add,wadd,put,lift,uncurry,bind_ok,bind_tc_ok]
    obtain ⟨r,go,rl,rw_,rest⟩ := ih i1 m (by omega) (by omega)
    refine ⟨r,?_,rl.trans ml,fun j q le h => ?_,fun q away => ?_⟩
    · unfold write.write_front_loop at go ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
    · by_cases same : j = i.val
      · subst same
        rw [at_] at h; obtain rfl := Option.some.inj h
        rw [word_same (l := m.val) (fun q lo hi => rest q (.inl (by omega))),mv,show 3 * size.val + 4 * i.val = k.val by omega]
        exact LeFields.word_self _ _ _ (by omega)
      · exact rw_ j q (by omega) h
    · rw [rest q (by omega),mv]
      exact LeFields.set_other _ _ _ _ (by omega) (by omega)

/-- The file after `write_front`. -/
structure Front (file : List Std.U8) (size blocks directory : Nat) (listed : List Std.U32) : Prop where
  mark : file.take 32 = [77#u8,105#u8,99#u8,114#u8,111#u8,115#u8,111#u8,102#u8,116#u8,32#u8,67#u8,47#u8,67#u8,43#u8,43#u8,32#u8,77#u8,83#u8,70#u8,
    32#u8,55#u8,46#u8,48#u8,48#u8,13#u8,10#u8,26#u8,68#u8,83#u8,0#u8,0#u8,0#u8]
  sizeWord : word file 32 = size
  activeWord : word file 36 = 2
  blocksWord : word file 40 = blocks
  directoryWord : word file 44 = directory
  mapWord : word file 52 = 3
  map : ∀ i p, listed[i]? = some p → word file (3 * size + 4 * i) = p.val
  /-- A bit of the free-page maps is clear exactly if the file has its page. -/
  maps : ∀ q, InMap size q → q < file.length → (file[q]?.map (·.val)) = some (PageMaps.clear (PageMaps.used blocks size (q / size / size) (q % size)) 255)

private theorem known {s : Slice Std.U8} {q : Nat} (h : q < s.val.length) : s.val[q]?.map (·.val) = some (PageMaps.bytes s q) := by
  rw [PageMaps.bytes,List.getElem?_eq_getElem h]; rfl

theorem front_exact (out : Slice Std.U8) (width blocks directory : Std.U32) (listed : Slice Std.U32) (big : 512 ≤ width.val) (most : width.val ≤ 32768) (few : 3 < blocks.val)
    (whole : out.val.length = blocks.val * width.val) (room : listed.val.length ≤ width.val / 4) :
    ∃ r : Slice Std.U8, write.write_front out width blocks directory listed = ok r ∧ r.val.length = out.val.length ∧
      Front r.val width.val blocks.val directory.val listed.val := by
  have bound : out.val.length ≤ Std.Usize.max := out.property
  have long : 4 * width.val ≤ out.val.length := by rw [whole]; exact Nat.mul_le_mul_right _ few
  have cw := MsfCopy.cast_val width
  have cb := MsfCopy.cast_val blocks
  have sl : (Array.to_slice write.SIGNATURE).val.length = 32 := by simp [Array.to_slice]
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨32#usize⟩ out (by change 32 ≤ out.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a (Array.to_slice write.SIGNATURE) (by
    change a.val.length = (Array.to_slice write.SIGNATURE).val.length
    have : a.val.length = 32 := len
    omega))
  subst same
  have o1v := put (Array.to_slice write.SIGNATURE)
  generalize o1e : back (Array.to_slice write.SIGNATURE) = o1 at o1v
  have l1 : o1.val.length = out.val.length := by rw [o1v,List.length_setSlice!]
  have h1 : o1.val.take 32 = (Array.to_slice write.SIGNATURE).val := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_take]
    split_ifs with lt
    · rw [o1v,MsfCopy.splice _ _ _ (by omega),ite_eq_left (by omega),Nat.sub_zero]
    · rw [List.getElem?_eq_none (by omega)]
  obtain ⟨o2,r2,v2⟩ := put_run o1 32#usize width (by change 32 + 4 ≤ _; omega)
  have v2 : o2.val = LeFields.set o1.val 32 width := v2
  have l2 : o2.val.length = out.val.length := by rw [v2,LeFields.set_length,l1]
  obtain ⟨o3,r3,v3⟩ := put_run o2 36#usize 2#u32 (by change 36 + 4 ≤ _; omega)
  have v3 : o3.val = LeFields.set o2.val 36 2#u32 := v3
  have l3 : o3.val.length = out.val.length := by rw [v3,LeFields.set_length,l2]
  obtain ⟨o4,r4,v4⟩ := put_run o3 40#usize blocks (by change 40 + 4 ≤ _; omega)
  have v4 : o4.val = LeFields.set o3.val 40 blocks := v4
  have l4 : o4.val.length = out.val.length := by rw [v4,LeFields.set_length,l3]
  obtain ⟨o5,r5,v5⟩ := put_run o4 44#usize directory (by change 44 + 4 ≤ _; omega)
  have v5 : o5.val = LeFields.set o4.val 44 directory := v5
  have l5 : o5.val.length = out.val.length := by rw [v5,LeFields.set_length,l4]
  obtain ⟨o6,r6,v6⟩ := put_run o5 52#usize 3#u32 (by change 52 + 4 ≤ _; omega)
  have v6 : o6.val = LeFields.set o5.val 52 3#u32 := v6
  have l6 : o6.val.length = out.val.length := by rw [v6,LeFields.set_length,l5]
  have e52 : word o6.val 52 = 3 := by rw [v6]; exact LeFields.word_self _ _ _ (by omega)
  have e44 : word o6.val 44 = directory.val := by
    rw [v6,LeFields.word_other _ _ _ _ (by omega) (by omega),v5]; exact LeFields.word_self _ _ _ (by omega)
  have e40 : word o6.val 40 = blocks.val := by
    rw [v6,LeFields.word_other _ _ _ _ (by omega) (by omega),v5,LeFields.word_other _ _ _ _ (by omega) (by omega),v4]; exact LeFields.word_self _ _ _ (by omega)
  have e36 : word o6.val 36 = 2 := by
    rw [v6,LeFields.word_other _ _ _ _ (by omega) (by omega),v5,LeFields.word_other _ _ _ _ (by omega) (by omega),v4,LeFields.word_other _ _ _ _ (by omega) (by omega),v3]
    exact LeFields.word_self _ _ _ (by omega)
  have e32 : word o6.val 32 = width.val := by
    rw [v6,LeFields.word_other _ _ _ _ (by omega) (by omega),v5,LeFields.word_other _ _ _ _ (by omega) (by omega),v4,LeFields.word_other _ _ _ _ (by omega) (by omega),
      v3,LeFields.word_other _ _ _ _ (by omega) (by omega),v2]
    exact LeFields.word_self _ _ _ (by omega)
  have e0 : o6.val.take 32 = (Array.to_slice write.SIGNATURE).val := by
    rw [← h1]
    refine head_same fun q lt => ?_
    rw [v6,LeFields.set_other _ _ _ _ (by omega) (by omega),v5,LeFields.set_other _ _ _ _ (by omega) (by omega),v4,LeFields.set_other _ _ _ _ (by omega) (by omega),
      v3,LeFields.set_other _ _ _ _ (by omega) (by omega),v2,LeFields.set_other _ _ _ _ (by omega) (by omega)]
  obtain ⟨o7,r7,l7,are7⟩ := free_run o6 (UScalar.cast .Usize blocks) (UScalar.cast .Usize width) (by omega) (by omega) (by rw [l6,whole,cb,cw])
  rw [cw] at are7
  obtain ⟨o8,r8,l8,are8⟩ := PageMaps.marks_exact o7 (UScalar.cast .Usize blocks) (UScalar.cast .Usize width) (by omega) (by rw [cw]; scalar_tac) (by omega) (by rw [cb,cw,l7,l6,whole])
  rw [cb,cw] at are8
  have plain : ∀ q, q < out.val.length → ¬ InMap width.val q → o8.val[q]? = o6.val[q]? := by
    intro q lt no
    have h := are8 q
    rw [PageMaps.marked,ite_eq_right (show ¬ (q / width.val % width.val = 1 ∨ q / width.val % width.val = 2) from no)] at h
    have a := known (s := o8) (q := q) (by omega)
    have b := known (s := o7) (q := q) (by omega)
    rw [h,← b] at a
    have := (Option.map_injective (fun _ _ e => UScalar.eq_of_val_eq e) : Function.Injective (Option.map (fun x : Std.U8 => x.val))) a
    rw [this,are7,ite_eq_right (fun g => no g.1)]
  have low : ∀ q, q < width.val → ¬ InMap width.val q := fun q lt => by unfold InMap; rw [Nat.div_eq_of_lt lt]; simp
  have third : ∀ q, 3 * width.val ≤ q → q < 3 * width.val + width.val → ¬ InMap width.val q := fun q lo hi => by
    unfold InMap
    rw [show q / width.val = 3 from Nat.div_eq_of_lt_le (by omega) (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨r,r9,l9,words9,rest⟩ := listed_run listed (UScalar.cast .Usize width) _ 0#usize o8 rfl (by omega)
  rw [cw] at words9 rest
  have head : ∀ q, q < width.val → r.val[q]? = o6.val[q]? := fun q lt => by
    rw [rest q (.inl (by change q < 3 * width.val + 4 * 0; omega))]; exact plain q (by omega) (low q lt)
  have keep : ∀ k, k + 4 ≤ width.val → word r.val k = word o6.val k := fun k lt => word_same fun q _ hi => head q (by omega)
  refine ⟨r,?_,by omega,?_⟩
  · have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out {«end» := 32#usize} = ok (a,back) := cut
    have r9 : write.write_front_loop ⟨⟨listed,0⟩,0#usize⟩ o8 (UScalar.cast .Usize width) = ok r := r9
    simp only [write.write_front,cut,copy,o1e,r2,r3,r4,r5,r6,r7,r8,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,r9,lift,uncurry,bind_ok,bind_tc_ok]
  · refine ⟨?_,?_,?_,?_,?_,?_,fun i p h => words9 i p (Nat.zero_le _) h,fun q inside lt => ?_⟩
    · rw [head_same (l := o6.val) fun q lt => head q (by omega),e0]
      simp [write.SIGNATURE,Array.to_slice,Array.make]
    · rw [keep 32 (by omega),e32]
    · rw [keep 36 (by omega),e36]
    · rw [keep 40 (by omega),e40]
    · rw [keep 44 (by omega),e44]
    · rw [keep 52 (by omega),e52]
    · have away : r.val[q]? = o8.val[q]? := by
        refine rest q ?_
        by_contra no
        exact third q (by change ¬ (q < 3 * width.val + 4 * 0 ∨ _) at no; omega) (by omega) inside
      have b : PageMaps.bytes o7 q = 255 := by
        have := known (s := o7) (q := q) (by omega)
        rw [are7,ite_eq_left ⟨inside,by omega⟩] at this
        exact (Option.some.inj this).symm
      rw [away,known (by omega),are8,PageMaps.marked,ite_eq_left (show q / width.val % width.val = 1 ∨ q / width.val % width.val = 2 from inside),b]

#print axioms front_exact
end MsfFront
