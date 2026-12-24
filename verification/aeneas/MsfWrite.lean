import MsfFront

/-! The serial path of the PDB writer stores an `Image`, from which `MsfRead` gets the same streams back. -/
open Aeneas Aeneas.Std Result bald_pdb_msf_write MsfImage
namespace MsfWrite
set_option linter.unusedVariables false

/-- The pages that `allocate_blocks` gives when it is asked for these numbers in turn. -/
def chain (size : Nat) : Nat → List Nat → List (List Nat)
  | _,[] => []
  | p,n :: ns => PageRuns.pages size p n :: chain size (PageRuns.cursor size p n) ns

theorem chain_flat (size : Nat) (ns : List Nat) : ∀ p, (chain size p ns).flatten = PageRuns.pages size p ns.sum := by
  induction ns with
  | nil => intro p; rfl
  | cons n ns ih => intro p; rw [chain,List.flatten_cons,ih,List.sum_cons,(PageRuns.split size n ns.sum p).1]

private theorem up_le (n : Nat) {size : Nat} (pos : 0 < size) : n ≤ up n size * size := by
  have := Nat.lt_div_mul_add (a := n + size - 1) pos
  unfold up; omega

/-- For any streams that fit, the steps of the serial path succeed. In the file that they leave, the directory lists every stream with its size
and its pages, those pages hold its bytes, and the free-page maps show exactly the file's pages as used. -/
theorem image_written {T : Type} (inst : core.convert.AsRef T (Slice Std.U8)) (data : T → Slice Std.U8) (asked : ∀ x, inst.as_ref x = ok (data x))
    (out : Slice Std.U8) (width blocks directory : Std.U32) (streams : Slice T) (sizes : Slice Std.U32) (lists : Slice (alloc.vec.Vec Std.U32)) (listed : Slice Std.U32)
    (capacity : Std.Usize) (S : List (List Std.U8)) (P : List (List Std.U32)) (Sv : S = streams.val.map fun x => (data x).val) (Pv : P = lists.val.map (·.val))
    (sized : width.val ∈ [512,1024,2048,4096,8192,16384,32768]) (lengths : ∀ s ∈ S, s.length < 2^32 - 1) (are : sizes.val.map (·.val) = S.map (·.length))
    (counts : List.Forall₂ (fun s ps => ps.length = up s.length width.val) S P)
    (dv : directory.val = 4 * (words S P).length) (dcount : listed.val.length = up directory.val width.val) (room : listed.val.length ≤ width.val / 4)
    (planned : P.map (·.map (·.val)) ++ [listed.val.map (·.val)] = chain width.val 4 (P.map (·.length) ++ [listed.val.length]))
    (last : blocks.val = PageRuns.cursor width.val 4 (P.map (·.length) ++ [listed.val.length]).sum) (whole : out.val.length = blocks.val * width.val) :
    ∃ (a b c : Slice Std.U8) (d : alloc.vec.Vec Std.U8), write.write_front out width blocks directory listed = ok a ∧
      write.copy_streams inst a streams lists (UScalar.cast .Usize width) = ok b ∧ write.encode_directory sizes lists capacity = ok d ∧
      write.copy_stream b d.deref listed 0#u32 (UScalar.cast .Usize width) = ok c ∧ Image c.val width.val blocks.val S P listed.val ∧
      ∀ q, MsfFront.InMap width.val q → q < c.val.length →
        (c.val[q]?.map (·.val)) = some (PageMaps.clear (PageMaps.used blocks.val width.val (q / width.val / width.val) (q % width.val)) 255) := by
  have big : 512 ≤ width.val ∧ width.val ≤ 32768 := by simp at sized; omega
  have cw := MsfCopy.cast_val width
  have bound : out.val.length ≤ Std.Usize.max := out.property
  have ds : directory.val < 2^32 := directory.bv.isLt
  -- The pages are apart, after the first four and outside the maps.
  have flat : (P.flatten ++ listed.val).map (·.val) = PageRuns.pages width.val 4 (P.map (·.length) ++ [listed.val.length]).sum := by
    rw [← chain_flat,← planned]; simp [List.map_flatten]
  obtain ⟨total,sorted,mem⟩ := PageRuns.pages_first (size := width.val) (by omega) (P.map (·.length) ++ [listed.val.length]).sum 4
  rw [← flat,List.length_map] at total
  rw [← flat] at sorted mem
  rw [← last] at mem
  have after := PageRuns.cursor_le (size := width.val) (by omega) (P.map (·.length) ++ [listed.val.length]).sum 4
  rw [← last,← total,List.length_append] at after
  have page : ∀ p ∈ P.flatten ++ listed.val, 4 ≤ p.val ∧ p.val < blocks.val ∧ PageRuns.Free width.val p.val := fun p m => (mem p.val).mp (List.mem_map_of_mem m)
  have once : (P.flatten ++ listed.val).Nodup := by
    have : ((P.flatten ++ listed.val).map (·.val)).Nodup := sorted.imp fun h => Nat.ne_of_lt h
    exact List.Nodup.of_map _ this
  obtain ⟨once1,once2,apart⟩ := List.nodup_append.mp once
  have wl : 1 ≤ (words S P).length := by simp [words]
  have low := up_le directory.val (size := width.val) (by omega)
  rw [← dcount] at low
  have some_ : 1 ≤ listed.val.length := by
    rcases Nat.eq_zero_or_pos listed.val.length with e | e
    · rw [e] at low; omega
    · exact e
  have fits : ∀ n k, n ≤ k * width.val → k + 4 ≤ blocks.val → n + width.val ≤ Std.Usize.max := fun n k h1 h2 => by
    have := Nat.mul_le_mul_right width.val (show k + 1 ≤ blocks.val by omega)
    rw [Nat.add_mul] at this; omega
  -- The four steps.
  obtain ⟨a,ra,la,front⟩ := MsfFront.front_exact out width blocks directory listed big.1 big.2 (by omega) whole room
  have each : List.Forall₂ (fun x (ps : alloc.vec.Vec Std.U32) => ps.val.length = up (data x).val.length (UScalar.cast .Usize width : Std.Usize).val ∧
      (data x).val.length + (UScalar.cast .Usize width : Std.Usize).val ≤ Std.Usize.max) (streams.val.drop 0) (lists.val.drop 0) := by
    rw [List.drop_zero,List.drop_zero,cw]
    rw [Sv,Pv,List.forall₂_map_left_iff,List.forall₂_map_right_iff] at counts
    refine (List.forall₂_iff_get.mpr ⟨counts.length_eq,fun i h1 h2 => ?_⟩)
    have c := (List.forall₂_iff_get.mp counts).2 i h1 h2
    refine ⟨c,fits _ (lists.val.get ⟨i,h2⟩).val.length (by rw [c]; exact up_le _ (by omega)) ?_⟩
    have : (lists.val.get ⟨i,h2⟩).val.length ≤ P.flatten.length := by
      rw [Pv]; exact (List.sublist_flatten_of_mem (List.mem_map_of_mem (List.get_mem ..))).length_le
    omega
  have Pd : ((lists.val.drop 0).map (·.val)).flatten = P.flatten := by rw [List.drop_zero,Pv]
  obtain ⟨b,rb,lb,held,restb⟩ := MsfCopy.streams_run inst data asked streams lists (UScalar.cast .Usize width) (by omega) blocks.val _ 0 a rfl (by rw [la,whole,cw]) blocks.bv.isLt each
    (by rw [Pd]; exact fun p m => (page p (List.mem_append_left _ m)).2.1) (by rw [Pd]; exact once1)
  rw [Pd] at restb
  rw [List.drop_zero,List.drop_zero] at held
  obtain ⟨d,rd,dv'⟩ := MsfCopy.directory_run S sizes lists capacity are (by rw [← Pv,← dv]; exact ds)
  rw [← Pv] at dv'
  have dsame : (alloc.vec.Vec.deref d).val = d.val := by simp [alloc.vec.Vec.deref]
  have dl : d.val.length = directory.val := by rw [dv',flat_length,dv]
  have small : ∀ p ∈ listed.val, p.val < blocks.val := fun p m => (page p (List.mem_append_right _ m)).2.1
  have bl : blocks.val < 2^32 := blocks.bv.isLt
  obtain ⟨c,rc,placed⟩ := MsfCopy.stream_run b d.deref listed 0#u32 (UScalar.cast .Usize width) (by omega) (by rw [dsame,dl,cw]; exact fits _ listed.val.length low (by omega))
    (by rw [dsame,dl,cw]; exact dcount) (fun p m => by have := small p m; omega) once2 (fun _ _ => Nat.zero_le _)
    (fun p m => by rw [lb,la,whole,cw]; exact Nat.mul_le_mul_right _ (small p m))
  have placed : MsfCopy.Placed b.val c.val d.val listed.val 0 width.val listed.val.length := by rw [← dsame,← cw]; exact placed
  rw [cw] at restb held
  -- The front stays.
  have stays : ∀ q, (∀ p ∈ P.flatten ++ listed.val, q / width.val ≠ p.val) → c.val[q]? = a.val[q]? := fun q none_ => by
    rw [placed.rest q fun i p _ h => by rw [Nat.sub_zero]; exact none_ p (List.mem_append_right _ (List.mem_of_getElem? h))]
    exact restb q fun p m => none_ p (List.mem_append_left _ m)
  have early : ∀ q, q < 4 * width.val → c.val[q]? = a.val[q]? := fun q lt => stays q fun p m e => by
    have := (page p m).1
    have := (Nat.div_lt_iff_lt_mul (show 0 < width.val by omega)).mpr lt
    omega
  have keep : ∀ k, k + 4 ≤ 4 * width.val → word c.val k = word a.val k := fun k lt => MsfFront.word_same fun q _ hi => early q (by omega)
  have cl : c.val.length = blocks.val * width.val := by rw [placed.length,lb,la,whole]
  refine ⟨a,b,c,d,ra,?_,rd,rc,?_,fun q inside lt => ?_⟩
  · simp only [write.copy_streams,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    exact rb
  · refine ⟨sized,cl,⟨by omega,bl⟩,?_,?_,?_,?_,by rw [← dv]; exact ds,?_,room,fun i p h => ?_,small,⟨by rw [← dv',dl]; exact dcount,fun k p lt h => ?_⟩,?_,lengths,by omega⟩
    · rw [MsfFront.head_same (l := a.val) fun q lt => early q (by omega)]; exact front.mark
    · rw [keep 32 (by omega)]; exact front.sizeWord
    · rw [keep 40 (by omega)]; exact front.blocksWord
    · rw [keep 44 (by omega),front.directoryWord,dv]
    · rw [keep 52 (by omega)]; exact front.mapWord
    · have := (List.getElem?_eq_some_iff.mp h).1
      rw [keep _ (by omega)]; exact front.map i p h
    · rw [← dv'] at lt ⊢
      exact placed.has k p lt (List.getElem?_eq_some_iff.mp h).1 h
    · rw [Sv,Pv,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      refine (List.forall₂_iff_get.mpr ⟨held.length_eq,fun i h1 h2 => ?_⟩)
      have inP : ∀ p ∈ (lists.val.get ⟨i,h2⟩).val, p ∈ P.flatten := fun p m => by
        rw [Pv]; exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.get_mem ..),m⟩
      exact ⟨placed.keeps (by omega) ((List.forall₂_iff_get.mp held).2 i h1 h2) fun p m n => apart p (inP p m) p n rfl,
        fun p m => (page p (List.mem_append_left _ (inP p m))).2.1⟩
  · rw [stays q fun p m e => by
      have free := (page p m).2.2
      rw [← e] at free
      rcases inside with h | h
      · exact free.1 h
      · exact free.2 h]
    exact front.maps q inside (by rw [la,whole,← cl]; exact lt)

#print axioms image_written
end MsfWrite
