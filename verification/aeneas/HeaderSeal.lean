import HeaderStore
import EditedBytes
import YieldLoop
import LoadFlags

/-! What Bald changes when the image is complete: the flags for `/DEPENDENTLOADFLAG`, a hash in place of the timestamps for `/Brepro`, and the checksum for `/RELEASE`.
None of them touches any other byte. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore (num)
open PartialLoop (Gives bound)
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
open EditedBytes (range_put range_edited)
namespace HeaderSeal
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem recorded {file : Slice Std.U8} {p : Std.Usize} (run : recorded_pe_offset file = ok p) : p.val = num file.val 0x3c 4 := by
  unfold recorded_pe_offset at run
  obtain ⟨s,cut,run⟩ := bound run
  obtain ⟨r,from_,run⟩ := bound run
  obtain ⟨a,un,run⟩ := bound run
  have run : UScalar.cast .Usize (core.num.U32.from_le_bytes a) = p := by simpa [lift] using run
  have big : 64 ≤ file.val.length := by
    unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index at cut
    simp only at cut
    split at cut
    · rename_i h; simpa using h.2
    · simp at cut
  obtain ⟨s',cut',part⟩ := Stub.middle file 60#usize 64#usize (by simp) (by simpa using big)
  cases YieldLoop.same_value (cut'.symm.trans cut)
  have part : s.val = (file.val.drop 0x3c).take 4 := by simpa using part
  obtain ⟨a',made,same⟩ := Stub.array (n := 4#usize) s (by rw [part,List.length_take,List.length_drop]; simp; omega)
  cases YieldLoop.same_value (made.symm.trans from_)
  obtain rfl : a' = a := YieldLoop.same_value (show ok a' = ok a from un)
  rw [← run,UScalar.cast_val_eq]
  unfold num
  rw [← part,← same,← Stub.word32]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (core.num.U32.from_le_bytes a').bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))

/-! The places are inside the file, so sums are the same in both modes of overflow checks. -/
private theorem added {x y z : Std.Usize} (h : (x+y : Result Std.Usize) = ok z) (_ : x.val+y.val ≤ Std.Usize.max) : z.val = x.val+y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  omega
private theorem added' {x y z : Std.Usize} (h : lift (Std.Usize.wrapping_add x y) = ok z) (small : x.val+y.val ≤ Std.Usize.max) : z.val = x.val+y.val := by
  obtain rfl : Std.Usize.wrapping_add x y = z := by simpa [lift] using h
  rw [Std.Usize.wrapping_add_val_eq]
  have eq : UScalar.size .Usize = Std.Usize.size := by simp
  have less : Std.Usize.max < Std.Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by omega)

private theorem copied {a b u : Slice Std.U8} (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 a b = ok u) : u.val.length = a.val.length := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · rename_i same
    rw [← YieldLoop.same_value h]
    have := congrArg UScalar.val same
    simpa using this.symm
  · simp at h

/-- **The checksum only touches its own field.** -/
theorem checksum_alone {par : bald_par.Par} {file file' : Slice Std.U8} (run : write_checksum par file = ok file') (room : num file.val 0x3c 4+92 ≤ file.val.length) :
    Edited (bytes file.val) (bytes file'.val) [(num file.val 0x3c 4+88,4)] := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  unfold write_checksum at run
  obtain ⟨p,hp,run⟩ := bound run
  have pv := recorded hp
  obtain ⟨p1,h1,run⟩ := bound run
  have v1 : p1.val = p.val+4 := by first | exact added h1 (by simp; omega) | exact added' h1 (by simp; omega)
  obtain ⟨p2,h2,run⟩ := bound run
  have v2 : p2.val = p1.val+20 := by first | exact added h2 (by simp; omega) | exact added' h2 (by simp; omega)
  obtain ⟨at_,h3,run⟩ := bound run
  have v3 : at_.val = p2.val+64 := by first | exact added h3 (by simp; omega) | exact added' h3 (by simp; omega)
  obtain ⟨e,h4,run⟩ := bound run
  have v4 : e.val = at_.val+4 := by first | exact added h4 (by simp; omega) | exact added' h4 (by simp; omega)
  obtain ⟨⟨s,back⟩,cut,run⟩ := bound run
  dsimp only at run
  obtain ⟨s1,fill,run⟩ := bound run
  have len : s1.val.length = s.val.length := by
    obtain ⟨_,go,same,_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
    cases YieldLoop.same_value (fill.symm.trans go)
    exact same
  have one := range_edited cut len
  have size : (back s1).val.length = file.val.length := by obtain ⟨_,_,_,put⟩ := range_put (u := s1) cut; rw [put]; simp
  generalize back s1 = file1 at one size run
  obtain ⟨⟨words,tail⟩,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨halves,tail1⟩,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨c,_,run⟩ := bound run
  obtain ⟨f2,go',put⟩ := HeaderStore.put32_at file1 at_ c 0 at_.val (by omega) (by omega)
  have go : put32 file1 at_ c = ok file' := run
  obtain rfl : f2 = file' := YieldLoop.same_value (go'.symm.trans go)
  have two : Edited (bytes file1.val) (bytes f2.val) [(at_.val,4)] :=
    EditedBytes.edited put.length fun i free => put.rest i fun f mem => by
      obtain rfl := List.mem_singleton.mp mem
      have := free _ (.head _)
      dsimp only at this ⊢; omega
  refine (one.trans two).wider fun q mem => .inr ⟨_,.head _,?_⟩
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> dsimp only <;> omega

/-- **The hash only replaces timestamps:** that of the header and those of the entries of the debug directory. -/
theorem stamps_alone {file file' : Slice Std.U8} {entries : Slice Std.Usize} {σ : Type} [Foreign σ] (run : write_reproducible_timestamp file entries = ok file')
    (room : num file.val 0x3c 4+12 ≤ file.val.length) (inside : ∀ e ∈ entries.val, e.val+8 ≤ file.val.length) :
    Edited (bytes file.val) (bytes file'.val) ((num file.val 0x3c 4+8,4) :: entries.val.map fun e => (e.val+4,4)) := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  unfold write_reproducible_timestamp at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨stamp,_,run⟩ := bound run
  obtain ⟨p,hp,run⟩ := bound run
  have pv := recorded hp
  obtain ⟨p1,h1,run⟩ := bound run
  have v1 : p1.val = p.val+8 := by first | exact added h1 (by simp; omega) | exact added' h1 (by simp; omega)
  obtain ⟨p2,h2,run⟩ := bound run
  have v2 : p2.val = p.val+12 := by first | exact added h2 (by simp; omega) | exact added' h2 (by simp; omega)
  obtain ⟨⟨s,back⟩,cut,run⟩ := bound run
  dsimp only at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨s2,copy,run⟩ := bound run
  obtain ⟨it,hi,run⟩ := bound run
  obtain rfl : (⟨entries,0⟩ : core.slice.iter.Iter _) = it := YieldLoop.same_value hi
  have one := range_edited cut (copied copy)
  rw [show p1.val = num file.val 0x3c 4+8 by omega,show p2.val-(num file.val 0x3c 4+8) = 4 by omega] at one
  unfold write_reproducible_timestamp_loop at run
  refine YieldLoop.along (core.iter.traits.iterator.Iterator.Yields.ofSlice entries 0) (fun i f => (i,f))
    (fun _ (f : Slice Std.U8) => Edited (bytes file.val) (bytes f.val) ((num file.val 0x3c 4+8,4) :: entries.val.map fun e => (e.val+4,4)))
    (post := fun (r : Slice Std.U8) => Edited (bytes file.val) (bytes r.val) ((num file.val 0x3c 4+8,4) :: entries.val.map fun e => (e.val+4,4))) ?_ ?_
    (one.wider fun q mem => .inr ⟨q,by obtain rfl := List.mem_singleton.mp mem; exact .head _,Nat.le_refl _,Nat.le_refl _⟩) _ run
  · intro i j x f before next own inv
    have own : x ∈ entries.val := by simpa using own
    have small := inside x own
    dsimp only
    unfold write_reproducible_timestamp_loop.body
    have next : core.slice.iter.IteratorSliceIter.next i = ok (some x,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun a ha => Gives.step fun b hb => Gives.step fun ⟨o,back'⟩ cut' => ?_
    have va : a.val = x.val+4 := by first | exact added ha (by simp; omega) | exact added' ha (by simp; omega)
    have vb : b.val = x.val+8 := by first | exact added hb (by simp; omega) | exact added' hb (by simp; omega)
    have size : f.val.length = file.val.length := by have := inv.size; simpa [LinkBytes.bytes_size] using this
    have there : a ≤ b ∧ b ≤ f.length := ⟨by rw [UScalar.le_equiv]; omega,by change b.val ≤ f.val.length; omega⟩
    simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,there,and_self,ite_true] at cut'
    cases YieldLoop.same_value cut'
    refine Gives.step fun _ _ => Gives.step fun u copy' => Gives.ret ⟨_,rfl,?_⟩
    have lu : u.length = b.val-a.val := by
      have := copied copy'
      change u.val.length = _
      rw [this]
      simp [List.slice]; omega
    simp only [lu,↓reduceDIte]
    refine (inv.trans (EditedBytes.edited (edits := [(x.val+4,4)]) (by simp) fun i free => ?_)).wider fun q mem => .inr ?_
    · have := free _ (.head _)
      dsimp only at this
      have lu' : u.val.length = b.val-a.val := lu
      simp only [Slice.from_val]
      rcases this with lt | ge
      · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega)]
      · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega)]
    · rcases List.mem_append.mp mem with mem | mem
      · exact ⟨q,mem,Nat.le_refl _,Nat.le_refl _⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨_,.tail _ (List.mem_map_of_mem own),Nat.le_refl _,Nat.le_refl _⟩
  · intro i j f next inv
    dsimp only
    unfold write_reproducible_timestamp_loop.body
    have next : core.slice.iter.IteratorSliceIter.next i = ok (none,j) := next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    exact Gives.ret inv

/-- **The load flags only touch their field** in the load configuration, two bytes that end at `reach`. -/
theorem flags_alone {file file' : Slice Std.U8} {config : Std.Usize} {flags pe32 w} (run : write_dependent_load_flags file (some config) flags pe32 = ok (w,file'))
    (room : config.val+0x50 ≤ Std.Usize.max) : Edited (bytes file.val) (bytes file'.val) [(config.val+(LoadFlags.reach pe32-2),2)] := by
  obtain ⟨w',r,go,all⟩ := LoadFlags.flags_exact file (some config) flags pe32 (fun a h => by cases h; exact room)
  cases YieldLoop.same_value (go.symm.trans run)
  by_cases usable : LoadFlags.Usable file config.val pe32
  · have adds := (all.1 usable).2
    exact EditedBytes.edited adds.length fun i free => adds.rest i fun f mem => by
      obtain rfl := List.mem_singleton.mp mem
      have := free _ (.head _)
      dsimp only at this ⊢; omega
  · rw [(all.2 usable).2]
    exact PeLink.Meaning.Edited.refl.wider (by simp)

#print axioms checksum_alone
#print axioms flags_alone
#print axioms stamps_alone
end HeaderSeal
