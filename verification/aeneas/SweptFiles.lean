import ParLaws
import SweepFile
import LinkOrderSweep

/-! The sweep of section GC over all files, from the shipped driver: `sweep_pre` drops what has no mark, and `sweep_link_order` what describes a dropped
section. Each file has its own mask, so the order of the threads doesn't matter. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_state bald_par
open bald_input_types (InputSectionId ObjectFile)
open ScanFrames (split)
open ParLaws
namespace SweptFiles
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

private theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys →
    ys.length = xs.length ∧ ∀ (i : Nat) (x : α), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = ok y
  | [], ys, run => by
    obtain rfl : [] = ys := by simpa [each] using run
    simp
  | x :: xs, ys, run => by
    unfold each at run
    obtain ⟨y,one,run⟩ := split run
    obtain ⟨zs,more,run⟩ := split run
    obtain rfl : y :: zs = ys := by simpa using run
    obtain ⟨len,at_⟩ := each_at more
    refine ⟨by simp [len],fun i a ha => ?_⟩
    cases i with
    | zero => cases ha; exact ⟨y,rfl,one⟩
    | succ i => exact at_ i a (by simpa using ha)

private theorem pure_runs {α β : Type} {h : List α → List β} (joins : ∀ a b, h (a ++ b) = h a ++ h b) : ∀ (r : Runs α) (n : Nat) (r' : Runs β),
    r.mapRuns (fun _ xs => ok (h xs)) n = ok r' → r'.items = h r.items
  | .one xs, n, r', run => by
    unfold Runs.mapRuns at run
    obtain ⟨ys,same,run⟩ := split run
    rw [← ok_injective run,← ok_injective same]; rfl
  | .two l r, n, r', run => by
    unfold Runs.mapRuns at run
    obtain ⟨a,one,run⟩ := split run
    obtain ⟨b,two,run⟩ := split run
    rw [← ok_injective run]
    simp only [Runs.items,pure_runs joins l _ _ one,pure_runs joins r _ _ two,joins]

/-- What `Storing.of` leaves: `f` ran on each item, and the iterator has what it left. -/
private theorem stored {I Item R Back : Type} [lends : Lends I Back] {inst : rayon.iter.ParallelIterator I Item} {f : Item → Result (List R × Back)} {i i' : I}
    {xs : List Item} {out : Items R} (h : Gives inst i xs) (run : Storing.of inst f i = ok (out,i')) :
    ∃ ys, each f xs = ok ys ∧ out.all = ys.flatMap (·.1) ∧ lends.put i (ys.map (·.2)) = ok i' := by
  unfold Storing.of at run
  obtain ⟨items,drive,run⟩ := split run
  obtain ⟨done_,calls,run⟩ := split run
  obtain ⟨o,flat,run⟩ := split run
  obtain ⟨i1,put,run⟩ := split run
  cases ok_injective run
  obtain rfl := driven h drive
  unfold Items.mapRuns at calls flat
  obtain ⟨r1,called,same⟩ := split calls
  obtain rfl := ok_injective same
  obtain ⟨r2,flat',same⟩ := split flat
  obtain rfl := ok_injective same
  exact ⟨_,mapRuns_each _ _ _ called,pure_runs (fun _ _ => List.flatMap_append) _ _ _ flat',put⟩

private theorem numbers {α : Type} (xs : List α) (few : xs.length ≤ Std.Usize.max) : ∃ ys, numbered 0 xs = ok ys ∧ ys.length = xs.length ∧
    ∀ (k : Nat) x, xs[k]? = some x → ∃ i : Std.Usize, i.val = k ∧ ys[k]? = some (i,x) := by
  obtain ⟨ys,run,items,places⟩ := numbered_ok xs 0 (by omega)
  have len : ys.length = xs.length := by rw [← items]; simp
  refine ⟨ys,run,len,fun k x here => ?_⟩
  have low : k < ys.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp here).choose
  have at_ : ys[k]? = some ys[k] := List.getElem?_eq_getElem low
  have number := congrArg (·[k]?) places
  simp only [List.getElem?_map,at_,Option.map_some] at number
  rw [List.getElem?_range' (by omega)] at number
  have item := congrArg (·[k]?) items
  simp only [List.getElem?_map,at_,Option.map_some,here] at item
  exact ⟨ys[k].1,by simpa using number,by rw [at_]; exact congrArg some (Prod.ext rfl (Option.some.inj item))⟩

/-- Without overflow checks, Bald doesn't check that the number fits. -/
theorem file_number {i : Std.Usize} {file : bald_input_types.FileId} (few : i.val < 2^32) (h : bald_input_types.FileId.from_usize_unchecked i = ok file) :
    file.val = i.val := by
  have cast_ : (UScalar.cast .U32 i : Std.U32).val = i.val := (UScalar.cast_val_eq _ _).trans (Nat.mod_eq_of_lt few)
  have low : i.val ≤ U32.rMax := by rw [show U32.rMax = 2^32-1 from rfl]; omega
  have made : bald_input_types.FileId.from_usize_unchecked i = ok (UScalar.cast .U32 i) := by
    unfold bald_input_types.FileId.from_usize_unchecked
    simp [lift,massert,UScalar.le_equiv,low]
  rw [← ok_injective (made.symm.trans h)]
  exact cast_

/-- `sweep_pre` hands each file its own number, sections, candidates and mask. -/
theorem swept {par : Par} {pre : bald_gc_pre.GcPre} {live : Live} {files : Slice ObjectFile} {masks masks' : Slice (Option (alloc.vec.Vec Bool))}
    {counts} (run : sweep_pre par pre live files masks = ok (counts,masks')) :
    masks'.val.length = masks.val.length ∧
      ∀ (k : Nat) mask words, masks.val[k]? = some mask → pre.collectable.val[k]? = some words →
        ∃ (file : bald_input_types.FileId) (obj : ObjectFile) (c : Std.Usize × Std.Usize) (mask' : Option (alloc.vec.Vec Bool)), (k < 2^32 → file.val = k) ∧
          files.val[k]? = some obj ∧ masks'.val[k]? = some mask' ∧ sweep_file live file (Slice.len obj.sections) words mask = ok (c,mask') := by
  unfold sweep_pre at run
  obtain ⟨⟨im,imback⟩,first,run⟩ := split run
  cases ok_injective ((iter_mut_ok par masks).symm.trans first)
  obtain ⟨_,same,run⟩ := split run
  obtain rfl := ok_injective same
  obtain ⟨⟨z,zback⟩,zipped,run⟩ := split run
  cases ok_injective ((zip_parallel (left := rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT _) _ (gives_iter_mut par masks)).symm.trans zipped)
  obtain ⟨⟨e,eback⟩,counted,run⟩ := split run
  cases ok_injective counted
  obtain ⟨⟨m,mback⟩,mapped,run⟩ := split run
  cases ok_injective mapped
  obtain ⟨⟨p,m1⟩,reduced,last⟩ := split run
  cases ok_injective last
  unfold rayon.iter.ParallelIterator.reduce.wrote at reduced
  obtain ⟨⟨items,i1⟩,drive,reduced⟩ := split reduced
  obtain ⟨_,_,reduced⟩ := split reduced
  cases ok_injective reduced
  unfold Storing.map at drive
  obtain ⟨⟨out,base⟩,ran,drive⟩ := split drive
  cases ok_injective drive
  obtain ⟨ys,numbered_,len,at_⟩ := numbers (masks.val.zip pre.collectable.val) (by
    rw [List.length_zip]; exact (Nat.min_le_left _ _).trans masks.property)
  obtain ⟨rs,calls,_,put⟩ := stored (gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair _ _)
    (gives_zip (gives_iter_mut par masks) (gives_iter par pre.collectable.slice)) numbered_) ran
  obtain ⟨z,put1,same⟩ := split put
  cases ok_injective same
  obtain ⟨a,put2,same⟩ := split put1
  cases ok_injective same
  have left_ : a.slice.val = rs.map (·.2) := iter_mut_put put2
  obtain ⟨count,call⟩ := each_at calls
  have same : a.slice.val.length = masks.val.length := by
    simp only [Lends.put] at put2
    split at put2
    · rename_i h; rw [left_]; exact h
    · simp at put2
  refine ⟨same,fun k mask words hm hw => ?_⟩
  obtain ⟨i,rfl,here⟩ := at_ k (mask,words) (by simp [List.zip,List.getElem?_zipWith,hm,hw])
  obtain ⟨y,out_,ran⟩ := call _ _ here
  obtain ⟨⟨c,mask'⟩,one,ran⟩ := split ran
  cases ok_injective ran
  obtain ⟨file,named,one⟩ := split one
  obtain ⟨obj,found,one⟩ := split one
  refine ⟨file,obj,c,mask',?_,ScanFrames.indexed found,?_,one⟩
  · exact fun few => file_number few named
  · show a.slice.val[i.val]? = _
    rw [left_,List.getElem?_map,out_]; rfl

/-- `sweep_link_order` gives each file with SHF_LINK_ORDER sections its own number, sections and mask, and leaves the masks of the others. -/
theorem followed {par : Par} {live : Live} {files : Slice ObjectFile} {masks masks' : Slice (Option (alloc.vec.Vec Bool))} {lost}
    (run : sweep_link_order par files masks live = ok (lost,masks')) :
    masks'.val.length = masks.val.length ∧
      ∀ (k : Nat) obj mask, files.val[k]? = some obj → masks.val[k]? = some mask → ∃ mask', masks'.val[k]? = some mask' ∧
        if obj.may_have_link_order = true then
          match mask with
          | none => mask' = none
          | some m => ∃ (file : bald_input_types.FileId) (out : alloc.vec.Vec InputSectionId) (rest : alloc.vec.Vec Bool), (k < 2^32 → file.val = k) ∧ mask' = some rest ∧
              drop_followers file obj.sections m.slice live = ok (out,rest.slice)
        else mask' = mask := by
  unfold sweep_link_order at run
  obtain ⟨_,same,run⟩ := split run
  obtain rfl := ok_injective same
  obtain ⟨⟨im,imback⟩,first,run⟩ := split run
  cases ok_injective ((iter_mut_ok par masks).symm.trans first)
  obtain ⟨⟨z,zback⟩,zipped,run⟩ := split run
  cases ok_injective ((zip_parallel (left := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT _) _ (gives_iter par files)).symm.trans zipped)
  obtain ⟨⟨e,eback⟩,counted,run⟩ := split run
  cases ok_injective counted
  obtain ⟨⟨f,fback⟩,filtered,run⟩ := split run
  cases ok_injective filtered
  obtain ⟨⟨m,mback⟩,mapped,run⟩ := split run
  cases ok_injective mapped
  obtain ⟨⟨p,m1⟩,collected,last⟩ := split run
  cases ok_injective last
  unfold rayon.iter.ParallelIterator.collect.wrote at collected
  obtain ⟨⟨items,i1⟩,drive,collected⟩ := split collected
  obtain ⟨_,_,collected⟩ := split collected
  cases ok_injective collected
  unfold Storing.flat at drive
  obtain ⟨⟨out,base⟩,ran,drive⟩ := split drive
  cases ok_injective drive
  obtain ⟨ys,numbered_,len,at_⟩ := numbers (files.val.zip masks.val) (by
    rw [List.length_zip]; exact (Nat.min_le_left _ _).trans files.property)
  obtain ⟨rs,calls,_,put⟩ := stored (gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair _ _)
    (gives_zip (gives_iter par files) (gives_iter_mut par masks)) numbered_) ran
  obtain ⟨z,put1,same⟩ := split put
  cases ok_injective same
  obtain ⟨a,put2,same⟩ := split put1
  cases ok_injective same
  have left_ : a.slice.val = rs.map (·.2) := iter_mut_put put2
  obtain ⟨count,call⟩ := each_at calls
  have same : a.slice.val.length = masks.val.length := by
    simp only [Lends.put] at put2
    split at put2
    · rename_i h; rw [left_]; exact h
    · simp at put2
  refine ⟨same,fun k obj mask ho hm => ?_⟩
  obtain ⟨i,rfl,here⟩ := at_ k (obj,mask) (by simp [List.zip,List.getElem?_zipWith,ho,hm])
  obtain ⟨y,out_,ran⟩ := call _ _ here
  have place : a.slice.val[i.val]? = some y.2 := by rw [left_,List.getElem?_map,out_]; rfl
  refine ⟨y.2,place,?_⟩
  obtain ⟨b,asked,ran⟩ := split ran
  have asked : obj.may_have_link_order = b := ok_injective asked
  subst asked
  cases on : obj.may_have_link_order with
  | false =>
    simp only [on,Bool.false_eq_true,ite_false] at ran ⊢
    rw [← ok_injective ran]
    rfl
  | true =>
    simp only [on,ite_true] at ran ⊢
    obtain ⟨⟨s,back⟩,one,ran⟩ := split ran
    obtain ⟨_,_,ran⟩ := split ran
    obtain ⟨_,_,ran⟩ := split ran
    rw [← ok_injective ran]
    cases mask with
    | none => cases ok_injective one; rfl
    | some m =>
      obtain ⟨file,named,one⟩ := split one
      obtain ⟨⟨s1,put_⟩,taken,one⟩ := split one
      cases ok_injective taken
      obtain ⟨⟨v,s2⟩,dropped,one⟩ := split one
      cases ok_injective one
      exact ⟨file,_,_,fun few => file_number few named,rfl,dropped⟩

/-- The mask of a file. A file without one drops nothing. -/
def bits (mask : Option (alloc.vec.Vec Bool)) : List Bool := (mask.map (·.val)).getD []

private theorem has_bits (mask : Option (alloc.vec.Vec Bool)) (n : Nat) : LinkOrderSweep.Has (bits mask) n ↔ SweepFile.drops mask n = true := by
  cases mask with
  | none => simp [LinkOrderSweep.Has,bits,SweepFile.drops]
  | some m =>
    simp only [LinkOrderSweep.Has,bits,SweepFile.drops,Option.map_some,Option.getD_some,Option.bind_some]
    cases m.val[n]? with
    | none => simp
    | some b => cases b <;> simp

/-- **`sweep_pre` drops exactly the candidates of each file that have no mark**, beside what was dropped before. `seen` is what the marks hold. -/
theorem swept_exact {par : Par} {pre : bald_gc_pre.GcPre} {live : Live} {files : Slice ObjectFile} {masks masks' : Slice (Option (alloc.vec.Vec Bool))}
    {counts} (run : sweep_pre par pre live files masks = ok (counts,masks')) {seen now : Set Nat} (views : LiveMark.Views live seen now)
    {file : bald_input_types.FileId} {obj : ObjectFile} {mask : Option (alloc.vec.Vec Bool)} {words : Slice Std.U64}
    (here : files.val[file.val]? = some obj) (at_ : masks.val[file.val]? = some mask) (candidates : pre.collectable.val[file.val]? = some words)
    (sized : SweepFile.Sized obj.sections.val.length mask) (small : 64 * words.val.length < 2^32)
    (known : ∀ n, DenseRank.bit words.val n = true → n < obj.sections.val.length ∧ LiveMark.Valid live (SweepFile.at_ file n)) :
    ∃ mask', masks'.val[file.val]? = some mask' ∧ SweepFile.Sized obj.sections.val.length mask' ∧
      ∀ n, LinkOrderSweep.Has (bits mask') n ↔
        LinkOrderSweep.Has (bits mask) n ∨ DenseRank.bit words.val n = true ∧ LiveMark.place live (SweepFile.at_ file n) ∉ seen := by
  classical
  obtain ⟨_,each_⟩ := swept run
  obtain ⟨file',obj',c,mask',same,here',there,ran⟩ := each_ _ _ _ at_ candidates
  obtain rfl : file' = file := UScalar.eq_of_val_eq (same (by scalar_tac))
  obtain rfl := Option.some.inj (here.symm.trans here')
  obtain ⟨c',mask'',ran',sized',is⟩ := SweepFile.sweep_exact live file' (Slice.len obj.sections) words mask seen now views sized small known
  cases ok_injective (ran.symm.trans ran')
  refine ⟨_,there,sized',fun n => ?_⟩
  rw [has_bits,has_bits,is]
  simp

/-- **`sweep_link_order` also drops exactly what describes a dropped section**, directly or through others. -/
theorem followed_exact {par : Par} {live : Live} {files : Slice ObjectFile} {masks masks' : Slice (Option (alloc.vec.Vec Bool))} {lost}
    (run : sweep_link_order par files masks live = ok (lost,masks')) {k : Nat} {obj : ObjectFile} {mask : Option (alloc.vec.Vec Bool)}
    (here : files.val[k]? = some obj) (at_ : masks.val[k]? = some mask) (sized : SweepFile.Sized obj.sections.val.length mask)
    (quiet : obj.may_have_link_order = false → ∀ n, LinkOrderSweep.owner obj.sections.val n = none) :
    ∃ mask', masks'.val[k]? = some mask' ∧ ∀ n, LinkOrderSweep.Has (bits mask') n ↔ LinkOrderSweep.Goes obj.sections.val (LinkOrderSweep.Has (bits mask)) n := by
  obtain ⟨_,each_⟩ := followed run
  obtain ⟨mask',there,is⟩ := each_ _ _ _ here at_
  refine ⟨mask',there,fun n => ?_⟩
  cases on : obj.may_have_link_order with
  | false =>
    simp only [on,Bool.false_eq_true,ite_false] at is
    subst is
    refine ⟨.first,fun g => ?_⟩
    cases g with
    | first h => exact h
    | follows o _ => rw [quiet on n] at o; cases o
  | true =>
    simp only [on,ite_true] at is
    cases mask with
    | none =>
      subst is
      refine ⟨.first,fun g => ?_⟩
      induction g with
      | first h => exact h
      | follows _ _ ih => simp [LinkOrderSweep.Has,bits] at ih
    | some m =>
      obtain ⟨file,_,rest,_,rfl,ran⟩ := is
      exact (LinkOrderSweep.drop_followers_exact file obj.sections m.slice live (sized m rfl) _ ran).2 n

#print axioms swept_exact
#print axioms followed_exact

end SweptFiles
