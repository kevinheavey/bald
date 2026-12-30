import UnwindLinkRun
import UnwindImage
import MachoLinkExampleUnwind

/-! What Bald lists of the `__eh_frame` of the small link, step by step. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open UnwindLinkExample UnwindLinkRun
open UnwindFrames (shown listed)
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (walk)
open MachoLink.Small
open UnwindObject (records IsCompact)
namespace UnwindLinkFrames
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The records of `main.o` and those of `work.o` in the image. -/
def mainFrames : List Std.U8 := [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,16#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,36#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,184#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,14#u8,16#u8,134#u8,2#u8,67#u8,13#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,68#u8,0#u8,0#u8,0#u8,160#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,3#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,14#u8,16#u8,46#u8,0#u8,0#u8,0#u8]
def workFrames : List Std.U8 := [28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,80#u8,76#u8,82#u8,0#u8,1#u8,120#u8,16#u8,7#u8,155#u8,197#u8,10#u8,0#u8,0#u8,16#u8,16#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,44#u8,0#u8,0#u8,0#u8,36#u8,0#u8,0#u8,0#u8,99#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,8#u8,23#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,65#u8,14#u8,16#u8,134#u8,2#u8,67#u8,13#u8,6#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
abbrev Fde := bald_macho_unwind.Fde
def fdes (l : List Fde) (h : l.length ≤ 1000 := by decide +kernel) : alloc.vec.Vec Fde := vec l h

def bytes_ : Slice Std.U8 := slice (mainFrames ++ workFrames)
theorem bytes_val : bytes_.val = mainFrames ++ workFrames := Slice.from_val _ _
theorem in_image {p : Nat} {l : List Std.U8} (h : ∀ k < l.length, Relr.Elf.bytes image (p+k) = (l[k]!).val) (room : p+l.length ≤ image.size) : UnwindFrames.Holds image p l :=
  ⟨room,fun k lt => by rw [h k lt,getElem!_pos l k lt]⟩
theorem eh_there : UnwindFrames.Holds image 1232 bytes_.val := by
  rw [bytes_val]; exact in_image (by decide +kernel) (by rw [image_size]; decide +kernel)
theorem table_there : UnwindFrames.Holds image 1412 table_bytes := in_image (by decide +kernel) (by rw [image_size]; decide +kernel)
theorem same_shown {v w : List Fde} (h : shown v = shown w) : v = w := by
  refine List.map_injective_iff.mpr (fun x y e => ?_) h
  simp only [Prod.mk.injEq] at e
  cases x; cases y
  simp only [bald_macho_unwind.Fde.mk.injEq]
  exact ⟨UScalar.eq_of_val_eq e.1,UScalar.eq_of_val_eq e.2.1,UScalar.eq_of_val_eq e.2.2⟩
def starts : Slice Std.Usize := slice [0#usize,0#usize,96#usize]
/-- One part of the section. -/
theorem part {k : Std.Usize} {a z : Nat} {rs : Array MachoLink.Runtime.Frames.Record} {l : List Fde} (hl : l.length ≤ 1000) (hk : k.val < 3) (start : (starts.val[k.val]!).val = a) (stop_ : UnwindListed.stop 176 starts.val k.val = z) (order : a ≤ z) (low : a < 176 ∨ a = 0) (most : z ≤ 176)
    (run : walk image ehTable (1232+z) (1232+a) [] #[] = .ok rs) (is : listed rs.toList = shown l) : bald_macho_unwind.part_frames bytes_ out2.addr starts k = ok (fdes l hl) := by
  have len : k.val < starts.val.length := by rw [show starts.val = _ from Slice.from_val _ _]; exact hk
  rw [getElem!_pos starts.val k.val len] at start
  obtain ⟨v,ran,shows⟩ := UnwindListed.part_run (t := ehTable) (sec := out2) eh_there (by rw [bytes_val]; rfl) rfl (by decide) (by decide) (starts := starts) (k := k) len (by rw [start]; exact low)
    (by rw [start]; show a ≤ UnwindListed.stop 176 _ _; rw [stop_]; exact order) (by show UnwindListed.stop 176 _ _ ≤ 176; rw [stop_]; exact most)
    (by rw [start]; show walk image ehTable (1232+UnwindListed.stop 176 _ _) _ _ _ = _; rw [stop_]; exact run)
  rw [ran]
  exact congrArg ok (alloc.vec.Vec.ext _ _ (by rw [show (fdes l hl).val = l from Slice.from_val _ _]; exact same_shown (shows.trans is)))
def x0 : Fde := ⟨4294968488#u64,24#u32,16#u64⟩
def x1 : Fde := ⟨4294968504#u64,64#u32,3#u64⟩
def x2 : Fde := ⟨4294968507#u64,128#u32,6#u64⟩
theorem starts_val : starts.val = [0#usize,0#usize,96#usize] := Slice.from_val _ _
theorem part0 : bald_macho_unwind.part_frames bytes_ out2.addr starts 0#usize = ok (fdes []) :=
  part (a := 0) (z := 0) (rs := #[]) _ (by simp) (by rw [starts_val]; rfl) (by rw [starts_val]; rfl) (by decide) (.inr rfl) (by decide) (by by_kernel) rfl
theorem part1 : bald_macho_unwind.part_frames bytes_ out2.addr starts 1#usize = ok (fdes [x0,x1]) :=
  part (a := 0) (z := 96) _ (by simp) (by rw [starts_val]; rfl) (by rw [starts_val]; rfl) (by decide) (.inr rfl) (by decide) walkedMain (by decide +kernel)
theorem part2 : bald_macho_unwind.part_frames bytes_ out2.addr starts 2#usize = ok (fdes [x2]) :=
  part (a := 96) (z := 176) _ (by simp) (by rw [starts_val]; rfl) (by rw [starts_val]; rfl) (by decide) (.inl (by decide)) (by decide) walkedWork (by decide +kernel)
theorem part_list : bald_macho_unwind.part_starts out2 176#usize = ok ⟨starts⟩ := by
  have order : [0#usize,0#usize,96#usize].mergeSort (fun a b => decide (a.val ≤ b.val)) = [0#usize,0#usize,96#usize] := List.mergeSort_of_pairwise (by simp)
  forward [out2,out,vec,slice,starts,order]
abbrev into := core.iter.traits.collect.IntoIteratorVec Fde
/-- The frames of one part, as the parallel loop lists them. -/
theorem lists {k : Std.Usize} {l : List Fde} (hl) (run : bald_macho_unwind.part_frames bytes_ out2.addr starts k = ok (fdes l hl)) (items : alloc.vec.FromIteratorVec.iterToList into.iteratorInst (fdes l hl) [] = ok l) : (do
    let s ← bald_macho_unwind.frames.closure.Insts.CoreOpsFunctionFnTupleUsizeVecFde.call (bytes_,out2,⟨starts⟩) k
    let it ← into.into_iter s
    alloc.vec.FromIteratorVec.iterToList into.iteratorInst it []) = ok l :=
  (Straight.pass (show bald_macho_unwind.frames.closure.Insts.CoreOpsFunctionFnTupleUsizeVecFde.call (bytes_,out2,⟨starts⟩) k = ok (fdes l hl) from run) _).trans ((Straight.pass (show into.into_iter (fdes l hl) = ok (fdes l hl) from rfl) _).trans items)
instance : DecidableEq Fde := fun x y => decidable_of_iff (x.address = y.address ∧ x.offset = y.offset ∧ x.length = y.length)
  ⟨fun ⟨p,q,r⟩ => by cases x; cases y; simp_all,fun h => by subst h; exact ⟨rfl,rfl,rfl⟩⟩
theorem sorted_ : bald_par.sort.unstable (bald_par.sort.keyed core.cmp.OrdU64 bald_macho_unwind.frames.closure_1.Insts.CoreOpsFunctionFnTupleShared3FdeU64 ()) (slice [x0,x1,x2]) = ok (slice [x0,x1,x2]) := by
  obtain ⟨l,run,perm,rises⟩ := ParLaws.unstable_ok (s := slice [x0,x1,x2]) (ParLaws.order_nat (fun a : Fde => a.address.val)
    (cmp := bald_par.sort.keyed core.cmp.OrdU64 bald_macho_unwind.frames.closure_1.Insts.CoreOpsFunctionFnTupleShared3FdeU64 ())
    fun a _ b _ => by
      change Std.bind (ok a.address) (fun x => Std.bind (ok b.address) fun y => core.cmp.OrdU64.cmp x y) = _
      simp only [bind_ok])
  rw [run]
  refine congrArg ok ((Slice.eq_iff ..).mpr ?_)
  rw [slice_val] at perm ⊢
  have one : ∀ i ∈ [x0,x1,x2], ∀ j ∈ [x0,x1,x2], i.address.val ≤ j.address.val → j.address.val ≤ i.address.val → i = j := by decide +kernel
  exact perm.eq_of_pairwise (le := fun a b => a.address.val ≤ b.address.val) (fun i j hi hj => one i (perm.mem_iff.mp hi) j hj) (rises.imp fun h => by simpa using h) (by decide +kernel)
theorem frames_ : bald_macho_unwind.frames .alone bytes_ out2 = ok (fdes [x0,x1,x2]) := by
  unfold bald_macho_unwind.frames
  have len : bytes_.len = 176#usize := UScalar.eq_of_val_eq (by rw [show bytes_.len.val = bytes_.val.length by simp,bytes_val]; rfl)
  have three : (⟨starts⟩ : alloc.vec.Vec Std.Usize).len = 3#usize := UScalar.eq_of_val_eq (by rw [show (⟨starts⟩ : alloc.vec.Vec Std.Usize).len.val = starts.val.length from rfl,starts_val]; rfl)
  have numbers : rayon.range.IterUsize.items ⟨0#usize,3#usize⟩ = [0#usize,1#usize,2#usize] := by
    refine List.ext_getElem (by simp [rayon.range.IterUsize.items]) fun k a b => UScalar.eq_of_val_eq ?_
    have b : k < 3 := b
    simp only [rayon.range.IterUsize.items,List.getElem_ofFn]
    match k, b with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
  simp only [len,part_list,bind_ok,three]
  have all : bald_par.each (fun k => do
      let s ← bald_macho_unwind.frames.closure.Insts.CoreOpsFunctionFnTupleUsizeVecFde.call (bytes_,out2,⟨starts⟩) k
      let it ← into.into_iter s
      alloc.vec.FromIteratorVec.iterToList into.iteratorInst it []) [0#usize,1#usize,2#usize] = ok [[],[x0,x1],[x2]] := by
    simp only [bald_par.each]
    rw [lists _ part0 (by forward [fdes]),lists _ part1 (by forward [fdes]),lists _ part2 (by forward [fdes])]
    simp only [bind_ok]
  have drive : (rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator (rayon.range.Iter.Insts.RayonIterParallelIterator Usize.Insts.RayonRangePrivateRangeInteger)
      bald_macho_unwind.frames.closure.Insts.CoreOpsFunctionFnTupleUsizeVecFde into).drive ⟨⟨.alone,⟨0#usize,3#usize⟩⟩,(bytes_,out2,⟨starts⟩)⟩ = ok ⟨.alone,.one [x0,x1,x2]⟩ := by
    refine (Straight.pass (x := ⟨.alone,.one [0#usize,1#usize,2#usize]⟩) (by rw [← numbers]; rfl) _).trans ?_
    refine (Straight.pass (x := .one [x0,x1,x2]) ?_ _).trans rfl
    refine (Straight.pass (x := [x0,x1,x2]) ?_ _).trans rfl
    exact (Straight.pass all _).trans rfl
  refine (Straight.pass (x := (⟨.alone,⟨0#usize,3#usize⟩⟩ : rayon.range.Iter Std.Usize)) rfl _).trans ?_
  refine (Straight.pass (x := (⟨⟨.alone,⟨0#usize,3#usize⟩⟩,(bytes_,out2,⟨starts⟩)⟩ : rayon.iter.flat_map_iter.FlatMapIter (rayon.range.Iter Std.Usize) bald_macho_unwind.frames.closure)) rfl _).trans ?_
  refine (Straight.pass (x := fdes [x0,x1,x2]) ((Straight.pass drive _).trans ?_) _).trans ?_
  · show bald_par.vec [x0,x1,x2] = _
    unfold bald_par.vec
    rw [dite_eq_left (by have := Std.Usize.bounds_eq; simp; scalar_tac)]
    exact congrArg ok (alloc.vec.Vec.ext _ _ (by rw [show (fdes [x0,x1,x2]).val = _ from Slice.from_val _ _]; exact Slice.from_val _ _))
  refine (Straight.pass (x := ((fdes [x0,x1,x2]).slice,fun s : Slice Fde => (⟨s⟩ : alloc.vec.Vec Fde))) rfl _).trans ?_
  refine (Straight.pass (x := slice [x0,x1,x2]) sorted_ _).trans ?_
  forward [fdes,x0,x1,x2,slice,vec]

theorem records_apart : UnwindListed.Apart image ehTable out2 := by
  intro s e lt top from_ to_ none_
  have starts_ : ∀ c, UnwindListed.Starts out2 c ↔ c = 0 ∨ c = 96 := fun c => by
    unfold UnwindListed.Starts
    simp only [out2,out,vec_val,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
    simp
  have top : e ≤ 176 := top
  have to_ : e = 176 ∨ e = 0 ∨ e = 96 := to_.imp id (starts_ e).mp
  have mid := none_ 96 ((starts_ 96).mpr (.inr rfl))
  have cases_ : s = 0 ∧ e = 96 ∨ s = 96 ∧ e = 176 := by rcases (starts_ s).mp from_ with h | h <;> omega
  rcases cases_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,walkedMain⟩
  · exact ⟨_,walkedWork⟩
theorem comes : UnwindImage.Comes image contents.header inputs.fde_offsets.val := by
  obtain ⟨s,there,place⟩ := ehPlace
  have few : ∀ p ∈ out2.parts.val, p.2.val ≤ Std.Usize.max := by
    have : ∀ p ∈ out2.parts.val, p.2.val ≤ 96 := by simp only [out2,out,vec_val]; decide +kernel
    intro p mem; have := this p mem; have := Std.Usize.bounds_eq; scalar_tac
  exact .some there place eh_there (by rw [bytes_val]; rfl) rfl (by decide) (by decide) few records_apart frames_ rfl

theorem framed : UnwindImage.Framed link x found tables.frames where
  known r mr g is := by
    obtain ⟨f,mf,rest⟩ := owners r mr g is
    exact ⟨f,Array.mem_toList_iff.mp mf,rest⟩
  bare f mf some_ start at_ no zero := absurd zero ((owned_ f (Array.mem_toList_iff.mpr mf) some_ start at_).1 no)
  needed f mf some_ start at_ _ := (owned_ f (Array.mem_toList_iff.mpr mf) some_ start at_).2
  same f mf some_ start at_ k program is r mr g has same := by
    obtain ⟨padded,table,none_,none'⟩ := says_same f (Array.mem_toList_iff.mpr mf) some_ start at_ (k,program) is r mr g has same
    refine ⟨padded,table,?_⟩
    rw [none_,none']; trivial

theorem holds_from {b : ByteArray} : ∀ {l : List Std.U8} {p : Nat}, UnwindFrames.Holds b p l → MachoLink.Tables.Holds b p (UnwindBytes.raw l)
  | [], p, h => by have := h.room; simpa [MachoLink.Tables.Holds,UnwindBytes.raw] using this
  | x :: l, p, h => by
    have room := h.room
    simp only [List.length_cons] at room
    refine ⟨by omega,h.same 0 (by simp),holds_from ⟨by omega,fun k lt => ?_⟩⟩
    have := h.same (k+1) (by simpa using lt)
    rw [show p+1+k = p+(k+1) by omega]; exact this

theorem few_records : (records mainObject).length ≤ 2 ∧ (records workObject).length ≤ 1 := by
  classical
  have main_ : (mainObject.sections.val.filter fun sec => IsCompact sec) = [main1] := by
    rw [show mainObject.sections.val = [main0,main1,main2] from Slice.from_val _ _]
    have k := kinds.1
    simp [IsCompact,k.1,k.2.1,k.2.2]
  have work_ : (workObject.sections.val.filter fun sec => IsCompact sec) = [work2] := by
    rw [show workObject.sections.val = [work0,work1,work2,work3] from Slice.from_val _ _]
    have k := kinds.2
    simp [IsCompact,k.1,k.2.1,k.2.2.1,k.2.2.2]
  constructor
  · unfold records; rw [show (mainObject.sections.val.filter fun sec => decide (IsCompact sec)) = _ by convert main_]; decide +kernel
  · unfold records; rw [show (workObject.sections.val.filter fun sec => decide (IsCompact sec)) = _ by convert work_]; decide +kernel

/-- **The unwinder finds what the objects say of the three functions of the small link**: one from its compact record alone, one from `__eh_frame`, and one with
a personality function of a library and an exception table. Nothing is assumed. -/
theorem small_unwinds : link.Unwinding x found := by
  let _ : Foreign Unit := ⟨fun _ _ _ => ok none⟩
  have starts_ : ∀ f ∈ link.pieces.functions.toList, ∀ start ∈ found.spot (f.piece,f.offset), 4294968488 ≤ start ∧ start < 4294968513 := by decide +kernel
  have outs_ : ∀ s ∈ inputs.out_secs.val, s.addr.val+s.extent.size.val < 2^64 := by simp only [inputs,outs,slice_val]; decide +kernel
  have big : 2^32-1 ≤ Std.Usize.max := by have := Std.Usize.bounds_eq; scalar_tac
  refine UnwindImage.unwinding (σ := Unit) (ran .alone) outs_ ?_ ?_ ?_ table rfl rfl reported ?_ keeps (fun _ => .rfl) small_suits comes framed ?_
  · intro f mf at_ spot
    have all : ∀ f ∈ inputs.fde_offsets.val, f.address.val-inputs.base.val+f.length.val < 2^32 := by simp only [inputs,slice_val]; decide +kernel
    unfold UnwindAdded.spotOf at spot
    split at spot
    · obtain rfl := Option.some.inj spot; exact all f mf
    · cases spot
  · rw [show inputs.objects.val = [mainObject,workObject] from Slice.from_val _ _,show inputs.fde_offsets.val.length = 3 by simp [inputs]]
    obtain ⟨p,q⟩ := few_records
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · intro o r lists
    obtain ⟨m,n,hm,hn,compact,lt⟩ := UnwindSuits.listed_iff.mp lists
    have small : r.1.size.val ≤ 64 := by
      simp only [inputs,slice_val] at hm
      match e : o.val with
      | 0 => rw [e] at hm; cases hm; obtain ⟨-,is⟩ := (main_compact hn).mp compact; rw [is]; decide +kernel
      | 1 => rw [e] at hm; cases hm; obtain ⟨-,is⟩ := (work_compact hn).mp compact; rw [is]; decide +kernel
      | _+2 => rw [e] at hm; cases hm
    omega
  · intro _
    obtain ⟨s,there,place⟩ := unwindPlace
    have is : (vec table_bytes).val = table_bytes := Slice.from_val _ _
    rw [is]
    exact ⟨s,_,there,place,holds_from table_there,by decide +kernel⟩
  · intro f mf _ start hstart
    obtain ⟨low,high⟩ := starts_ f (Array.mem_toList_iff.mpr mf) start hstart
    refine ⟨⟨out0,by simp only [inputs,outs,slice_val]; exact .head _,by decide +kernel,low,high⟩,?_,?_⟩
    · show 4294967296 ≤ start; omega
    · show start-4294967296 < 2^32; omega
#print axioms small_unwinds
end UnwindLinkFrames
