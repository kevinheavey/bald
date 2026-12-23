import MachoSeal
import MachoZeroPage
import ParLaws

/-! The page hashes of a signature are the reference linker's, if Bald's
SHA-256 is. That function is in another crate and stays a parameter here. -/
open Aeneas Aeneas.Std Result bald_macho_sign
open MachoLink.Tables (pageCount pageHashes)
open CoreLink.Sha (sha256)
open MachoBytes (raw)
open MachoSeal (digest)
-- The overflow mode decides which form of a step applies.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace MachoPageHash
variable {σ : Type} [Foreign σ]

def bytes (s : Slice Std.U8) : ByteArray := ⟨(raw s.val).toArray⟩

/-- Bald's SHA-256 is the reference's. -/
def Agrees : Prop := ∀ s : Slice Std.U8, ∃ r, bald_sha256.sha256 s = ok r ∧ digest r = sha256 (bytes s)

private def blank : Array Std.U8 8#usize := Array.repeat 8#usize 0#u8

private theorem compares (a b : Array Std.U8 8#usize) :
    ∃ t, core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok t ∧ (t = true ↔ a = b) := by
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b.to_slice
  simp only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    Array.val_to_slice,Array.length_to_slice,ite_true] at eq ⊢
  rw [ite_eq_left (show a.length = b.length from a.property.trans b.property.symm)]
  refine ⟨_,eq,?_⟩
  rw [beq_iff_eq,Array.eq_iff]
  constructor
  · intro h
    exact List.map_injective_iff.mpr (fun x y e => (UScalar.eq_equiv x y).mpr e) h
  · intro h; rw [h]

private theorem zero_digest : digest ZERO_PAGE_HASH = sha256 ⟨(List.replicate 4096 0).toArray⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [MachoZeroPage.zero_page]
  unfold ZERO_PAGE_HASH
  rfl

private theorem chunks (s : Slice Std.U8) (len : s.val.length = 4096) :
    ∃ (words : Slice (Array Std.U8 8#usize)) (rest : Slice Std.U8), core.slice.Slice.as_chunks 8#usize s = ok (words,rest) ∧
      words.val.length = 512 ∧ ∀ i (h : i < words.val.length), words.val[i].val = (s.val.drop (i*8)).take 8 := by
  unfold core.slice.Slice.as_chunks
  rw [ite_eq_right (show ¬ (8#usize : Std.Usize).val = 0 by decide)]
  refine ⟨_,_,rfl,?_,?_⟩
  · rw [Slice.from_val,List.length_ofFn,len]; rfl
  · intro i h
    simp

private theorem blanks (l : List Std.U8) (h : ∀ v ∈ l, v = 0#u8) : raw l = List.replicate l.length 0 := by
  rw [List.eq_replicate_iff.mpr ⟨rfl,h⟩]
  generalize l.length = n
  simp [raw]

private theorem via {α β : Type} {m : Result α} {x : α} {f : α → Result β} {p : β → Prop} (h : m = ok x)
    (k : ∃ r, f x = ok r ∧ p r) : ∃ r, (m >>= f) = ok r ∧ p r := by
  rw [h,bind_tc_ok]; exact k

private theorem taken {β : Type} {x y : Result β} {p : β → Prop} (k : ∃ r, x = ok r ∧ p r) :
    ∃ r, (if true = true then x else y) = ok r ∧ p r := k

/-- `code_page_hash` is SHA-256, also where it skips a page of zeros. -/
theorem page_hash (agrees : Agrees) (s : Slice Std.U8) :
    ∃ r, code_page_hash s = ok r ∧ digest r = sha256 (bytes s) := by
  obtain ⟨g,general,same⟩ := agrees s
  unfold code_page_hash
  by_cases whole : Slice.len s = 4096#usize
  case neg => simp only [whole,ite_false]; exact ⟨g,general,same⟩
  have len : s.val.length = 4096 := by simpa using congrArg UScalar.val whole
  obtain ⟨words,rest,cut,number,each⟩ := chunks s len
  obtain ⟨w0,r0,_⟩ := Straight.result (Slice.index_usize_spec words 0#usize (by change 0 < words.val.length; omega))
  obtain ⟨w1,r1,_⟩ := Straight.result (Slice.index_usize_spec words 256#usize (by change 256 < words.val.length; omega))
  obtain ⟨w2,r2,_⟩ := Straight.result (Slice.index_usize_spec words 511#usize (by change 511 < words.val.length; omega))
  obtain ⟨t0,c0,_⟩ := compares w0 blank
  obtain ⟨t1,c1,_⟩ := compares w1 blank
  obtain ⟨t2,c2,_⟩ := compares w2 blank
  have scan := core.slice.iter.IteratorSliceIter.all_eq
    code_page_hash.closure.Insts.CoreOpsFunctionFnMutTupleShared1ArrayU88Bool () (fun a => decide (a = blank)) (by
      intro a
      obtain ⟨t,c,is⟩ := compares a blank
      change (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a blank >>= fun b => ok (b,())) = _
      rw [c,bind_tc_ok]
      congr 2
      exact Bool.eq_iff_iff.mpr (is.trans decide_eq_true_iff.symm)) words 0
  unfold blank at c0 c1 c2
  have fall : ∃ r, bald_sha256.sha256 s = ok r ∧ digest r = sha256 (bytes s) := ⟨g,general,same⟩
  simp only [whole,ite_true]
  refine via cut (via r0 (via c0 ?_))
  cases t0 with
  | false => exact fall
  | true =>
  refine taken (via r1 (via c1 ?_))
  cases t1 with
  | false => exact fall
  | true =>
  refine taken (via r2 (via c2 ?_))
  cases t2 with
  | false => exact fall
  | true =>
  refine taken (via (x := ⟨words,0⟩) rfl (via scan ?_))
  by_cases b3 : ((words.val.drop 0).all fun a => decide (a = blank)) = true
  case neg => rw [Bool.not_eq_true] at b3; rw [b3]; exact fall
  case pos =>
    rw [b3]
    refine taken ?_
    refine ⟨_,rfl,?_⟩
    rw [zero_digest]
    congr 1
    rw [List.drop_zero,List.all_eq_true] at b3
    have zeros : ∀ v ∈ s.val, v = 0#u8 := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
      have small : j/8 < words.val.length := by omega
      have word := b3 _ (List.getElem_mem small)
      rw [decide_eq_true_iff] at word
      have here := each _ small
      rw [word] at here
      have item := congrArg (fun l => l[j%8]?) here
      have eight : j%8 < 8 := by omega
      have place : j/8*8+j%8 = j := by omega
      simp only [List.getElem?_take_of_lt eight,List.getElem?_drop,place,List.getElem?_eq_getElem hj] at item
      have none : blank.val[j%8]? = some 0#u8 := by
        have : blank.val = List.replicate 8 0#u8 := rfl
        rw [this,List.getElem?_replicate,ite_eq_left eight]
      rw [none] at item
      exact (Option.some.inj item).symm
    rw [bytes,blanks s.val zeros,len]

/-! ### Hashing some pages again -/

/-- The reference's hash of page `i`. -/
private def paged (file : Slice Std.U8) (i : Nat) : ByteArray :=
  sha256 ((bytes file).extract (i*4096) (min file.val.length ((i+1)*4096)))

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem extracted (file s : Slice Std.U8) (lo hi : Nat) (is : s.val = file.val.slice lo hi) :
    bytes s = (bytes file).extract lo hi := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [bytes,is,raw,List.slice,List.map_take,List.map_drop]

private theorem again (agrees : Agrees) (file : Slice Std.U8) (page hi : Std.Usize) (is : page.val = 4096)
    (room : file.val.length + 4096 ≤ Std.Usize.max) (inside : hi.val ≤ pageCount file.val.length 4096) :
    ∀ (k : Nat) (lo : Std.Usize) (hashes : Slice (Array Std.U8 32#usize)), (k = 0 → ¬ lo.val < hi.val) →
      (k ≠ 0 → lo.val + k = hi.val) → hashes.val.length = pageCount file.val.length 4096 →
      ∃ out, rehash_pages_loop ⟨lo,hi⟩ file hashes page = ok out ∧ out.val.length = hashes.val.length ∧
        ∀ i (h : i < out.val.length) (h' : i < hashes.val.length), digest out.val[i] =
          if lo.val ≤ i ∧ i < hi.val then paged file i else digest hashes.val[i]
  | 0, lo, hashes, last, _, _ => by
    have done := last rfl
    refine ⟨hashes,?_,rfl,fun i _ _ => by rw [ite_eq_right (by omega)]⟩
    have once : rehash_pages_loop.body file page ⟨lo,hi⟩ hashes = ok (.done hashes) := Straight.pass (stop lo hi done) _
    unfold rehash_pages_loop
    rw [loop]
    simp only [once,bind_ok]
  | k+1, lo, hashes, _, more, size => by
    replace more := more (by omega)
    have here : lo.val < hi.val := by omega
    have start : lo.val*4096 < file.val.length := by
      unfold pageCount at inside; omega
    obtain ⟨j,next,go⟩ := advance lo hi here
    obtain ⟨j1,a1,w1,v1⟩ := Straight.plusSize lo 1#usize (by change lo.val + 1 ≤ _; omega)
    replace v1 : j1.val = lo.val + 1 := v1
    obtain ⟨e,a2,w2,v2⟩ := Straight.timesSize j1 page (by rw [is,v1]; omega)
    obtain ⟨b,a3,w3,v3⟩ := Straight.timesSize lo page (by rw [is]; omega)
    rw [is] at v2 v3
    have least : (core.cmp.impls.OrdUsize.min e (Slice.len file)).val = min file.val.length ((lo.val+1)*4096) := by
      have len : (Slice.len file).val = file.val.length := by simp
      have pick : core.cmp.impls.OrdUsize.min e (Slice.len file) = if (Slice.len file).val < e.val then Slice.len file else e := by
        simp [core.cmp.impls.OrdUsize.min]
      rw [pick]
      split_ifs <;> omega
    obtain ⟨s,cut,part,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ⟨b,core.cmp.impls.OrdUsize.min e (Slice.len file)⟩ file (by change b.val ≤ _; rw [least]; omega)
      (by change (core.cmp.impls.OrdUsize.min e (Slice.len file)).val ≤ file.val.length; rw [least]; omega))
    obtain ⟨r,hashed,right⟩ := page_hash agrees s
    obtain ⟨n,put,set⟩ := Straight.result (Slice.update_spec hashes lo r (by change lo.val < hashes.val.length; omega))
    have changed : n.val = hashes.val.set lo.val r := by rw [set]; simp
    obtain ⟨out,rest,len,each⟩ := again agrees file page hi is room inside k j n (by omega) (by omega) (by rw [changed]; simpa using size)
    refine ⟨out,?_,by rw [len,changed]; simp,?_⟩
    · have once : rehash_pages_loop.body file page ⟨lo,hi⟩ hashes = ok (.cont (⟨j,hi⟩,n)) := by
        refine (Straight.pass go _).trans ?_
        refine (Straight.pass (x := j1) (by first | exact a1 | exact congrArg ok w1) _).trans ?_
        refine (Straight.pass (x := e) (by first | exact a2 | exact congrArg ok w2) _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        refine (Straight.pass (x := b) (by first | exact a3 | exact congrArg ok w3) _).trans ?_
        exact (Straight.pass cut _).trans ((Straight.pass hashed _).trans (Straight.pass put _))
      unfold rehash_pages_loop at rest ⊢
      rw [loop]
      simp only [once,bind_ok]
      exact rest
    · intro i h h'
      rw [each i h (by rw [changed]; simpa using h')]
      simp only [changed,List.getElem_set]
      by_cases at_ : lo.val = i
      · subst at_
        rw [ite_eq_right (by omega),ite_eq_left rfl,ite_eq_left ⟨Nat.le_refl _,here⟩,right,
          extracted file s _ _ part]
        change sha256 ((bytes file).extract b.val _) = _
        rw [v3,least]; rfl
      · rw [ite_eq_right at_]
        by_cases later : j.val ≤ i ∧ i < hi.val
        · rw [ite_eq_left later,ite_eq_left (by omega)]
        · rw [ite_eq_right later,ite_eq_right (by omega)]

private theorem page_size : ∃ p : Std.Usize, 1#usize <<< bald_macho_types.CS_PAGE_SIZE_LOG2 = ok p ∧
    Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 bald_macho_types.CS_PAGE_SIZE_LOG2) = p ∧ p.val = 4096 := by
  have bits : bald_macho_types.CS_PAGE_SIZE_LOG2 = 12#u8 := by unfold bald_macho_types.CS_PAGE_SIZE_LOG2; rfl
  have wide : 12 < UScalarTy.numBits .Usize := by have := System.Platform.numBits_eq; simp; omega
  refine ⟨⟨(1#usize : Std.Usize).bv.shiftLeft 12⟩,?_,?_,?_⟩
  · rw [bits]
    change UScalar.shiftLeft 1#usize 12 = _
    rw [UScalar.shiftLeft,ite_eq_left wide]
  · rw [bits]
    refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#usize : Std.Usize).bv.shiftLeft ?_)
    exact Nat.mod_eq_of_lt wide
  · change ((1#usize : Std.Usize).bv <<< 12).toNat = 4096
    have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
    rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) wide : 2^12 < 2^_)

/-- Hashing the pages of `range` again makes all hashes right, if the others
were. A Rust slice is shorter than half of the address space. -/
theorem rehash (agrees : Agrees) (file : Slice Std.U8) (hashes : Slice (Array Std.U8 32#usize))
    (range : core.ops.range.Range Std.Usize) (room : file.val.length + 4096 ≤ Std.Usize.max)
    (inside : range.end.val ≤ file.val.length) (size : hashes.val.length = pageCount file.val.length 4096)
    (others : ∀ i (h : i < hashes.val.length), i < range.start.val/4096 ∨ pageCount range.end.val 4096 ≤ i →
      digest hashes.val[i] = sha256 ((bytes file).extract (i*4096) (min file.val.length ((i+1)*4096)))) :
    ∃ out, rehash_pages file hashes range = ok out ∧
      (out.val.map digest).toArray = pageHashes (bytes file) file.val.length 4096 := by
  obtain ⟨p,shift,wshift,is⟩ := page_size
  obtain ⟨lo,d1,v1⟩ : ∃ lo, range.start / p = ok lo ∧ lo.val = range.start.val/4096 := by
    obtain ⟨z,run,value⟩ := UScalar.div_spec range.start (y := p) (by omega)
    exact ⟨z,run,by rw [value,is]⟩
  obtain ⟨hi,d2,low,high⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds range.end p (by omega))
  rw [is] at low high
  have count : hi.val = pageCount range.end.val 4096 := by unfold pageCount; omega
  obtain ⟨out,run,len,each⟩ := again agrees file p hi is room (by rw [count]; unfold pageCount; omega) (hi.val - lo.val) lo hashes
    (by omega) (by omega) size
  refine ⟨out,?_,?_⟩
  · refine (Straight.pass (x := p) (by first | exact shift | exact congrArg ok wshift) _).trans ?_
    exact (Straight.pass d1 _).trans ((Straight.pass d2 _).trans run)
  · apply Array.toList_inj.mp
    unfold pageHashes
    apply List.ext_getElem
    · simp [len,size]
    · intro i h _
      have h : i < out.val.length := by simpa using h
      simp only [List.getElem_map,Array.toList_map,Array.toList_range,List.getElem_range]
      rw [each i h (by omega)]
      split_ifs with touched
      · rfl
      · exact others i (by omega) (by omega)

/-! ### Hashing all pages in parallel -/

/-- The parallel hashes are the reference's, however Rayon divides the pages. -/
theorem all_pages (agrees : Agrees) (par : bald_par.Par) (file : Slice Std.U8) (room : file.val.length + 4096 ≤ Std.Usize.max) :
    ∃ out, page_hashes par file = ok out ∧
      (out.val.map digest).toArray = pageHashes (bytes file) file.val.length 4096 := by
  obtain ⟨p,shift,wshift,is⟩ := page_size
  obtain ⟨hashes,run,right⟩ := ParLaws.each_ok code_page_hash (fun s r => digest r = sha256 (bytes s))
    (bald_par.pieces p.val file) fun s _ => page_hash agrees s
  have count := ParLaws.pieces_length p.val file
  obtain ⟨out,collected,same⟩ := ParLaws.collect_ok (ParLaws.gives_map
    P.Insts.CoreOpsFunctionFnTupleShared0SliceU8ArrayU832 code_page_hash (ParLaws.gives_chunks par file p) run) (by
      rw [← right.length_eq,count,is]; omega)
  refine ⟨out,?_,?_⟩
  · refine (Straight.pass (x := p) (by first | exact shift | exact congrArg ok wshift) _).trans ?_
    refine (Straight.pass (x := (⟨par,file,p⟩ : rayon.slice.chunks.Chunks Std.U8)) (by
      unfold bald_par.Par.chunks
      rw [ite_eq_right (by omega)]) _).trans ?_
    exact (Straight.pass rfl _).trans collected
  · rw [same]
    apply Array.toList_inj.mp
    unfold pageHashes
    apply List.ext_getElem
    · rw [is] at count
      simp [← right.length_eq,is,count,pageCount]
    · intro i h _
      have h : i < hashes.length := by simpa using h
      have h' : i < (bald_par.pieces p.val file).length := by rwa [right.length_eq]
      simp only [List.getElem_map,Array.toList_map,Array.toList_range,List.getElem_range]
      refine ((List.forall₂_iff_get.mp right).2 i h' h).trans ?_
      congr 1
      apply extracted
      rw [List.get_eq_getElem,ParLaws.pieces_get]
      simp only [is,List.slice]
      rw [show min file.val.length ((i+1)*4096) - i*4096 = min 4096 (file.val.drop (i*4096)).length by
        rw [List.length_drop]; omega,← List.take_take,List.take_length]

#print axioms page_hash
#print axioms rehash
#print axioms all_pages
end MachoPageHash
