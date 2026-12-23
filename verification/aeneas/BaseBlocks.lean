import PeWriteReloc
import PeBytes
import PeLinkTablesRelocations

/-! `.reloc` holds the blocks that the PE reference writes for the same
fields, so a loader finds exactly those fields. Bald lists a field twice if
two relocations name it. The reference does not write such a table, but reads
it back unchanged. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_reloc
open PeBytes (raw)
namespace BaseBlocks
set_option linter.unusedSimpArgs false

abbrev Site := Std.U64 × Std.U16

def field (s : Site) : Nat × Nat := (s.1.val,s.2.val)

/-- A field's entry in its block. -/
def word (f : Nat × Nat) : Nat := f.2*4096+f.1%4096

private theorem page_bits (x : Std.U64) : (x &&& ~~~4095#u64).val = x.val/4096*4096 := by
  have h : x.bv &&& ~~~4095#64 = (x.bv >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  change (x.bv &&& ~~~4095#64).toNat = _
  have small : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  rw [h,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  change x.bv.toNat / 4096 * 4096 % 2 ^ 64 = x.bv.toNat / 4096 * 4096
  omega

private theorem low_bits (x : Std.U64) : (x &&& 4095#u64).val = x.val%4096 := by
  change (x.bv &&& 4095#64).toNat = x.bv.toNat%4096
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.bv.toNat 12

private theorem entry (rva : Std.U64) (kind high : Std.U16) (small : kind.val < 16) (is : high = ⟨kind.bv <<< 12⟩) :
    (high ||| UScalar.cast .U16 (rva &&& 4095#u64)).val = word (rva.val,kind.val) := by
  have low : (UScalar.cast .U16 (rva &&& 4095#u64)).val = rva.val%4096 := by
    rw [UScalar.cast_val_eq,low_bits]
    change rva.val%4096%65536 = _; omega
  have shifted : high.val = 2^12*kind.val := by
    subst is
    change (kind.bv <<< 12).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    change kind.val*2^12%2^16 = _; omega
  rw [UScalar.val_or,low,shifted,← Nat.two_pow_add_eq_or_of_lt (by omega)]
  simp only [word]; omega

/-- The sites from `i` on that are on `page` get their entries. -/
theorem page_run (sorted : Slice Site) (page : Std.U64) (start : Std.Usize) (entries : alloc.vec.Vec Std.U16)
    (room : entries.val.length+sorted.val.length ≤ Std.Usize.max) (le : start.val ≤ sorted.val.length) :
    page_entries sorted start page entries ⦃ r => match r.1 with
      | .Ok j => start.val ≤ j.val ∧ j.val ≤ sorted.val.length ∧
          (∀ s ∈ (sorted.val.drop start.val).take (j.val-start.val), s.1.val/4096*4096 = page.val ∧ s.2.val < 16) ∧
          r.2.val.map (·.val) = entries.val.map (·.val) ++
            ((sorted.val.drop start.val).take (j.val-start.val)).map (word ∘ field) ∧
          (∀ s, sorted.val[j.val]? = some s → s.1.val/4096*4096 ≠ page.val)
      | .Err _ => ∃ s ∈ sorted.val, 16 ≤ s.2.val ⦄ := by
  unfold page_entries page_entries_loop
  refine loop.spec_decr_nat (measure := fun x => sorted.val.length-x.2.val)
    (inv := fun x => start.val ≤ x.2.val ∧ x.2.val ≤ sorted.val.length ∧
      (∀ s ∈ (sorted.val.drop start.val).take (x.2.val-start.val), s.1.val/4096*4096 = page.val ∧ s.2.val < 16) ∧
      x.1.val.map (·.val) = entries.val.map (·.val) ++
        ((sorted.val.drop start.val).take (x.2.val-start.val)).map (word ∘ field))
    _ _ _ ?_ (by simp [le])
  rintro ⟨es,i⟩ ⟨low,high,on,are⟩
  simp only at low high on are
  unfold page_entries_loop.body
  by_cases more : i.val < sorted.val.length
  · have more' : i < Slice.len sorted := by simpa using more
    obtain ⟨⟨rva,kind⟩,at_,isp⟩ := Straight.result (Slice.index_usize_spec sorted i (by simpa using more))
    have isp' : sorted.val[i.val]? = some (rva,kind) := by rw [isp]; exact List.getElem?_eq_getElem more
    have grown : (sorted.val.drop start.val).take (i.val+1-start.val) =
        (sorted.val.drop start.val).take (i.val-start.val) ++ [(rva,kind)] := by
      rw [show i.val+1-start.val = i.val-start.val+1 by omega,List.take_add_one,List.getElem?_drop,
        show start.val+(i.val-start.val) = i.val by omega,isp']
      rfl
    have mem : (rva,kind) ∈ sorted.val := List.mem_of_getElem? isp'
    simp only [more',ite_true,at_,bind_ok,lift,uncurry_apply_pair]
    by_cases same : rva &&& ~~~4095#u64 = page
    · have ispage : rva.val/4096*4096 = page.val := by rw [← same,page_bits]
      by_cases big : kind > 15#u16
      · simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false,big,ite_true,WP.spec_ok]
        exact ⟨_,mem,by change 15 < kind.val at big; change 16 ≤ kind.val; omega⟩
      · have small : kind.val < 16 := by change ¬ 15 < kind.val at big; omega
        have count : es.val.length = entries.val.length+(i.val-start.val) := by
          have := congrArg List.length are
          simp only [List.length_map,List.length_append,List.length_take,List.length_drop] at this
          omega
        obtain ⟨es',push,ispush⟩ := Straight.result (alloc.vec.Vec.push_spec es
          ((⟨kind.bv <<< (12#i32).toNat⟩ : Std.U16) ||| UScalar.cast .U16 (rva &&& 4095#u64)) (by omega))
        obtain ⟨n,add,wadd,isn⟩ := Straight.plusSize i 1#usize (by
          have : sorted.val.length ≤ Std.Usize.max := sorted.property
          change i.val+1 ≤ _; omega)
        replace isn : n.val = i.val+1 := isn
        have shift : kind <<< 12#i32 = ok (⟨kind.bv <<< (12#i32).toNat⟩ : Std.U16) := Straight.shl _ _ (by decide)
        simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false,big,shift,Straight.shlU16 _ _ (show 0 ≤ (12#i32).val ∧ (12#i32).toNat < 16 by decide),bind_ok,push,add,wadd,WP.spec_ok]
        refine ⟨⟨by omega,by omega,?_,?_⟩,by omega⟩
        · rw [isn,grown]
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact on s hs
          · rw [List.mem_singleton.mp hs]; exact ⟨ispage,small⟩
        · rw [isn,grown,ispush,List.map_append,are,List.map_append,List.append_assoc]
          congr 2
          simp only [List.map_cons,List.map_nil,Function.comp,field]
          exact congrArg (fun x => [x]) (entry rva kind _ small rfl)
    · have other : (rva &&& ~~~4095#u64 != page) = true := by simpa using same
      simp only [other,ite_true,WP.spec_ok]
      refine ⟨low,high,on,are,fun s hs e => same ?_⟩
      rw [isp',Option.some.injEq] at hs
      subst hs
      exact UScalar.eq_of_val_eq (by rw [page_bits,e])
  · have more' : ¬ i < Slice.len sorted := by simpa using more
    simp only [more',ite_false,WP.spec_ok]
    exact ⟨low,high,on,are,fun s hs => by rw [List.getElem?_eq_none (by omega)] at hs; cases hs⟩

/-! The reference's pages. -/

private theorem pages_head {l : List (Nat × Nat)} {g r} (h : PeLink.Tables.pages l = g :: r) :
    ∃ f, l.head? = some f ∧ g.1 = f.1/4096 := by
  cases l with
  | nil => cases h
  | cons f t =>
    refine ⟨f,rfl,?_⟩
    simp only [PeLink.Tables.pages,List.foldr_cons] at h
    split at h
    · split at h <;> (cases h; first | rfl | assumption)
    · cases h; rfl

theorem pages_run (p : Nat) (xs rest : List (Nat × Nat)) (ne : xs ≠ []) (on : ∀ f ∈ xs, f.1/4096 = p)
    (next : ∀ f, rest.head? = some f → f.1/4096 ≠ p) :
    PeLink.Tables.pages (xs ++ rest) = (p,xs) :: PeLink.Tables.pages rest := by
  induction xs with
  | nil => exact absurd rfl ne
  | cons f t ih =>
    have at_ : f.1/4096 = p := on f (by simp)
    have step (l : List (Nat × Nat)) : PeLink.Tables.pages (f :: l) = match PeLink.Tables.pages l with
        | (page,fs) :: r => if page = f.1/4096 then (page,f :: fs) :: r else (f.1/4096,[f]) :: PeLink.Tables.pages l
        | [] => [(f.1/4096,[f])] := rfl
    rw [List.cons_append,step]
    by_cases last : t = []
    · subst last
      rw [List.nil_append,at_]
      cases h : PeLink.Tables.pages rest with
      | nil => rfl
      | cons g r =>
        obtain ⟨f',hf,hg⟩ := pages_head h
        have : g.1 ≠ p := by rw [hg]; exact next f' hf
        simp only [this,ite_false]
    · rw [ih last (fun f hf => on f (List.mem_cons_of_mem _ hf)),at_]
      simp only [ite_true]

/-- Why Bald refuses the sites: one is out of a block's range, or a block
is larger than its header can say. -/
def Bad (sorted : List Site) : Prop :=
  (∃ s ∈ sorted, 2^32 ≤ s.1.val ∨ 16 ≤ s.2.val) ∨ 2^32 ≤ 2*sorted.length+10

/-- One block's fields, page, size and words. -/
theorem block_run (sorted : Slice Site) (cursor : Std.Usize) (entries : alloc.vec.Vec Std.U16)
    (clear : entries.val = []) (room : 16*sorted.val.length ≤ Std.Usize.max) (more : cursor.val < sorted.val.length) :
    next_block sorted cursor entries ⦃ r => match r.1 with
      | .Ok (page,size) => cursor.val < r.2.1.val ∧ r.2.1.val ≤ sorted.val.length ∧
          ∃ run, run = (sorted.val.drop cursor.val).take (r.2.1.val-cursor.val) ∧
          (∀ s ∈ run, s.1.val/4096*4096 = page.val ∧ s.2.val < 16) ∧
          r.2.2.val.map (·.val) = run.map (word ∘ field) ++ (if run.length%2 = 0 then [] else [0]) ∧
          size.val = 8+2*r.2.2.val.length ∧
          (∀ s, sorted.val[r.2.1.val]? = some s → s.1.val/4096*4096 ≠ page.val)
      | .Err _ => Bad sorted.val ⦄ := by
  obtain ⟨⟨rva,kind⟩,at_,isp⟩ := Straight.result (Slice.index_usize_spec sorted cursor (by simpa using more))
  have isp' : sorted.val[cursor.val]? = some (rva,kind) := by rw [isp]; exact List.getElem?_eq_getElem more
  obtain ⟨⟨r,es⟩,run_,post⟩ := Straight.result
    (page_run sorted (rva &&& ~~~4095#u64) cursor entries (by rw [clear]; change 0+_ ≤ _; omega) (by omega))
  unfold next_block
  simp only [at_,bind_ok,lift,uncurry_apply_pair,run_]
  cases r with
  | Err e =>
    obtain ⟨s,hs,big⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
    exact .inl ⟨s,hs,.inr big⟩
  | Ok j =>
    obtain ⟨low,high,on,are,next⟩ := post
    simp only at low high on are next
    have past : cursor.val < j.val := by
      rcases Nat.lt_or_ge cursor.val j.val with h | h
      · exact h
      · have : j.val = cursor.val := by omega
        rw [this] at next
        exact absurd (page_bits rva).symm (next (rva,kind) isp')
    obtain ⟨n,sub,wsub,isn⟩ := Straight.minusSize j cursor low
    have len : ((sorted.val.drop cursor.val).take (j.val-cursor.val)).length = n.val := by
      rw [List.length_take,List.length_drop,isn]; omega
    rw [clear,List.map_nil,List.nil_append] at are
    have count : es.val.length = n.val := by
      have := congrArg List.length are
      rw [List.length_map,List.length_map,len] at this; exact this
    have nsmall : n.val ≤ sorted.val.length := by omega
    obtain ⟨two,rem,istwo⟩ := Straight.result (Std.Usize.rem_spec n (y := 2#usize) (by decide))
    replace istwo : two.val = n.val%2 := istwo
    have padded : ∃ (es' : alloc.vec.Vec Std.U16) (n' : Std.Usize),
        (if two = 1#usize then do
            let count2 ← n + 1#usize
            let i3 ← bald_pe_write_plan.IMAGE_REL_BASED_ABSOLUTE <<< 12#i32
            let entries3 ← alloc.vec.Vec.push es i3
            ok (entries3,count2)
          else ok (es,n)) = ok (es',n') ∧
        (if two = 1#usize then do
            let count2 ← lift (Std.Usize.wrapping_add n 1#usize)
            let i3 ← lift (Std.U16.wrapping_shl bald_pe_write_plan.IMAGE_REL_BASED_ABSOLUTE (IScalar.hcast .U32 12#i32))
            let entries3 ← alloc.vec.Vec.push es i3
            ok (entries3,count2)
          else ok (es,n)) = ok (es',n') ∧ es'.val.length = n'.val ∧ n'.val ≤ n.val+1 ∧
        es'.val.map (·.val) = es.val.map (·.val) ++ (if n.val%2 = 0 then [] else [0]) := by
      by_cases odd : two = 1#usize
      · obtain ⟨m,add,wadd,ism⟩ := Straight.plusSize n 1#usize (by change n.val+1 ≤ _; omega)
        replace ism : m.val = n.val+1 := ism
        obtain ⟨es',push,ispush⟩ := Straight.result (alloc.vec.Vec.push_spec es
          (⟨(bald_pe_write_plan.IMAGE_REL_BASED_ABSOLUTE).bv <<< (12#i32).toNat⟩ : Std.U16) (by omega))
        refine ⟨es',m,?_,?_,?_,by omega,?_⟩
        · simp only [odd,ite_true,add,bind_ok,Straight.shl bald_pe_write_plan.IMAGE_REL_BASED_ABSOLUTE 12#i32 (by decide),push]
        · simp only [odd,ite_true,wadd,lift,bind_ok,
            Straight.shlU16 bald_pe_write_plan.IMAGE_REL_BASED_ABSOLUTE 12#i32 (by decide),push]
        · rw [ispush]; simp; omega
        · have : n.val%2 = 1 := by rw [← istwo,odd]; rfl
          rw [ispush,List.map_append,ite_eq_right (by omega)]
          congr 1
          simp only [List.map_cons,List.map_nil,bald_pe_write_plan.IMAGE_REL_BASED_ABSOLUTE]
          rfl
      · have : n.val%2 = 0 := by
          have : two.val ≠ 1 := fun h => odd (UScalar.eq_of_val_eq h)
          omega
        exact ⟨es,n,by simp only [odd,ite_false],by simp only [odd,ite_false],count,by omega,by simp [this]⟩
    obtain ⟨es',n',pad,wpad,count',most,are'⟩ := padded
    have mul := Std.Usize.checked_mul_bv_spec n' 2#usize
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,sub,wsub,rem]
    simp only [lift,bind_ok] at pad wpad
    simp only [pad,wpad,bind_ok,uncurry_apply_pair]
    cases hw : Std.Usize.checked_mul n' 2#usize with
    | none =>
      rw [hw] at mul
      replace mul : Std.Usize.max < n'.val*2 := mul
      omega
    | some w =>
      rw [hw] at mul
      have isw : w.val = n'.val*2 := mul.2.1
      have add := Std.Usize.checked_add_bv_spec w 8#usize
      cases hz : Std.Usize.checked_add w 8#usize with
      | none =>
        rw [hz] at add
        replace add : Std.Usize.max < w.val+8 := add
        omega
      | some z =>
        rw [hz] at add
        have isz : z.val = w.val+8 := add.2.1
        obtain ⟨pr,topage,pok,perr⟩ := Straight.result
          (core.convert.num.TryFromU32U64.try_from.step_spec (rva &&& ~~~4095#u64))
        simp only [hz,topage,bind_ok]
        rcases Nat.lt_or_ge Std.U32.max (rva &&& ~~~4095#u64).val with big | small
        · rw [perr big]
          simp only [WP.spec_ok]
          rw [page_bits] at big
          refine .inl ⟨_,List.mem_of_getElem? isp',.inl ?_⟩
          have := Std.U32.max_eq
          change 2^32 ≤ rva.val; omega
        · obtain ⟨page,isok,ispage⟩ := pok small
          subst isok
          obtain ⟨sr,tosize,sok,serr⟩ := Straight.result
            (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec z)
          simp only [tosize,bind_ok]
          rcases Nat.lt_or_ge Std.U32.max z.val with big | small
          · rw [serr big]
            simp only [WP.spec_ok]
            have := Std.U32.max_eq
            exact .inr (by omega)
          · obtain ⟨size,isok,issize⟩ := sok small
            subst isok
            simp only [WP.spec_ok]
            refine ⟨past,high,_,rfl,by rw [ispage]; exact on,?_,by omega,by rw [ispage]; exact next⟩
            rw [are',are,len]

/-- The words of a block are appended to the section. -/
theorem words_run (es : Slice Std.U16) (out : alloc.vec.Vec Std.U8)
    (room : out.val.length+2*es.val.length ≤ Std.Usize.max) :
    base_blocks_loop0_loop0 ⟨es,0⟩ out ⦃ r =>
      raw r.val = raw out.val ++ (es.val.map (·.val)).flatMap (PeLink.Tables.leBytes 2) ⦄ := by
  unfold base_blocks_loop0_loop0
  refine loop.spec_decr_nat (measure := fun x => es.val.length-x.1.i)
    (inv := fun x => x.1.slice = es ∧ x.1.i ≤ es.val.length ∧ x.2.val.length = out.val.length+2*x.1.i ∧
      raw x.2.val = raw out.val ++ ((es.val.take x.1.i).map (·.val)).flatMap (PeLink.Tables.leBytes 2))
    _ _ _ ?_ (by simp)
  rintro ⟨⟨s,i⟩,o⟩ ⟨same,high,len,are⟩
  simp only at same high len are
  subst same
  unfold base_blocks_loop0_loop0.body
  by_cases more : i < s.val.length
  · have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]
      rfl
    have two : (core.num.U16.to_le_bytes s.val[i]).to_slice.val.length = 2 := by simp [Array.to_slice]
    obtain ⟨o',ext,iso⟩ := PeBytes.extend o (core.num.U16.to_le_bytes s.val[i]).to_slice (by omega)
    simp only [next,bind_ok,lift,uncurry_apply_pair,ext,WP.spec_ok]
    refine ⟨⟨by trivial,by omega,by rw [iso,List.length_append,two]; omega,?_⟩,by omega⟩
    rw [iso,PeBytes.raw_append,are,List.take_add_one,List.getElem?_eq_getElem more,List.append_assoc]
    simp only [Option.toList_some,List.map_append,List.flatMap_append,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    congr 2
    rw [PeBytes.whole]; exact PeBytes.raw16 s.val[i]
  · have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]
    simp only [next,bind_ok,uncurry_apply_pair,WP.spec_ok]
    rw [are,List.take_of_length_le (by omega)]

/-- The section is what the reference writes for the same fields. -/
theorem base_blocks_refines (sorted : Slice Site) (room : 16*sorted.val.length ≤ Std.Usize.max) :
    base_blocks sorted ⦃ r => match r with
      | .Ok out => raw out.val = (PeLink.Tables.pages (sorted.val.map field)).flatMap PeLink.Tables.blockBytes ∧
          ∀ s ∈ sorted.val, s.1.val < 2^32 ∧ s.2.val < 16
      | .Err _ => Bad sorted.val ⦄ := by
  unfold base_blocks base_blocks_loop0
  refine loop.spec_decr_nat (measure := fun x => sorted.val.length-x.1.val)
    (inv := fun x => x.1.val ≤ sorted.val.length ∧ x.2.1.val.length ≤ 12*x.1.val ∧
      (∀ s ∈ sorted.val.take x.1.val, s.1.val < 2^32 ∧ s.2.val < 16) ∧
      raw x.2.1.val ++ (PeLink.Tables.pages ((sorted.val.drop x.1.val).map field)).flatMap PeLink.Tables.blockBytes =
        (PeLink.Tables.pages (sorted.val.map field)).flatMap PeLink.Tables.blockBytes)
    _ _ _ ?_ (by simp [alloc.vec.Vec.new])
  rintro ⟨i,out,es⟩ ⟨high,len,good,are⟩
  simp only at high len good are
  unfold base_blocks_loop0.body
  by_cases more : i.val < sorted.val.length
  · have more' : i < Slice.len sorted := by simpa using more
    obtain ⟨⟨r,j,es'⟩,run_,post⟩ := Straight.result (block_run sorted i (alloc.vec.Vec.new Std.U16) rfl room more)
    have clear : alloc.vec.Vec.clear es = ok (alloc.vec.Vec.new Std.U16) := rfl
    simp only [more',ite_true,clear,bind_ok,run_,uncurry_apply_pair]
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
      exact post
    | Ok ps =>
      obtain ⟨page,size⟩ := ps
      obtain ⟨past,top,run,isrun,on,words,issize,next⟩ := post
      simp only at past top isrun words issize next
      have runlen : run.length = j.val-i.val := by
        rw [isrun,List.length_take,List.length_drop]; omega
      have eslen : es'.val.length = run.length+run.length%2 := by
        have := congrArg List.length words
        rw [List.length_map,List.length_append,List.length_map] at this
        rw [this]; split <;> simp <;> omega
      have four (v : Std.U32) : (core.num.U32.to_le_bytes v).to_slice.val.length = 4 := by simp [Array.to_slice]
      obtain ⟨o1,ext1,is1⟩ := PeBytes.extend out (core.num.U32.to_le_bytes page).to_slice (by rw [four]; omega)
      have l1 : o1.val.length = out.val.length+4 := by rw [is1,List.length_append,four]
      obtain ⟨o2,ext2,is2⟩ := PeBytes.extend o1 (core.num.U32.to_le_bytes size).to_slice (by rw [four]; omega)
      have l2 : o2.val.length = out.val.length+8 := by rw [is2,List.length_append,four]; omega
      obtain ⟨o3,ext3,is3⟩ := Straight.result (words_run es'.deref o2 (by
        rw [PeBytes.viewed]; omega))
      replace is3 : raw o3.val = raw o2.val ++ (es'.val.map (·.val)).flatMap (PeLink.Tables.leBytes 2) := by
        rw [is3,PeBytes.viewed]
      have l3 : o3.val.length = out.val.length+8+2*es'.val.length := by
        have := congrArg List.length is3
        rw [PeBytes.raw_length,List.length_append,PeBytes.raw_length] at this
        rw [this,l2]; congr 1
        generalize es'.val = l
        induction l with
        | nil => rfl
        | cons a t ih => simp only [List.map_cons,List.flatMap_cons,List.length_append,PeLink.Tables.leBytes_length,List.length_cons,ih]; omega
      have iter : alloc.vec.IntoIteratorSharedVec.into_iter es' = ok ⟨es'.deref,0⟩ := rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,uncurry_apply_pair,ext1,ext2,iter,ext3,WP.spec_ok]
      have cut : sorted.val.drop i.val = run ++ sorted.val.drop j.val := by
        conv_lhs => rw [← List.take_append_drop (j.val-i.val) (sorted.val.drop i.val),List.drop_drop]
        rw [← isrun]; congr 2; omega
      have some_ : run ≠ [] := by intro h; rw [h] at runlen; simp at runlen; omega
      obtain ⟨s0,hs0⟩ := List.exists_mem_of_ne_nil run some_
      have whole : page.val = page.val/4096*4096 := by have := (on s0 hs0).1; omega
      have blocks : PeLink.Tables.pages ((sorted.val.drop i.val).map field) =
          (page.val/4096,run.map field) :: PeLink.Tables.pages ((sorted.val.drop j.val).map field) := by
        rw [cut,List.map_append]
        refine pages_run _ _ _ (by simpa using some_) ?_ ?_
        · intro f hf
          obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
          have := (on s hs).1
          simp only [field]; omega
        · intro f hf
          rw [List.head?_map,List.head?_drop] at hf
          obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hf
          have := next s hs
          simp only [field]; omega
      refine ⟨⟨top,by omega,?_,?_⟩,by omega⟩
      · intro s hs
        have : sorted.val.take j.val = sorted.val.take i.val ++ run := by
          rw [isrun,← List.take_add]; congr 1; omega
        rw [this] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact good s hs
        · have h := on s hs
          have := page.hmax
          have : page.val < 2^32 := page.bv.isLt
          exact ⟨by omega,h.2⟩
      · rw [← are,blocks,List.flatMap_cons,← List.append_assoc]
        congr 1
        rw [is3,is2,is1,PeBytes.raw_append,PeBytes.raw_append,List.append_assoc,List.append_assoc]
        congr 1
        have b1 : raw (core.num.U32.to_le_bytes page).to_slice.val = PeLink.Tables.leBytes 4 page.val := by
          rw [PeBytes.whole]; exact PeBytes.raw32 page
        have b2 : raw (core.num.U32.to_le_bytes size).to_slice.val = PeLink.Tables.leBytes 4 size.val := by
          rw [PeBytes.whole]; exact PeBytes.raw32 size
        have wordsize : (run.map (word ∘ field) ++ (if run.length%2 = 0 then [] else [0])).length = es'.val.length := by
          rw [← words,List.length_map]
        simp only [PeLink.Tables.blockBytes,List.length_map]
        rw [b1,b2,words,issize,← whole,List.map_map,List.append_assoc]
        have : (fun f : Nat × Nat => f.2*4096+f.1%4096) = word := rfl
        rw [this,wordsize]
  · have more' : ¬ i < Slice.len sorted := by simpa using more
    have done : i.val = sorted.val.length := by omega
    simp only [more',ite_false,WP.spec_ok]
    rw [done] at good are
    rw [List.take_length] at good
    refine ⟨?_,good⟩
    simpa [PeLink.Tables.pages] using are

/-- A loader that reads the section finds the sites Bald was given. Type 0
only pads a block, and type 4 would take the next entry as its operand. -/
theorem loader_finds_sites (sorted : Slice Site) (out : alloc.vec.Vec Std.U8) (m : PeLink.Tables.Memory) (a : Nat)
    (room : 16*sorted.val.length ≤ Std.Usize.max) (ran : base_blocks sorted = ok (.Ok out))
    (kinds : ∀ s ∈ sorted.val, s.2.val ≠ 0 ∧ s.2.val ≠ 4) (small : out.val.length < 2^32)
    (h : m.Holds a (raw out.val)) :
    m.relocations a out.val.length = .ok (sorted.val.map field) := by
  have spec := base_blocks_refines sorted room
  rw [ran,WP.spec_ok] at spec
  obtain ⟨are,good⟩ := spec
  rw [← PeBytes.raw_length,are]
  rw [are] at h
  refine PeLink.Tables.relocations_held ?_ (by rw [← are,PeBytes.raw_length]; exact small) h
  intro f hf
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  have := good s hs
  have := kinds s hs
  simp only [field]; omega

#print axioms base_blocks_refines
#print axioms loader_finds_sites
end BaseBlocks
