import MachoChainedPages

/-! All chains of a segment: `chain_segment` returns the page starts of the
reference's `pageStarts` and stores its words. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (Write apart le le_length put putAll putAll_holds)
open MachoLink.Tables.Chain (Slot Format chain link paged pageStarts firstStart noStart)
open MachoStore (whole)
namespace bald_macho_chained.MachoChainedSegment
open MachoOctets (step)
open MachoChainedWords (slot)
open MachoChainedSteps (stride)
open MachoChainedPages
set_option linter.unusedSimpArgs false

local notation "Fixup" => bald_macho_chain_encoding.Fixup
local notation "Record" => bald_macho_chain_encoding.ImportRecordId
local notation "Span" => bald_macho_chain_encoding.SegmentSpan

/-- Pages without a fixup have no start. -/
theorem skip (fmt : Format) (size n : Nat) {slots : List (Nat × Slot)} : ∀ {d start : Nat},
    (∀ x ∈ slots.head?, start + d*size ≤ x.1) → {starts : List Nat} → {words : List Write} →
    pageStarts fmt size (start+d*size) (paged size n (start+d*size) slots) = .ok (starts,words) →
    pageStarts fmt size start (paged size (d+n) start slots) = .ok (List.replicate d noStart ++ starts,words)
  | 0, start, _, _, _, h => by simpa using h
  | d+1, start, far, starts, words, h => by
    have go : start + (d+1)*size = start+size + d*size := by rw [Nat.succ_mul]; omega
    rw [go] at far h
    have rest := skip fmt size n far h
    have none_ : slots.takeWhile (fun x => decide (x.1 < start+size)) = [] := by
      cases slots with
      | nil => rfl
      | cons x l => have := far x rfl; rw [List.takeWhile_cons_of_neg (by simp; omega)]
    have all : slots.dropWhile (fun x => decide (x.1 < start+size)) = slots := by
      cases slots with
      | nil => rfl
      | cons x l => have := far x rfl; rw [List.dropWhile_cons_of_neg (by simp; omega)]
    rw [show d+1+n = (d+n)+1 by omega,paged]
    simp only [none_,all,pageStarts,firstStart,chain,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
    exact ⟨_,rfl,_,rfl,_,rest,by simp [List.replicate_succ]⟩

/-- The first page's chain and the later ones. -/
theorem split_page {limit : Nat} {here rest : List (Nat × Slot)} (inside : ∀ x ∈ here, x.1 < limit)
    (after : ∀ x ∈ rest.head?, limit ≤ x.1) :
    (here++rest).takeWhile (fun x => decide (x.1 < limit)) = here ∧
      (here++rest).dropWhile (fun x => decide (x.1 < limit)) = rest := by
  have a : ∀ x ∈ here, decide (x.1 < limit) = true := fun x hx => by simp [inside x hx]
  rw [List.takeWhile_append_of_pos a,List.dropWhile_append_of_pos a]
  cases rest with
  | nil => simp
  | cons x l =>
    have := after x rfl
    rw [List.takeWhile_cons_of_neg (by simp; omega),List.dropWhile_cons_of_neg (by simp; omega)]
    simp

theorem putAll_append (b : ByteArray) (r s : List Write) : putAll b (r++s) = putAll (putAll b r) s := by
  simp [putAll,List.foldl_append]

/-- One turn: the page `n` of the fixup at `k`, `first` bytes into it. -/
private theorem round {absolute arm : Bool} {span : Span} {fixups : Slice Fixup} {records : Slice (Option Record)}
    {size base : Std.U64} {image : Slice Std.U8} {starts : alloc.vec.Vec Std.U16} {k : Std.Usize} {r}
    (less : k.val < fixups.val.length) (two : 2 ≤ size.val)
    (begins : span.offset.val ≤ (fixups.val[k.val]).offset.val)
    (run : pages.chain_segment_loop.body absolute span fixups records size arm base image starts k = ok r) :
    let within := (fixups.val[k.val]).offset.val - span.offset.val
    (∃ e i, r = .done (.Err e,i)) ∨ ∃ (first : Std.U16) (left : Std.U64) (starts' : alloc.vec.Vec Std.U16)
        (k' : Std.Usize) (image' : Slice Std.U8),
      first.val = within % size.val ∧ first.val < 0x8000 ∧ left.val = size.val - first.val ∧ within / size.val < 65535 ∧
      starts'.val = starts.val.resize (within / size.val) 65535#u16 ++ [first] ∧
      pages.chain_page absolute image span fixups records k left arm base = ok (.Ok k',image') ∧
      r = .cont (image',starts',k') := by
  intro within
  have some_ : 0 < size.val := by omega
  have len : (Slice.len fixups).val = fixups.val.length := by simp
  have go : k < Slice.len fixups := by change k.val < (Slice.len fixups).val; omega
  obtain ⟨f,at_,rfl⟩ := Straight.result (Slice.index_usize_spec fixups k less)
  obtain ⟨d,sub,wsub,hd⟩ := Straight.minus64 _ span.offset begins
  obtain ⟨p,div,hp⟩ := UScalar.div_spec d (y := size) (by omega)
  obtain ⟨q,rem,hq⟩ := Straight.result (UScalar.rem_spec d (y := size) (by omega))
  have most : (UScalar.cast .U64 bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI).val = 0x8000 := by
    simp [bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI]
  have less' : q.val < size.val := by rw [hq]; exact Nat.mod_lt _ some_
  obtain ⟨l,sub',wsub',hl⟩ := Straight.minus64 size q (by omega)
  unfold pages.chain_segment_loop.body at run
  simp only [go,ite_true,at_,sub,wsub,div,rem,sub',wsub',lift,bind_ok] at run
  split at run
  · rename_i many
    obtain ⟨_,more,wmore,_⟩ := Straight.plus64 p 1#u64 (by
      have := Nat.div_le_div_left (a := d.val) two (by decide)
      have : d.val ≤ Std.U64.max := by scalar_tac
      change p.val + 1 ≤ _
      scalar_tac)
    exact .inl ⟨_,_,by simpa [more,wmore] using run.symm⟩
  rename_i few
  have few : ¬ 65535 ≤ p.val := few
  split at run
  · exact .inl ⟨_,_,by simpa using run.symm⟩
  rename_i low
  have low : ¬ (UScalar.cast .U64 bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI).val ≤ q.val := low
  rw [most] at low
  have cast_ : (UScalar.cast .Usize p).val = p.val := MachoChainedSteps.narrow p (by scalar_tac)
  have none_ : bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE = 65535#u16 := by
    simp [bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE]
  have first : (UScalar.cast .U16 q).val = q.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change q.val < 2 ^ 16; omega)
  obtain ⟨a,h1,run⟩ := step run
  obtain ⟨a',h1',ha⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU16 starts (UScalar.cast .Usize p)
    bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE rfl)
  rw [h1] at h1'
  obtain rfl : a = a' := by simpa using h1'
  obtain ⟨b,h2,run⟩ := step run
  have hb : b.val = a.val ++ [UScalar.cast .U16 q] := by
    unfold alloc.vec.Vec.push at h2
    simp only at h2
    split at h2
    · obtain rfl := by simpa using h2
      simp
    · simp at h2
  obtain ⟨⟨c,image'⟩,h3,run⟩ := step run
  cases c with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
    exact .inl ⟨_,_,run.symm⟩
  | Ok k' =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry_apply_pair,bind_ok] at run
    refine .inr ⟨UScalar.cast .U16 q,l,b,k',image',?_,by omega,by omega,by rw [hp,hd] at few; exact Nat.lt_of_not_le few,?_,h3,by simpa using run.symm⟩
    · rw [first,hq,hd]
    · rw [hb,ha,cast_,hp,hd,none_]

private theorem walk {absolute arm : Bool} {span : Span} {fixups : Slice Fixup} {records : Slice (Option Record)}
    {size base : Std.U64} {fmt : Format} (ready : Ready arm span fixups.val records.val) (is : fmt.arm64e = arm)
    (by_ : fmt.stride = stride arm) (two : 2 ≤ size.val) (small : size.val < 2 ^ 63) :
    ∀ (m : Nat) (k : Std.Usize) (starts out : alloc.vec.Vec Std.U16) (image image' : Slice Std.U8),
      fixups.val.length - k.val = m →
      (∀ h : k.val < fixups.val.length, span.file_offset.val + starts.val.length*size.val ≤ place span fixups.val[k.val]) →
      pages.chain_segment_loop absolute image span fixups records size arm base starts k = ok (.Ok out,image') →
      ∃ tail words, out.val = starts.val ++ tail ∧
        pageStarts fmt size.val (span.file_offset.val + starts.val.length*size.val)
          (paged size.val tail.length (span.file_offset.val + starts.val.length*size.val)
            (pointers absolute arm base span (fixups.val.drop k.val) (records.val.drop k.val))) =
          .ok (tail.map UScalar.val,words) ∧
        apart image.val.length words ∧
        (∀ w ∈ words, span.file_offset.val + starts.val.length*size.val ≤ w.position) ∧
        whole image' = putAll (whole image) words ∧
        -- The last page has a fixup.
        (tail ≠ [] → out.val.length ≤ 65535 ∧ ∃ f ∈ fixups.val, (out.val.length-1)*size.val ≤ f.offset.val-span.offset.val) := by
  have some_ : 0 < size.val := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k starts out image image' e after run
  rw [pages.chain_segment_loop,loop.eq_def] at run
  obtain ⟨r,turn,run⟩ := step run
  by_cases less : k.val < fixups.val.length
  swap
  · have len : (Slice.len fixups).val = fixups.val.length := by simp
    have go : ¬ k < Slice.len fixups := by change ¬ k.val < (Slice.len fixups).val; omega
    change pages.chain_segment_loop.body absolute span fixups records size arm base image starts k = _ at turn
    unfold pages.chain_segment_loop.body at turn
    simp only [go,ite_false,ok.injEq] at turn
    subst turn
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨[],[],by simp,?_,rfl,by simp,rfl,by simp⟩
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  have low := ready.inside _ (List.getElem_mem less)
  rcases round less two low turn with ⟨err,i,rfl⟩ | ⟨first,left,starts',k',image₁,h1,h2,h3,most,h4,h5,rfl⟩
  · simp at run
  have after := after less
  simp only [place] at after
  generalize hw : (fixups.val[k.val]).offset.val - span.offset.val = within at *
  have parts := Nat.div_add_mod within size.val
  have fits : starts.val.length ≤ within / size.val := (Nat.le_div_iff_mul_le some_).mpr (by omega)
  have rem := Nat.mod_lt within some_
  obtain ⟨d,hd⟩ : ∃ d, within / size.val = starts.val.length + d := ⟨_,(Nat.add_sub_cancel' fits).symm⟩
  have long : starts'.val.length = starts.val.length + d + 1 := by rw [h4,hd]; simp
  have grown : starts'.val = starts.val ++ (List.replicate d 65535#u16 ++ [first]) := by
    rw [h4,hd]; simp [List.resize]
  rw [hd,Nat.mul_comm,Nat.add_mul] at parts
  obtain ⟨f,at_,rfl⟩ := Straight.result (Slice.index_usize_spec fixups k less)
  unfold pages.chain_page at h5
  replace h5 := (Straight.pass at_ _).symm.trans h5
  obtain ⟨s,here,words,split_,lt,lim,head,linked,ap,at₁,stored⟩ :=
    page ready is by_ (by omega) low _ k k' image image₁ less rfl (Nat.le_refl _) (by omega) h5
  have limit : within + span.file_offset.val + left.val =
      span.file_offset.val + starts.val.length*size.val + d*size.val + size.val := by omega
  rw [hw,limit] at lim head linked at₁
  have begin_ : place span fixups.val[k.val] = span.file_offset.val + starts.val.length*size.val + d*size.val + first.val := by
    simp only [place]; omega
  have next : span.file_offset.val + starts'.val.length*size.val =
      span.file_offset.val + starts.val.length*size.val + d*size.val + size.val := by
    rw [long,Nat.add_mul,Nat.add_mul]; omega
  obtain ⟨tail,words',hout,later,ap',at₂,stored',last⟩ := ih _ (by omega) k' starts' out image₁ image' rfl (by
    intro h
    rw [next]
    exact head _ (by simp only [List.drop_eq_getElem_cons h,pointers]; rfl)) run
  rw [next] at later at₂
  have same : image₁.val.length = image.val.length := by
    have := (MachoLink.Tables.putAll_other (b := whole image) (by simpa using ap)).1
    rw [← stored] at this
    simpa using this
  simp only at split_
  refine ⟨List.replicate d 65535#u16 ++ first :: tail,words ++ words',by rw [hout,grown]; simp,?_,?_,?_,?_,fun _ => ?_⟩
  · have shown : (List.replicate d 65535#u16 ++ first :: tail).map UScalar.val =
        List.replicate d noStart ++ first.val :: tail.map UScalar.val := by simp [noStart]
    have size_ : (List.replicate d 65535#u16 ++ first :: tail).length = d + (tail.length+1) := by simp
    rw [shown,size_,split_]
    refine skip fmt size.val _ (by simp only [List.cons_append,List.head?_cons,Option.mem_def,Option.some.injEq]; rintro _ rfl; simp only; omega) ?_
    obtain ⟨a,b⟩ := split_page lim head
    rw [paged]
    simp only [a,b,pageStarts,firstStart,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,
      Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨_,⟨(),⟨by omega,by omega⟩,rfl⟩,_,linked,_,later,?_⟩
    simp only [begin_,Nat.add_sub_cancel_left]
  · exact apart_append ap (by rw [← same]; exact ap') fun x hx y hy => Nat.le_trans (at₁ x hx).2 (at₂ y hy)
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · have := (at₁ w hw).1; omega
    · have := at₂ w hw; omega
  · rw [stored',stored,putAll_append]
  · by_cases none_ : tail = []
    · have size' : out.val.length = starts.val.length + d + 1 := by rw [hout,none_,List.append_nil,long]
      refine ⟨by omega,_,List.getElem_mem less,?_⟩
      rw [size',hw,Nat.add_sub_cancel,Nat.add_mul]; omega
    · exact last none_

/-- `chain_segment` returns the page starts that the reference gives for the
same pointers, and changes the image by exactly the reference's words. -/
theorem segment {absolute arm : Bool} {span : Span} {fixups : Slice Fixup} {records : Slice (Option Record)}
    {size base : Std.U64} {fmt : Format} {image image' : Slice Std.U8} {starts : alloc.vec.Vec Std.U16}
    (ready : Ready arm span fixups.val records.val) (is : fmt.arm64e = arm) (by_ : fmt.stride = stride arm)
    (two : 2 ≤ size.val) (small : size.val < 2 ^ 63)
    (run : pages.chain_segment absolute image span fixups records size arm base = ok (.Ok starts,image')) :
    ∃ words, pageStarts fmt size.val span.file_offset.val (paged size.val starts.val.length span.file_offset.val
        (pointers absolute arm base span fixups.val records.val)) = .ok (starts.val.map UScalar.val,words) ∧
      apart image.val.length words ∧ whole image' = putAll (whole image) words := by
  obtain ⟨tail,words,hout,h,ap,_,stored,_⟩ := walk ready is by_ two small _ 0#usize (alloc.vec.Vec.new Std.U16) starts image image'
    rfl (by intro _; simp [place]) run
  obtain rfl : starts.val = tail := by simpa using hout
  exact ⟨words,by simpa using h,ap,stored⟩

/-- The last page has a fixup, and there are not too many. -/
theorem segment_ends {absolute arm : Bool} {span : Span} {fixups : Slice Fixup} {records : Slice (Option Record)}
    {size base : Std.U64} {image image' : Slice Std.U8} {starts : alloc.vec.Vec Std.U16}
    (ready : Ready arm span fixups.val records.val) (two : 2 ≤ size.val) (small : size.val < 2 ^ 63)
    (run : pages.chain_segment absolute image span fixups records size arm base = ok (.Ok starts,image')) :
    starts.val ≠ [] → starts.val.length ≤ 65535 ∧ ∃ f ∈ fixups.val, (starts.val.length-1)*size.val ≤ f.offset.val-span.offset.val := by
  obtain ⟨tail,_,hout,_,_,_,_,last⟩ := walk (fmt := ⟨0,arm,stride arm,0⟩) ready rfl rfl two small _ 0#usize (alloc.vec.Vec.new Std.U16) starts image image'
    rfl (by intro _; simp [place]) run
  obtain rfl : starts.val = tail := by simpa using hout
  exact last

#print axioms segment
#print axioms segment_ends

end bald_macho_chained.MachoChainedSegment
