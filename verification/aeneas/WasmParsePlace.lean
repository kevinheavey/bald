import WasmParseRecord
import LebRead

/-! Where Bald finds the item that a relocation belongs to, and what it asks of the bytes there. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open WasmLink (Fixup)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Part := bald_wasm_object.object.Chunk
abbrev Home := bald_wasm_input_relocs.input_relocs.Home

/-- Where a chunk of Bald's lies, and its bytes. -/
def placed (c : Part) : WasmLink.Parse.Chunk := ⟨c.start.val,bytes c.bytes.val⟩

def places (chunks : Slice Part) : List WasmLink.Parse.Chunk := chunks.val.map placed

theorem places_at (chunks : Slice Part) (i : Nat) : (places chunks)[i]? = (chunks.val[i]?).map placed := by simp [places]

/-- The chunks of a section lie one after another in its contents. -/
structure Laid (chunks : Slice Part) : Prop where
  apart : WasmLink.Parse.Apart ((places chunks).map (·.item))
  inside : ∀ c ∈ chunks.val, c.start.val + c.bytes.val.length ≤ Std.Usize.max

/-- A chunk holds the bytes from `offset` to `fin` of its section. -/
def Around (c : Part) (offset fin : Nat) : Prop := c.start.val ≤ offset ∧ fin ≤ c.start.val + c.bytes.val.length

/-- A home is that of chunk `i`. -/
structure Homes (chunks : Slice Part) (h : Home) (i : Nat) (c : Part) : Prop where
  index : h.index.val = i
  chunk : chunks.val[i]? = some c
  start : h.start.val = c.start.val
  fin : h.end.val = c.start.val + c.bytes.val.length

theorem Homes.holds {chunks h i c} (is : Homes chunks h i c) (offset fin : Std.Usize) :
    ∃ b, bald_wasm_input_relocs.input_relocs.Home.holds h offset fin = ok b ∧ (b = true ↔ Around c offset.val fin.val) := by
  unfold bald_wasm_input_relocs.input_relocs.Home.holds Around
  rw [← is.fin,← is.start]
  by_cases low : h.start.val ≤ offset.val
  · refine ⟨_,ite_eq_left (show h.start ≤ offset from low),?_⟩
    simp only [low,true_and,decide_eq_true_eq]; exact Iff.rfl
  · exact ⟨false,ite_eq_right (show ¬ h.start ≤ offset from low),by simp [low]⟩

theorem homes_of {chunks : Slice Part} (laid : Laid chunks) {i : Std.Usize} (lt : i.val < chunks.val.length) :
    ∃ h, bald_wasm_input_relocs.input_relocs.Home.of chunks i = ok h ∧ Homes chunks h i.val chunks.val[i.val] := by
  have get : Slice.index_usize chunks i = ok chunks.val[i.val] := by
    simp only [Slice.index_usize]
    rw [show chunks[i]? = some chunks.val[i.val] from List.getElem?_eq_getElem lt]
  have fits := laid.inside _ (List.getElem_mem lt)
  have at_ := index_val chunks.val[i.val].start
  obtain ⟨e,add,wadd,ev⟩ := Straight.plusSize (UScalar.cast .Usize chunks.val[i.val].start) (Slice.len chunks.val[i.val].bytes)
    (by rw [at_]; simpa using fits)
  refine ⟨⟨i,UScalar.cast .Usize chunks.val[i.val].start,e⟩,?_,rfl,List.getElem?_eq_getElem lt,at_,?_⟩
  · unfold bald_wasm_input_relocs.input_relocs.Home.of
    refine (Straight.pass get _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_))
    first
      | exact (Straight.pass add _).trans rfl
      | exact (Straight.pass (congrArg ok wadd) _).trans rfl
  · change e.val = _
    rw [ev,at_]; simp

/-- What the search for a chunk gives. -/
def Found (chunks : Slice Part) (offset fin : Nat) (run : Result (Option Home)) : Prop :=
  (∃ h i c, run = ok (some h) ∧ Homes chunks h i c ∧ Around c offset fin) ∨ (run = ok none ∧ ∀ c ∈ chunks.val, ¬ Around c offset fin)

theorem Found.as {chunks offset fin run run'} (h : Found chunks offset fin run) (e : run' = run) : Found chunks offset fin run' := e ▸ h

theorem Laid.order {chunks : Slice Part} (laid : Laid chunks) {i j : Nat} (lt : i < j) (hj : j < chunks.val.length) :
    (chunks.val[i]'(by omega)).start.val + (chunks.val[i]'(by omega)).bytes.val.length ≤ chunks.val[j].start.val := by
  have := List.pairwise_iff_getElem.1 laid.apart i j (by simp [places]; omega) (by simp [places]; omega) lt
  simpa [places,WasmLink.Parse.Chunk.item,placed] using this

theorem search_found {chunks : Slice Part} (laid : Laid chunks) {offset fin : Std.Usize} (lt : offset.val < fin.val) :
    Found chunks offset.val fin.val (bald_wasm_input_relocs.input_relocs.Home.search chunks offset fin) := by
  obtain ⟨cut,is⟩ : ∃ cut, cut = chunks.val.findIdx fun c => decide (offset.val < c.start.val) := ⟨_,rfl⟩
  have within : cut ≤ chunks.val.length := is ▸ List.findIdx_le_length
  have before (i : Nat) (h : i < chunks.val.length) : i < cut ↔ chunks.val[i].start.val ≤ offset.val := by
    constructor
    · intro lt
      have := List.not_of_lt_findIdx (is ▸ lt)
      simpa using this
    · intro le
      by_contra ge
      have small : cut < chunks.val.length := by omega
      have here : offset.val < chunks.val[cut].start.val := by
        have := List.findIdx_getElem (w := is ▸ small)
        simpa [is] using this
      rcases Nat.lt_or_ge cut i with lt | ge'
      · have := laid.order lt h; omega
      · have : i = cut := by omega
        subst this; omega
  obtain ⟨after,find,av⟩ := Straight.result (core.slice.Slice.partition_point.spec
    bald_wasm_input_relocs.input_relocs.Home.search.closure.Insts.CoreOpsFunctionFnMutTupleShared4ChunkBool chunks offset cut within (fun i h => by
      refine (Straight.pass (x := UScalar.cast .Usize chunks.val[i].start) rfl _).trans ?_
      refine congrArg (fun b => ok (b,offset)) (decide_eq_decide.mpr ?_)
      refine Iff.trans ?_ (before i h).symm
      change (UScalar.cast .Usize chunks.val[i].start).val ≤ _ ↔ _
      rw [index_val]))
  unfold bald_wasm_input_relocs.input_relocs.Home.search
  refine Found.as ?_ (Straight.pass find _)
  by_cases zero : after = 0#usize
  · refine .inr ⟨ite_eq_left zero,fun c mem near => ?_⟩
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
    have := (before i h).2 near.1
    rw [zero] at av
    change 0 = cut at av
    omega
  · have pos : 0 < after.val := by
      rcases Nat.eq_zero_or_pos after.val with z | p
      · exact absurd (UScalar.eq_of_val_eq z) zero
      · exact p
    obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize after 1#usize (by change 1 ≤ _; omega)
    have iv : i.val = cut - 1 := by rw [iv,av]; rfl
    have small : i.val < chunks.val.length := by omega
    obtain ⟨h,of,homes⟩ := homes_of laid small
    obtain ⟨b,holds,yes⟩ := homes.holds offset fin
    refine Found.as (run := ok (if b then some h else none)) ?_ (by
      refine (ite_eq_right zero).trans ?_
      first
        | exact (Straight.pass sub _).trans ((Straight.pass of _).trans ((Straight.pass holds _).trans rfl))
        | exact (Straight.pass (congrArg ok wsub) _).trans ((Straight.pass of _).trans ((Straight.pass holds _).trans rfl)))
    cases b with
    | true => exact .inl ⟨h,_,_,rfl,homes,yes.mp rfl⟩
    | false =>
      refine .inr ⟨rfl,fun c mem near => ?_⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
      have low := (before j hj).2 near.1
      have : j = i.val := by
        by_contra ne
        have := laid.order (show j < i.val by omega) small
        have := (before i.val small).1 (by omega)
        have := near.2
        omega
      subst this
      exact absurd (yes.mpr near) (by simp)

theorem find_found {chunks : Slice Part} (laid : Laid chunks) (last : Std.Usize) (code : Bool) {offset fin : Std.Usize} (lt : offset.val < fin.val) :
    Found chunks offset.val fin.val (bald_wasm_input_relocs.input_relocs.Home.find chunks last code offset fin) := by
  unfold bald_wasm_input_relocs.input_relocs.Home.find
  refine Found.as ?_ (Straight.pass rfl _)
  have search := search_found laid lt
  cases code with
  | false => exact search
  | true =>
    by_cases more : core.num.Usize.wrapping_add last 1#usize < Slice.len chunks
    · obtain ⟨h,of,homes⟩ := homes_of (i := core.num.Usize.wrapping_add last 1#usize) laid (by simpa using more)
      obtain ⟨b,holds,yes⟩ := homes.holds offset fin
      simp only [ite_true,more]
      refine Found.as ?_ ((Straight.pass of _).trans (Straight.pass holds _))
      cases b with
      | true => exact .inl ⟨h,_,_,rfl,homes,yes.mp rfl⟩
      | false => exact search
    · simp only [ite_true,more,ite_false]
      exact search

/-- The home that the loop keeps: of some chunk, or one that holds nothing. -/
def Kept (chunks : Slice Part) (h : Home) : Prop := (∃ i c, Homes chunks h i c) ∨ (0 < h.start.val ∧ h.end.val = 0)

theorem or_find_found {chunks : Slice Part} (laid : Laid chunks) {h : Home} (kept : Kept chunks h) (code : Bool) {offset fin : Std.Usize}
    (lt : offset.val < fin.val) :
    Found chunks offset.val fin.val (bald_wasm_input_relocs.input_relocs.Home.or_find h chunks code offset fin) := by
  unfold bald_wasm_input_relocs.input_relocs.Home.or_find
  have find := find_found laid h.index code lt
  rcases kept with ⟨i,c,homes⟩ | ⟨pos,zero⟩
  · obtain ⟨b,holds,yes⟩ := homes.holds offset fin
    refine Found.as ?_ (Straight.pass holds _)
    cases b with
    | true => exact .inl ⟨h,i,c,rfl,homes,yes.mp rfl⟩
    | false => exact find
  · have holds : bald_wasm_input_relocs.input_relocs.Home.holds h offset fin = ok false := by
      unfold bald_wasm_input_relocs.input_relocs.Home.holds
      have : ¬ fin ≤ h.end := by change ¬ fin.val ≤ h.end.val; omega
      split
      · simp [this]
      · rfl
    refine Found.as ?_ (Straight.pass holds _)
    exact find

/-! ## Padded numbers -/

theorem bytes_at (l : List Std.U8) (i : Nat) : (bytes l)[i]? = (l[i]?).map raw := by
  by_cases h : i < l.length
  · rw [getElem?_pos (bytes l) i (by simpa using h),List.getElem?_eq_getElem h]
    simp [bytes]
  · rw [getElem?_neg (bytes l) i (by simpa using h),List.getElem?_eq_none (by omega)]; rfl

/-- The bytes of a field have the longest spelling of a number: all but the last say that more follows. -/
theorem padded_list (l : List Std.U8) (offset w : Nat) (fits : offset + w ≤ l.length) (pos : 0 < w) :
    (((List.range (w-1)).all fun i => ((bytes l)[offset+i]?).any (128 ≤ ·.toNat)) && ((bytes l)[offset+(w-1)]?).any (·.toNat < 128)) =
      (((l.drop offset).take (w-1)).all (fun b => decide (128 ≤ b.val)) && decide ((l[offset+(w-1)]'(by omega)).val < 128)) := by
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,bytes_at]
    constructor
    · intro h b mem
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
      have small : i < w - 1 := by simp at lt; omega
      have := h i small
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa [byte_val] using this
    · intro h i small
      rw [List.getElem?_eq_getElem (by omega)]
      have := h l[offset+i] (List.mem_iff_getElem.mpr ⟨i,by simp; omega,by simp⟩)
      simpa [byte_val] using this
  · rw [bytes_at,List.getElem?_eq_getElem (by omega)]
    simp [byte_val]

theorem padded_ok {bs : Slice Std.U8} {offset width : Std.Usize} (fits : offset.val + width.val ≤ bs.val.length) (pos : 0 < width.val) :
    bald_wasm_input_relocs.input_relocs.padded bs offset width = ok (WasmLink.Parse.padded (bytes bs.val) offset.val width.val) := by
  have cap := bs.property
  obtain ⟨e,add,wadd,ev⟩ := Straight.plusSize offset width (by scalar_tac)
  obtain ⟨m,sub,wsub,mv⟩ := Straight.minusSize width 1#usize (by change 1 ≤ _; omega)
  have mv : m.val = width.val - 1 := mv
  obtain ⟨F,cut,Fv⟩ : ∃ F, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bs { start := offset, «end» := e } = ok F ∧
      F.val = (bs.val.drop offset.val).take width.val := by
    have ok_ : offset ≤ e ∧ e.val ≤ bs.length := ⟨by change offset.val ≤ e.val; omega,by simp; omega⟩
    refine ⟨_,ite_eq_left ok_,?_⟩
    simp [List.slice,ev]
  have Fl : F.val.length = width.val := by rw [Fv]; simp; omega
  obtain ⟨G,cut2,Gv⟩ : ∃ G, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) F { «end» := m } = ok G ∧
      G.val = (bs.val.drop offset.val).take (width.val - 1) := by
    have ok_ : m.val ≤ F.length := by simp; omega
    refine ⟨_,ite_eq_left ok_,?_⟩
    simp [List.slice,mv,Fv,List.take_take]
  have scan := core.slice.iter.IteratorSliceIter.all_eq
    bald_wasm_input_relocs.input_relocs.padded.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () (fun b => decide (128 ≤ b.val))
    (fun b => by
      refine (Straight.pass (x := b &&& 128#u8) rfl _).trans (congrArg (fun x => ok (x,())) ?_)
      have := bald_binary_read.high_bit b
      by_cases h : b.val < 128
      · rw [decide_eq_false (by omega : ¬ 128 ≤ b.val)]
        exact bne_eq_false_iff_eq.mpr (this.mpr h)
      · have : ¬ b &&& 128#u8 = 0#u8 := fun e => h (this.mp e)
        rw [decide_eq_true (by omega : 128 ≤ b.val)]
        exact bne_iff_ne.mpr this) G 0
  have last : Slice.index_usize F m = ok (bs.val[offset.val+(width.val-1)]'(by omega)) := by
    simp only [Slice.index_usize]
    rw [show F[m]? = some (bs.val[offset.val+(width.val-1)]'(by omega)) by
      change F.val[m.val]? = _
      rw [Fv,mv,List.getElem?_take_of_lt (by omega),List.getElem?_drop,List.getElem?_eq_getElem (by omega)]]
  have list := padded_list bs.val offset.val width.val fits pos
  have low := bald_binary_read.high_bit (bs.val[offset.val+(width.val-1)]'(by omega))
  have done_ : ∀ b, b = ((bs.val.drop offset.val).take (width.val-1)).all (fun b => decide (128 ≤ b.val)) →
      (if b = true then do
        let i3 ← Slice.index_usize F m
        let i4 ← lift (i3 &&& 128#u8)
        ok (decide (i4 = 0#u8))
      else ok false) = ok (((List.range (width.val-1)).all fun i => ((bytes bs.val)[offset.val+i]?).any (128 ≤ ·.toNat)) &&
        ((bytes bs.val)[offset.val+(width.val-1)]?).any (·.toNat < 128)) := by
    rintro b is
    rw [list,← is]
    cases b with
    | false => rfl
    | true =>
      refine (ite_eq_left rfl).trans ((Straight.pass last _).trans ((Straight.pass rfl _).trans ?_))
      simp only [Bool.true_and]
      exact congrArg ok (decide_eq_decide.mpr low)
  have again : ∀ (b : Bool) r, (if b = true then do
        let i3 ← Slice.index_usize F m
        let i4 ← lift (i3 &&& 128#u8)
        ok (decide (i4 = 0#u8))
      else ok false) = r → (if b = true then do
        let j ← lift (Std.Usize.wrapping_sub width 1#usize)
        let i3 ← Slice.index_usize F j
        let i4 ← lift (i3 &&& 128#u8)
        ok (decide (i4 = 0#u8))
      else ok false) = r := by
    rintro b r is
    cases b with
    | false => exact is
    | true => exact (Straight.pass (congrArg ok wsub) _).trans is
  have scan' : core.slice.iter.IteratorSliceIter.all bald_wasm_input_relocs.input_relocs.padded.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
      ⟨G,0⟩ () = _ := scan
  unfold bald_wasm_input_relocs.input_relocs.padded WasmLink.Parse.padded
  by_cases five : width = 5#usize
  · have w : width.val = 5 := by rw [five]; rfl
    refine (ite_eq_right (by simp [five])).trans ?_
    simp only [w,beq_self_eq_true,Bool.true_or,Bool.not_true,Bool.false_or]
    rw [w] at done_
    first
      | exact (Straight.pass add _).trans ((Straight.pass cut _).trans ((Straight.pass sub _).trans ((Straight.pass cut2 _).trans
          ((Straight.pass rfl _).trans ((Straight.pass scan' _).trans (done_ _ (by rw [Gv,w]; rfl)))))))
      | exact (Straight.pass (congrArg ok wadd) _).trans ((Straight.pass cut _).trans ((Straight.pass (congrArg ok wsub) _).trans ((Straight.pass cut2 _).trans
          ((Straight.pass rfl _).trans ((Straight.pass scan' _).trans (again _ _ (done_ _ (by rw [Gv,w]; rfl))))))))
  · have w5 : ¬ width.val = 5 := fun h => five (UScalar.eq_of_val_eq h)
    refine (ite_eq_left (by simp [five])).trans ?_
    by_cases ten : width = 10#usize
    · have w : width.val = 10 := by rw [ten]; rfl
      refine (ite_eq_right (by simp [ten])).trans ?_
      rw [show (width.val == 5 || width.val == 10) = true by simp [w]]
      simp only [Bool.not_true,Bool.false_or]
      first
        | exact (Straight.pass add _).trans ((Straight.pass cut _).trans ((Straight.pass sub _).trans ((Straight.pass cut2 _).trans
            ((Straight.pass rfl _).trans ((Straight.pass scan' _).trans (done_ _ (by rw [Gv]; rfl)))))))
        | exact (Straight.pass (congrArg ok wadd) _).trans ((Straight.pass cut _).trans ((Straight.pass (congrArg ok wsub) _).trans ((Straight.pass cut2 _).trans
            ((Straight.pass rfl _).trans ((Straight.pass scan' _).trans (again _ _ (done_ _ (by rw [Gv]; rfl))))))))
    · have w10 : ¬ width.val = 10 := fun h => ten (UScalar.eq_of_val_eq h)
      refine (ite_eq_left (by simp [ten])).trans ?_
      simp [w5,w10]

#print axioms or_find_found
#print axioms padded_ok
end WasmParse
