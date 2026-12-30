import CoffEach
import CoffWeak

/-! The COMDAT definitions that Bald looks for again, if a symbol declares a section. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open PartialLoop (Gives)
open CoffComdats CoffDeclare CoffLoop CoffRecords CoffTable CoffWalk
namespace CoffAgain
set_option linter.unusedSimpArgs false

private theorem equal {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- Which sections have COMDAT groups. -/
private theorem flag_exact (obj : CoffObject) (j : Std.Usize) :
    CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call obj j = ok (((Sections.list obj.sections)[j.val]?.map comdat).getD false) := by
  obtain ⟨l,run,lv⟩ := deref_ok obj.sections
  unfold CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call
  simp only [run,core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,bind_ok,bind_tc_ok]
  rw [← lv]
  change core.option.Option.is_some_and _ l.val[j.val]? () = _
  cases l.val[j.val]? <;> simp [core.option.Option.is_some_and,comdat,lift,
    CoffObject.comdat_definitions.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SectionHeaderBool.call_once]

/-- A symbol without a section adds nothing. -/
private theorem nothing {T U : Type} (section_ : core.ops.function.Fn T Std.Usize Bool) (first : core.ops.function.FnOnce U Unit (Option (Slice Std.U8)))
    (v : comdats.Collector) (at_ : Std.U32) (s : bald_coff_types.Symbol) (c : T) (a : U) (none_ : s.section_number.val ≤ 0) :
    comdats.Collector.note section_ first v at_ s c a = ok v := by
  have : s.section_number ≤ 0#i32 := by rw [IScalar.le_equiv]; simpa using none_
  unfold comdats.Collector.note
  simp [this]

/-- **`CoffObject::comdat_definitions` finds what parsing would have noted.** -/
theorem definitions_exact {data : Slice Std.U8} {h : PeLink.Header} {rows : List PeLink.Row} {obj : CoffObject} {old new : List bald_coff_types.SectionHeader}
    (known : Known data h rows obj.symbols old new) (chain : PeLink.Chain (LinkBytes.bytes data.val) h 0 rows)
    (list : Sections.list obj.sections = old ++ new) (count : old.length = h.sections) (sects : ∀ r ∈ rows, r.sect ≤ h.sections)
    (width : h.width = 18 ∨ h.width = 20)
    (format : obj.symbol_format = if h.width = 20 then .BigObj else .Regular) (raw : obj.symbol_records.val = Stub.field data.val h.table (h.rows*h.width))
    (room : h.table+h.rows*h.width ≤ data.val.length) (low : h.rows*h.width < 2^32) (few : h.rows+1 < 2^32) :
    Gives (CoffObject.comdat_definitions obj) fun defs => defs.val.map seen = rows.foldl (track data h fun i => (old[i]?.map comdat).getD false) [] := by
  obtain ⟨p,blank,_,zero⟩ := blank_
  obtain ⟨g,reads⟩ := known.reads
  obtain ⟨it,iter,yields⟩ := reads.yields
  have asc := ascending chain
  let flag := fun i : Nat => (old[i]?.map comdat).getD false
  let inv (k : Nat) (v : comdats.Collector) : Prop := v.val.map seen = (rows.filter fun r => decide (r.place < k)).foldl (track data h flag) [] ∧ v.val.length ≤ k ∧
    ∀ d ∈ v.val.map seen, d.part < h.sections
  have keeps : ∀ (k : Std.U32) t (v w : comdats.Collector), ((List.range h.rows).map g)[k.val]? = some t → inv k.val v →
      comdats.Collector.note CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
        CoffObject.comdat_definitions.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 v k t obj (obj,k) = ok w → inv (k.val+1) w := by
    intro k t v w at_ ⟨is,short,low_⟩ run
    have lt : k.val < h.rows := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simpa using this
    have gt : g k.val = t := by simpa [lt] using at_
    have iv : (UScalar.cast .Usize k : Std.Usize).val = k.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le k.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
    have here := reads.at_ (UScalar.cast .Usize k) (iv ▸ lt)
    rw [iv,gt] at here
    have one {t' : bald_coff_types.Symbol} (run : symbols.Symbols.at obj.symbols (UScalar.cast .Usize k) = ok t') : t = t' := by
      have := here.symm.trans run
      simpa using this
    -- What a symbol of section `i` adds.
    have adds (r : PeLink.Row) (hr : r ∈ rows) (place : r.place = k.val) (aux : t.aux_count.val = r.aux) (i : Nat) (sect : t.section_number.val = i+1) :=
      note_exact CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
        CoffObject.comdat_definitions.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 v (by scalar_tac) k t obj (obj,k) sect
        (flag := ((Sections.list obj.sections)[i]?.map comdat).getD false) (fun j js => by rw [← js]; exact flag_exact obj j) (l := data.val) (p := h.row (k.val+1)) (width := h.width) width
        (by have := row_inside chain r hr; omega) (fun some_ => by
          have some_ : t.aux_count.val ≠ 0 := fun e => some_ (UScalar.eq_of_val_eq e)
          obtain ⟨x,run,all⟩ := CoffWeak.first_exact width format raw room low (UScalar.cast .Usize k) (CoffWeak.get_exact known.len (iv ▸ lt) here) some_
            (by have := row_inside chain r hr; rw [iv]; omega)
          rw [iv] at all
          exact ⟨x,by simp only [CoffObject.comdat_definitions.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once,uncurry_apply_pair,lift,bind_ok,bind_tc_ok]; exact run,all⟩)
    by_cases some_ : ∃ r ∈ rows, r.place = k.val
    · obtain ⟨r,hr,place⟩ := some_
      have more : (rows.filter fun x => decide (x.place < k.val+1)) = (rows.filter fun x => decide (x.place < k.val)) ++ [r] := by
        rw [← place]; exact one_more asc hr
      have next : w.val.map seen = track data h flag (v.val.map seen) r := by
        cases kind : r.declares with
        | false =>
          obtain ⟨t',at',same⟩ := known.plain r hr kind (UScalar.cast .Usize k) (iv.trans place.symm)
          cases one at'
          unfold track
          by_cases pos : 0 < r.sect
          · obtain ⟨i,ri⟩ : ∃ i : Nat, r.sect = i+1 := ⟨r.sect.toNat-1,by omega⟩
            obtain ⟨w',run',all⟩ := adds r hr place same.aux i (same.sect.trans ri)
            cases equal (run.symm.trans run')
            have inside := sects r hr
            have which : ((Sections.list obj.sections)[i]?.map comdat).getD false = flag i := by
              rw [list,List.getElem?_append_left (by omega)]
            rw [all,ite_eq_left pos,which,show r.sect.toNat-1 = i by omega,place,same.storage,same.aux,same.value,same.type]
          · have := nothing CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
              CoffObject.comdat_definitions.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 v k t obj (obj,k) (by rw [same.sect]; omega)
            cases equal (run.symm.trans this)
            rw [ite_eq_right pos]
        | true =>
          obtain ⟨j,hj⟩ := List.getElem?_of_mem (List.mem_filter.mpr ⟨hr,kind⟩)
          obtain ⟨⟨t',at',u,m,same,moved,mv⟩,_⟩ := known.declares j r hj (UScalar.cast .Usize k) (iv.trans place.symm)
          cases one at'
          obtain ⟨st,none_⟩ : r.storage = 104 ∧ r.sect = 0 := by simpa [PeLink.Row.declares] using kind
          obtain ⟨w',run',all⟩ := adds r hr place (by rw [moved]; exact same.aux) (old.length+j) (by rw [moved]; exact_mod_cast mv)
          cases equal (run.symm.trans run')
          have storage : t.storage_class.val = 104 := by rw [moved]; exact same.storage.trans st
          rw [all,touch_other _ _ _ _ fun d hd => by have := low_ d hd; omega]
          simp [track,none_,storage]
      refine ⟨by rw [next,more,List.foldl_append,is]; rfl,?_,?_⟩
      · have := track_length (data := data) (h := h) (flag := flag) (done := v.val.map seen) (r := r)
        rw [← next,List.length_map,List.length_map] at this
        omega
      · rw [next]; exact track_parts (sects r hr) low_
    · have more : (rows.filter fun x => decide (x.place < k.val+1)) = rows.filter fun x => decide (x.place < k.val) :=
        List.filter_congr fun x hx => decide_eq_decide.mpr ⟨fun lt => by have : x.place ≠ k.val := fun e => some_ ⟨x,hx,e⟩; omega,fun lt => by omega⟩
      have tp := one ((known.aux (UScalar.cast .Usize k) (iv ▸ lt) fun r hr e => some_ ⟨r,hr,e.trans iv⟩).trans blank)
      have := nothing CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
        CoffObject.comdat_definitions.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 v k t obj (obj,k) (by rw [tp]; omega)
      cases equal (run.symm.trans this)
      exact ⟨by rw [more]; exact is,by omega,low_⟩
  unfold CoffObject.comdat_definitions
  refine Gives.step fun fresh made => ?_
  have made : fresh.val = [] := by
    simp only [comdats.Collector.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok,Result.ok.injEq] at made
    subst made; rfl
  simp only [iter,bind_ok,bind_tc_ok]
  refine Gives.step fun z zipped => ?_
  have zipped : z = ⟨⟨0#u32⟩,it⟩ := by simpa [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default] using zipped.symm
  subst zipped
  refine Gives.step fun last looped => ?_
  unfold CoffObject.comdat_definitions_loop at looped
  have all := CoffEach.each_symbol (fun k t v => comdats.Collector.note CoffObject.comdat_definitions.closure.Insts.CoreOpsFunctionFnTupleUsizeBool
        CoffObject.comdat_definitions.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8 v k t obj (obj,k)) (fun z v => by
      dsimp only
      unfold CoffObject.comdat_definitions_loop.body
      congr 1) (by simpa using few) inv keeps yields (v := fresh) (by refine ⟨?_,by simp [made],by simp [made]⟩; simp [made]) last looped
  intro defs done_
  have : defs.val = last.val := by
    simp only [comdats.Collector.finish,core.convert.IntoFrom.into,core.convert.FromBoxSliceVec,alloc.vec.FromBoxSliceVec.from,bind_ok,bind_tc_ok,Result.ok.injEq] at done_
    subst done_; rfl
  rw [this,all.1,List.length_map,List.length_range,List.filter_eq_self.mpr fun r hr => by have := row_inside chain r hr; simp; omega]

#print axioms definitions_exact
end CoffAgain
