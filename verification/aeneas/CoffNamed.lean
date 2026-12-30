import CoffFamilies

/-! Parsing keeps where the name of every section is. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index.long_names
open Stub (field)
open LinkBytes (bytes)
open CoffNames CoffDigits CoffLong CoffTitles CoffFamilies
open CoffHeader (back)
open CoffSymbols (Window)
namespace CoffNamed
set_option linter.unusedSimpArgs false

abbrev Header := bald_coff_types.SectionHeader

/-- `o` says where the name of the section with header `x` is. If the Lean linker finds a name at any place of the file that has the
eight bytes of `x`, it is this one. `fams` has the family of the name. -/
def Good (data : Slice Std.U8) (h : PeLink.Header) (fams : bald_coff_index.SectionFamilies) (x : Header) (o : Option SectionName) : Prop :=
  ∃ l, Titled data x o l ∧ Flagged fams l ∧ ∀ p title, x.name.val = field data.val p 8 → PeLink.sectionName (bytes data.val) h p = .ok title → title = text l

/-- The first round of a loop that returns. -/
theorem enter {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ r, body x = ok r ∧ (match r with | .cont z => loop body z | .done z => ok z) = ok y := by
  rw [loop.eq_1] at h
  exact back h

theorem next_item (s : Slice Header) (i : Std.Usize) (x : Header) (xs : List Header) (left : s.val.drop i.val = x :: xs) :
    ∃ n : Std.Usize, n.val = i.val+1 ∧ core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Header)
      ⟨⟨s,i.val⟩,i⟩ = ok (some (i,x),⟨⟨s,n.val⟩,n⟩) := by
  obtain ⟨item,_,_⟩ := LoopRounds.item s i.val x xs left
  have lt : i.val < s.val.length := by
    by_contra no
    rw [List.drop_eq_nil_of_le (by omega)] at left; cases left
  obtain ⟨n,sum,nv⟩ := Straight.result (UScalar.add_spec (x := i) (y := 1#usize) (by have := s.property; scalar_tac))
  have nv : n.val = i.val+1 := by rw [nv]; rfl
  refine ⟨n,nv,?_⟩
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine (Straight.pass item _).trans ?_
  simp only [sum,bind_ok,nv]
  rfl

theorem loop_exact {data : Slice Std.U8} {h : PeLink.Header} {strings : StringTable} {name_ : Str} {s : Slice Header}
    (table : CoffSymbols.Strings data h strings) (window : Window data strings) (few : s.val.length < 2^31) :
    ∀ (xs : List Header) (i : Std.Usize) (long : LongNames) (g : Nat → Option SectionName) v b v1 v2 v3 v4 v5 sf i1 v6 i2 rsc {m notes},
      s.val.drop i.val = xs → i.val ≤ s.val.length → Kept long i.val g →
      note_sections_loop ⟨⟨s,i.val⟩,i⟩ name_ data strings.start strings.bytes strings.last_nul long v b v1 v2 v3 v4 v5 sf i1 v6 i2 rsc = ok (.Ok (m,notes)) →
      ∃ g', Kept m s.val.length g' ∧ (∀ j < i.val, g' j = g j) ∧ (∀ j x, i.val ≤ j → s.val[j]? = some x → Good data h notes.families x (g' j)) ∧ ∀ l, Flagged sf l → Flagged notes.families l := by
  intro xs
  induction xs with
  | nil =>
    intro i long g v b v1 v2 v3 v4 v5 sf i1 v6 i2 rsc m notes left le kept run
    have last : s.val.length ≤ i.val := by
      by_contra no
      rw [List.drop_eq_getElem_cons (by omega)] at left; cases left
    have stop : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Header) ⟨⟨s,i.val⟩,i⟩ = ok (none,⟨⟨s,i.val⟩,i⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass (LoopRounds.noItem s i.val left) _).trans ?_
      rfl
    obtain ⟨cf,body,run⟩ := enter run
    simp only [note_sections_loop.body,stop,bind_ok,bind_tc_ok,uncurry_apply_pair] at body
    simp only [Result.ok.injEq] at body
    subst body
    have same : sf = notes.families := by simp at run; rw [← run.2]
    have run : long = m := by simp at run; exact run.1
    subst run
    refine ⟨g,?_,fun _ _ => rfl,fun j x lo at_ => ?_,fun l h => same ▸ h⟩
    · rw [show s.val.length = i.val by omega]; exact kept
    · have := (List.getElem?_eq_some_iff.mp at_).1; omega
  | cons x xs ih =>
    intro i long g v b v1 v2 v3 v4 v5 sf i1 v6 i2 rsc m notes left le kept run
    obtain ⟨n,nv,next⟩ := next_item s i x xs left
    obtain ⟨cf,body,run⟩ := enter run
    simp only [note_sections_loop.body,next,bind_ok,bind_tc_ok,uncurry_apply_pair] at body
    obtain ⟨⟨r,long1⟩,read,body⟩ := back body
    simp only [uncurry_apply_pair] at body
    obtain ⟨c,branch,body⟩ := back body
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at body
      subst body
      simp at run
    | Ok name1 =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp only [lift,bind_ok,bind_tc_ok] at body
    obtain ⟨notes1,noted,body⟩ := back body
    obtain ⟨more,own_⟩ := note_flags noted
    simp only [Result.ok.injEq] at body
    subst body
    have here : s.val[i.val]? = some x := by
      have := congrArg (·[0]?) left
      simpa using this
    have lt : i.val < s.val.length := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨o,titled,long2⟩ := titled_exact window read
    obtain ⟨kept1,own⟩ : Kept long1 n.val (fun j => if j = i.val then o else g j) ∧ True := by
      refine ⟨?_,trivial⟩
      rw [nv]
      cases o with
      | none =>
        have same : (fun j => if j = i.val then none else g j) = g := by
          funext j
          by_cases e : j = i.val
          · rw [ite_eq_left e,e,kept.later _ (Nat.le_refl _)]
          · rw [ite_eq_right e]
        have long2 : long1 = long := long2
        rw [same,long2]
        exact kept.mono (by omega) (by omega)
      | some k =>
        obtain ⟨m',set_,kept'⟩ := set_exact kept i (Nat.le_refl _) (by omega) k
        have : long1 = m' := by
          have := Eq.trans (Eq.symm long2) set_
          simpa using this
        rw [this]; exact kept'
    obtain ⟨g',all,before_,after,grows⟩ := ih n long1 _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [nv,← List.drop_drop,left]; rfl) (by omega) kept1 run
    refine ⟨g',all,fun j hj => ?_,fun j y lo hy => ?_,fun l h => grows l (more l h)⟩
    · rw [before_ j (by omega),ite_eq_right (by omega)]
    · by_cases e : j = i.val
      · subst e
        rw [before_ _ (by omega),ite_eq_left rfl]
        have : y = x := by rw [here] at hy; exact (Option.some.inj hy).symm
        subst this
        exact ⟨_,titled,grows _ own_,fun p t at_ ht => spelled_exact table window at_ read ht⟩
      · exact after j y (by omega) hy

/-- All names of the sections `s`. -/
theorem notes_exact {data : Slice Std.U8} {h : PeLink.Header} {strings : StringTable} {name_ : Str} {s : Slice Header}
    (table : CoffSymbols.Strings data h strings) (window : Window data strings) (few : s.val.length < 2^31) {m : LongNames} {notes : SectionNotes}
    (run : note_sections name_ data strings s = ok (.Ok (m,notes))) :
    ∃ f, Kept m s.val.length f ∧ ∀ j x, s.val[j]? = some x → Good data h notes.families x (f j) := by
  obtain ⟨long,fresh,empty⟩ : ∃ l, LongNames.Insts.CoreDefaultDefault.default = ok l ∧ Kept l 0 fun _ => none := by
    refine ⟨⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩,?_,?_⟩
    · simp only [LongNames.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok]
    · exact { later := fun _ _ => rfl, small := by decide, blocks := fun b hb => (by simp at hb), covered := fun _ h => (by simp at h)
              count := by simp [before], names := fun _ _ h => (by cases h), few := by simp }
  unfold note_sections at run
  simp only [fresh,bind_ok,bind_tc_ok] at run
  obtain ⟨sn,_,run⟩ := back run
  obtain ⟨it,iter_,run⟩ := back run
  obtain ⟨en,enum_,run⟩ := back run
  have iter_ : it = ⟨s,0⟩ := by simpa [core.slice.Slice.iter] using iter_.symm
  subst iter_
  have enum_ : en = ⟨⟨s,(0#usize : Std.Usize).val⟩,0#usize⟩ := by simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default] using enum_.symm
  subst enum_
  obtain ⟨f,kept,_,all,_⟩ := loop_exact table window few _ 0#usize long _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (Nat.zero_le _) empty run
  exact ⟨f,kept,fun j x hx => all j x (Nat.zero_le _) hx⟩

/-- What parsing keeps of the headers, and the names of all sections. -/
theorem finish_exact {data : Slice Std.U8} {h : PeLink.Header} {p : ParsedHeaders} {syms : bald_coff_index.symbols.Symbols} {n : Std.Usize} {obj : CoffObject}
    (from_ : p.data = data) (table : CoffSymbols.Strings data h p.strings) (window : Window data p.strings) (few : (CoffDeclare.Sections.list p.sections).length < 2^31) (run : ParsedHeaders.finish p (syms,n) = ok (.Ok obj)) :
    obj.data = data ∧ obj.sections = p.sections ∧ obj.symbols = syms ∧ obj.header = p.header ∧ obj.symbol_records = p.symbol_records ∧
      obj.symbol_format = p.symbol_format ∧ obj.string_table_off = p.strings.start ∧
      ∃ f, Kept obj.long_section_names (CoffDeclare.Sections.list p.sections).length f ∧
        ∀ j x, (CoffDeclare.Sections.list p.sections)[j]? = some x → Good data h obj.notes.families x (f j) := by
  unfold ParsedHeaders.finish at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨text,_,run⟩ := back run
  obtain ⟨l,view,run⟩ := back run
  obtain ⟨r,noted,run⟩ := back run
  obtain ⟨cf,branch,run⟩ := back run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok r =>
  obtain ⟨long,notes⟩ := r
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  simp only [uncurry_apply_pair] at run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at run
  subst run
  obtain ⟨l',view',lv⟩ := CoffDeclare.deref_ok p.sections
  have : l = l' := by have := view.symm.trans view'; simpa using this
  subst this
  rw [from_] at noted
  obtain ⟨f,kept,all⟩ := notes_exact table window (by rw [lv]; exact few) noted
  rw [lv] at kept all
  exact ⟨from_,rfl,rfl,rfl,rfl,rfl,rfl,f,kept,all⟩

/-- **Bald's name of a section is the one that the Lean linker reads.** A declared section has the first eight bytes of its symbol's name. -/
theorem name_exact {data : Slice Std.U8} {h : PeLink.Header} {obj : CoffObject} {n : Nat} {f : Nat → Option SectionName} (is : obj.data = data)
    (kept : Kept obj.long_section_names n f) (i : Std.Usize) {x : Header} (at_ : (CoffDeclare.Sections.list obj.sections)[i.val]? = some x)
    (good : Good data h obj.notes.families x (f i.val)) : ∃ s, CoffObject.section_name_at obj i = ok s ∧
      (x.name.val[0]? ≠ some 47#u8 → s.val = cut x.name.val) ∧
      (∀ p title, x.name.val = field data.val p 8 → PeLink.sectionName (bytes data.val) h p = .ok title → title = text s.val) ∧ Flagged obj.notes.families s.val := by
  obtain ⟨l,titled,flagged,same⟩ := good
  obtain ⟨v,view,lv⟩ := CoffDeclare.deref_ok obj.sections
  rw [← lv] at at_
  obtain ⟨y,r1,yv⟩ := Straight.result (Slice.index_usize_spec v i (List.getElem?_eq_some_iff.mp at_).1)
  have : y = x := by rw [yv]; exact (List.getElem?_eq_some_iff.mp at_).2
  subst this
  obtain ⟨b,r2,bv⟩ := Straight.result (Array.index_usize_spec y.name 0#usize (by simp))
  have first : y.name.val[0]? = some b := by rw [bv]; exact List.getElem?_eq_getElem _
  unfold CoffObject.section_name_at
  simp only [view,r1,r2,bind_ok,bind_tc_ok]
  cases o : f i.val with
  | none =>
    obtain ⟨no,lv⟩ := titled.short o
    have other : (b != 47#u8) = true := by rw [first] at no; simpa using no
    obtain ⟨s,run,sv⟩ := CoffInline.inline_exact y.name
    simp only [other,ite_true,run]
    exact ⟨s,rfl,fun _ => sv,fun p t a ht => by rw [same p t a ht,lv,sv],by rw [sv,← lv]; exact flagged⟩
  | some k =>
    obtain ⟨slash,order,fits,lv⟩ := titled.long k o
    have here : (b != 47#u8) = false := by rw [first] at slash; simpa using slash
    simp only [here,Bool.false_eq_true,ite_false]
    obtain ⟨s,cut_,sv⟩ := Stub.middle data k.start k.end order fits
    refine ⟨s,?_,fun no => absurd slash no,fun p t a ht => by rw [same p t a ht,lv,sv]; rfl,by rw [sv]; rw [lv] at flagged; exact flagged⟩
    unfold CoffObject.long_section_name
    simp only [get_exact kept i,o,is,core.option.Option.expect,ofOption,bind_ok,bind_tc_ok]
    exact cut_

/-- **Bald never overlooks thread-local data or resources:** an object with a section `.tls…` or `.rsrc…` says so. -/
theorem families_exact {data : Slice Std.U8} {h : PeLink.Header} {p : ParsedHeaders} {syms : bald_coff_index.symbols.Symbols} {n : Std.Usize} {obj : CoffObject}
    (from_ : p.data = data) (table : CoffSymbols.Strings data h p.strings) (window : Window data p.strings) (few : (CoffDeclare.Sections.list p.sections).length < 2^31) (run : ParsedHeaders.finish p (syms,n) = ok (.Ok obj))
    {i : Std.Usize} (lt : i.val < (CoffDeclare.Sections.list obj.sections).length) {s : Slice Std.U8} (named : CoffObject.section_name_at obj i = ok s) :
    (tls <+: s.val → CoffObject.has_sections obj bald_coff_index.SectionFamilies.TLS = ok true) ∧
      (rsrc <+: s.val → CoffObject.has_sections obj bald_coff_index.SectionFamilies.RSRC = ok true) := by
  obtain ⟨d,same,_,_,_,_,_,f,kept,good⟩ := finish_exact from_ table window few run
  rw [← same] at good
  obtain ⟨s',run',_,_,flags⟩ := name_exact d kept i (List.getElem?_eq_getElem lt) (good _ _ (List.getElem?_eq_getElem lt))
  obtain rfl : s = s' := by simpa using named.symm.trans run'
  have yes : ∀ family, Has obj.notes.families family → CoffObject.has_sections obj family = ok true := by
    intro family has
    obtain ⟨b,run,iff⟩ := contains_exact obj.notes.families family
    exact run.trans (congrArg ok (iff.mpr has))
  exact ⟨fun p => yes _ (flags.tls p),fun p => yes _ (flags.rsrc p)⟩

#print axioms families_exact
#print axioms finish_exact
#print axioms name_exact

#print axioms loop_exact
end CoffNamed
