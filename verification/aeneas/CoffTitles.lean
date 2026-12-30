import CoffInline

/-! **The names of sections,** in the header or in the string table. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index.long_names
open Stub (field)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffNames CoffDigits CoffLong
open CoffSymbols (Window)
open CoffHeader (back)
namespace CoffTitles
set_option linter.unusedSimpArgs false

theorem same_text (l : List Std.U8) : Same l (text l).toList := by
  unfold Same text CoreLink.spell
  change _ = CoreLink.letters (CoreLink.ofLetters _)
  rw [CoreLink.letters_exact (by simp only [List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt)]
  simp [bytes,LinkBytes.raw]

private theorem all_same : ∀ {x y : List Std.U8}, x.length = y.length → List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (x.zip y) = ok (decide (x = y))
  | [], [], _ => by simp; rfl
  | a :: x, b :: y, h => by
    have rest := all_same (x := x) (y := y) (by simpa using h)
    have one : core.cmp.PartialEqU8.eq a b = ok (decide (a = b)) := rfl
    simp only [List.zip_cons_cons,List.allM,bind_tc_ok]
    by_cases e : a = b
    · simp [e,rest]
    · simp [e]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Bald's comparison of a slice with an array. -/
theorem equals (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · next h => exact all_same h
  · next h => rw [decide_eq_false]; exact fun k => h (by rw [k])

/-- Text says which bytes it was. -/
theorem text_inj {a b : List Std.U8} (h : text a = text b) : a = b := by
  have one := same_text a
  rw [h] at one
  exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) (one.trans (same_text b).symm)

theorem name_exact {t : StringTable} {object kind : Str} {offset i : Std.Usize} {s : Slice Std.U8} (run : StringTable.name t object offset kind i = ok (.Ok s)) :
    s.val = cut (t.bytes.val.drop offset.val) ∧ offset.val+s.val.length ≤ t.bytes.val.length := by
  have refused : ∀ {r}, StringTable.error t object offset kind i = ok r → ∃ e, r = .Err e := by
    intro r run
    unfold StringTable.error at run
    split at run
    · repeat obtain ⟨_,_,run⟩ := back run
      exact ⟨_,by simpa using run.symm⟩
    obtain ⟨o,_,run⟩ := back run
    obtain ⟨c,_,run⟩ := back run
    obtain ⟨cf,branch,run⟩ := back run
    cases c with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      exact ⟨_,run.symm⟩
    | Ok _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    dsimp only at run
    split at run
    · repeat obtain ⟨_,_,run⟩ := back run
      exact ⟨_,by simpa using run.symm⟩
    · repeat obtain ⟨_,_,run⟩ := back run
      exact ⟨_,by simpa using run.symm⟩
  unfold StringTable.name at run
  split at run
  · obtain ⟨_,e⟩ := refused run; cases e
  obtain ⟨b,_,run⟩ := back run
  split at run
  · obtain ⟨_,e⟩ := refused run; cases e
  obtain ⟨u,cut_,run⟩ := back run
  obtain ⟨o,search,run⟩ := back run
  obtain ⟨n,some_,run⟩ := back run
  obtain ⟨v,part,run⟩ := back run
  have run : v = s := by simpa using run
  subst run
  have le : offset.val ≤ t.bytes.val.length := by
    by_contra no
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _ at cut_
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at cut_
    rw [ite_eq_right (by simpa using no)] at cut_
    simp at cut_
  obtain ⟨u',cut',uv⟩ := Stub.tail t.bytes offset le
  have : u = u' := by
    have := cut_.symm.trans cut'
    simpa using this
  subst this
  obtain ⟨w,ended,wv⟩ := until_exact u
  have : v = w := by
    unfold until_nul at ended
    rw [search] at ended
    cases o with
    | none => simp [core.option.Option.expect,ofOption] at some_
    | some k =>
      have : k = n := by simpa [core.option.Option.expect,ofOption] using some_
      subst this
      simp only [lift,core.option.Option.unwrap_or,bind_ok,bind_tc_ok] at ended
      have := part.symm.trans ended
      simpa using this
  rw [this,wv,uv]
  refine ⟨rfl,?_⟩
  have := (List.takeWhile_prefix (l := t.bytes.val.drop offset.val) (· != 0#u8)).length_le
  rw [List.length_drop] at this
  unfold cut; omega

/-- What Bald notes for a name: nothing if the header has it, and otherwise where it is. -/
structure Titled (data : Slice Std.U8) (x : bald_coff_types.SectionHeader) (o : Option SectionName) (l : List Std.U8) : Prop where
  short : o = none → x.name.val[0]? ≠ some 47#u8 ∧ l = cut x.name.val
  long : ∀ n, o = some n → x.name.val[0]? = some 47#u8 ∧ n.start.val ≤ n.end.val ∧ n.end.val ≤ data.val.length ∧ l = field data.val n.start.val (n.end.val-n.start.val)

/-- The first byte of a name tells which kind it is. -/
theorem first_byte {l : List Std.U8} {b : Std.U8} (at_ : l[0]? = some b) (slash : b = 47#u8) : ∃ ds, (text (cut l)).toList = '/' :: ds ∧ Same (cut (l.drop 1)) ds := by
  cases l with
  | nil => simp at at_
  | cons c l =>
    have : c = 47#u8 := by have : c = b := by simpa using at_
                           rw [this,slash]
    subst this
    have split : cut (47#u8 :: l) = 47#u8 :: cut l := by simp [cut]
    have same := same_text (cut (47#u8 :: l))
    rw [split] at same ⊢
    cases h : (text (47#u8 :: cut l)).toList with
    | nil => rw [h] at same; simp [Same] at same
    | cons d ds =>
      rw [h] at same
      obtain ⟨head,rest⟩ := List.cons.inj same
      exact ⟨ds,by rw [show d = '/' from Char.ext (UInt32.toNat.inj head.symm)],rest⟩

theorem not_slash {l : List Std.U8} (no : l[0]? ≠ some 47#u8) (ds : List Char) : (text (cut l)).toList ≠ '/' :: ds := by
  intro e
  have same := same_text (cut l)
  rw [e] at same
  cases h : cut l with
  | nil => rw [h] at same; simp [Same] at same
  | cons b m =>
    rw [h] at same
    obtain ⟨head,_⟩ := List.cons.inj same
    have pre := List.takeWhile_prefix (l := l) (· != 0#u8)
    change cut l <+: l at pre
    rw [h] at pre
    obtain ⟨rest,is⟩ := pre
    apply no
    rw [← is]
    simp only [List.cons_append,List.getElem?_cons_zero,Option.some.injEq]
    exact UScalar.eq_of_val_eq head

/-- How a name goes that starts with a slash. -/
theorem slash_case {data : Slice Std.U8} {strings : StringTable} {name_ : Str} {i : Std.Usize} {x : bald_coff_types.SectionHeader}
    {long m : LongNames} {s : Slice Std.U8} (window : Window data strings) {b : Std.U8} (r1 : Array.index_usize x.name 0#usize = ok b) (slash : b = 47#u8)
    (run : read_section_name name_ strings i x long = ok (.Ok s,m)) :
    ∃ (w : Str) (off : Std.Usize) (n : SectionName), w.val = cut (x.name.val.drop 1) ∧ bald_coff_types.sections.long_name_offset w = ok (some off) ∧
      s.val = cut (strings.bytes.val.drop off.val) ∧ off.val+s.val.length ≤ strings.bytes.val.length ∧
      n.start.val = strings.start.val+off.val ∧ n.end.val = n.start.val+s.val.length ∧ LongNames.set long i n = ok m := by
  unfold read_section_name at run
  simp only [r1,bind_ok,bind_tc_ok,slash,bne_self_eq_false,Bool.false_eq_true,ite_false] at run
  obtain ⟨u,named,run⟩ := back run
  obtain ⟨v,cut_,run⟩ := back run
  obtain ⟨r,utf,run⟩ := back run
  obtain ⟨c1,context,run⟩ := back run
  obtain ⟨cf,branch,run⟩ := back run
  cases c1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok w =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  dsimp only at run
  have digits : w.val = cut (x.name.val.drop 1) := by
    obtain ⟨u',named',uv⟩ := CoffInline.inline_exact x.name
    have : u = u' := by have := named.symm.trans named'; simpa using this
    subst this
    have uv : u.val = 47#u8 :: cut (x.name.val.drop 1) := by
      obtain ⟨b',run',is⟩ := Straight.result (Array.index_usize_spec x.name 0#usize (by simp))
      have : b' = 47#u8 := by have := run'.symm.trans r1; rw [slash] at this; simpa using this
      rw [uv]
      rw [this] at is
      rcases hx : x.name.val with _ | ⟨c,l⟩
      · have : x.name.val.length = 8 := by simp
        rw [hx] at this; cases this
      · have : c = 47#u8 := by simpa [hx] using is.symm
        rw [this]; simp [cut]
    obtain ⟨v',cut',v'v⟩ := Stub.tail u 1#usize (by rw [uv]; simp)
    have : v = v' := by have := cut_.symm.trans cut'; simpa using this
    subst this
    have wv : w = v := by
      unfold core.str.converts.from_utf8 at utf
      cases valid : (Str.utf8 v).validateUTF8 with
      | false =>
        simp [valid] at utf; subst utf
        simp [core.result.Result.Insts.AnyhowContext.with_context] at context
      | true =>
        simp [valid] at utf; subst utf
        simp [core.result.Result.Insts.AnyhowContext.with_context] at context
        exact (core.result.Result.Ok.inj context).symm
    rw [wv,v'v,uv]; simp
  obtain ⟨o,offset,run⟩ := back run
  obtain ⟨c2,context,run⟩ := back run
  obtain ⟨cf,branch,run⟩ := back run
  cases c2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok off =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  dsimp only at run
  have some_ : o = some off := by
    cases o <;> simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at context
    rw [context]
  rw [some_] at offset
  obtain ⟨r,named,run⟩ := back run
  obtain ⟨cf,branch,run⟩ := back run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok t =>
  simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
  dsimp only at run
  obtain ⟨tv,inside⟩ := name_exact named
  have top := data.property
  have fits := window.2
  obtain ⟨a,p1,p2,av⟩ := Straight.plusSize strings.start off (by omega)
  obtain ⟨e,q1,q2,ev⟩ := Straight.plusSize a (Slice.len t) (by simp; omega)
  have ev : e.val = a.val+t.val.length := by simpa using ev
  simp only [p1,p2,q1,q2,lift,bind_ok,bind_tc_ok] at run
  obtain ⟨m',set_,run⟩ := back run
  have run : t = s ∧ m' = m := by simpa using run
  obtain ⟨rfl,rfl⟩ := run
  exact ⟨w,off,⟨a,e⟩,digits,offset,tv,inside,av,ev,set_⟩

theorem plain_case {strings : StringTable} {name_ : Str} {i : Std.Usize} {x : bald_coff_types.SectionHeader}
    {long m : LongNames} {s : Slice Std.U8} {b : Std.U8} (r1 : Array.index_usize x.name 0#usize = ok b) (slash : ¬ b = 47#u8)
    (run : read_section_name name_ strings i x long = ok (.Ok s,m)) : s.val = cut x.name.val ∧ m = long := by
  unfold read_section_name at run
  have other : (b != 47#u8) = true := by simpa using slash
  obtain ⟨u,found,uv⟩ := CoffInline.inline_exact x.name
  simp only [r1,other,ite_true,found,bind_ok,bind_tc_ok] at run
  have run : u = s ∧ long = m := by simpa using run
  obtain ⟨rfl,rfl⟩ := run
  exact ⟨uv,rfl⟩

private theorem first_of (x : bald_coff_types.SectionHeader) : ∃ b, Array.index_usize x.name 0#usize = ok b ∧ x.name.val[0]? = some b := by
  have len : x.name.val.length = 8 := by simp
  obtain ⟨b,r1,bv⟩ := Straight.result (Array.index_usize_spec x.name 0#usize (by simp))
  exact ⟨b,r1,by rw [bv]; exact List.getElem?_eq_getElem _⟩

/-- **Bald keeps where the name is,** also for a section that a symbol declares. -/
theorem titled_exact {data : Slice Std.U8} {strings : StringTable} {name_ : Str} {i : Std.Usize} {x : bald_coff_types.SectionHeader}
    {long m : LongNames} {s : Slice Std.U8} (window : Window data strings) (run : read_section_name name_ strings i x long = ok (.Ok s,m)) :
    ∃ o, Titled data x o s.val ∧ (match o with | none => m = long | some n => LongNames.set long i n = ok m) := by
  obtain ⟨b,r1,first⟩ := first_of x
  by_cases slash : b = 47#u8
  · obtain ⟨w,off,n,_,_,sv,inside,av,ev,set_⟩ := slash_case window r1 slash run
    have fits := window.2
    refine ⟨some n,⟨fun e => (by cases e),fun k hk => ?_⟩,set_⟩
    cases hk
    refine ⟨by rw [first,slash],by omega,by omega,?_⟩
    have pre := List.takeWhile_prefix (l := strings.bytes.val.drop off.val) (· != 0#u8)
    change cut _ <+: _ at pre
    rw [← sv] at pre
    have taken : s.val = (strings.bytes.val.drop off.val).take s.val.length := List.prefix_iff_eq_take.mp pre
    rw [ev,Nat.add_sub_cancel_left,av]
    rw [window.1] at taken
    generalize s.val.length = c at *
    rw [taken]
    simp only [field,List.drop_take,List.drop_drop,List.take_take]
    congr 1; omega
  · obtain ⟨sv,mv⟩ := plain_case r1 slash run
    exact ⟨none,⟨fun _ => ⟨by rw [first]; simpa using slash,sv⟩,fun _ e => (by cases e)⟩,mv⟩

/-- **It is the name that the Lean linker reads.** -/
theorem spelled_exact {data : Slice Std.U8} {h : PeLink.Header} {strings : StringTable} {name_ : Str} {i : Std.Usize} {x : bald_coff_types.SectionHeader}
    {long m : LongNames} {s : Slice Std.U8} (table : CoffSymbols.Strings data h strings) (window : Window data strings)
    {p : Nat} (at_ : x.name.val = field data.val p 8) (run : read_section_name name_ strings i x long = ok (.Ok s,m))
    {title : String} (lean : PeLink.sectionName (bytes data.val) h p = .ok title) : title = text s.val := by
  obtain ⟨b,r1,first⟩ := first_of x
  unfold PeLink.sectionName at lean
  obtain ⟨short,hs,lean⟩ := CoreLink.bind_ok.mp lean
  have hs := short_read hs
  rw [← at_] at hs
  by_cases slash : b = 47#u8
  · obtain ⟨ds,spelled,same⟩ := first_byte first slash
    rw [← hs] at spelled
    simp only [spelled] at lean
    obtain ⟨w,off,n,digits,offset,sv,_⟩ := slash_case window r1 slash run
    split at lean
    rotate_left
    · cases lean
    rename_i n given
    have same_ : off.val = n := digits_exact (by rw [digits]; exact same) offset given
    obtain ⟨four,_,whole⟩ := table _ _ lean
    obtain ⟨room,_,lt,zero,is⟩ := long_text lean
    rw [is,sv,whole,same_]
    simp only [field,List.drop_take,List.drop_drop]
  · obtain ⟨sv,_⟩ := plain_case r1 slash run
    rw [sv,← hs]
    split at lean
    · rename_i ds e
      rw [hs] at e
      exact absurd e (not_slash (by rw [first]; simpa using slash) ds)
    · cases lean; rfl

#print axioms titled_exact
#print axioms spelled_exact
end CoffTitles
