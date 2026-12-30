import MachoTargets

/-! An address that Bald knows from its tables is the one that it would find otherwise. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open bald_macho_known_addresses (KnownAddresses moved_to)
namespace MachoKnown
open MachoTargets
set_option linter.unusedSimpArgs false

/-- The tables tell the truth: where a section went, and what the chosen definition of a name is. -/
structure Tells (K : KnownAddresses) (T : RelocTargetContext) : Prop where
  moved : ∀ (o : bald_macho_ids.ObjectId) (k : bald_macho_ids.InputSectionId) s (v u : Std.U64), Has T o.val k.val s → s.addr.val ≤ v.val →
    v.val < 2^62 → moved_to K.atoms o k v = ok (some u) → Put T (.Section o k v) u.val
  /-- They answer for every name and section. -/
  moves : ∀ o k v, ∃ a, moved_to K.atoms o k v = ok a
  named : ∀ id, ∃ a, KnownAddresses.name K id = ok a
  names : ∀ id u, KnownAddresses.name K id = ok (some u) → ∃ d, lookup T id = some d ∧ Put T d u.val

variable {K : KnownAddresses} {T : RelocTargetContext} {o : bald_macho_ids.ObjectId} {x : Object}

theorem final {d : Def} {u : Std.U64} (put : Put T d u.val) : final_addr T.out_secs T.placements T.objects d = ok u := by
  obtain ⟨u',run,same⟩ := finals put
  rw [run,UScalar.eq_of_val_eq same]

/-- The symbol table of an object, at a row that a relocation names. -/
structure Row (T : RelocTargetContext) (o : bald_macho_ids.ObjectId) (x : Object) (i : Std.U32) (y : Entry) : Prop where
  object : T.objects.val[o.val]? = some x
  entry : x.symbols.val[i.val]? = some y
  named : ∃ id, bald_macho_names.ObjectNames.get T.object_names ⟨o,i⟩ = ok id
  inside : type y = 7 → ∃ k s, x.sym_sect.val[i.val]? = some k ∧ Has T o.val k.val s ∧ s.addr.val ≤ y.n_value.val ∧ y.n_value.val < 2^62

theorem known_symbol (tells : Tells K T) (filed : Filed T.globals) {i : Std.U32} {y : Entry} (row : Row T o x i y) {r : Info}
    (names : external r) (is : number r = i.val) {u : Std.U64} (known : KnownAddresses.target K T.objects T.object_names o r = ok (some u)) :
    reloc_target T o r = ok (.Ok u) := by
  obtain ⟨obj,sym,⟨id,named⟩,inside⟩ := row
  obtain ⟨b,extern,hb⟩ := extern_is r
  obtain ⟨n,num,hn⟩ := number_is r
  have : n = i := UScalar.eq_of_val_eq (hn.trans is)
  subst this
  have : b = true := hb.mpr names
  subst this
  obtain ⟨abs,absolute,habs⟩ := absolute_is y
  obtain ⟨def_,defined,hdef⟩ := defined_is y
  obtain ⟨w,weak_,hw⟩ := weak_is y
  obtain ⟨e,ext,he⟩ := shared_is y
  rw [← wide] at obj sym
  simp only [KnownAddresses.target,reloc_target,definition,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,ite_true,num,
    bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,at_vec sym,absolute,defined,weak_,ext,
    bald_macho_ids.InputSymbolId.new,named,lookup_is filed] at known ⊢
  have by_name (h : KnownAddresses.name K id = ok (some u)) : ∃ d, lookup T id = some d ∧ final_addr T.out_secs T.placements T.objects d = ok u := by
    obtain ⟨d,found,put⟩ := tells.names id u h
    exact ⟨d,found,final put⟩
  cases abs with
  | true => simp only [ite_true,bind_ok,final_addr] at known ⊢; simpa using known
  | false =>
    simp only [Bool.false_eq_true,ite_false] at known ⊢
    cases def_ with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at known ⊢
      obtain ⟨d,found,run⟩ := by_name known
      simp only [found,core.option.Option.copied,run,bind_ok]
    | true =>
      obtain ⟨k,s,sect,has,start,small⟩ := inside (hdef.mp rfl)
      rw [← wide] at sect
      simp only [ite_true,at_vec sect,bind_ok] at known ⊢
      have own (h : moved_to K.atoms o k y.n_value = ok (some u)) : final_addr T.out_secs T.placements T.objects (.Section o k y.n_value) = ok u :=
        final (tells.moved o k s _ _ has start small h)
      cases w with
      | false => simp only [Bool.false_eq_true,ite_false] at known ⊢; simp only [own known,bind_ok]
      | true =>
        cases e with
        | false => simp only [ite_true,Bool.false_eq_true,ite_false] at known ⊢; simp only [own known,bind_ok]
        | true =>
          simp only [ite_true] at known ⊢
          obtain ⟨d,found,run⟩ := by_name known
          simp only [found,core.option.Option.copied,run,bind_ok]

/-- They answer for each symbol, if only that they do not know. -/
theorem known_total (tells : Tells K T) {i : Std.U32} {y : Entry} (row : Row T o x i y) {r : Info} (names : external r) (is : number r = i.val) :
    ∃ a, KnownAddresses.target K T.objects T.object_names o r = ok a := by
  obtain ⟨obj,sym,⟨id,named⟩,inside⟩ := row
  obtain ⟨b,extern,hb⟩ := extern_is r
  obtain ⟨n,num,hn⟩ := number_is r
  have : n = i := UScalar.eq_of_val_eq (hn.trans is)
  subst this
  have : b = true := hb.mpr names
  subst this
  obtain ⟨abs,absolute,habs⟩ := absolute_is y
  obtain ⟨def_,defined,hdef⟩ := defined_is y
  obtain ⟨w,weak_,hw⟩ := weak_is y
  obtain ⟨e,ext,he⟩ := shared_is y
  rw [← wide] at obj sym
  simp only [KnownAddresses.target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,ite_true,num,
    bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,at_vec sym,absolute,defined,weak_,ext,
    bald_macho_ids.InputSymbolId.new,named]
  cases abs with
  | true => exact ⟨_,rfl⟩
  | false =>
    cases def_ with
    | false => exact tells.named id
    | true =>
      obtain ⟨k,s,sect,_⟩ := inside (hdef.mp rfl)
      rw [← wide] at sect
      simp only [at_vec sect,bind_ok]
      cases w <;> cases e <;> first | exact tells.moves o k _ | exact tells.named id

/-- The same for a section, by its number. -/
theorem known_section (tells : Tells K T) (obj : T.objects.val[o.val]? = some x) {r : Info} (names : ¬external r)
    {k : bald_macho_ids.InputSectionId} (is : number r = k.val + 1) {s : Sect} (sect : x.sections.val[k.val]? = some s) (low : s.addr.val < 2^62)
    {u : Std.U64} (known : KnownAddresses.target K T.objects T.object_names o r = ok (some u)) : reloc_target T o r = ok (.Ok u) := by
  obtain ⟨b,extern,hb⟩ := extern_is r
  have : b = false := by simpa using fun h => names (hb.mp h)
  subst this
  obtain ⟨n,num,hn⟩ := number_is r
  obtain ⟨i,ord,vi⟩ := ordinal (hn.trans is)
  have : i = k := UScalar.eq_of_val_eq vi
  subst this
  have has : Has T o.val i.val s := ⟨x,obj,sect⟩
  have obj' := obj
  rw [← wide] at obj sect
  simp only [KnownAddresses.target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,Bool.false_eq_true,ite_false,num,ord,
    core.option.Try.branch,bald_macho_ids.InputSectionId.index,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
    show (alloc.vec.Vec.deref x.sections).val = x.sections.val by simp [alloc.vec.Vec.deref],sect] at known
  obtain ⟨s',b,has',went,_,_,at_⟩ := tells.moved o i s _ _ has (Nat.le_refl _) low known
  have : s' = s := by
    obtain ⟨x',o',e'⟩ := has'
    obtain ⟨x'',o'',e''⟩ := has
    rw [o'] at o''; cases o''; rw [e'] at e''; cases e''; rfl
  subst this
  rw [Nat.sub_self,Nat.add_zero] at at_
  obtain ⟨u',run,same⟩ := (section_is obj' names is).1 b went
  rw [run,UScalar.eq_of_val_eq (same.trans at_.symm)]

theorem section_total (tells : Tells K T) (obj : T.objects.val[o.val]? = some x) {r : Info} (names : ¬external r)
    {k : bald_macho_ids.InputSectionId} (is : number r = k.val + 1) {s : Sect} (sect : x.sections.val[k.val]? = some s) :
    ∃ a, KnownAddresses.target K T.objects T.object_names o r = ok a := by
  obtain ⟨b,extern,hb⟩ := extern_is r
  have : b = false := by simpa using fun h => names (hb.mp h)
  subst this
  obtain ⟨n,num,hn⟩ := number_is r
  obtain ⟨i,ord,vi⟩ := ordinal (hn.trans is)
  have : i = k := UScalar.eq_of_val_eq vi
  subst this
  rw [← wide] at obj sect
  simp only [KnownAddresses.target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,Bool.false_eq_true,ite_false,num,ord,
    core.option.Try.branch,bald_macho_ids.InputSectionId.index,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,
    show (alloc.vec.Vec.deref x.sections).val = x.sections.val by simp [alloc.vec.Vec.deref],sect]
  exact tells.moves o i _

/-- The object's own copy of a symbol that it defines, for unwind records. -/
theorem known_own (tells : Tells K T) {i : Std.U32} {y : Entry} (row : Row T o x i y) (seven : type y = 7) {r : Info} (names : external r)
    (is : number r = i.val) : ∃ a, KnownAddresses.own_target K T.objects T.object_names o r = ok a ∧
      ∀ u, a = some u → own_reloc_target T o r = ok (.Ok u) := by
  obtain ⟨obj,sym,_,inside⟩ := row
  obtain ⟨k,s,sect,has,start,small⟩ := inside seven
  obtain ⟨b,extern,hb⟩ := extern_is r
  obtain ⟨n,num,hn⟩ := number_is r
  have : n = i := UScalar.eq_of_val_eq (hn.trans is)
  subst this
  have : b = true := hb.mpr names
  subst this
  obtain ⟨def_,defined,hdef⟩ := defined_is y
  have : def_ = true := hdef.mpr seven
  subst this
  obtain ⟨a,moved⟩ := tells.moves o k y.n_value
  have obj' := obj
  have sym' := sym
  have sect' := sect
  rw [← wide] at obj sym sect
  refine ⟨a,?_,fun u h => ?_⟩
  · simp only [KnownAddresses.own_target,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,extern,ite_true,num,
      bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,at_vec sym,defined,at_vec sect,moved]
  · subst h
    obtain ⟨u',run,same⟩ := own_is obj' sym' seven sect' names is (tells.moved o k s _ _ has start small moved)
    rw [run,UScalar.eq_of_val_eq same]

#print axioms known_own
#print axioms known_symbol
#print axioms known_section

end MachoKnown
