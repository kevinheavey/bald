import GcRings

/-! Stage 82: section GC reads the parsed files of stage 79. Aeneas translates a type once for each crate, so that the two are related field by field. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_mark.bald_gc_closure (GcGraphView)
open SymbolEdge (homeOf home target)
open GraphEdges ScanSection
variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_gc_mark.Foreign τ]

/-- The same parsed file in the two translations, as far as section GC reads its tables. -/
structure Twin (u : bald_output_apply_types.bald_input_types.ObjectFile (σ := σ)) (obj : GcFile τ) : Prop where
  sections : List.Forall₂ (fun h k => h.sh_type.val = k.sh_type.val ∧ h.sh_flags.val = k.sh_flags.val ∧ h.sh_link.val = k.sh_link.val)
    u.sections.val obj.sections.val
  symbols : u.symbols.val.map (·.st_shndx.val) = obj.symbols.val.map (·.st_shndx.val)
  extended : u.shndx_ext.val.map (·.val) = obj.shndx_ext.val.map (·.val)
  first : u.first_global.val = obj.first_global.val
  groups : u.comdat_groups.val.map (fun g => g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val)) =
    obj.comdat_groups.val.map (fun g => g.members.val.map (fun m => (show Aeneas.Std.U32 from m).val))

variable {u : bald_output_apply_types.bald_input_types.ObjectFile (σ := σ)} {obj : GcFile τ}

private theorem slice_get {α : Type} {s : Aeneas.Std.Slice α} {i : Aeneas.Std.Usize} {x : α} (h : Aeneas.Std.Slice.index_usize s i = .ok x) :
    s.val[i.val]? = some x := ScanFrames.indexed h

private theorem escape_value : bald_output_apply_types.bald_elf_types.SHN_XINDEX.val = 0xffff := by
  unfold bald_output_apply_types.bald_elf_types.SHN_XINDEX; rfl

/-- The section that section GC finds for a symbol is the one that stage 79 says. -/
theorem Twin.home (t : Twin u obj) {x : bald_output_apply_types.bald_elf_abi.Sym} {v : Aeneas.Std.Usize} {k : Aeneas.Std.U32} (row : u.symbols.val[v.val]? = some x)
    (ran : u.sym_shndx v = .ok k) {n : Nat} (some_ : n ≠ 0) (few : n < 2^32) : homeOf obj v.val = some n ↔ index x k.val = n := by
  obtain ⟨y,there,same⟩ : ∃ y, obj.symbols.val[v.val]? = some y ∧ y.st_shndx.val = x.st_shndx.val := by
    have := congrArg (·[v.val]?) t.symbols
    simp only [List.getElem?_map,row,Option.map_some] at this
    obtain ⟨y,at_,is⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨y,at_,is⟩
  have ext : (obj.shndx_ext.val[v.val]?).map (·.val) = (u.shndx_ext.val[v.val]?).map (·.val) := by
    have := congrArg (·[v.val]?) t.extended
    simpa only [List.getElem?_map] using this.symm
  unfold homeOf SymbolEdge.home
  rw [there]
  simp only [Option.bind_some,same,ext]
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx at ran
  obtain ⟨x',load,ran⟩ := PartialLoop.bound ran
  obtain rfl := Option.some.inj (row.symm.trans (slice_get load))
  have escape : x.st_shndx = bald_output_apply_types.bald_elf_types.SHN_XINDEX ↔ x.st_shndx.val = 0xffff :=
    ⟨fun e => by rw [e]; exact escape_value,fun e => Aeneas.Std.UScalar.eq_of_val_eq (by rw [e]; exact escape_value.symm)⟩
  unfold index
  by_cases far : x.st_shndx.val = 0xffff
  · rw [ite_eq_left (escape.mpr far)] at ran
    rw [ite_eq_left far,slice_get ran,ite_eq_right (by omega)]
    simp
  · rw [ite_eq_right (fun h => far (escape.mp h)),Aeneas.Std.Result.ok.injEq] at ran
    have k_ : k.val = x.st_shndx.val := by rw [← ran]; simp
    rw [ite_eq_right far,k_]
    by_cases high : 0xff00 ≤ x.st_shndx.val
    · rw [ite_eq_left (.inr high),ite_eq_left ⟨high,far⟩]
      constructor
      · intro h; cases h
      · intro h; omega
    · rw [ite_eq_right (show ¬(0xff00 ≤ x.st_shndx.val ∧ x.st_shndx.val ≠ 0xffff) from fun h => high h.1)]
      by_cases zero : x.st_shndx.val = 0
      · rw [ite_eq_left (.inl zero),zero]
        constructor
        · intro h; cases h
        · intro h; omega
      · rw [ite_eq_right (by omega)]
        simp

/-- What `Listed` asks of groups and headers follows from stage 79. The rest is about the list of sections with SHF_LINK_ORDER. -/
theorem Twin.listed (t : Twin u obj) {look : Lookup} {p : Parsed σ} {old : ByteArray} {f : FileInfo} (is : p.file = u) (reads : ReadsTables p old f)
    (indexed : Indexed look p old f) (machine : obj.e_machine.val ≠ 40)
    (ordered : ∀ i, (∃ n ∈ obj.link_order_sections.val, n.val = i) ↔ ∃ s, f.sections[i]? = some s ∧ s.flags &&& 0x80 ≠ 0)
    (asks : obj.may_have_link_order = true ↔ obj.link_order_sections.val ≠ [])
    (links : ∀ s ∈ f.sections.toList, s.flags &&& 0x80 ≠ 0 → s.link < f.sections.size) (few : obj.link_order_sections.val.length < 2^32) :
    Listed obj old f := by
  subst is
  refine ⟨?_,?_,machine,ordered,asks,links,few⟩
  · have one := reads.sections
    have two := t.sections
    rw [List.forall₂_iff_get] at one two ⊢
    refine ⟨two.1.symm.trans one.1,fun i h h' => ?_⟩
    have a := one.2 i (by omega) h'
    have b := two.2 i (by omega) h
    exact ⟨b.2.1.symm.trans a.flags,b.2.2.symm.trans a.link⟩
  · rw [← t.groups]
    have := indexed.groups
    clear indexed
    revert this
    generalize p.file.comdat_groups.val = gs
    generalize f.sections.toList.filter _ = ts
    intro h
    induction h with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons,List.map_cons,ih]; congr 1; exact one.members

variable {raw : List ByteArray} {us : List (Parsed σ)} {b : Binding σ}

/-- Where a global symbol of a file leads: to the section that its definition names, in the file of the definition. -/
def GoesTo (objs : List (GcFile τ)) (us : List (Parsed σ)) (b : Binding σ) (file : Nat) (goes : Nat → Option GcSection) : Prop :=
  ∀ sym t, goes sym = some t ↔ ∃ g s obj, b.of us file sym = some g ∧ g.def = .Section s ∧ objs[s.file.val]? = some obj ∧
    t.file.val = s.file.val ∧ homeOf obj s.sym.val = some t.section.val

/-- All files of the link in the two translations. -/
def Twins (us : List (Parsed σ)) (objs : List (GcFile τ)) : Prop := List.Forall₂ (fun p obj => Twin p.file obj) us objs

theorem Twins.at (h : Twins us objs) {k : Nat} {p : Parsed σ} (here : us[k]? = some p) : ∃ obj : GcFile τ, objs[k]? = some obj ∧ Twin p.file obj := by
  have lt := (List.getElem?_eq_some_iff.mp here).choose
  have len := h.length_eq
  have := (List.forall₂_iff_get.mp h).2 k lt (by omega)
  simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp here).choose_spec] at this
  exact ⟨_,List.getElem?_eq_getElem (by omega),this⟩

private theorem word32 {n : Nat} (h : n < 2^32) : ∃ x : Aeneas.Std.U32, x.val = n := ⟨⟨BitVec.ofNat 32 n⟩,Nat.mod_eq_of_lt h⟩

/-- `found` in `Tabled1`: section GC follows a symbol to where stage 81 says that it leads. -/
theorem Twins.found {objs : List (GcFile τ)} (h : Twins us objs) {file : GcFileId} {goes : Nat → Option GcSection} (bound : GoesTo objs us b file.val goes)
    (few : us.length < 2^32)
    {obj : GcFile τ} (here : objs[file.val]? = some obj)
    (small : ∀ p ∈ us, p.file.sections.val.length < 2^31) {sym : Nat} (inside : sym < obj.symbols.val.length) {n : Place}
    (leads : Leads us b file.val sym n) (real : Real us n) (some_ : n.2 ≠ 0) :
    ∃ w t, target obj sym = some w ∧ Word file goes w t ∧ spot t = n := by
  have low : n.1 < us.length ∧ n.2 < 2^31 := by
    obtain ⟨q,at_,inside⟩ := real
    have := small q (List.mem_of_getElem? at_)
    exact ⟨(List.getElem?_eq_some_iff.mp at_).choose,by omega⟩
  cases leads with
  | @own p x v k parsed loc row v_ ran =>
    obtain ⟨obj',here',twin⟩ := h.at parsed
    obtain rfl := Option.some.inj (here.symm.trans here')
    rw [← v_] at row
    have home := (twin.home row ran some_ (by dsimp only at low ⊢; omega)).mpr rfl
    dsimp only at low some_ ⊢
    obtain ⟨sec,is⟩ := word32 (n := index x k.val) (by omega)
    refine ⟨index x k.val,⟨file,sec⟩,?_,?_,by rw [spot,is]⟩
    · unfold target
      rw [ite_eq_right (by omega),ite_eq_right (by rw [← twin.first]; omega),← v_]
      exact home
    · unfold Word
      rw [ite_eq_right (by omega)]
      exact ⟨rfl,is⟩
  | @global g s p x v k bound_ def_ parsed row v_ ran =>
    obtain ⟨obj',there,twin⟩ := h.at parsed
    rw [← v_] at row
    have home := (twin.home row ran some_ (by dsimp only at low ⊢; omega)).mpr rfl
    dsimp only at low some_ ⊢
    obtain ⟨sec,is⟩ := word32 (n := index x k.val) (by omega)
    obtain ⟨fi,fi_⟩ := word32 (n := s.file.val) (by omega)
    obtain ⟨p₀,at₀⟩ : ∃ p₀, us[file.val]? = some p₀ := by
      have := (List.getElem?_eq_some_iff.mp here).choose
      exact ⟨_,List.getElem?_eq_getElem (by rw [h.length_eq]; exact this)⟩
    obtain ⟨obj'',here',twin'⟩ := h.at at₀
    obtain rfl := Option.some.inj (here.symm.trans here')
    have after : obj.first_global.val ≤ sym := by
      unfold Binding.of at bound_
      rw [at₀] at bound_
      simp only [Option.bind_eq_bind,Option.bind_some] at bound_
      rw [← twin'.first]
      by_contra low
      rw [ite_eq_left (Nat.lt_of_not_le low)] at bound_
      cases bound_
    refine ⟨2^31 + sym,⟨fi,sec⟩,?_,?_,by rw [spot,is,fi_]⟩
    · unfold target
      rw [ite_eq_right (by omega),ite_eq_left after]
    · unfold Word
      rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
      exact (bound sym _).mpr ⟨g,s,obj',bound_,def_,there,fi_,by rw [← v_,is]; exact home⟩

private theorem Twin.shown (t : Twin u obj) {p : Parsed σ} {old : ByteArray} {f : FileInfo} (is : p.file = u) (reads : ReadsTables p old f) {sym n : Nat}
    (at_ : homeOf obj sym = some n) (some_ : n ≠ 0) (few : n < 2^32) : ∃ x v k, u.symbols.val[sym]? = some x ∧ v.val = sym ∧ u.sym_shndx v = .ok k ∧ index x k.val = n := by
  subst is
  have inside : sym < p.file.symbols.val.length := by
    have := congrArg List.length t.symbols
    simp only [List.length_map] at this
    rw [this]
    unfold homeOf at at_
    obtain ⟨y,there,_⟩ := Option.bind_eq_some_iff.mp at_
    exact (List.getElem?_eq_some_iff.mp there).choose
  have row : p.file.symbols.val[sym]? = some p.file.symbols.val[sym] := List.getElem?_eq_getElem inside
  have row' : f.symbols[sym]? = some (f.symbols[sym]'(by rw [← reads.symbols.1]; exact inside)) := Array.getElem?_eq_getElem _
  obtain ⟨v,k,rfl,ran,_⟩ := (reads.symbols.2 sym _ _ row row').sect
  exact ⟨_,v,k,row,rfl,ran,(t.home row ran some_ few).mp at_⟩

/-- `leads` in `Tabled1`: section GC follows a symbol nowhere else. -/
theorem Twins.leads {objs : List (GcFile τ)} (h : Twins us objs) (reads : ∀ p ∈ us, ∃ old f, ReadsTables p old f) {file : GcFileId}
    {goes : Nat → Option GcSection} (bound : GoesTo objs us b file.val goes) {obj : GcFile τ} (here : objs[file.val]? = some obj)
    (sound : ScanRows.Sound obj) {sym w : Nat} {t : GcSection} (some_ : t.section.val ≠ 0) (way : target obj sym = some w) (word : Word file goes w t) :
    Leads us b file.val sym (spot t) := by
  have wide : t.section.val < 2^32 := (show Aeneas.Std.U32 from t.section).bv.isLt
  unfold target at way
  split at way
  · cases way
  split at way
  · rename_i global
    obtain rfl := Option.some.inj way
    unfold Word at word
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left] at word
    obtain ⟨g,s,obj',bound_,def_,there,file_,at_⟩ := (bound sym t).mp word
    obtain ⟨p,parsed⟩ : ∃ p, us[s.file.val]? = some p := by
      have := (List.getElem?_eq_some_iff.mp there).choose
      exact ⟨_,List.getElem?_eq_getElem (by rw [h.length_eq]; exact this)⟩
    obtain ⟨obj'',there',twin⟩ := h.at parsed
    obtain rfl := Option.some.inj (there.symm.trans there')
    obtain ⟨old,f,reads⟩ := reads p (List.mem_of_getElem? parsed)
    obtain ⟨x,v,k,row,v_,ran,is⟩ := twin.shown rfl reads at_ some_ wide
    rw [spot,file_,← is]
    exact .global bound_ def_ parsed row v_ ran
  · rename_i loc
    unfold Word at word
    rw [ite_eq_right (Nat.not_le_of_lt (sound.sections sym w way))] at word
    obtain ⟨rfl,rfl⟩ := word
    obtain ⟨p,parsed⟩ : ∃ p, us[t.file.val]? = some p := by
      have := (List.getElem?_eq_some_iff.mp here).choose
      exact ⟨_,List.getElem?_eq_getElem (by rw [h.length_eq]; exact this)⟩
    obtain ⟨obj'',there',twin⟩ := h.at parsed
    obtain rfl := Option.some.inj (here.symm.trans there')
    obtain ⟨old,f,reads⟩ := reads p (List.mem_of_getElem? parsed)
    obtain ⟨x,v,k,row,v_,ran,is⟩ := twin.shown rfl reads way some_ wide
    rw [spot,← is]
    exact .own parsed (by rw [twin.first]; omega) row v_ ran

#print axioms Twins.leads
#print axioms Twin.home
#print axioms Twin.listed
#print axioms Twins.found
end BaldStage
