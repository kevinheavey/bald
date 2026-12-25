import LiveJoin
import SectionPins

/-! What `Marking` asks for can hold: every link that the reference reads has such tables. So `live_sound` is about real links, and
its assumptions leave out none of them. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The tables of the globals have no more rows than the files have global symbols. -/
def Short (us : List (Parsed σ)) (b : Binding σ) : Prop :=
  ∀ file sym g, b.of us file sym = some g → ∃ u : Parsed σ, us[file]? = some u ∧ sym < u.file.symbols.val.length

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part}

theorem Linking.reads_of (h : Linking x d raw us m b opt i ps) {file : Nat} {u : Parsed σ} (parsed : us[file]? = some u) :
    ∃ old f, Holds raw file old f ∧ Reads u old f := by
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨_,old,_,f,_,u',_,copy⟩ := h.copied members made (List.getElem?_eq_some_iff.mp parsed).choose
  obtain rfl := Option.some.inj (parsed.symm.trans copy.parsed)
  exact ⟨old,f,copy.holds,copy.reads⟩

theorem steady_of (h : Linking x d raw us m b opt i ps) {file : Nat} {old : ByteArray} {f : FileInfo} (holds : Holds raw file old f) :
    Edited.steady f = true := by
  obtain ⟨_,_,members,made⟩ := h.decoded.read
  exact (h.tidy members made holds).2.1

/-- The local symbols of each file come first. -/
theorem Linking.sorted (h : Linking x d raw us m b opt i ps) {file sym : Nat} {old : ByteArray} {f : FileInfo} (holds : Holds raw file old f)
    (low : sym < f.symbols.size) : orderedBindings f = true := by
  obtain ⟨_,_,members,made⟩ := h.decoded.read
  obtain ⟨_,_,g,_,there,copy,chosen⟩ := h.file members made holds
  obtain ⟨_,at_,_⟩ := copy.moved.symbols sym _ (Array.getElem?_eq_getElem low)
  exact (copy.moved.follows rfl).sorted (Nat.zero_lt_of_lt low) ((Sources.selected_sorted (reading_plain d) made there chosen copy.read).1 _
    (Array.getElem?_eq_some_iff.mp at_).choose)

/-- A symbol leads only to sections with contents. -/
theorem Linking.solid (h : Linking x d raw us m b opt i ps) {file sym : Nat} {n : Place} (leads : Leads us b file sym n) (real : Real us n)
    (some_ : n.2 ≠ 0) : Solid raw n := by
  have at_ {place : Nat} {u : Parsed σ} {y : bald_elf_abi.Sym} {v k} (parsed : us[place]? = some u) (row : u.file.symbols.val[v.val]? = some y)
      (ran : u.file.sym_shndx v = .ok k) (real : Real us (place,index y k.val)) (some_ : index y k.val ≠ 0) : Solid raw (place,index y k.val) := by
    obtain ⟨old,f,holds,reads⟩ := h.reads_of parsed
    obtain ⟨u',parsed',inside⟩ := real
    obtain rfl := Option.some.inj (parsed.symm.trans parsed')
    have count : u.file.sections.val.length = f.sections.size := by simpa using reads.sections.length_eq
    have low : v.val < f.symbols.size := reads.symbols.1 ▸ (List.getElem?_eq_some_iff.mp row).choose
    obtain ⟨v',k',is,ran',eq⟩ := (reads.symbols.2 v.val y _ row (Array.getElem?_eq_getElem low)).sect
    obtain rfl : v = v' := Aeneas.Std.UScalar.eq_of_val_eq is.symm
    obtain rfl : k = k' := by simpa using ran.symm.trans ran'
    dsimp only at inside
    have few : f.sections.size < 2^32 := (numbered holds.2 (Array.getElem_mem_toList (xs := f.sections) (i := index y k.val) (by omega))).2.2
    have sect : (f.symbols[v.val]'low).sect = index y k.val := by
      split at eq
      · unfold LinkIndex.inputCommon at eq; omega
      · exact eq.symm
    have there : f.sections[index y k.val]? = some (f.sections[index y k.val]'(by omega)) := Array.getElem?_eq_getElem _
    have kept := Edited.steady_symbol (steady_of h holds) (Array.getElem_mem_toList low) (by rw [sect]; exact some_) (by rw [sect]; exact there)
    exact ⟨old,f,_,holds,Array.getElem_mem_toList _,Edited.read_sections holds.2 there,kept⟩
  cases leads with
  | own parsed _ row v_ ran => rw [← v_] at row; exact at_ parsed row ran real some_
  | global _ _ parsed row v_ ran => rw [← v_] at row; exact at_ parsed row ran real some_

theorem Shows.real (h : Linking x d raw us m b opt i ps) {n old f s called} (shows : Shows raw n old f s called) : Real us n := by
  have low := (List.getElem?_eq_some_iff.mp shows.holds.1).choose
  have parsed := List.getElem?_eq_getElem (l := us) (i := n.1) (by rw [h.reads.length_eq]; exact low)
  obtain ⟨old',f',holds,reads⟩ := h.reads_of parsed
  obtain ⟨rfl,rfl⟩ := shows.holds.same holds
  refine ⟨_,parsed,?_⟩
  have count : (us[n.1]'(by rw [h.reads.length_eq]; exact low)).file.sections.val.length = f.sections.size := by simpa using reads.sections.length_eq
  rw [count,← shows.index]
  exact (numbered holds.2 shows.here).1

private theorem Shows.lasting (h : Linking x d raw us m b opt i ps) {n old f s called} (shows : Shows raw n old f s called) : Edited.lasting s = true := by
  refine Edited.steady_scanned (steady_of h shows.holds) shows.here ?_
  have both : s.flags &&& 0x200082 &&& 2 = s.flags &&& 2 := by rw [Nat.and_assoc]; rfl
  have : s.flags &&& 0x200082 ≠ 0 := fun zero => shows.loaded (by rw [← both,zero]; rfl)
  simp [Edited.scanned,this]

open Classical in
/-- **For every link there are tables as `Marking` wants them**: the edges and roots are those that have a reason. -/
theorem Linking.marking (h : Linking x d raw us m b opt i ps) (short : Short us b) (words : List (List Nat)) :
    ∃ roots edges collectable live, Marking raw us b words roots edges collectable live := by
  let roots : Set Place := {n | Origin raw us b words n}
  let dead := Dead (fun n => b.dropped n.1 n.2 = true) (fun _ => True) (Marked roots (Edge raw us b)) (Describes raw)
  have row {file sym : Nat} {old : ByteArray} {f : FileInfo} {n : Place} (holds : Holds raw file old f) (leads : Leads us b file sym n) :
      ∃ y, f.symbols[sym]? = some y := by
    have known {u : Parsed σ} (parsed : us[file]? = some u) (low : sym < u.file.symbols.val.length) : ∃ y, f.symbols[sym]? = some y := by
      obtain ⟨old',f',holds',reads⟩ := h.reads_of parsed
      obtain ⟨rfl,rfl⟩ := holds.same holds'
      exact ⟨_,Array.getElem?_eq_getElem (by rw [← reads.symbols.1]; exact low)⟩
    cases leads with
    | own parsed _ row _ _ => exact known parsed (List.getElem?_eq_some_iff.mp row).choose
    | global bound _ _ _ _ _ =>
      obtain ⟨u,parsed,low⟩ := short _ _ _ bound
      exact known parsed low
  have scanned {s : Objects.Section} (loaded : s.flags &&& 2 ≠ 0) : Edited.scanned s = true := by
    have both : s.flags &&& 0x200082 &&& 2 = s.flags &&& 2 := by rw [Nat.and_assoc]; rfl
    have : s.flags &&& 0x200082 ≠ 0 := fun zero => loaded (by rw [← both,zero]; rfl)
    simp [Edited.scanned,this]
  refine ⟨roots,Edge raw us b,fun _ => True,fun a c => decide (¬(Real us (a,c) ∧ dead (a,c))),⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,fun _ _ e => e,fun _ o => o,⟨?_,?_⟩,fun _ _ _ _ _ _ _ _ => trivial⟩
  · intro file old f q s n holds mq rel ms info loaded plain bare sym mem some_ leads real nonzero
    obtain ⟨y,at_⟩ := row holds leads
    have on := scanned loaded
    exact .use holds mq rel ms (Edited.steady_scanned (steady_of h holds) ms on) info (Edited.followed_of_scanned on) plain mem some_ at_
      (.defined leads (h.solid leads real nonzero))
  · intro file old f t holds mt kind x mx y my
    exact .single (.group holds mt kind mx my)
  · intro file old f s holds ms order some_
    have steady := steady_of h holds
    obtain ⟨o,at_,lasts⟩ := Edited.steady_ordered steady ms order some_
    have on : Edited.scanned s = true := by
      have both : s.flags &&& 0x200082 &&& 0x80 = s.flags &&& 0x80 := by rw [Nat.and_assoc]; rfl
      have : s.flags &&& 0x200082 ≠ 0 := fun zero => order (by rw [← both,zero]; rfl)
      simp [Edited.scanned,this]
    exact .ordered holds ms (Edited.steady_scanned steady ms on) order
      ⟨old,f,o,holds,by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_,Edited.read_sections holds.2 at_,lasts⟩
  · intro file old f sym y n holds at_ global word leads real nonzero safe
    obtain ⟨w,mw,spelled⟩ := word
    exact .word (List.mem_append_left _ mw) holds at_ global spelled.1.symm (.defined leads (h.solid leads real nonzero))
  · intro n old f s called shows safe why
    have ls := shows.lasting h
    rcases why with keep | ⟨note,flags⟩ | array | start
    · exact .retained shows.holds shows.here shows.index ls (.inl keep)
    · exact .retained shows.holds shows.here shows.index ls (.inr ⟨note,by rw [flags]; rfl⟩)
    · exact .named shows.holds shows.here shows.index ls shows.named (SectionPins.within_name _ (SectionPins.covers_name _ (.inl array)))
    · refine .named shows.holds shows.here shows.index ls shows.named (SectionPins.within_name _ (SectionPins.covers_name _ (.inr ?_)))
      simp only [startup,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at start
      exact start.1
  · intro file old f q s sym y g x stop n old' f' s' holds mq rel ms info loaded plain bare mem some_ at_ global spelled _ _ word shows safe
    have on := scanned loaded
    exact .use holds mq rel ms (Edited.steady_scanned (steady_of h holds) ms on) info (Edited.followed_of_scanned on) plain mem some_ at_
      (.bound global shows (shows.lasting h) spelled.1.symm)
  · rintro n ⟨old,f,s,called,shows,_⟩
    have real := shows.real h
    simp [real,dead]
  · intro n none_
    simp [none_]

open Classical in
/-- **So a stage can do what `Marks` asks**, with and without section GC: under all of its conditions there is such an answer. -/
theorem marks_met (readable : Readable d) (reading : SameReading us raw) (unwrapped : x.finish.wrap = [])
    (bound : ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) (short : Short us b) :
    ∃ live, if d.request.gc then ∃ roots edges collectable, Marking raw us b (Spared.words d.request.options) roots edges collectable live
      else Swept (Loaded raw) (fun n => b.dropped n.1 n.2 = true) us live := by
  obtain ⟨i,ps,decoded⟩ := readable
  obtain ⟨same,names⟩ := bound _ _ _ .plain decoded
  have h : Linking x d raw us m b d.request.options i ps := ⟨same,reading,by rw [unwrapped]; rfl,decoded,names⟩
  cases gc : d.request.gc with
  | true =>
    obtain ⟨roots,edges,collectable,live,tables⟩ := h.marking short (Spared.words d.request.options)
    exact ⟨live,roots,edges,collectable,tables⟩
  | false =>
    refine ⟨fun a c => decide (¬(Real us (a,c) ∧ b.dropped a c = true)),?_,?_⟩
    · rintro n ⟨old,f,s,called,shows,_⟩
      simp [shows.real h]
    · intro n none_
      simp [none_]

#print axioms marks_met
#print axioms Linking.solid
#print axioms Linking.marking
end BaldStage
