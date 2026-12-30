import MachoCutSymbols

/-! **Where `split_object` cuts an object, for the Lean linker.** -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open MachoInput (Orderly Ready sectionOf held)
open MachoLink.Bald (Held Proposed Parts CutFrom Cuttable Starts large Pairs)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- **All offsets that Bald proposes** are at a record or at a symbol. -/
theorem offsets_ok {o : MachoObject} {narrow} {old : Slice MachoSection} {keep : Slice Bool} {large_ cuts} (ready : Ready { o with sections := ⟨old⟩ }) (h : offsets.offsets o narrow old keep large_ = ok cuts) :
    Each (Fine o ⟨old⟩ keep.val) cuts.val := by
  unfold offsets.offsets at h
  try dsimp only at h
  peel h with cuts0 e1
  have none_ : Each (Fine o ⟨old⟩ keep.val) cuts0.val := by
    intro k cs hk c m
    rw [filled (fresh_copy _) e1] at hk
    obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hk)).2
    simp [alloc.vec.Vec.new] at m
  peel h with cuts1 e2
  have first_ : Each (Fine o ⟨old⟩ keep.val) cuts1.val := by
    cases narrow with
    | none => cases same e2; exact none_
    | some n =>
      try dsimp only at e2
      two e2 with s back e3
      cases same e3
      peel e2 with s1 e4
      cases same e2
      exact weak_ok ready none_ e4
  peel h with it e3
  cases same e3
  peel h with it e3
  cases same e3
  peel h with cuts2 e4
  have second_ : Each (Fine o ⟨old⟩ keep.val) cuts2.val := by
    unfold offsets.offsets_loop at e4
    refine loop_ok (Inv := fun x => (∃ k, Before old k x.1) ∧ Each (Fine o ⟨old⟩ keep.val) x.2.val) (left := fun x => old.val.length - x.1.count.val) (Post := fun x => Each _ x.val) ?_ ?_ _ _ ⟨⟨0,rfl,rfl⟩,first_⟩ e4
    · rintro ⟨it,cs⟩ ⟨it',cs'⟩ ⟨⟨k,at_⟩,before⟩ run
      dsimp only at at_ before ⊢
      unfold offsets.offsets_loop.body at run
      two run with o1 it1 step
      rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,s,rfl,hi,hs,next⟩
      · cases same run
      have less : old.val.length - it1.count.val < old.val.length - it.count.val := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        rw [next.2,at_.2]; omega
      try dsimp only at run
      peel run with b e5
      rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
      · cases same run; exact ⟨⟨⟨_,next⟩,before⟩,less⟩
      two run with v back e6
      peel run with v1 e7
      cases same run
      obtain ⟨here,there⟩ := opened_vec e6
      have kept := entry e5
      have : b = false := by simpa using no
      subst this
      refine ⟨⟨⟨_,next⟩,before.put here ((records_ok (ready.sections s (List.mem_of_getElem? hs)) e7).mono fun c edge => ⟨edge.proposed ?_,kept⟩) (there _)⟩,less⟩
      show (old.val.map _)[_]? = _
      rw [List.getElem?_map,hi,hs]; rfl
    · rintro ⟨it,cs⟩ cs' ⟨⟨k,at_⟩,before⟩ run
      dsimp only at at_ before ⊢
      unfold offsets.offsets_loop.body at run
      two run with o1 it1 step
      rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,s,rfl,hi,hs,next⟩
      · cases same run; exact before
      exfalso
      try dsimp only at run
      peel run with b e5
      rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
      · cases same run
      two run with v back e6
      peel run with v1 e7
      cases same run
  have last {all : Bool} (h : (do
      let (s, back) ← lift (alloc.vec.Vec.deref_mut cuts2)
      let s1 ← offsets.symbol_cuts o all old keep s
      ok (back s1)) = ok cuts) : Each (Fine o ⟨old⟩ keep.val) cuts.val := by
    two h with s back e5
    cases same e5
    peel h with s1 e6
    cases same h
    exact symbol_cuts_ok ready second_ e6
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · exact last h
  · rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · exact last h
    · cases same h; exact second_

/-- A section that isn't kept whole may be cut. -/
def Open (sub : Bool) (old : List MachoSection) (keep : List Bool) : Prop := ∀ (k : Nat) s, keep[k]? = some false → old[k]? = some s → offsets.is_whole s sub = ok false

/-- **Which sections Bald cuts.** The Lean linker divides these sections, except large zero-filled ones of an object that can't be divided. -/
theorem kept_ok {o : MachoObject} {old : Slice MachoSection} {lsda : Bool} {keep} (ready : Ready { o with sections := ⟨old⟩ }) (h : offsets.kept o old lsda = ok keep) :
    ∀ k : Nat, keep.val[k]? = some false → ∀ s, (held { o with sections := ⟨old⟩ }).sections[k]? = some s → Cuttable (held { o with sections := ⟨old⟩ }) s := by
  unfold offsets.kept at h
  peel h with i e1
  try dsimp only at h
  peel h with it e2
  cases same e2
  peel h with keep1 loop0
  generalize sub_ : (i != 0#u32) = sub at h loop0
  have atoms : (held { o with sections := ⟨old⟩ }).atoms = sub := by
    show (o.flags.val &&& 0x2000 != 0) = sub
    have v : i.val = o.flags.val &&& 0x2000 := by
      rw [← same e1,UScalar.val_and]; unfold bald_macho_types.MH_SUBSECTIONS_VIA_SYMBOLS; rfl
    rw [← sub_,← v,Bool.eq_iff_iff]
    simp only [bne_iff_ne,ne_eq,not_iff_not]
    exact ⟨fun e => UScalar.eq_of_val_eq e,fun e => by rw [e]; rfl⟩
  have open1 : Open sub old.val keep1.val := by
    unfold offsets.kept_loop0 at loop0
    refine loop_ok (Inv := fun x => x.1.slice = old ∧ x.2.val.length = x.1.i ∧ Open sub old.val x.2.val) (left := fun x => old.val.length - x.1.i) (Post := fun x => Open sub old.val x.val) ?_ ?_ _ _
      ⟨rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],fun k s e _ => by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new] at e⟩ loop0
    · rintro ⟨it,v⟩ ⟨it',v'⟩ ⟨own,long,before⟩ run
      dsimp only at own long before ⊢
      unfold offsets.kept_loop0.body at run
      two run with o1 it1 step
      rcases take_ok step with ⟨rfl,_⟩ | ⟨s,rfl,hs,rfl⟩
      · cases same run
      rw [own] at hs
      have lt := (List.getElem?_eq_some_iff.mp hs).1
      try dsimp only at run
      peel run with b e3
      two run with it2 b1 e4
      peel run with v1 push
      cases same run
      have shape : it' = ⟨it.slice,it.i+1⟩ ∧ (b1 = false → b = false) := by
        rcases tested e4 with ⟨yes,e4⟩ | ⟨no,e4⟩
        · cases same e4; exact ⟨rfl,fun e => by cases e⟩
        · peel e4 with b2 e5
          cases same e4; exact ⟨rfl,fun _ => by simpa using no⟩
      obtain ⟨rfl,imp⟩ := shape
      refine ⟨⟨own,by rw [MachoInput.pushed push,List.length_append,long]; rfl,fun k s1 hk hs1 => ?_⟩,by dsimp only; omega⟩
      rw [MachoInput.pushed push] at hk
      by_cases old_ : k < v.val.length
      · rw [List.getElem?_append_left old_] at hk; exact before k s1 hk hs1
      · rw [List.getElem?_append_right (by omega)] at hk
        have := (List.getElem?_eq_some_iff.mp hk).1
        have : k = it.i := by simp at this; omega
        subst this
        rw [hs] at hs1; cases hs1
        rw [long,Nat.sub_self] at hk
        cases hk
        rw [imp rfl] at e3; exact e3
    · rintro ⟨it,v⟩ v' ⟨own,long,before⟩ run
      dsimp only at own long before ⊢
      unfold offsets.kept_loop0.body at run
      two run with o1 it1 step
      rcases take_ok step with ⟨rfl,_⟩ | ⟨s,rfl,hs,rfl⟩
      · cases same run; exact before
      try dsimp only at run
      peel run with b e3
      two run with it2 b1 e4
      peel run with v1 push
      cases same run
  have open2 : Open sub old.val keep.val := by
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    rotate_left
    · cases same h; exact open1
    peel h with it e3
    cases same e3
    peel h with it e3
    cases same e3
    unfold offsets.kept_loop1 at h
    refine loop_ok (Inv := fun x => (∃ k, Before o.symbols.deref k x.1) ∧ Open sub old.val x.2.val) (left := fun x => o.symbols.deref.val.length - x.1.count.val) (Post := fun x => Open sub old.val x.val) ?_ ?_ _ _ ⟨⟨0,rfl,rfl⟩,open1⟩ h
    · rintro ⟨it,v⟩ ⟨it',v'⟩ ⟨⟨k,at_⟩,before⟩ run
      dsimp only at at_ before ⊢
      unfold offsets.kept_loop1.body at run
      two run with o1 it1 step
      rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,y,rfl,hi,hy,next⟩
      · cases same run
      have less : o.symbols.deref.val.length - it1.count.val < o.symbols.deref.val.length - it.count.val := by
        have := (List.getElem?_eq_some_iff.mp hy).1
        rw [next.2,at_.2]; omega
      try dsimp only at run
      peel run with b e3
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run; exact ⟨⟨⟨_,next⟩,before⟩,less⟩
      peel run with b1 e4
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run; exact ⟨⟨⟨_,next⟩,before⟩,less⟩
      peel run with p e5
      peel run with si e6
      peel run with s e7
      peel run with b2 e8
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run; exact ⟨⟨⟨_,next⟩,before⟩,less⟩
      peel run with b3 e9
      two run with u back e10
      cases same run
      obtain ⟨here,there⟩ := opened_vec e10
      refine ⟨⟨⟨_,next⟩,fun j s1 hj hs1 => ?_⟩,less⟩
      rw [there,ParseRun.put (List.getElem?_eq_some_iff.mp here).1] at hj
      split at hj
      · rename_i e
        cases hj; subst e
        rw [entry e7] at hs1; cases hs1
        exact e9
      · exact before j s1 hj hs1
    · rintro ⟨it,v⟩ v' ⟨⟨k,at_⟩,before⟩ run
      dsimp only at at_ before ⊢
      unfold offsets.kept_loop1.body at run
      two run with o1 it1 step
      rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,y,rfl,hi,hy,next⟩
      · cases same run; exact before
      exfalso
      try dsimp only at run
      peel run with b e3
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run
      peel run with b1 e4
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run
      peel run with p e5
      peel run with si e6
      peel run with s e7
      peel run with b2 e8
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run
      peel run with b3 e9
      two run with u back e10
      cases same run
  intro k hk t ht
  have ht : (old.val.map (sectionOf o.data.val))[k]? = some t := ht
  rw [List.getElem?_map] at ht
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp ht
  exact whole_ok (H := held { o with sections := ⟨old⟩ }) (ready.sections s (List.mem_of_getElem? hs)) (by rw [atoms]; exact open2 k s hk hs) rfl

/-- Where a piece of Bald may start in section `k`: where an atom of the Lean linker does. Two kinds of offsets are exceptions. A label at the end of a section has an empty piece of its own,
and a large zero-filled section is cut at its symbols even if the object's sections can't be divided. -/
def Atomic (h : Held) (atoms : _root_.Array (_root_.Array MachoLink.Atom)) (k c : Nat) : Prop :=
  ∃ s, h.sections[k]? = some s ∧ (c = s.size ∨ (large s ∧ h.atoms = false) ∨ Starts atoms k c)

omit [Calls σ] in
theorem _root_.MachoLink.Bald.CutFrom.mono {h : Held} {P Q : Nat → Nat → Prop} {x : Parts} (cut_ : CutFrom h P x) (imp : ∀ k c, c ≠ 0 → P k c → Q k c) : CutFrom h Q x :=
  { cut_ with cuts := fun k ps hk q m nz => imp k _ nz (cut_.cuts k ps hk q m nz) }

/-- **`split_object` cuts an object where the Lean linker does.** This holds for all five kinds of links, which cut more or less. -/
theorem split_ok {o o' : MachoObject} {lsda : Bool} {narrow} (ready : Ready o) {f : MachoLink.ObjectFile} (means : (held o).Means f) {atoms} (divided : f.divide = .ok atoms) (h : split_object lsda o narrow = ok o') :
    ∃ x : Parts, x.held = held o' ∧ x.home = o'.sym_sect.val.map (UScalar.val ·) ∧ CutFrom (held o) (Atomic (held o) atoms) x := by
  unfold split_object at h
  try dsimp only at h
  peel h with it e1
  two h with large_ u e2
  peel h with b e3
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  rotate_left
  · cases same h; exact uncut (sorted ready) _
  two h with old none_ e4
  have : old = o.sections := by
    unfold core.mem.take at e4
    peel e4 with fresh e5
    cases same e4; rfl
  subst this
  peel h with keep e5
  peel h with cuts e6
  rw [deref_is] at e5 e6
  have ready' : Ready { { o with sections := none_ } with sections := ⟨o.sections.slice⟩ } := ready
  have fine := offsets_ok (σ := σ) ready' e6
  have may := kept_ok (σ := σ) ready' e5
  rw [deref_is] at fine
  have fits : ∀ (k : Nat) (s : MachoSection) cs, o.sections.val[k]? = some s → cuts.val[k]? = some cs → ∀ c ∈ cs.val, c.val ≤ s.size.val := by
    intro k s cs hs hc c m
    obtain ⟨p,_⟩ := fine k cs hc c m
    exact p.inside (sectionOf o.data.val s) (by
      show (o.sections.val.map _)[k]? = _
      rw [List.getElem?_map,hs]; rfl)
  obtain ⟨x,e,home,cut_⟩ := cut_ok (o := { o with sections := none_ }) (old := o.sections) ready fits h
  refine ⟨x,e,home,cut_.mono ?_⟩
  rintro k c nz ⟨cs,hc,c,m,rfl⟩
  obtain ⟨p,kept⟩ := fine k cs hc c m
  obtain ⟨s,hs,where_⟩ := p.starts means divided (may k kept)
  exact ⟨s,hs,where_.resolve_left nz⟩

/-- **An object that Bald reads and splits.** For every section that both keep, each piece starts where an atom does and has the Lean linker's fixups in its range. -/
theorem read_split_ok (pods : MachoInput.Pods σ) {nm : Str} {d : Slice Std.U8} {o o' : MachoObject} {path : String} {f : MachoLink.ObjectFile} (read_ : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (LinkBytes.bytes d.val) = .ok f) (well : f.WellFormed) {atoms} (divided : f.divide = .ok atoms) {lsda : Bool} {narrow} (h : split_object lsda o narrow = ok o') :
    ∃ x : Parts, x.held = held o' ∧ x.home = o'.sym_sect.val.map (UScalar.val ·) ∧ CutFrom (held o) (Atomic (held o) atoms) x ∧
      ∀ (k : Nat) p ps, f.sections[k]? = some p → ¬MachoLink.Bald.debug p → x.pieces[k]? = some ps → ∀ q ∈ ps, ∃ rs fs, (held o').records[q.2.2]? = some rs ∧
        MachoLink.Bald.joined (held o').arch (held o').target none (rs.map MachoLink.Bald.raw) = .ok fs ∧
        Pairs (MachoLink.Bald.SameFixup f p x.pieces q.1) fs (p.fixups.toList.filter fun y => q.1 ≤ y.offset && y.offset < q.2.1) := by
  have means := MachoInput.parse_ok pods read_ lean
  obtain ⟨x,e,home,cut_⟩ := split_ok (MachoInput.parse_ready pods read_ lean) means divided h
  refine ⟨x,e,home,cut_,fun k p ps hp used hs q m => ?_⟩
  rw [← e]
  exact MachoLink.Bald.piece_fixups cut_ means well hp used hs m

#print axioms offsets_ok
#print axioms kept_ok
#print axioms read_split_ok
end MachoCut
