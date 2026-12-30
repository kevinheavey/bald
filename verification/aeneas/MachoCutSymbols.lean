import MachoCutRecords

/-! Where Bald cuts a section at its symbols. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open MachoInput (Orderly Ready sectionOf rowOf pushed held)
open MachoLink.Bald (stringObjects Held Proposed)
open bald_macho_types (Nlist64)
open bald_macho_ids (InputSectionId)
open Stub (field)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A symbol lies `c` bytes into section `k`. -/
structure Lies (symbols : List Nlist64) (old : List MachoSection) (k c i : Nat) (y : Nlist64) (s : MachoSection) : Prop where
  symbol : symbols[i]? = some y
  home : old[k]? = some s
  plain : y.n_type.val &&& 0xe0 = 0
  kind : y.n_type.val &&& 0xe = 0xe
  divides : y.n_desc.val &&& 0x200 = 0
  sect : k = y.n_sect.val - 1
  low : s.addr.val ≤ y.n_value.val
  place : c = y.n_value.val - s.addr.val
  inside : c ≤ s.size.val

omit [Calls σ] in
theorem lies_ok {o : MachoObject} {old : Slice MachoSection} (ready : Ready { o with sections := ⟨old⟩ }) {index : Std.Usize} {r} (h : offsets.place o old index = ok r) :
    ∀ si off, r = some (si,off) → ∃ y s, Lies o.symbols.val old.val si.val off.val index.val y s := by
  unfold offsets.place at h
  peel h with y e1
  have hy := entry_vec e1
  peel h with b e2
  rcases tested h with ⟨_,h⟩ | ⟨no1,h⟩
  · cases same h; intro _ _ e; cases e
  peel h with b1 e3
  rcases tested h with ⟨yes2,h⟩ | ⟨_,h⟩
  rotate_left
  · cases same h; intro _ _ e; cases e
  peel h with i e4
  rcases tested h with ⟨_,h⟩ | ⟨no3,h⟩
  · cases same h; intro _ _ e; cases e
  peel h with p e5
  have hp := entry_vec e5
  peel h with si e6
  peel h with os e7
  have hs := got e7
  cases os with
  | none =>
    peel h with cf e8
    cases same e8
    cases same h; intro _ _ e; cases e
  | some s =>
  peel h with cf e8
  cases same e8
  try dsimp only at h
  peel h with oo e9
  cases oo with
  | none =>
    peel h with cf e10
    cases same e10
    cases same h; intro _ _ e; cases e
  | some off =>
  peel h with cf e10
  cases same e10
  try dsimp only at h
  have sub := U64.checked_sub_bv_spec y.n_value s.addr
  rw [same e9] at sub
  rcases tested h with ⟨le,h⟩ | ⟨_,h⟩
  rotate_left
  · cases same h; intro _ _ e; cases e
  cases same h
  intro si' off' e
  cases e
  have si_ : si.val = UScalar.val p := by
    unfold InputSectionId.index at e6
    rw [← same e6]; exact widened p
  have sect : UScalar.val p = y.n_sect.val - 1 := by
    have := ready.places
    obtain ⟨_,all⟩ := List.forall₂_iff_get.mp this
    have a := (List.getElem?_eq_some_iff.mp hy)
    have b := (List.getElem?_eq_some_iff.mp hp)
    have := all index.val a.1 b.1
    simpa [a.2,b.2] using this
  refine ⟨y,s,hy,hs,?_,(defined_ok e3).mp yes2,?_,si_.trans sect,sub.1,sub.2.1,le⟩
  · have := (stab_ok e2).not.mp no1
    simpa using this
  · have no3 : i = 0#u16 := UScalar.eq_of_val_eq (by simpa using no3)
    have := congrArg UScalar.val ((same e4).trans no3)
    rw [UScalar.val_and] at this
    unfold bald_macho_types.N_ALT_ENTRY at this
    exact this

omit [Calls σ] in
theorem Lies.proposed {o : MachoObject} {old : alloc.vec.Vec MachoSection} {k c i y s} (l : Lies o.symbols.val old.val k c i y s) (other : s.flags.val % 256 ∉ [2,3,4,0xe])
    (not : ¬stringObjects (sectionOf o.data.val s)) : Proposed (held { o with sections := old }) k c := by
  have at_ : (held { o with sections := old }).sections[k]? = some (sectionOf o.data.val s) := by
    show (old.val.map _)[k]? = _
    rw [List.getElem?_map,l.home]; rfl
  have row : (held { o with sections := old }).rows[i]? = some (rowOf (field o.data.val o.strtab_off.val o.strtab_len.val) y) := by
    show (o.symbols.val.map _)[i]? = _
    rw [List.getElem?_map,l.symbol]; rfl
  exact .symbol at_ row (by simp [MachoLink.Read.Row.stab,rowOf,l.plain]) l.kind l.divides l.sect l.low l.place l.inside other not

/-! ## All symbols -/

/-- Every offset in every list. -/
def Each (P : Nat → Nat → Prop) (cuts : List (alloc.vec.Vec Std.U64)) : Prop := ∀ k cs, cuts[k]? = some cs → ∀ c ∈ cs.val, P k c.val

theorem Each.put {P : Nat → Nat → Prop} {cuts cuts' : List (alloc.vec.Vec Std.U64)} (all : Each P cuts) {k : Nat} {u v} (at_ : cuts[k]? = some u) (added : Adds (P k) u v) (new : cuts' = cuts.set k v) : Each P cuts' := by
  subst new
  intro j cs h c m
  rw [ParseRun.put (List.getElem?_eq_some_iff.mp at_).1] at h
  split at h
  · rename_i e
    cases h; subst e
    exact (added c m).elim (all _ _ at_ c) id
  · exact all j cs h c m

theorem records_no {d : List Std.U8} {s : MachoSection} (good : Orderly d s) {b} (h : offsets.holds_records s = ok b) (no : ¬b = true) : s.flags.val % 256 ∉ [2,3,4,0xe] ∧ ¬stringObjects (sectionOf d s) := by
  unfold offsets.holds_records at h
  peel h with b1 e1
  rcases tested h with ⟨_,h⟩ | ⟨no1,h⟩
  · cases same h; exact absurd rfl no
  · have a := (literals_ok e1).not.mp no1
    exact ⟨a,fun w => no ((objects_ok good h).mpr ⟨w,a⟩)⟩

/-- The offsets that Bald proposes in the sections that it doesn't keep whole. -/
def Fine (o : MachoObject) (old : alloc.vec.Vec MachoSection) (keep : List Bool) (k c : Nat) : Prop := Proposed (held { o with sections := old }) k c ∧ keep[k]? = some false

omit [Calls σ] in
theorem symbol_cuts_ok {o : MachoObject} {all : Bool} {old : Slice MachoSection} {keep : Slice Bool} {cuts cuts' : Slice (alloc.vec.Vec Std.U64)} (ready : Ready { o with sections := ⟨old⟩ })
    (before : Each (Fine o ⟨old⟩ keep.val) cuts.val) (h : offsets.symbol_cuts o all old keep cuts = ok cuts') : Each (Fine o ⟨old⟩ keep.val) cuts'.val := by
  unfold offsets.symbol_cuts offsets.symbol_cuts_loop at h
  try dsimp only at h
  refine loop_ok (Inv := fun x => Each (Fine o ⟨old⟩ keep.val) x.2.val) (left := fun x => x.1.end.val - x.1.start.val) (Post := fun x => Each _ x.val) ?_ ?_ _ _ before h
  · rintro ⟨it,cs⟩ ⟨it',cs'⟩ before run
    dsimp only at before ⊢
    unfold offsets.symbol_cuts_loop.body at run
    two run with o1 it1 step
    rcases range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e,s⟩
    · cases same run
    try dsimp only at e s lt
    have less : it1.end.val - it1.start.val < it.end.val - it.start.val := by rw [e,s]; omega
    try dsimp only at run
    peel run with r placed
    have lies := lies_ok (o := o) ready placed
    cases r with
    | none => cases same run; exact ⟨before,less⟩
    | some p =>
      obtain ⟨si,off⟩ := p
      obtain ⟨y,s,lies⟩ := lies si off rfl
      try dsimp only at run
      have add {ms b5 v back v6} (e2 : Slice.index_usize old si = ok ms) (e3 : offsets.holds_records ms = ok b5) (no : ¬b5 = true) {b} (e1 : Slice.index_usize keep si = ok b) (cut_ : ¬b = true)
          (e4 : Slice.index_mut_usize cs si = ok (v,back)) (e5 : alloc.vec.Vec.push v off = ok v6) : Each (Fine o ⟨old⟩ keep.val) (back v6).val := by
        have hs := entry e2
        rw [lies.home] at hs; cases hs
        obtain ⟨other,not⟩ := records_no (d := o.data.val) (ready.sections s (List.mem_of_getElem? lies.home)) e3 no
        obtain ⟨here,there⟩ := opened e4
        have kept := entry e1
        have : b = false := by simpa using cut_
        subst this
        exact before.put here ((Adds.none _).push e5 ⟨lies.proposed other not,kept⟩) (there _)
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run; exact ⟨before,less⟩
      peel run with b3 e1
      rcases tested run with ⟨_,run⟩ | ⟨cut_,run⟩
      · cases same run; exact ⟨before,less⟩
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with ms e2
        peel run with b4 e3
        rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
        · cases same run; exact ⟨before,less⟩
        two run with v back e4
        peel run with v6 e5
        cases same run
        exact ⟨add e2 e3 no e1 cut_ e4 e5,less⟩
      · peel run with ms e2
        peel run with b4 e6
        rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        rotate_left
        · cases same run; exact ⟨before,less⟩
        peel run with b5 e3
        rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
        · cases same run; exact ⟨before,less⟩
        two run with v back e4
        peel run with v6 e5
        cases same run
        exact ⟨add e2 e3 no e1 cut_ e4 e5,less⟩
  · rintro ⟨it,cs⟩ cs' before run
    dsimp only at before ⊢
    unfold offsets.symbol_cuts_loop.body at run
    two run with o1 it1 step
    rcases range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e,s⟩
    · cases same run; exact before
    exfalso
    try dsimp only at run
    peel run with r placed
    cases r with
    | none => cases same run
    | some p =>
      obtain ⟨si,off⟩ := p
      try dsimp only at run
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      rotate_left
      · cases same run
      peel run with b3 e1
      rcases tested run with ⟨_,run⟩ | ⟨cut_,run⟩
      · cases same run
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with ms e2
        peel run with b4 e3
        rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
        · cases same run
        two run with v back e4
        peel run with v6 e5
        cases same run
      · peel run with ms e2
        peel run with b4 e6
        rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        rotate_left
        · cases same run
        peel run with b5 e3
        rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
        · cases same run
        two run with v back e4
        peel run with v6 e5
        cases same run

/-! ## Weak definitions -/

/-- Whether a record starts at an offset. -/
theorem starts_ok {d : Slice Std.U8} {s : MachoSection} (good : Orderly d.val s) {off : Std.U64} (h : offsets.starts_record d s off = ok true) (low : off.val ≠ 0) (inside : off.val ≤ s.size.val) :
    Edge (sectionOf d.val s) off.val ∨ s.flags.val % 256 ∉ [2,3,4,0xe] ∧ ¬stringObjects (sectionOf d.val s) := by
  have divides {a b : Std.U64} (h : core.num.U64.is_multiple_of a b = ok true) : b.val ∣ a.val := by
    unfold core.num.U64.is_multiple_of UScalar.is_multiple_of at h
    have := same h
    simp at this
    exact Nat.dvd_of_mod_eq_zero (by simpa using this)
  unfold offsets.starts_record at h
  peel h with t e1
  have t_ := type_is e1
  peel h with w e2
  rcases number_is e2 with ⟨w,rfl,m⟩ | ⟨rfl,m⟩
  · rw [t_] at m
    exact .inl (.number m (divides h) inside)
  try dsimp only at h
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · have two_ : s.flags.val % 256 = 2 := by rw [← t_,yes,cstring_is]
    obtain ⟨same_,room⟩ := contents_two good two_
    peel h with i1 a1
    cases same a1
    peel h with i2 a2
    cases same a2
    peel h with i3 a3
    peel h with i4 a4
    peel h with b a5
    have cast_ : (UScalar.cast .Usize off : Std.Usize).val = off.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := d.property; scalar_tac)
    have i3_ : i3.val = s.offset.val + off.val := by
      have : i3.val = (UScalar.cast .Usize s.offset : Std.Usize).val + (UScalar.cast .Usize off : Std.Usize).val := by
        first
          | exact plus a3
          | exact wrapped (m := Slice.len d) a3 (by rw [cast_,widened]; show _ ≤ d.val.length; omega)
      rw [this,cast_,widened]
    have i4_ : i4.val = i3.val - 1 := by
      have pos : (1#usize).val ≤ i3.val := by rw [i3_]; show 1 ≤ _; omega
      have : i4.val = i3.val - (1#usize).val := by diff a4 using pos
      exact this
    have zero : b = 0#u8 := by simpa using same h
    have at_ := entry a5
    subst zero
    refine .inl (After.edge good two_ ⟨by omega,by rw [MachoInput.field_length room]; exact inside,fun _ => ?_⟩)
    unfold field
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,← at_]
    congr 1; omega
  · peel h with b e3
    have other : s.flags.val % 256 ∉ [2,3,4,0xe] := by
      have : t.val ≠ 2 := fun e => no (UScalar.eq_of_val_eq (e.trans cstring_is.symm))
      rw [← t_]
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m ⊢
      omega
    rcases tested h with ⟨yes,h⟩ | ⟨no,_⟩
    · have which := (objects_ok good e3).mp yes
      exact .inl (.object which.2 which.1 (divides h) inside)
    · exact .inr ⟨other,fun w => no ((objects_ok good e3).mpr ⟨w,other⟩)⟩

abbrev Start := Std.U64 × Bool × Bool

theorem fold_ok {starts : Slice Start} {index offset weak external r} (h : offsets.around_loop0_loop0 starts index offset weak external = ok r) : index.val ≤ r.1.val := by
  unfold offsets.around_loop0_loop0 at h
  have up {i j : Std.Usize} (lt : i < Slice.len starts) (h : i + 1#usize = ok j ∨ lift (Std.Usize.wrapping_add i 1#usize) = ok j) : j.val = i.val + 1 := by
    have lt : i.val < (Slice.len starts).val := lt
    rcases h with h | h
    · rw [plus h]; rfl
    · rw [wrapped (m := Slice.len starts) h (by show _ + 1 ≤ _; omega)]; rfl
  refine loop_ok (Inv := fun x => index.val ≤ x.1.val) (left := fun x => (Slice.len starts).val - x.1.val) (Post := fun x => index.val ≤ x.1.val) ?_ ?_ _ _ (Nat.le_refl _) h
  · rintro ⟨i,w,x⟩ ⟨i',w',x'⟩ low run
    dsimp only at low ⊢
    unfold offsets.around_loop0_loop0.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    three run with i1 b b1 e1
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    two run with w1 x1 e2
    peel run with j e3
    cases same run
    have := up lt (by first | exact .inl e3 | exact .inr e3)
    have lt : i.val < (Slice.len starts).val := lt
    constructor <;> omega
  · rintro ⟨i,w,x⟩ ⟨i',w'⟩ low run
    dsimp only at low ⊢
    unfold offsets.around_loop0_loop0.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run; exact low
    three run with i1 b b1 e1
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run; exact low
    two run with w1 x1 e2
    peel run with j e3
    cases same run

/-- The cuts are among the offsets where something starts. -/
theorem around_ok {d : Slice Std.U8} {s : MachoSection} {starts : Slice Start} {cuts cuts'} (h : offsets.around d s starts cuts = ok cuts') :
    Adds (fun c => ∃ x ∈ starts.val, x.1.val = c ∧ x.1.val ≠ 0 ∧ offsets.starts_record d s x.1 = ok true) cuts cuts' := by
  unfold offsets.around offsets.around_loop0 at h
  let P (c : Nat) : Prop := ∃ x ∈ starts.val, x.1.val = c ∧ x.1.val ≠ 0 ∧ offsets.starts_record d s x.1 = ok true
  show Adds P cuts cuts'
  refine loop_ok (Inv := fun x => Adds P cuts x.1) (left := fun x => (Slice.len starts).val - x.2.2.val) (Post := fun x => Adds P cuts x) ?_ ?_ _ _ (.none _) h
  · rintro ⟨cs,w,i⟩ ⟨cs',w',i'⟩ adds run
    dsimp only at adds ⊢
    unfold offsets.around_loop0.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    three run with off b b1 e1
    have here := List.mem_of_getElem? (entry e1)
    peel run with j e2
    two run with i2 w1 e3
    have far : j.val ≤ i2.val := fold_ok e3
    have lt : i.val < (Slice.len starts).val := lt
    have j_ : j.val = i.val + 1 := by
      have : j.val = i.val + (1#usize).val := by
        first
          | exact plus e2
          | exact wrapped (m := Slice.len starts) e2 (by show _ + 1 ≤ _; omega)
      exact this
    have less : (Slice.len starts).val - i2.val < (Slice.len starts).val - i.val := by omega
    have add {cs1 : alloc.vec.Vec Std.U64} (no : (off != 0#u64) = true) {b2 : Bool} (e4 : offsets.starts_record d s off = ok b2) (yes : b2 = true) (e5 : alloc.vec.Vec.push cs off = ok cs1) :
        Adds (fun c => ∃ x ∈ starts.val, x.1.val = c ∧ x.1.val ≠ 0 ∧ offsets.starts_record d s x.1 = ok true) cuts cs1 := by
      subst yes
      exact adds.push e5 ⟨_,here,rfl,fun e => by rw [show off = 0#u64 from UScalar.eq_of_val_eq e] at no; simp at no,e4⟩
    rcases tested run with ⟨no,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run; exact ⟨adds,less⟩
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with b2 e4
      rcases tested run with ⟨yes,run⟩ | ⟨_,run⟩
      · peel run with cs1 e5
        cases same run; exact ⟨add no e4 yes e5,less⟩
      · cases same run; exact ⟨adds,less⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with b2 e4
        rcases tested run with ⟨yes,run⟩ | ⟨_,run⟩
        · peel run with cs1 e5
          cases same run; exact ⟨add no e4 yes e5,less⟩
        · cases same run; exact ⟨adds,less⟩
      · cases same run; exact ⟨adds,less⟩
  · rintro ⟨cs,w,i⟩ cs' adds run
    dsimp only at adds ⊢
    unfold offsets.around_loop0.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run; exact adds
    exfalso
    three run with off b b1 e1
    peel run with j e2
    two run with i2 w1 e3
    rcases tested run with ⟨no,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · peel run with b2 e4
      rcases tested run with ⟨yes,run⟩ | ⟨_,run⟩
      · peel run with cs1 e5
        cases same run
      · cases same run
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with b2 e4
        rcases tested run with ⟨yes,run⟩ | ⟨_,run⟩
        · peel run with cs1 e5
          cases same run
        · cases same run
      · cases same run

/-- What starts at each offset in a list is a symbol in a section that isn't kept whole. -/
def Known (o : MachoObject) (old : List MachoSection) (keep : List Bool) (k : Nat) (x : Start) : Prop :=
  (∃ i y s, Lies o.symbols.val old k x.1.val i y s) ∧ keep[k]? = some false

theorem start_ok {o : MachoObject} {narrow} {old : Slice MachoSection} {keep : Slice Bool} (ready : Ready { o with sections := ⟨old⟩ }) {index : Std.Usize} {r} (h : offsets.start o narrow old keep index = ok r) :
    ∀ si x, r = some (si,x) → Known o old.val keep.val si.val x := by
  unfold offsets.start at h
  peel h with r0 placed
  have lies := lies_ok ready placed
  peel h with cf e1
  cases r0 with
  | none =>
    cases same e1
    cases same h; intro _ _ e; cases e
  | some p =>
  cases same e1
  obtain ⟨si,off⟩ := p
  obtain ⟨y,s,lies⟩ := lies si off rfl
  try dsimp only at h
  peel h with n e2
  peel h with ext e3
  peel h with b e4
  rcases tested h with ⟨_,h⟩ | ⟨no,h⟩
  · cases same h; intro _ _ e; cases e
  have kept := entry e4
  have : b = false := by simpa using no
  subst this
  have good {w : Bool} : Known o old.val keep.val si.val (off,w,ext) := ⟨⟨_,y,s,lies⟩,kept⟩
  peel h with ms e5
  peel h with b1 e6
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with w e7
      cases same h
      rintro _ _ ⟨⟩; exact good
    · peel h with c e8
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
      · cases same h; intro _ _ e; cases e
      · peel h with w e7
        cases same h
        rintro _ _ ⟨⟩; exact good
  · peel h with w e7
    cases same h
    rintro _ _ ⟨⟩; exact good

theorem sorts : core.slice.Slice.KeyOrder offsets.weak_function_cuts.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6TupleU64BoolBoolU64
    core.cmp.OrdU64 () (fun a b : Start => decide (a.1.val < b.1.val)) := by
  refine ⟨⟨fun r => r.1,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · simp [core.cmp.impls.PartialOrdU64.lt]
  · intro a b h; simp at *; omega
  · intro a b c h g; simp at *; omega

/-- **The cuts around weak definitions are where symbols are.** -/
theorem weak_ok {o : MachoObject} {narrow} {old : Slice MachoSection} {keep : Slice Bool} {cuts cuts' : Slice (alloc.vec.Vec Std.U64)} (ready : Ready { o with sections := ⟨old⟩ })
    (before : Each (Fine o ⟨old⟩ keep.val) cuts.val) (h : offsets.weak_function_cuts o narrow old keep cuts = ok cuts') : Each (Fine o ⟨old⟩ keep.val) cuts'.val := by
  unfold offsets.weak_function_cuts at h
  try dsimp only at h
  peel h with starts e1
  peel h with starts1 loop0
  have known : ∀ k xs, starts1.val[k]? = some xs → ∀ x ∈ xs.val, Known o old.val keep.val k x := by
    unfold offsets.weak_function_cuts_loop0 at loop0
    refine loop_ok (Inv := fun x => ∀ k xs, x.2.val[k]? = some xs → ∀ x ∈ xs.val, Known o old.val keep.val k x) (left := fun x => x.1.end.val - x.1.start.val)
      (Post := fun v => ∀ k xs, v.val[k]? = some xs → ∀ x ∈ xs.val, Known o old.val keep.val k x) ?_ ?_ _ _ ?_ loop0
    · rintro ⟨it,cs⟩ ⟨it',cs'⟩ before run
      dsimp only at before ⊢
      unfold offsets.weak_function_cuts_loop0.body at run
      two run with o1 it1 step
      rcases range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e,s⟩
      · cases same run
      try dsimp only at e s lt
      have less : it1.end.val - it1.start.val < it.end.val - it.start.val := by rw [e,s]; omega
      try dsimp only at run
      peel run with r placed
      have one := start_ok (o := o) ready placed
      cases r with
      | none => cases same run; exact ⟨before,less⟩
      | some p =>
        obtain ⟨si,x⟩ := p
        have one := one si x rfl
        try dsimp only at run
        two run with v back e4
        peel run with v6 e5
        cases same run
        obtain ⟨here,there⟩ := opened_vec e4
        refine ⟨fun k xs hk z m => ?_,less⟩
        rw [there,ParseRun.put (List.getElem?_eq_some_iff.mp here).1] at hk
        split at hk
        · rename_i e
          cases hk; subst e
          rw [pushed e5] at m
          rcases List.mem_append.mp m with m | m
          · exact before _ _ here z m
          · obtain rfl := List.mem_singleton.mp m; exact one
        · exact before k xs hk z m
    · rintro ⟨it,cs⟩ cs' before run
      dsimp only at before ⊢
      unfold offsets.weak_function_cuts_loop0.body at run
      two run with o1 it1 step
      rcases range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e,s⟩
      · cases same run; exact before
      exfalso
      try dsimp only at run
      peel run with r placed
      cases r with
      | none => cases same run
      | some p =>
        obtain ⟨si,x⟩ := p
        try dsimp only at run
        two run with v back e4
        peel run with v6 e5
        cases same run
    · intro k xs hk x m
      have := filled (fresh_copy _) e1
      dsimp only at hk
      rw [this] at hk
      obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hk)).2
      simp [alloc.vec.Vec.new] at m
  peel h with it e2
  cases same e2
  peel h with it e3
  cases same e3
  unfold offsets.weak_function_cuts_loop1 at h
  refine loop_ok (Inv := fun x => (∃ k, Left starts1.val k x.1) ∧ Each (Fine o ⟨old⟩ keep.val) x.2.val) (left := fun x => (x.1.iter : alloc.vec.Vec (alloc.vec.Vec Start)).val.length) (Post := fun x => Each _ x.val) ?_ ?_ _ _ ⟨⟨0,rfl,rfl⟩,before⟩ h
  · rintro ⟨it,cs⟩ ⟨it',cs'⟩ ⟨⟨k,at_⟩,before⟩ run
    dsimp only at at_ before ⊢
    unfold offsets.weak_function_cuts_loop1.body at run
    two run with o1 it1 step
    rcases left_next at_ step with ⟨rfl,_⟩ | ⟨si,xs,rfl,si_,hx,next⟩
    · cases same run
    have less : (it1.iter : alloc.vec.Vec (alloc.vec.Vec Start)).val.length < (it.iter : alloc.vec.Vec (alloc.vec.Vec Start)).val.length := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [next.1,at_.1,List.length_drop,List.length_drop]; omega
    try dsimp only at run
    peel run with i e4
    two run with b u e5
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run; exact ⟨⟨⟨_,next⟩,before⟩,less⟩
    two run with s1 back1 e6
    cases same e6
    peel run with s2 sorted_
    peel run with ms e7
    two run with v back e8
    peel run with v1 e9
    cases same run
    refine ⟨⟨⟨_,next⟩,?_⟩,less⟩
    have perm : s2.val.Perm xs.val := by
      obtain ⟨s,e,perm,_⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ xs.slice () _ sorts)
      have sorted_ : core.slice.Slice.sort_unstable_by_key _ _ xs.slice () = ok s2 := sorted_
      rw [e] at sorted_
      cases same sorted_
      exact perm
    have hs := entry e7
    obtain ⟨here,there⟩ := opened e8
    refine before.put here ((around_ok e9).mono ?_) (there _)
    rintro c ⟨x,m,rfl,low,starts_⟩
    have m : x ∈ s2.val := by simpa [deref_is] using m
    obtain ⟨⟨i,y,s,lies⟩,kept⟩ := known k xs hx x (perm.mem_iff.mp m)
    rw [← si_] at lies kept
    rw [lies.home] at hs; cases hs
    refine ⟨?_,kept⟩
    rcases starts_ok (ready.sections _ (List.mem_of_getElem? lies.home)) starts_ low lies.inside with edge | ⟨other,not⟩
    · refine edge.proposed ?_
      show (old.val.map _)[_]? = _
      rw [List.getElem?_map,lies.home]; rfl
    · exact lies.proposed other not
  · rintro ⟨it,cs⟩ cs' ⟨⟨k,at_⟩,before⟩ run
    dsimp only at at_ before ⊢
    unfold offsets.weak_function_cuts_loop1.body at run
    two run with o1 it1 step
    rcases left_next at_ step with ⟨rfl,_⟩ | ⟨si,xs,rfl,si_,hx,next⟩
    · cases same run; exact before
    exfalso
    try dsimp only at run
    peel run with i e4
    two run with b u e5
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    two run with s1 back1 e6
    peel run with s2 sorted_
    peel run with ms e7
    two run with v back e8
    peel run with v1 e9
    cases same run

#print axioms symbol_cuts_ok
#print axioms weak_ok

end MachoCut
