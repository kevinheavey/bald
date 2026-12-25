import LoadPlace
import LoopRun

/-! Sections between two cursors, and what RELRO protects of them. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep LoadStart LoadPlace
namespace LoadBody
set_option linter.unusedSimpArgs false

abbrev Id := bald_layout_merge_types.OutputSectionId

def number (id : Id) : Nat := UScalar.val (ty := .U32) id

/-- `ss` are the sections in the order of their file and memory positions. -/
structure Ordered (outsecs : Slice Section) (order : Slice Id) (ss : List Section) : Prop where
  row : order.val.map (fun id => outsecs.val[number id]?) = ss.map some
  once : (order.val.map number).Nodup

/-- Only sections of the order differ. -/
def Others (order : Slice Id) (outsecs outsecs' : Slice Section) : Prop :=
  outsecs'.val.length = outsecs.val.length ∧ ∀ i, i ∉ order.val.map number → outsecs'.val[i]? = outsecs.val[i]?

theorem Ordered.length {outsecs order ss} (o : Ordered outsecs order ss) : order.val.length = ss.length := by
  simpa using congrArg List.length o.row

theorem Ordered.fits {outsecs order ss} (o : Ordered outsecs order ss) : ss.length ≤ Std.Usize.max := by
  rw [← o.length]; exact order.property

theorem Ordered.fetch {outsecs order ss} (o : Ordered outsecs order ss) (i : Std.Usize) {x : Section} (h : ss[i.val]? = some x) :
    ∃ id j, Slice.index_usize order i = ok id ∧ order.val[i.val]? = some id ∧
      bald_layout_merge_types.OutputSectionId.index id = ok j ∧ j.val = number id ∧ outsecs.val[j.val]? = some x := by
  have lt : i.val < order.val.length := by rw [o.length]; exact (List.getElem?_eq_some_iff.mp h).1
  have here := List.getElem?_eq_getElem lt
  have at_ := congrArg (·[i.val]?) o.row
  simp only [List.getElem?_map,h,Option.map_some,here,Option.some.injEq] at at_
  have wide : (UScalar.cast .Usize (order.val[i.val] : Std.U32)).val = number order.val[i.val] := by simp [number]
  exact ⟨_,_,LoopRun.peek here,here,rfl,wide,by rw [wide]; exact at_⟩

/-- Writing one section changes one place of the order. -/
theorem Ordered.write {outsecs order ss} (o : Ordered outsecs order ss) {k : Nat} {id : Id} {j : Std.Usize} (y : Section)
    (at_ : order.val[k]? = some id) (is : j.val = number id) :
    Ordered (outsecs.set j y) order (ss.set k y) ∧ Others order outsecs (outsecs.set j y) := by
  have after : (outsecs.set j y).val = outsecs.val.set (number id) y := by simp [is]
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨⟨?_,o.once⟩,by simp [after],fun i no => ?_⟩
  · apply List.ext_getElem?
    intro n
    have old := congrArg (·[n]?) o.row
    simp only [List.getElem?_map] at old ⊢
    rw [after]
    by_cases e : n = k
    · subst e
      have len : n < ss.length := by rw [← o.length]; exact lt
      have room : number id < outsecs.val.length := by
        rw [at_,List.getElem?_eq_getElem len] at old
        simp only [Option.map_some,Option.some.injEq] at old
        exact (List.getElem?_eq_some_iff.mp old).1
      rw [at_,List.getElem?_set_self len]
      simp only [Option.map_some]
      rw [List.getElem?_set_self room]
    · rw [List.getElem?_set_ne (Ne.symm e),← old]
      cases other : order.val[n]? with
      | none => rfl
      | some id' =>
        simp only [Option.map_some]
        rw [List.getElem?_set_ne]
        intro clash
        have a : (order.val.map number)[k]? = some (number id) := by simp [at_]
        have b : (order.val.map number)[n]? = some (number id) := by simp [other,clash]
        exact e ((List.Nodup.getElem?_inj (by simpa using lt) o.once).mp (a.trans b.symm)).symm
  · rw [after,List.getElem?_set_ne]
    rintro rfl
    exact no (List.mem_map_of_mem (List.mem_of_getElem? at_))

theorem Others.trans {order a b c} (x : Others order a b) (y : Others order b c) : Others order a c :=
  ⟨y.1.trans x.1,fun i no => (y.2 i no).trans (x.2 i no)⟩

/-! ## Sections that have places -/

def fin (s : Section) : Nat := s.addr.val + s.size.val
def pos (s : Section) : Nat := UScalar.val (ty := .U64) s.offset

/-- Placing a section changes its address and offsets, and pads the one
that GNU ld pads. -/
structure Moved (grows : Prop) (s s' : Section) : Prop where
  same : s' = { s with size := s'.size, addr := s'.addr, lma := s'.lma, offset := s'.offset }
  size : s.size.val ≤ s'.size.val ∧ (¬grows → s'.size = s.size)
  «at» : s'.addr.val % s.align.val = 0 ∧ fin s' < bound

theorem Moved.kinds {g s s'} (m : Moved g s s') : overlay s' = overlay s ∧ zero s' = zero s ∧ s'.align = s.align := by
  rw [m.same]; exact ⟨rfl,rfl,rfl⟩

/-- The sections at the positions `P` have places between two cursors, one after the other. -/
structure Spread (grows : Nat → Prop) (ss ss' : List Section) (P : Nat → Prop) (a o b p : Nat) : Prop where
  length : ss'.length = ss.length
  rest : ∀ i, ¬P i → ss'[i]? = ss[i]?
  each : ∀ i s, P i → ss[i]? = some s → ∃ s', ss'[i]? = some s' ∧ Moved (grows i) s s' ∧
    (overlay s = false → a ≤ s'.addr.val ∧ fin s' ≤ b) ∧ (zero s = false → o ≤ pos s' ∧ pos s' + s'.size.val ≤ p)
  ahead : ∀ i j s t, P i → P j → i < j → ss'[i]? = some s → ss'[j]? = some t →
    (overlay s = false → overlay t = false → fin s ≤ t.addr.val) ∧
      (zero s = false → zero t = false → pos s + s.size.val ≤ pos t)

theorem Spread.back {grows ss ss' P a o b p} (x : Spread grows ss ss' P a o b p) {i s'} (h : P i) (at_ : ss'[i]? = some s') :
    ∃ s, ss[i]? = some s ∧ Moved (grows i) s s' ∧ (overlay s' = false → a ≤ s'.addr.val ∧ fin s' ≤ b) ∧
      (zero s' = false → o ≤ pos s' ∧ pos s' + s'.size.val ≤ p) := by
  have lt : i < ss.length := by rw [← x.length]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨t,there,m,u,v⟩ := x.each i _ h (List.getElem?_eq_getElem lt)
  obtain rfl := Option.some.inj (at_.symm.trans there)
  exact ⟨_,List.getElem?_eq_getElem lt,m,by rw [m.kinds.1]; exact u,by rw [m.kinds.2.1]; exact v⟩

theorem Spread.join {grows ss ss₁ ss₂ P Q a o b p a' o' b' p'} (x : Spread grows ss ss₁ P a o b p)
    (y : Spread grows ss₁ ss₂ Q a' o' b' p') (apart : ∀ i j, P i → Q j → i < j) (h₁ : a ≤ b ∧ b ≤ a' ∧ a' ≤ b')
    (h₂ : o ≤ p ∧ p ≤ o' ∧ o' ≤ p') : Spread grows ss ss₂ (fun i => P i ∨ Q i) a o b' p' := by
  have off i (h : P i) : ¬Q i := fun q => absurd (apart i i h q) (lt_irrefl _)
  refine ⟨y.length.trans x.length,fun i no => (y.rest i (fun q => no (.inr q))).trans (x.rest i (fun q => no (.inl q))),?_,?_⟩
  · rintro i s (h|h) at_
    · obtain ⟨s',there,m,u,v⟩ := x.each i s h at_
      refine ⟨s',(y.rest i (off i h)).trans there,m,fun z => ?_,fun z => ?_⟩
      · have := u z; omega
      · have := v z; omega
    · obtain ⟨s',there,m,u,v⟩ := y.each i s h ((x.rest i (fun q => off i q h)).trans at_)
      refine ⟨s',there,m,fun z => ?_,fun z => ?_⟩
      · have := u z; omega
      · have := v z; omega
  · rintro i j s t (h|h) (k|k) lt f g
    · rw [y.rest i (off i h)] at f
      rw [y.rest j (off j k)] at g
      exact x.ahead i j s t h k lt f g
    · rw [y.rest i (off i h)] at f
      obtain ⟨-,-,-,u,v⟩ := x.back h f
      obtain ⟨-,-,-,u',v'⟩ := y.back k g
      refine ⟨fun z z' => ?_,fun z z' => ?_⟩
      · have := u z; have := u' z'; omega
      · have := v z; have := v' z'; omega
    · exact absurd (apart j i k h) (by omega)
    · exact y.ahead i j s t h k lt f g

theorem Spread.none (grows : Nat → Prop) (ss : List Section) (P : Nat → Prop) (no : ∀ i, ¬P i) (a o b p : Nat) :
    Spread grows ss ss P a o b p :=
  ⟨rfl,fun _ _ => rfl,fun i _ h => absurd h (no i),fun i _ _ _ h => absurd h (no i)⟩

theorem Spread.cast {grows ss ss' P Q a o b p} (x : Spread grows ss ss' P a o b p) (h : ∀ i, Q i ↔ P i) :
    Spread grows ss ss' Q a o b p := by
  have : Q = P := funext fun i => propext (h i)
  rw [this]; exact x

/-- One section. -/
theorem Spread.one {grows : Nat → Prop} {ss : List Section} {k : Nat} {s s' : Section} {a o b p : Nat} (at_ : ss[k]? = some s)
    (m : Moved (grows k) s s') (u : overlay s = false → a ≤ s'.addr.val ∧ fin s' ≤ b)
    (v : zero s = false → o ≤ pos s' ∧ pos s' + s'.size.val ≤ p) :
    Spread grows ss (ss.set k s') (· = k) a o b p := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨by simp,fun i no => List.getElem?_set_ne (Ne.symm no),?_,?_⟩
  · rintro i t rfl other
    obtain rfl := Option.some.inj (at_.symm.trans other)
    exact ⟨s',List.getElem?_set_self lt,m,u,v⟩
  · rintro i j _ _ rfl rfl no
    exact absurd no (lt_irrefl _)

/-- The file image of a LOAD at `v` and `f` that ends at `p` holds the
sections in the file. Zero-filled memory at its end lies past the image. -/
structure Imaged (ss : List Section) (P : Nat → Prop) (v f p : Nat) : Prop where
  stored : ∀ i s, P i → ss[i]? = some s → zero s = false → pos s + v = s.addr.val + f
  filled : ∀ i s, P i → ss[i]? = some s → zero s = true → overlay s = false →
    (∀ j t, P j → i < j → ss[j]? = some t → zero t = true) → p + v ≤ s.addr.val + f

/-- What RELRO makes read-only. -/
def shielded (rules : plain.Rules) (T : Section → plain.Traits) (s : Section) : Prop :=
  overlay s = false ∧ 0 < s.size.val ∧ (rules.relro && (T s).relro) = true

/-- What stays writable. -/
def exposed (rules : plain.Rules) (T : Section → plain.Traits) (s : Section) : Prop :=
  overlay s = false ∧ (rules.relro && (T s).relro) = false

/-- No page holds both memory that RELRO protects and, later, memory that
it does not. The header of a lazy GOT is protected with what precedes it. -/
structure Shielded (rules : plain.Rules) (T : Section → plain.Traits) (ss ss' : List Section) (P : Nat → Prop)
    (a : Nat) (isOpen : Bool) : Prop where
  shut : isOpen = false → ∀ i s s', P i → ss[i]? = some s → ss'[i]? = some s' → shielded rules T s →
    Mir.up (fin s') rules.pages.relro.val ≤ a
  pages : ∀ i j s s' t t', P i → P j → i < j → ss[i]? = some s → ss'[i]? = some s' → ss[j]? = some t → ss'[j]? = some t' →
    shielded rules T s → exposed rules T t →
      ∃ n ≤ t'.size.val, (n = 0 ∨ (T t).lazy = true ∧ n = rules.lazy.val) ∧
        Mir.up (fin s') rules.pages.relro.val ≤ t'.addr.val + n

/-! ## The loop -/

/-- GNU ld pads the section at position `i`. -/
def grows (rules : plain.Rules) (order : Slice Id) (i : Nat) : Prop :=
  ∃ id, order.val[i]? = some id ∧ rules.bss.map (·.val) = some (number id)

/-- A section at one of these positions is the first that RELRO protects, at least in part. -/
def At (rules : plain.Rules) (T : Section → plain.Traits) (ss ss' : List Section) (P : Nat → Prop) (s' : Section) : Prop :=
  ∃ i s, P i ∧ ss[i]? = some s ∧ ss'[i]? = some s' ∧ Guarded rules (T s) ∧
    ∀ j t, P j → j < i → ss[j]? = some t → ¬shielded rules T t

/-- Without a RELRO range, nothing at these positions is protected. -/
def Quiet (rules : plain.Rules) (T : Section → plain.Traits) (ss : List Section) (P : Nat → Prop) (c c' : plain.Cursor) : Prop :=
  c.relro_start = none → c'.relro_start = none → ∀ j t, P j → ss[j]? = some t → ¬shielded rules T t

theorem Quiet.join {rules T ss P Q R w} {c c' c'' : plain.Cursor} {A : Section → Prop} (x : Quiet rules T ss P c c')
    (y : Quiet rules T ss Q c' c'') (b : Began A w c' c'') (split : ∀ i, R i → P i ∨ Q i) : Quiet rules T ss R c c'' := by
  intro h k j t r f
  have m : c'.relro_start = none := by
    cases m : c'.relro_start with
    | none => rfl
    | some a => exact absurd ((b.kept a m).symm.trans k) (by simp)
  rcases split j r with p|q
  · exact x h m j t p f
  · exact y m k j t q f

/-- What comes first in one of two runs of positions comes first in both. -/
theorem At.left {rules T ss ss₁ ss₂ s} {P Q R : Nat → Prop} (x : At rules T ss ss₁ P s) (split : ∀ i, R i ↔ (P i ∨ Q i))
    (early : ∀ i j, P i → Q j → i < j) (kept : ∀ i, P i → ss₂[i]? = ss₁[i]?) : At rules T ss ss₂ R s := by
  obtain ⟨i,s₀,p,f,f',g,all_⟩ := x
  refine ⟨i,s₀,(split i).mpr (.inl p),f,by rw [kept i p]; exact f',g,fun j t r lt q => ?_⟩
  rcases (split j).mp r with r|r
  · exact all_ j t r lt q
  · exact absurd (early i j p r) (by omega)

theorem At.right {rules T ss ss₂ s} {P Q R : Nat → Prop} (y : At rules T ss ss₂ Q s) (split : ∀ i, R i ↔ (P i ∨ Q i))
    (none_ : ∀ j t, P j → ss[j]? = some t → ¬shielded rules T t) : At rules T ss ss₂ R s := by
  obtain ⟨i,s₀,q,f,f',g,all_⟩ := y
  refine ⟨i,s₀,(split i).mpr (.inr q),f,f',g,fun j t r lt h => ?_⟩
  rcases (split j).mp r with r|r
  · exact none_ j t r h
  · exact all_ j t r lt h

end LoadBody
