import LoadPlace
import LoopRun

/-! The sections of one LOAD in the default layout, in order. -/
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

/-! ## How far the sections can go -/

/-- RELRO protects the section, which can be empty. -/
def covered (rules : plain.Rules) (T : Section → plain.Traits) (s : Section) : Prop :=
  overlay s = false ∧ (rules.relro && (T s).relro) = true

/-- RELRO ends before the section at position `i`: it protects one from `low` on, and all between the two. -/
def Edge (rules : plain.Rules) (T : Section → plain.Traits) (ss : List Section) (low i : Nat) : Prop :=
  ∃ j s, low ≤ j ∧ j < i ∧ ss[j]? = some s ∧ covered rules T s ∧ ∀ m t, j < m → m < i → ss[m]? = some t → ¬exposed rules T t

open Classical in
/-- The most that the section at position `i` adds to the address: its size, its alignment, the padding of `.bss`, and a page
where RELRO ends. The header of a lazy GOT can need a page too. -/
noncomputable def cost (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (low i : Nat) : Nat :=
  match ss[i]? with
  | none => 0
  | some s => if overlay s = true then s.align.val else s.size.val + s.align.val + (if grows rules order i then rules.word.val else 0) +
      (if (T s).lazy = true then rules.pages.relro.val + s.align.val
        else if exposed rules T s ∧ Edge rules T ss low i then rules.pages.relro.val else 0)

/-- The cost of the first `n` positions. -/
noncomputable def spent (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (low : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => spent rules T order ss low n + cost rules T order ss low n

theorem spent_mono (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (low : Nat) {m n : Nat} (le : m ≤ n) :
    spent rules T order ss low m ≤ spent rules T order ss low n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h|h
    · obtain rfl : m = n + 1 := by omega
      exact le_rfl
    · exact le_trans (ih h) (Nat.le_add_right ..)

theorem spent_between {rules : plain.Rules} {T : Section → plain.Traits} {order : Slice Id} {ss ss₁ : List Section} {low low₁ a b : Nat} (le : a ≤ b)
    (each : ∀ i, a ≤ i → i < b → cost rules T order ss₁ low₁ i ≤ cost rules T order ss low i) :
    spent rules T order ss₁ low₁ b + spent rules T order ss low a ≤ spent rules T order ss low b + spent rules T order ss₁ low₁ a := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h|h
    · obtain rfl : a = b + 1 := by omega
      omega
    · have := ih h fun i x y => each i x (by omega)
      have := each b h (by omega)
      simp only [spent]; omega

/-- The cost depends only on the sections of the LOAD, and counts more from an earlier position on. -/
theorem cost_le {rules : plain.Rules} {T : Section → plain.Traits} {order : Slice Id} {ss ss₁ : List Section} {low low₁ i : Nat} (le : low ≤ low₁)
    (same : ∀ j, low₁ ≤ j → j ≤ i → ss₁[j]? = ss[j]?) (from_ : low₁ ≤ i) : cost rules T order ss₁ low₁ i ≤ cost rules T order ss low i := by
  classical
  unfold cost
  rw [same i from_ le_rfl]
  split
  · exact le_rfl
  split
  · exact le_rfl
  refine Nat.add_le_add_left ?_ _
  split
  · exact le_rfl
  split
  · rename_i h
    obtain ⟨x,j,s,a,b,f,c,all_⟩ := h
    rw [ite_eq_left ⟨x,j,s,by omega,b,(same j a (by omega)).symm.trans f,c,fun m t p q g => all_ m t p q ((same m (by omega) (by omega)).trans g)⟩]
  · exact Nat.zero_le _

/-- One section stays within its cost. An address that is already aligned for it does not pay for the alignment again. -/
theorem step_cost {rules : plain.Rules} {T : Section → plain.Traits} {order : Slice Id} {ss : List Section} {low k : Nat} {s s' : Section}
    {bss : Bool} {w w' : plain.Within} {c c' : plain.Cursor} (at_ : ss[k]? = some s) (flag : bss = true → grows rules order k)
    (y : Put rules bss (T s) s s' w w' c c') (align : valid s.align.val) (edge : w.relro = true → Edge rules T ss low k) :
    c'.address.val ≤ c.address.val + cost rules T order ss low k ∧
      (w.relro = false → ∀ x, c.address.val ≤ Mir.up x s.align.val → c'.address.val ≤ x + cost rules T order ss low k) := by
  classical
  have pos := valid_pos align
  have top (x : Nat) : Mir.up x s.align.val < x + s.align.val := (skew_min x 0 _ pos).2.2.1
  have reach := y.reach
  have wide := y.wide
  have pad : (if bss = true then rules.word.val else 0) ≤ (if grows rules order k then rules.word.val else 0) := by
    cases bss
    · simp
    · rw [ite_eq_left rfl,ite_eq_left (flag rfl)]
  unfold cost
  rw [at_]
  simp only
  cases own : overlay s with
  | true =>
    simp only [own,ite_true,Nat.add_zero] at reach ⊢
    refine ⟨by have := top c.address.val; omega,fun _ x near => ?_⟩
    have again : Mir.up c.address.val s.align.val ≤ Mir.up x s.align.val :=
      (aligned c.address.val _ pos).2.2 _ near (aligned x _ pos).2.1
    have := top x; omega
  | false =>
    simp only [own,Bool.false_eq_true,ite_false] at reach ⊢
    by_cases eager : (T s).lazy = true
    · have t : toll rules (T s) w.relro = rules.pages.relro.val := ite_eq_left (.inl eager)
      rw [t] at reach
      rw [ite_eq_left eager]
      have := top (c.address.val + rules.pages.relro.val)
      exact ⟨by omega,fun _ x near => by have := top x; omega⟩
    · rw [ite_eq_right eager]
      cases run : w.relro with
      | false =>
        have t : toll rules (T s) w.relro = 0 := ite_eq_right (by simp [eager,run])
        rw [t,Nat.add_zero] at reach
        refine ⟨by have := top c.address.val; omega,fun _ x near => ?_⟩
        have again : Mir.up c.address.val s.align.val ≤ Mir.up x s.align.val :=
          (aligned c.address.val _ pos).2.2 _ near (aligned x _ pos).2.1
        have := top x; omega
      | true =>
        refine ⟨?_,fun h => by cases h⟩
        cases kept : (rules.relro && (T s).relro) with
        | true =>
          have t : toll rules (T s) w.relro = 0 := ite_eq_right (by simp [eager,kept])
          rw [t,Nat.add_zero] at reach
          have := top c.address.val; omega
        | false =>
          have t : toll rules (T s) w.relro = rules.pages.relro.val := ite_eq_left (.inr ⟨run,kept⟩)
          rw [t] at reach
          have leaves : exposed rules T s ∧ Edge rules T ss low k := ⟨⟨own,kept⟩,edge run⟩
          rw [ite_eq_left leaves]
          have := top (c.address.val + rules.pages.relro.val); omega

/-- The sum of `h` over the first `n` positions. -/
def upTo (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => upTo h n + h n

theorem upTo_mono (h : Nat → Nat) {m n : Nat} (le : m ≤ n) : upTo h m ≤ upTo h n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n m with x|x
    · obtain rfl : m = n + 1 := by omega
      exact le_rfl
    · exact le_trans (ih x) (Nat.le_add_right ..)

/-- `h` covers the size and alignment of each `.tbss` section at the positions `P`. -/
def Hung (rules : plain.Rules) (order : Slice Id) (ss : List Section) (P : Nat → Prop) (h : Nat → Nat) : Prop :=
  ∀ i s, P i → ss[i]? = some s → overlay s = true → s.size.val + s.align.val ≤ h i ∧
    (grows rules order i → s.size.val + s.align.val + rules.word.val ≤ h i)

/-- The positions `first` to `n`, without the last one, have places. -/
structure Filled (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (first n : Nat)
    (w w' : plain.Within) (c c' : plain.Cursor) (ss' : List Section) : Prop where
  spread : Spread (grows rules order) ss ss' (fun i => first ≤ i ∧ i < n) c.address.val c.offset.val c'.address.val c'.offset.val
  line : w'.address = w.address ∧ w'.offset = w.offset ∧ Line w' c'
  later : c.address.val ≤ c'.address.val ∧ c.offset.val ≤ c'.offset.val
  imaged : Imaged ss' (fun i => first ≤ i ∧ i < n) w.address.val w.offset.val c'.offset.val
  shield : Shielded rules T ss ss' (fun i => first ≤ i ∧ i < n) c'.address.val w'.relro
  starts : (w.relro = true → c.relro_start ≠ none) → Began (At rules T ss ss' fun i => first ≤ i ∧ i < n) w' c c'
  quiet : (w.relro = true → c.relro_start ≠ none) → Quiet rules T ss (fun i => first ≤ i ∧ i < n) c c'
  ends : ∀ k s s', first ≤ k → k + 1 = n → ss[k]? = some s → ss'[k]? = some s' → overlay s' = false →
    c'.address.val = fin s' ∧ (0 < s'.size.val → w'.relro = (rules.relro && (T s).relro))
  idle : n = first → w' = w ∧ c' = c
  /-- RELRO goes on only after a section that it protects. -/
  edge : w.relro = false → w'.relro = true → Edge rules T ss first n
  /-- The addresses go no further than the cost of the sections. The LOAD can start aligned for the first one. -/
  reach : w.relro = false → first < n → ∀ x s, ss[first]? = some s → c.address.val ≤ Mir.up x s.align.val →
    c'.address.val + spent rules T order ss first first ≤ x + spent rules T order ss first n
  /-- `.tbss` sections can pass the address by their sizes and alignments. -/
  hangs : w.tbss = none → ∀ h, Hung rules order ss (fun i => first ≤ i ∧ i < n) h →
    (∀ v, w'.tbss = some v → c.address.val ≤ v.val ∧ v.val + upTo h first ≤ c'.address.val + upTo h n) ∧
    ∀ i s', first ≤ i → i < n → ss'[i]? = some s' → overlay s' = true → c.address.val ≤ s'.addr.val ∧ fin s' + upTo h first ≤ c'.address.val + upTo h n

theorem Filled.next {rules T order ss first w w' w'' c c' c'' ss'} {k : Nat} {s s' : Section} {id : Id} {bss : Bool} (fit : Fit rules)
    (x : Filled rules T order ss first k w w' c c' ss') (low : first ≤ k) (at_ : ss[k]? = some s) (is : order.val[k]? = some id)
    (flag : bss = true → grows rules order k) (align : valid s.align.val) (y : Put rules bss (T s) s s' w' w'' c' c'') :
    Filled rules T order ss first (k + 1) w w'' c c'' (ss'.set k s') := by
  have page := valid_pos fit.relro
  have here : ss'[k]? = some s := (x.spread.rest k (by omega)).trans at_
  have m : Moved (grows rules order k) s s' :=
    ⟨y.same,⟨y.size.1,fun no => y.size.2 (by cases bss; rfl; exact absurd (flag rfl) no)⟩,y.at⟩
  have own := Spread.one here m y.memory (fun z => ⟨(y.stored z).1,(y.stored z).2.2⟩)
  have split i : (first ≤ i ∧ i < k + 1) ↔ ((first ≤ i ∧ i < k) ∨ i = k) := by omega
  have whole := (x.spread.join own (fun i j p q => by omega) ⟨x.later.1,le_rfl,y.later.1⟩ ⟨x.later.2,le_rfl,y.later.2⟩).cast split
  have len : k < ss'.length := (List.getElem?_eq_some_iff.mp here).1
  have new : (ss'.set k s')[k]? = some s' := List.getElem?_set_self len
  have old i (h : i < k) : (ss'.set k s')[i]? = ss'[i]? := List.getElem?_set_ne (by omega)
  refine ⟨whole,⟨y.line.1.trans x.line.1,y.line.2.1.trans x.line.2.1,y.line.2.2⟩,
    ⟨by have := x.later; have := y.later; omega,by have := x.later; have := y.later; omega⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,fun h => absurd h (by omega),?_,?_,?_⟩
  · intro i r ⟨a,b⟩ f z
    by_cases e : i = k
    · subst e
      obtain rfl := Option.some.inj (new.symm.trans f)
      have := (y.stored (by rw [← m.kinds.2.1]; exact z)).2.1
      rw [x.line.1,x.line.2.1] at this
      exact this
    · rw [old i (by omega)] at f
      exact x.imaged.stored i r ⟨a,by omega⟩ f z
  · intro i r ⟨a,b⟩ f z o all_
    by_cases e : i = k
    · subst e
      obtain rfl := Option.some.inj (new.symm.trans f)
      have := y.filled (by rw [← m.kinds.2.1]; exact z) (by rw [← m.kinds.1]; exact o)
      rw [x.line.1,x.line.2.1] at this
      exact this
    · rw [old i (by omega)] at f
      have last := all_ k s' ⟨low,by omega⟩ (by omega) new
      rw [m.kinds.2.1] at last
      rw [y.still last]
      exact x.imaged.filled i r ⟨a,by omega⟩ f z o fun j t p q g => all_ j t ⟨p.1,by omega⟩ q (by rw [old j p.2]; exact g)
  · intro done_ i r r' ⟨a,b⟩ f g h
    by_cases e : i = k
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      have := y.runs h.1 h.2.1 h.2.2
      rw [done_] at this; cases this
    · rw [old i (by omega)] at g
      have := y.later.1
      cases run : w'.relro with
      | false => exact le_trans (x.shield.shut run i r r' ⟨a,by omega⟩ f g h) this
      | true =>
        rcases y.keeps run with more|more
        · rw [done_] at more; cases more
        · obtain ⟨q,q₁,mq,u,-⟩ := x.spread.back ⟨a,by omega⟩ g
          obtain rfl := Option.some.inj (f.symm.trans q₁)
          exact le_trans (up_mono page (u (by rw [mq.kinds.1]; exact h.1)).2) more
  · intro i j r r' q q' ⟨a,b⟩ ⟨d,e⟩ lt f f' g g' h h'
    rw [old i (by omega)] at f'
    by_cases e : j = k
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans g)
      obtain rfl := Option.some.inj (new.symm.trans g')
      have mem := y.memory h'.1
      cases run : w'.relro with
      | false => exact ⟨0,Nat.zero_le _,.inl rfl,by have := x.shield.shut run i r r' ⟨a,lt⟩ f f' h; omega⟩
      | true =>
        obtain ⟨n,small,lazy_,le⟩ := y.leaves h'.1 run h'.2
        obtain ⟨q,q₁,mq,u,-⟩ := x.spread.back ⟨a,lt⟩ f'
        obtain rfl := Option.some.inj (f.symm.trans q₁)
        exact ⟨n,small,lazy_,le_trans (up_mono page (u (by rw [mq.kinds.1]; exact h.1)).2) le⟩
    · rw [old j (by omega)] at g'
      exact x.shield.pages i j r r' q q' ⟨a,by omega⟩ ⟨d,by omega⟩ lt f f' g g' h h'
  · intro before
    have from_ := x.starts before
    refine from_.join (y.starts from_.runs) ?_ ?_
    · exact fun r a _ => a.left split (fun i j p q => by omega) fun i p => old i p.2
    · rintro h gone r ⟨rfl,g⟩
      refine At.right (Q := (· = k)) ⟨k,s,rfl,at_,new,g,fun j t e lt => absurd lt (by omega)⟩ split (x.quiet before h gone)
  · intro before
    have from_ := x.starts before
    refine Quiet.join (Q := (· = k)) (x.quiet before) (fun _ gone => ?_) (y.starts from_.runs) fun i => (split i).mp
    rintro j t rfl f z
    obtain rfl := Option.some.inj (at_.symm.trans f)
    exact (y.starts from_.runs).runs (y.runs z.1 z.2.1 z.2.2) gone
  · intro j r r' _ e f f' own
    obtain rfl : j = k := by omega
    obtain rfl := Option.some.inj (at_.symm.trans f)
    obtain rfl := Option.some.inj (new.symm.trans f')
    exact y.ends (by rw [← m.kinds.1]; exact own)
  · intro off on
    rcases y.goes_on on with ⟨kept,live⟩|⟨run,none_⟩
    · exact ⟨k,s,low,by omega,at_,⟨by rw [← m.kinds.1]; exact live.1,kept⟩,fun _ _ a b => absurd a (by omega)⟩
    · obtain ⟨j,t,ge,lt,f,c_,all_⟩ := x.edge off run
      refine ⟨j,t,ge,by omega,f,c_,fun i u a b g => ?_⟩
      by_cases h : i = k
      · subst h
        obtain rfl := Option.some.inj (at_.symm.trans g)
        rcases none_ with z|z
        · exact fun h => by rw [h.1] at z; cases z
        · exact fun h => by rw [h.2] at z; cases z
      · exact all_ i u a (by omega) g
  · intro off _ z t f near
    have pay := step_cost at_ flag y align fun run => x.edge off run
    have next_ : spent rules T order ss first (k + 1) = spent rules T order ss first k + cost rules T order ss first k := rfl
    rw [next_]
    rcases Nat.eq_or_lt_of_le low with e|lt
    · subst e
      obtain ⟨rfl,rfl⟩ := x.idle rfl
      obtain rfl := Option.some.inj (at_.symm.trans f)
      have := pay.2 off z near
      omega
    · have := x.reach off lt z t f near
      have := pay.1
      omega
  · intro none_ h all_
    obtain ⟨a,b⟩ := x.hangs none_ h fun i t p => all_ i t ⟨p.1,by omega⟩
    have grow := y.later.1
    have next_ : upTo h (k + 1) = upTo h k + h k := rfl
    have more := upTo_mono h low
    have new_ : overlay s = true → c.address.val ≤ s'.addr.val ∧ fin s' + upTo h first ≤ c''.address.val + upTo h (k + 1) := by
      intro own
      have start := (y.hangs.2 own).2
      have wide := y.wide
      have pays := all_ k s ⟨low,by omega⟩ at_ own
      have pad := skew_min ((w'.tbss.map UScalar.val).getD c'.address.val) 0 s.align.val (valid_pos align)
      have near : c.address.val ≤ (w'.tbss.map UScalar.val).getD c'.address.val ∧ (w'.tbss.map UScalar.val).getD c'.address.val + upTo h first ≤ c'.address.val + upTo h k := by
        cases e : w'.tbss with
        | none => have := x.later.1; simp only [Option.map_none,Option.getD_none]; omega
        | some v => exact a v e
      have size : s'.size.val + s.align.val ≤ h k := by
        cases bss with
        | false => simp only [Bool.false_eq_true,ite_false] at wide; omega
        | true => have := pays.2 (flag rfl); simp only [ite_true] at wide; omega
      have := pad.2.2.1
      have := (aligned ((w'.tbss.map UScalar.val).getD c'.address.val) s.align.val (valid_pos align)).1
      unfold Mir.up at start this
      unfold fin
      omega
    constructor
    · intro v e
      cases own : overlay s with
      | false => have := a v ((y.hangs.1 own).symm.trans e); omega
      | true =>
        have is := (y.hangs.2 own).1
        rw [e,Option.map_some] at is
        have is := Option.some.inj is
        have := new_ own
        unfold fin at this
        omega
    · intro i r ge lt f own
      by_cases e : i = k
      · subst e
        obtain rfl := Option.some.inj (new.symm.trans f)
        exact new_ (by rw [← m.kinds.1]; exact own)
      · rw [old i (by omega)] at f
        have := b i r ge (by omega) f own
        omega

theorem Filled.start (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (n : Nat)
    (w : plain.Within) (c : plain.Cursor) (line : Line w c) : Filled rules T order ss n n w w c c ss :=
  ⟨Spread.none _ _ _ (fun i => by omega) _ _ _ _,⟨rfl,rfl,line⟩,⟨le_rfl,le_rfl⟩,
    ⟨fun i _ h => absurd h (by omega),fun i _ h => absurd h (by omega)⟩,
    ⟨fun _ i _ _ h => absurd h (by omega),fun i _ _ _ _ _ h => absurd h (by omega)⟩,
    fun before => ⟨fun _ h => h,fun h a k => absurd (h.symm.trans k) (by simp),before⟩,fun _ _ _ j _ h => absurd h (by omega),
    fun k _ _ a b => absurd a (by omega),fun _ => ⟨rfl,rfl⟩,fun off on => absurd (off.symm.trans on) (by simp),fun _ h => absurd h (lt_irrefl _),
    fun none_ h _ => ⟨fun v e => absurd (none_.symm.trans e) (by simp),fun i _ a b => absurd a (by omega)⟩⟩

/-- The tests on sections that the caller supplies: any that always return. -/
def Tests {F : Type} (inst : core.ops.function.Fn F Section plain.Traits) (f : F) (T : Section → plain.Traits) : Prop :=
  ∀ s, inst.call f s = ok (T s) ∧ ((T s).lazy = true → zero s = false)

/-- Every section of a LOAD gets a place, or the caller learns which one
does not fit. -/
theorem section_run {F : Type} (inst : core.ops.function.Fn F Section plain.Traits) (f : F) (T : Section → plain.Traits)
    (tests : Tests inst f T) (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (o : Ordered outsecs order ss)
    (rules : plain.Rules) (fit : Fit rules) (aligns : ∀ s ∈ ss, valid s.align.val) (first last : Std.Usize)
    (low : first.val ≤ last.val) (high : last.val < ss.length) (w : plain.Within) (c : plain.Cursor) (line : Line w c) :
    ∃ r outsecs' w' c', plain.sections inst outsecs order (first,last) w c rules f = ok (r,outsecs',w',c') ∧
      (r = .Ok () → ∃ ss', Ordered outsecs' order ss' ∧ Others order outsecs outsecs' ∧
        Filled rules T order ss first.val (last.val + 1) w w' c c' ss') := by
  have fits := o.fits
  simp only [plain.sections,plain.sections_loop,uncurry_apply_pair]
  have goal := LoopRun.run
    (fun (a : Slice Section × plain.Within × plain.Cursor × Std.Usize) =>
      plain.sections_loop.body inst order rules f last a.1 a.2.1 a.2.2.1 a.2.2.2) (last.val + 1)
    (fun n a => a.2.2.2.val = n ∧ first.val ≤ n ∧ n ≤ last.val + 1 ∧ ∃ ss', Ordered a.1 order ss' ∧ Others order outsecs a.1 ∧
      Filled rules T order ss first.val n w a.2.1 c a.2.2.1 ss')
    (fun b => b.1 = .Ok () → ∃ ss', Ordered b.2.1 order ss' ∧ Others order outsecs b.2.1 ∧
      Filled rules T order ss first.val (last.val + 1) w b.2.2.1 c b.2.2.2 ss') ?_ first.val (outsecs,w,c,first)
    ⟨rfl,le_rfl,by omega,ss,o,⟨rfl,fun _ _ => rfl⟩,.start _ _ _ _ _ _ _ line⟩
  · obtain ⟨⟨r,x,y,z⟩,run,q⟩ := goal
    exact ⟨r,x,y,z,run,q⟩
  rintro n ⟨outs,w₁,c₁,k⟩ ⟨rfl,le,most,ss',o',others,state⟩
  replace le : first.val ≤ k.val := le
  replace most : k.val ≤ last.val + 1 := most
  replace state : Filled rules T order ss first.val k.val w w₁ c c₁ ss' := state
  simp only
  unfold plain.sections_loop.body
  by_cases more : k.val ≤ last.val
  swap
  · refine .inr ⟨(.Ok (),outs,w₁,c₁),?_,fun _ => ⟨ss',o',others,?_⟩⟩
    · rw [ite_eq_right (by scalar_tac)]
    · have : k.val = last.val + 1 := by omega
      rw [← this]; exact state
  rw [ite_eq_left (by scalar_tac)]
  have lt : k.val < ss.length := by omega
  obtain ⟨s,at_⟩ : ∃ s, ss[k.val]? = some s := ⟨_,List.getElem?_eq_getElem lt⟩
  have here := (state.spread.rest k.val (by omega)).trans at_
  obtain ⟨id,j,get,is,index,jv,there⟩ := o'.fetch k here
  obtain ⟨b,eq,flag⟩ : ∃ b, core.option.PartialEqOption.eq core.cmp.PartialEqUsize rules.bss (some j) = ok b ∧
      (b = true → grows rules order k.val) := by
    cases e : rules.bss with
    | none => exact ⟨false,by simp [core.option.PartialEqOption.eq],by simp⟩
    | some i =>
      refine ⟨decide (i = j),by simp [core.option.PartialEqOption.eq],fun h => ⟨id,is,?_⟩⟩
      obtain rfl : i = j := by simpa using h
      simp [e,jv]
  obtain ⟨r,s',w₂,c₂,run,spec⟩ := put s b (T s) w₁ c₁ rules fit (aligns _ (List.mem_of_getElem? at_)) state.line.2.2
    (tests _).2
  simp only [get,index,LoopRun.slot there,(tests s).1,eq,run,bind_ok,uncurry_apply_pair]
  cases r with
  | none =>
    right
    exact ⟨(.Err (.Section j),outs.set j s',w₂,c₂),by simp [core.option.Option.is_none],by simp⟩
  | some u =>
    left
    obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
    obtain ⟨o₂,others₂⟩ := o'.write s' is jv
    refine ⟨(outs.set j s',w₂,c₂,k'),?_,by omega,u3,by omega,by omega,_,o₂,others.trans others₂,
      state.next fit le at_ is flag (aligns _ (List.mem_of_getElem? at_)) (spec rfl)⟩
    simp [core.option.Option.is_none,u1,u2,lift]

#print axioms section_run

end LoadBody
