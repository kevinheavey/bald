import RelroRange

/-! The sections of one LOAD in the default layout, in order. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep LoadStart LoadPlace
namespace LoadBody
set_option linter.unusedSimpArgs false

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

/-- No `.tbss` section comes before the position. -/
def Ahead (ss' : List Section) (P : Nat → Prop) (i : Nat) : Prop := ∀ k u, P k → k < i → ss'[k]? = some u → overlay u = false

/-- A `.tbss` section comes behind the sections before the first one, and behind the `.tbss` sections before it. -/
def Follows (ss' : List Section) (P : Nat → Prop) : Prop :=
  ∀ i j s t, P i → P j → i < j → ss'[i]? = some s → ss'[j]? = some t → overlay t = true → overlay s = true ∨ Ahead ss' P i → fin s ≤ t.addr.val

/-- What the cursor of the `.tbss` sections says of those at the positions `P`. -/
structure Strand (ss' : List Section) (P : Nat → Prop) (t : Option Std.U64) : Prop where
  none_ : t = none → ∀ i s, P i → ss'[i]? = some s → overlay s = false
  some_ : t ≠ none → ∃ i s, P i ∧ ss'[i]? = some s ∧ overlay s = true
  past : ∀ v, t = some v → ∀ i s, P i → ss'[i]? = some s → overlay s = true ∨ Ahead ss' P i → fin s ≤ v.val
  follows : Follows ss' P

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
  range : w.relro = false → RelroRange.OneRun rules T order ss (fun i => first ≤ i ∧ i < n) → RelroRange.Ready rules T ss (fun i => first ≤ i ∧ i < n) c →
    RelroRange.Going rules T ss ss' (fun i => first ≤ i ∧ i < n) w'.relro c c'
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
  strand : w.tbss = none → Strand ss' (fun i => first ≤ i ∧ i < n) w'.tbss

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
    ⟨by have := x.later; have := y.later; omega,by have := x.later; have := y.later; omega⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,fun h => absurd h (by omega),?_,?_,?_,?_⟩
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
  · intro off one ready
    have sub i (h : first ≤ i ∧ i < k) : first ≤ i ∧ i < k + 1 := ⟨h.1,by omega⟩
    exact (x.range off (one.mono sub) (ready.mono sub)).next (fun _ h => h) one ready (fun i p => x.spread.rest i (by omega)) x.spread (Nat.le_refl _)
      (x.starts (by rw [off]; simp)) (x.starts (by rw [off]; simp)).runs low at_ flag y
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
  · intro none_
    have S := x.strand none_
    have kind : overlay s' = overlay s := m.kinds.1
    have before {i r} (h : i < k + 1) (ne : i ≠ k) (f : (ss'.set k s')[i]? = some r) : i < k ∧ ss'[i]? = some r := ⟨by omega,by rw [old i (by omega)] at f; exact f⟩
    have mine {r} (f : (ss'.set k s')[k]? = some r) : r = s' := (Option.some.inj (new.symm.trans f)).symm
    have ahead {i} (h : i ≤ k) (a : Ahead (ss'.set k s') (fun i => first ≤ i ∧ i < k + 1) i) : Ahead ss' (fun i => first ≤ i ∧ i < k) i :=
      fun j u p lt f => a j u ⟨p.1,by omega⟩ lt (by rw [old j (by omega)]; exact f)
    cases kin : overlay s with
    | false =>
      have same := y.hangs.1 kin
      refine ⟨fun e i r p f => ?_,fun e => ?_,fun v e i r p f h => ?_,fun i j r t p q lt f g o h => ?_⟩
      · by_cases c : i = k
        · subst c; rw [mine f,kind,kin]
        · obtain ⟨lt,f⟩ := before p.2 c f
          exact S.none_ (same ▸ e) i r ⟨p.1,lt⟩ f
      · obtain ⟨i,r,p,f,o⟩ := S.some_ (same ▸ e)
        exact ⟨i,r,⟨p.1,by omega⟩,by rw [old i p.2]; exact f,o⟩
      · by_cases c : i = k
        · subst c
          obtain ⟨j,u,q,g,o⟩ := S.some_ (by rw [← same,e]; simp)
          rcases h with h|h
          · rw [mine f,kind,kin] at h; cases h
          · have := ahead (Nat.le_refl _) h j u q q.2 g
            rw [this] at o; cases o
        · obtain ⟨lt,f⟩ := before p.2 c f
          exact S.past v (same ▸ e) i r ⟨p.1,lt⟩ f (h.imp_right (ahead (by omega)))
      · by_cases c : j = k
        · subst c; rw [mine g,kind,kin] at o; cases o
        · obtain ⟨lt',g⟩ := before q.2 c g
          obtain ⟨-,f⟩ := before p.2 (by omega) f
          exact S.follows i j r t ⟨p.1,by omega⟩ ⟨q.1,lt'⟩ lt f g o (h.imp_right (ahead (by omega)))
    | true =>
      obtain ⟨stop,start_⟩ := y.hangs.2 kin
      have up_ (n : Nat) : n ≤ Mir.up n s.align.val := (aligned n _ (valid_pos align)).1
      -- Everything that counts lies before this section.
      have behind {i r} (p : first ≤ i ∧ i < k) (f : ss'[i]? = some r) (h : overlay r = true ∨ Ahead ss' (fun i => first ≤ i ∧ i < k) i) :
          fin r ≤ s'.addr.val := by
        rw [start_]
        cases e : w'.tbss with
        | none =>
          obtain ⟨-,-,-,u,-⟩ := x.spread.back p f
          exact le_trans (u (S.none_ e i r p f)).2 (up_ _)
        | some v => exact le_trans (S.past v e i r p f h) (up_ _)
      have cursor {v} (e : w''.tbss = some v) : v.val = fin s' := by rw [e] at stop; exact Option.some.inj stop
      refine ⟨fun e => (by rw [e] at stop; cases stop),fun _ => ⟨k,s',⟨low,by omega⟩,new,by rw [kind,kin]⟩,fun v e i r p f h => ?_,
        fun i j r t p q lt f g o h => ?_⟩
      · rw [cursor e]
        by_cases c : i = k
        · subst c; rw [mine f]
        · obtain ⟨lt,f⟩ := before p.2 c f
          exact le_trans (behind ⟨p.1,lt⟩ f (h.imp_right (ahead (by omega)))) (Nat.le_add_right ..)
      · obtain ⟨-,f₁⟩ := before p.2 (by omega) f
        have h := h.imp_right (ahead (i := i) (by omega))
        by_cases c : j = k
        · subst c; rw [mine g]; exact behind ⟨p.1,lt⟩ f₁ h
        · obtain ⟨lt',g⟩ := before q.2 c g
          exact S.follows i j r t ⟨p.1,by omega⟩ ⟨q.1,lt'⟩ lt f₁ g o h

theorem Filled.start (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (n : Nat)
    (w : plain.Within) (c : plain.Cursor) (line : Line w c) : Filled rules T order ss n n w w c c ss :=
  ⟨Spread.none _ _ _ (fun i => by omega) _ _ _ _,⟨rfl,rfl,line⟩,⟨le_rfl,le_rfl⟩,
    ⟨fun i _ h => absurd h (by omega),fun i _ h => absurd h (by omega)⟩,
    ⟨fun _ i _ _ h => absurd h (by omega),fun i _ _ _ _ _ h => absurd h (by omega)⟩,
    fun before => ⟨fun _ h => h,fun h a k => absurd (h.symm.trans k) (by simp),before⟩,fun _ _ _ j _ h => absurd h (by omega),
    fun off _ ready => by rw [off]; exact .start (fun i h => by omega) ready.ending ready.low,
    fun k _ _ a b => absurd a (by omega),fun _ => ⟨rfl,rfl⟩,fun off on => absurd (off.symm.trans on) (by simp),fun _ h => absurd h (lt_irrefl _),
    fun none_ h _ => ⟨fun v e => absurd (none_.symm.trans e) (by simp),fun i _ a b => absurd a (by omega)⟩,
    fun none_ => ⟨fun _ i _ p => absurd p.1 (by omega),fun h => absurd none_ h,fun v e => absurd (none_.symm.trans e) (by simp),fun i _ _ _ p => absurd p.1 (by omega)⟩⟩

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
