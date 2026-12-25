import LoadSpread

/-! Where the RELRO range of the default layout ends: past every section that RELRO protects, and on a page that ends
before the first section that stays writable. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep LoadStart LoadPlace LoadBody
namespace RelroRange

/-- RELRO protects one run of sections, without the slots of a lazy GOT. The header of that is its last part. -/
structure OneRun (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (P : Nat → Prop) : Prop where
  run : ∀ i k j s u t, P i → P k → P j → i ≤ k → k < j → ss[i]? = some s → ss[k]? = some u → ss[j]? = some t →
    Guarded rules (T s) → exposed rules T u → ¬shielded rules T t
  kinds : ∀ i s, P i → ss[i]? = some s → (rules.relro && (T s).relro) = true →
    ¬LoadBody.grows rules order i ∧ ((T s).lazy = true → rules.lazy.val = 0)

/-- What placed sections say about the range. -/
structure Ranged (rules : plain.Rules) (T : Section → plain.Traits) (ss ss' : List Section) (P : Nat → Prop) (run : Bool)
    (c : plain.Cursor) : Prop where
  ending : Ending rules run c
  covers : ∀ i s s', P i → ss[i]? = some s → ss'[i]? = some s' → shielded rules T s → c.relro_start ≠ none ∧ fin s' ≤ c.relro_end.val
  /-- What stays writable and does not come before the range lies past it. -/
  leaves : ∀ i s s' a, P i → ss[i]? = some s → ss'[i]? = some s' → exposed rules T s → 0 < s'.size.val → c.relro_start = some a →
    a.val ≤ s'.addr.val → run = false ∧
      ∃ n ≤ s'.size.val, (n = 0 ∨ (T s).lazy = true ∧ n = rules.lazy.val) ∧ Mir.up c.relro_end.val rules.pages.relro.val ≤ s'.addr.val + n
  low : ∀ a, c.relro_start = some a → a.val ≤ c.relro_end.val

/-- The same inside one LOAD, where the range can still grow. -/
structure Going (rules : plain.Rules) (T : Section → plain.Traits) (ss ss' : List Section) (P : Nat → Prop) (run : Bool)
    (c c' : plain.Cursor) : Prop extends Ranged rules T ss ss' P run c' where
  /-- A range that ended stays as it is. -/
  over : c.relro_start ≠ none → c'.relro_start ≠ none ∧ c'.relro_end = c.relro_end ∧ run = false
  /-- After the end, a section that stays writable has come. -/
  past : c.relro_start = none → c'.relro_start ≠ none → run = false →
    ∃ i k s u, P i ∧ P k ∧ i ≤ k ∧ ss[i]? = some s ∧ ss[k]? = some u ∧ Guarded rules (T s) ∧ exposed rules T u

/-- The cursor before a LOAD, or before some of its sections. -/
structure Ready (rules : plain.Rules) (T : Section → plain.Traits) (ss : List Section) (P : Nat → Prop) (c : plain.Cursor) : Prop where
  ending : Ending rules false c
  over : c.relro_start ≠ none → ∀ i s, P i → ss[i]? = some s → ¬shielded rules T s
  low : ∀ a, c.relro_start = some a → a.val ≤ c.relro_end.val

theorem OneRun.mono {rules T order ss} {P Q : Nat → Prop} (x : OneRun rules T order ss Q) (h : ∀ i, P i → Q i) : OneRun rules T order ss P :=
  ⟨fun i k j s u t a b c => x.run i k j s u t (h i a) (h k b) (h j c),fun i s a => x.kinds i s (h i a)⟩

theorem Ready.mono {rules T ss c} {P Q : Nat → Prop} (x : Ready rules T ss Q c) (h : ∀ i, P i → Q i) : Ready rules T ss P c :=
  ⟨x.ending,fun a i s b => x.over a i s (h i b),x.low⟩

theorem Ranged.empty {rules T ss ss'} {P : Nat → Prop} {c : plain.Cursor} (no : ∀ i, ¬P i) (e : Ending rules false c)
    (low : ∀ a, c.relro_start = some a → a.val ≤ c.relro_end.val) : Ranged rules T ss ss' P false c :=
  ⟨e,fun i _ _ h => absurd h (no i),fun i _ _ _ h => absurd h (no i),low⟩

theorem Going.start {rules T ss ss'} {P : Nat → Prop} {c : plain.Cursor} (no : ∀ i, ¬P i) (e : Ending rules false c)
    (low : ∀ a, c.relro_start = some a → a.val ≤ c.relro_end.val) : Going rules T ss ss' P false c c :=
  ⟨.empty no e low,fun h => ⟨h,rfl,rfl⟩,fun h k => absurd h k⟩

/-- One more section. -/
theorem Going.next {rules T order ss first w' w'' c c' c'' ss' a o b p w} {k : Nat} {s s' : Section} {bss : Bool} {R : Nat → Prop}
    (r : Going rules T ss ss' (fun i => first ≤ i ∧ i < k) w'.relro c c') (sub : ∀ i, first ≤ i ∧ i < k + 1 → R i)
    (one : OneRun rules T order ss R) (ready : Ready rules T ss R c) (rest : ∀ i, k ≤ i → ss'[i]? = ss[i]?)
    (spread : Spread (LoadBody.grows rules order) ss ss' (fun i => first ≤ i ∧ i < k) a o b p) (high : b ≤ c'.address.val)
    (starts : Began (At rules T ss ss' fun i => first ≤ i ∧ i < k) w c c') (runs : w'.relro = true → c'.relro_start ≠ none) (low : first ≤ k) (at_ : ss[k]? = some s)
    (flag : bss = true → LoadBody.grows rules order k) (y : Put rules bss (T s) s s' w' w'' c' c'') :
    Going rules T ss (ss'.set k s') (fun i => first ≤ i ∧ i < k + 1) w''.relro c c'' := by
  have here : ss'[k]? = some s := (rest k (Nat.le_refl _)).trans at_
  have new : (ss'.set k s')[k]? = some s' := List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1
  have old i (h : i < k) : (ss'.set k s')[i]? = ss'[i]? := List.getElem?_set_ne (by omega)
  have mine : R k := sub k ⟨low,by omega⟩
  have before := runs
  have started := y.starts before
  -- Nothing protected comes after the end.
  have once : c'.relro_start ≠ none → w'.relro = false → lives s → (rules.relro && (T s).relro) = false := by
    intro h z live
    by_contra is
    rw [Bool.not_eq_false] at is
    have mark : shielded rules T s := ⟨live.1,live.2,is⟩
    by_cases first_ : c.relro_start = none
    · obtain ⟨i,j,a,b,p,q,le,ai,bj,g,e⟩ := r.past first_ h z
      exact one.run i j k a b s (sub i (by omega)) (sub j (by omega)) mine le (by omega) ai bj at_ g e mark
    · exact ready.over first_ k s mine at_ mark
  have z := y.stops before r.ending (fun is => by
    obtain ⟨a,b⟩ := one.kinds k s mine at_ is
    exact ⟨by cases bss; rfl; exact absurd (flag rfl) a,b⟩) once
  have goes {a} (h : c'.relro_start = some a) : c''.relro_start = some a := started.kept a h
  have on (h : c'.relro_start ≠ none) : c''.relro_start ≠ none := by
    cases e : c'.relro_start with
    | none => exact absurd e h
    | some a => rw [goes e]; simp
  refine ⟨⟨z.ending,?_,?_,fun a e => ?low⟩,?_,?_⟩
  case low =>
    cases h : c'.relro_start with
    | none => exact z.opens h a e
    | some b =>
      obtain rfl := Option.some.inj ((goes h).symm.trans e)
      exact le_trans (r.low b h) (z.grows (by rw [h]; simp)).1
  rotate_left 2
  · intro h
    obtain ⟨a,b,d⟩ := r.over h
    refine ⟨on a,((z.grows a).2 d).trans b,?_⟩
    by_contra run
    rw [Bool.not_eq_false] at run
    -- Only a section that RELRO protects starts a run.
    obtain ⟨live,is⟩ := z.wakes d run
    rw [once a d live] at is; cases is
  · intro h h' done_
    by_cases start : c'.relro_start = none
    · obtain ⟨a,e⟩ := Option.ne_none_iff_exists'.mp h'
      obtain ⟨q,⟨rfl,g⟩,live,-⟩ := started.fresh start a e
      have own : overlay s = false := by have := live.1; rw [y.same] at this; exact this
      exact ⟨k,k,s,s,⟨low,by omega⟩,⟨low,by omega⟩,le_rfl,at_,at_,g,own,by rw [← (y.ends own).2 live.2]; exact done_⟩
    · cases run : w'.relro with
      | false =>
        obtain ⟨i,j,a,b,p,q,rest⟩ := r.past h start run
        exact ⟨i,j,a,b,⟨p.1,by omega⟩,⟨q.1,by omega⟩,rest⟩
      | true =>
        obtain ⟨a,e⟩ := Option.ne_none_iff_exists'.mp start
        obtain ⟨q,⟨i,t,p,f,-,g,-⟩,-,-⟩ := starts.fresh h a e
        exact ⟨i,k,t,s,⟨p.1,by have := p.2; omega⟩,⟨low,by omega⟩,by have := p.2; omega,f,at_,g,z.shuts run done_⟩
  · intro i t t' ⟨a,b⟩ f f' mark
    by_cases e : i = k
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      obtain rfl := Option.some.inj (new.symm.trans f')
      exact ⟨started.runs (y.runs mark.1 mark.2.1 mark.2.2),(z.covers ⟨mark.1,mark.2.1⟩ mark.2.2).ge⟩
    · rw [old i (by omega)] at f'
      obtain ⟨h,le⟩ := r.covers i t t' ⟨a,by omega⟩ f f' mark
      exact ⟨on h,le_trans le (z.grows h).1⟩
  · intro i t t' a ⟨p,q⟩ f f' mark live is le
    by_cases e : i = k
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      obtain rfl := Option.some.inj (new.symm.trans f')
      exact ⟨by rw [(y.ends mark.1).2 live]; exact mark.2,z.leaves mark.1 mark.2 (by rw [is]; simp)⟩
    · rw [old i (by omega)] at f'
      obtain ⟨t₀,f₀,m,u,-⟩ := spread.back ⟨p,by omega⟩ f'
      obtain rfl := Option.some.inj (f.symm.trans f₀)
      have low_ := (u (by rw [m.kinds.1]; exact mark.1)).2
      cases start : c'.relro_start with
      | none =>
        obtain ⟨q,⟨rfl,-⟩,l,rfl⟩ := started.fresh start a is
        have own : overlay s = false := by have := l.1; rw [y.same] at this; exact this
        have := (y.memory own).1
        unfold fin at low_
        omega
      | some b =>
        obtain rfl : b = a := Option.some.inj ((goes start).symm.trans is)
        obtain ⟨run,n,small,lazy_,far⟩ := r.leaves i t t' b ⟨p,by omega⟩ f f' mark live start le
        have some_ : c'.relro_start ≠ none := by rw [start]; simp
        rw [(z.grows some_).2 run]
        refine ⟨?_,n,small,lazy_,far⟩
        by_contra again
        rw [Bool.not_eq_false] at again
        obtain ⟨live',is'⟩ := z.wakes run again
        rw [once some_ run live'] at is'; cases is'

/-- A LOAD ends the range on a page. -/
theorem Going.close {rules T ss ss' P run c c' c''} (r : Going rules T ss ss' P run c c') (start : c''.relro_start = c'.relro_start)
    (stop : c''.relro_end = c'.relro_end)
    (is : c''.address.val = if run = true then Mir.up c'.address.val rules.pages.relro.val else c'.address.val) :
    Ranged rules T ss ss' P false c'' := by
  refine ⟨fun h => ?_,by rw [start,stop]; exact r.covers,fun i s s' a p f f' m l h le => ⟨rfl,?_⟩,by rw [start,stop]; exact r.low⟩
  · have := r.ending (by rw [← start]; exact h)
    simp only [Bool.false_eq_true,ite_false,stop]
    cases run with
    | true => simp only [ite_true] at this is; rw [is,this]
    | false => simp only [Bool.false_eq_true,ite_false] at this is; rw [is]; exact this
  · rw [stop]; exact (r.leaves i s s' a p f f' m l (start.symm.trans h) le).2

/-- Two runs of LOADs. A range that starts in the first one does not change in the second one. -/
theorem Ranged.join {rules T gr ss ss₁ ss₂ w a o b p o' b' p'} {P Q R : Nat → Prop} {c₁ c₂ : plain.Cursor}
    (x : Ranged rules T ss ss₁ P false c₁) (y : Ranged rules T ss₁ ss₂ Q false c₂) (split : ∀ i, R i ↔ (P i ∨ Q i))
    (kept : ∀ i, P i → ss₂[i]? = ss₁[i]?) (fresh : ∀ i, Q i → ss₁[i]? = ss[i]?)
    (spread : Spread gr ss ss₁ P a o b p) (high : b ≤ c₁.address.val) (spread' : Spread gr ss₁ ss₂ Q c₁.address.val o' b' p')
    (over : c₁.relro_start ≠ none → c₂.relro_end = c₁.relro_end) (starts : Began (At rules T ss₁ ss₂ Q) w c₁ c₂) :
    Ranged rules T ss ss₂ R false c₂ := by
  refine ⟨y.ending,fun i s s' q f f' m => ?_,fun i s s' x₀ q f f' m live is le => ⟨rfl,?_⟩,y.low⟩
  · rcases (split i).mp q with h|h
    · obtain ⟨g,e⟩ := x.covers i s s' h f ((kept i h).symm.trans f') m
      rw [over g]
      obtain ⟨z,at_⟩ := Option.ne_none_iff_exists'.mp g
      exact ⟨by rw [starts.kept z at_]; simp,e⟩
    · exact y.covers i s s' h ((fresh i h).trans f) f' m
  · rcases (split i).mp q with h|h
    · have f₁ := (kept i h).symm.trans f'
      cases g : c₁.relro_start with
      | some z =>
        obtain rfl := Option.some.inj ((starts.kept z g).symm.trans is)
        rw [over (by rw [g]; simp)]
        exact (x.leaves i s s' z h f f₁ m live g le).2
      | none =>
        -- The range starts behind this section.
        obtain ⟨t,⟨j,t₀,q',-,ft,-⟩,l,rfl⟩ := starts.fresh g x₀ is
        obtain ⟨u,fu,mu,hu,-⟩ := spread.back h f₁
        obtain rfl := Option.some.inj (f.symm.trans fu)
        have low := (hu (by rw [mu.kinds.1]; exact m.1)).2
        have far := ((spread'.back q' ft).choose_spec.2.2.1 l.1).1
        unfold fin at low
        omega
    · exact (y.leaves i s s' x₀ h ((fresh i h).trans f) f' m live is le).2

#print axioms Going.next
#print axioms Going.close
#print axioms Ranged.join

end RelroRange
