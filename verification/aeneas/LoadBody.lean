import RelroRange

/-! The sections of one LOAD in the default layout, in order. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep LoadStart LoadPlace
namespace LoadBody
set_option linter.unusedSimpArgs false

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

theorem Filled.next {rules T order ss first w w' w'' c c' c'' ss'} {k : Nat} {s s' : Section} {id : Id} {bss : Bool} (fit : Fit rules)
    (x : Filled rules T order ss first k w w' c c' ss') (low : first ≤ k) (at_ : ss[k]? = some s) (is : order.val[k]? = some id)
    (flag : bss = true → grows rules order k) (y : Put rules bss (T s) s s' w' w'' c' c'') :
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
    ⟨by have := x.later; have := y.later; omega,by have := x.later; have := y.later; omega⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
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

theorem Filled.start (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (ss : List Section) (n : Nat)
    (w : plain.Within) (c : plain.Cursor) (line : Line w c) : Filled rules T order ss n n w w c c ss :=
  ⟨Spread.none _ _ _ (fun i => by omega) _ _ _ _,⟨rfl,rfl,line⟩,⟨le_rfl,le_rfl⟩,
    ⟨fun i _ h => absurd h (by omega),fun i _ h => absurd h (by omega)⟩,
    ⟨fun _ i _ _ h => absurd h (by omega),fun i _ _ _ _ _ h => absurd h (by omega)⟩,
    fun before => ⟨fun _ h => h,fun h a k => absurd (h.symm.trans k) (by simp),before⟩,fun _ _ _ j _ h => absurd h (by omega),
    fun off _ ready => by rw [off]; exact .start (fun i h => by omega) ready.ending,
    fun k _ _ a b => absurd a (by omega)⟩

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
      state.next fit le at_ is flag (spec rfl)⟩
    simp [core.option.Option.is_none,u1,u2,lift]

#print axioms section_run

end LoadBody
