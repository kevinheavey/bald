import LayoutThread
import DefaultStage

/-! The thread-local block of an ordinary link. The facts about single sections, which the block needs (`LayoutPlaces.Threads`), follow from the layout of the
sections in their order (`LoadStage.Near`, `LoadStage.Runs`). -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace ThreadStage
open LoadStage LayoutStage LayoutPlaces
open LinkReference.Tls.Audit (Holds Backs)
open Relr.Dynamic.TlsLayout

abbrev local_ (s : Step.Section) : Prop := loaded s ∧ s.flags.val.testBit 10

/-- The thread-local sections in the order of the file: they lie together, with the same permissions, and those with bytes in the file come first. -/
structure Block (ss' : List Step.Section) : Prop where
  run : ∀ (i j : Nat) s t, i ≤ j → ss'[i]? = some s → ss'[j]? = some t → local_ s → local_ t → ∀ k, i ≤ k → k ≤ j →
    ∃ x, ss'[k]? = some x ∧ local_ x ∧ BaldStage.access x.flags.val = BaldStage.access s.flags.val
  zeros : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → local_ s → local_ t → s.sh_type.val = 8 → t.sh_type.val = 8

variable {rules : bald_layout_builtin_step.plain.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits} {order : Slice LoadBody.Id}
  {ss ss' : List Step.Section} {n low top : Nat} {a : BaldStage.Addresses}

/-- Placing sections keeps the block. -/
theorem Block.moved (B : Block ss) (len : ss'.length = ss.length) (keeps : ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' →
    s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val) : Block ss' := by
  have back {k : Nat} {s' : Step.Section} (f : ss'[k]? = some s') : ∃ s, ss[k]? = some s ∧ s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ (local_ s' ↔ local_ s) := by
    obtain ⟨s,g⟩ : ∃ s, ss[k]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← len]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
    obtain ⟨a,b,-⟩ := keeps k s s' g f
    exact ⟨s,g,a,b,by unfold local_; rw [allocated_bit,allocated_bit,a]⟩
  constructor
  · intro i j s t le f g ls lt k a b
    obtain ⟨s₀,f₀,fl,-,ls₀⟩ := back f
    obtain ⟨t₀,g₀,-,-,lt₀⟩ := back g
    obtain ⟨x,h,lx,ax⟩ := B.run i j s₀ t₀ le f₀ g₀ (ls₀.mp ls) (lt₀.mp lt) k a b
    obtain ⟨x',h'⟩ : ∃ x', ss'[k]? = some x' := ⟨_,List.getElem?_eq_getElem (by rw [len]; exact (List.getElem?_eq_some_iff.mp h).1)⟩
    obtain ⟨x₀,h₀,fx,-,lx₀⟩ := back h'
    cases h.symm.trans h₀
    exact ⟨x',h',lx₀.mpr lx,by rw [fx,fl]; exact ax⟩
  · intro i j s t lt f g ls lt' z
    obtain ⟨s₀,f₀,-,ty,ls₀⟩ := back f
    obtain ⟨t₀,g₀,-,ty',lt₀⟩ := back g
    rw [ty']; exact B.zeros i j s₀ t₀ lt f₀ g₀ (ls₀.mp ls) (lt₀.mp lt') (by rw [← ty]; exact z)

theorem threads (N : Near rules T order ss ss' n low top) (R : Runs (ss'.map staged) a) (B : Block ss')
    (N₀ : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → loaded t → loaded s) (covers : DefaultStage.Covers order ss' a)
    (alloc : ∀ o ∈ a.outputs, o.flags.val.testBit 10 → 0 < o.size.val → o.flags.val.testBit 1)
    (power : ∀ s ∈ ss', local_ s → s.align.val = 2^s.align.val.log2)
    (small : ∀ s ∈ ss', local_ s → ∀ t ∈ ss', local_ t → s.addr.val + s.size.val + t.align.val ≤ 2^47) :
    Threads (a.outputs.map TlsStage.view) a.loads := by
  -- The section in the order behind one of the block.
  have find {v : Mir.Section} (mem : v ∈ a.outputs.map TlsStage.view) (h : Holds v) : ∃ (k : Nat) (t : Step.Section) (o : Out.Section), ss'[k]? = some t ∧ local_ t ∧
      v = TlsStage.view o ∧ o = { staged t with offset := o.offset } ∧ (Lives o → o = staged t) ∧ 0 < t.size.val := by
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp mem
    have bit : o.flags.val.testBit 10 := by
      have h : o.flags.val &&& 1024 ≠ 0 := h.1
      have e := Nat.and_two_pow o.flags.val 10
      cases b : o.flags.val.testBit 10
      · rw [b] at e; exact absurd e h
      · rfl
    have size : o.size.val ≠ 0 := h.2
    obtain ⟨t,mt,l,e,same⟩ := covers.listed o mo (alloc o mo bit (by omega))
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mt
    have fl : o.flags = t.flags := by rw [e]; rfl
    have sz : o.size = t.size := by rw [e]; rfl
    exact ⟨k,t,o,f,⟨l,by rw [← fl]; exact bit⟩,rfl,e,same,by rw [← sz]; omega⟩
  have facts {o : Out.Section} {t : Step.Section} (e : o = { staged t with offset := o.offset }) : o.addr = t.addr ∧ o.size = t.size ∧ o.align = t.align ∧
      o.sh_type = t.sh_type ∧ o.flags = t.flags := by rw [e]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  constructor
  · intro v mv h
    obtain ⟨k,t,o,f,l,rfl,e,-,-⟩ := find mv h
    show o.align.val = 2^o.align.val.log2
    rw [(facts e).2.2.1]
    exact power t (List.mem_of_getElem? f) l
  · intro v mv h w mw h'
    obtain ⟨k,t,o,f,l,rfl,e,-,-⟩ := find mv h
    obtain ⟨k',t',o',f',l',rfl,e',-,-⟩ := find mw h'
    show o.addr.val + o.size.val + o'.align.val ≤ _
    rw [(facts e).1,(facts e).2.1,(facts e').2.2.1]
    exact small t (List.mem_of_getElem? f) l t' (List.mem_of_getElem? f') l'
  · intro v mv h z w mw h' z'
    obtain ⟨k,t,o,f,l,rfl,e,same,size⟩ := find mv h
    obtain ⟨k',t',o',f',l',rfl,e',same',size'⟩ := find mw h'
    have stored {o : Out.Section} (z : (TlsStage.view o).nobits = false) : o.sh_type.val ≠ 8 := by simpa [TlsStage.view] using z
    have live {o : Out.Section} {t : Step.Section} (e : o = { staged t with offset := o.offset }) (l : local_ t) (z : o.sh_type.val ≠ 8) (p : 0 < t.size.val) : Lives o := by
      obtain ⟨-,sz,-,-,fl⟩ := facts e
      exact ⟨by rw [fl]; exact (allocated_bit t).mp l.1,fun h => z h.2,by rw [sz]; exact p⟩
    have is := same (live e l (stored z) size)
    have is' := same' (live e' l' (stored z') size')
    have y : t.sh_type.val ≠ 8 := by rw [← (facts e).2.2.2.1]; exact stored z
    have y' : t'.sh_type.val ≠ 8 := by rw [← (facts e').2.2.2.1]; exact stored z'
    -- All between two sections with bytes have bytes too.
    have both {i j : Nat} {s t : Step.Section} (le : i ≤ j) (f : ss'[i]? = some s) (g : ss'[j]? = some t) (ls : local_ s) (lt : local_ t)
        (yt : t.sh_type.val ≠ 8) (p : 0 < s.size.val) (q : 0 < t.size.val) : ∃ h ∈ a.loads, BaldStage.Carries (staged s) h ∧ BaldStage.Carries (staged t) h := by
      refine R i j (staged s) (staged t) le (by simp [f]) (by simp [g]) p q fun k a b => ?_
      obtain ⟨x,fx,lx,ax⟩ := B.run i j s t le f g ls lt k a b
      refine ⟨staged x,by simp [fx],(allocated_bit x).mp lx.1,fun zx => ?_,ax⟩
      rcases Nat.lt_or_eq_of_le b with lt'|rfl
      · exact yt (B.zeros k j x t lt' fx g lx lt zx)
      · obtain rfl := Option.some.inj (fx.symm.trans g); exact yt zx
    have backs {t : Step.Section} {h : LinkReference.Program} (c : BaldStage.Carries (staged t) h) (y : t.sh_type.val ≠ 8) : Backs h (TlsStage.view (staged t)) := by
      obtain ⟨p,q⟩ := c.stored y
      exact ⟨c.start,p,q⟩
    rw [is,is']
    rcases Nat.le_total k k' with le|le
    · obtain ⟨h,m,c,c'⟩ := both le f f' l l' y' size size'
      exact ⟨h,m,backs c y,backs c' y'⟩
    · obtain ⟨h,m,c',c⟩ := both le f' f l' l y size' size
      exact ⟨h,m,backs c y,backs c' y'⟩
  · intro v mv h z w mw h' z'
    obtain ⟨k,t,o,f,l,rfl,e,-,-⟩ := find mv h
    obtain ⟨k',t',o',f',l',rfl,e',-,-⟩ := find mw h'
    have y : t.sh_type.val ≠ 8 := by rw [← (facts e).2.2.2.1]; simpa [TlsStage.view] using z
    have y' : t'.sh_type.val = 8 := by rw [← (facts e').2.2.2.1]; simpa [TlsStage.view] using z'
    show o.addr.val + o.size.val ≤ o'.addr.val
    rw [(facts e).1,(facts e).2.1,(facts e').1]
    have kind (x : Step.Section) (lx : local_ x) : LoadPlace.overlay x = true ↔ x.sh_type.val = 8 := by
      unfold LoadPlace.overlay
      rw [lx.2,Bool.true_and]; exact zero_bits x
    have lt : k < k' := by
      rcases Nat.lt_trichotomy k k' with h|rfl|h
      · exact h
      · obtain rfl := Option.some.inj (f.symm.trans f'); exact absurd y' y
      · exact absurd (B.zeros k' k t' t h f' f l' l y') y
    refine N.threads k k' t t' lt f f' (fun m a b => ?_) ((kind t' l').mpr y') (.inr fun m u before g => ?_)
    · obtain ⟨x,fx,lx,ax⟩ := B.run k k' t t' (Nat.le_of_lt lt) f f' l l' m a b
      refine ⟨x,fx,lx.1,?_,ax⟩
      show (x.flags &&& 1024#u64 != 0#u64) = true
      rw [SectionStep.flag x.flags 1024#u64 10 rfl]; exact lx.2
    · cases o : LoadPlace.overlay u with
      | false => rfl
      | true =>
        exfalso
        have o : (u.flags.val.testBit 10 && LoadPlace.zero u) = true := o
        obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp o
        exact y (B.zeros m k u t before g f ⟨N₀ m k u t before g f l.1,p⟩ l ((zero_bits u).mp q))

/-- **Each thread-local section ends before the next one starts,** in a thread's copy of the block. -/
theorem discrete (N : Near rules T order ss ss' n low top) (B : Block ss')
    (N₀ : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → loaded t → loaded s) (covers : DefaultStage.Covers order ss' a) :
    Discrete a.outputs := by
  have kind (x : Step.Section) (lx : local_ x) : LoadPlace.overlay x = true ↔ x.sh_type.val = 8 := by
    unfold LoadPlace.overlay
    rw [lx.2,Bool.true_and]; exact zero_bits x
  have next {k k' : Nat} {t t' : Step.Section} (lt : k < k') (f : ss'[k]? = some t) (f' : ss'[k']? = some t') (l : local_ t) (l' : local_ t') :
      LoadBody.fin t ≤ t'.addr.val := by
    cases o' : LoadPlace.overlay t' with
    | false =>
      refine N.ahead k k' t t' lt f f' l.1 l'.1 ?_ o'
      cases o : LoadPlace.overlay t with
      | false => rfl
      | true => rw [(kind t' l').mpr (B.zeros k k' t t' lt f f' l l' ((kind t l).mp o))] at o'; cases o'
    | true =>
      refine N.threads k k' t t' lt f f' (fun m a b => ?_) o' ?_
      · obtain ⟨x,fx,lx,ax⟩ := B.run k k' t t' (Nat.le_of_lt lt) f f' l l' m a b
        refine ⟨x,fx,lx.1,?_,ax⟩
        show (x.flags &&& 1024#u64 != 0#u64) = true
        rw [SectionStep.flag x.flags 1024#u64 10 rfl]; exact lx.2
      · by_cases o : LoadPlace.overlay t = true
        · exact .inl o
        refine .inr fun m u before g => ?_
        cases w : LoadPlace.overlay u with
        | false => rfl
        | true =>
          have w' : (u.flags.val.testBit 10 && LoadPlace.zero u) = true := w
          have lu : local_ u := ⟨N₀ m k u t before g f l.1,((Bool.and_eq_true _ _).mp w').1⟩
          exact absurd ((kind t l).mpr (B.zeros m k u t before g f lu l ((kind u lu).mp w))) o
  intro x y o o' lt f f' m t m' t'
  obtain ⟨i,id,s,h,rfl,g,l,e⟩ := covers.at_ x o f m
  obtain ⟨j,id',s',h',rfl,g',l',e'⟩ := covers.at_ y o' f' m'
  have ls : local_ s := ⟨l,by rw [e] at t; exact t⟩
  have ls' : local_ s' := ⟨l',by rw [e'] at t'; exact t'⟩
  rw [show o.addr = s.addr by rw [e]; rfl,show o.size = s.size by rw [e]; rfl,show o'.addr = s'.addr by rw [e']; rfl,show o'.size = s'.size by rw [e']; rfl]
  rcases Nat.lt_trichotomy i j with u|rfl|u
  · exact .inl (next u g g' ls ls')
  · rw [h] at h'; cases h'; omega
  · exact .inr (next u g' g ls' ls)

/-- **The first section has the alignment of the block,** and the lowest address. -/
theorem leading (N : Near rules T order ss ss' n low top) (B : Block ss')
    (N₀ : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → loaded t → loaded s) (covers : DefaultStage.Covers order ss' a)
    (alloc : ∀ o ∈ a.outputs, o.flags.val.testBit 10 → 0 < o.size.val → o.flags.val.testBit 1)
    (full : ∀ s ∈ ss', local_ s → 0 < s.size.val) (power : ∀ s ∈ ss', local_ s → s.align.val = 2^s.align.val.log2) {most : Nat}
    (below : ∀ s ∈ ss', local_ s → s.align.val ≤ most)
    (raised : ∀ (i : Nat) s, ss'[i]? = some s → local_ s → (∀ (j : Nat) t, j < i → ss'[j]? = some t → ¬t.flags.val.testBit 10) → most ≤ s.align.val) :
    Leading (a.outputs.map TlsStage.view) := by
  have find {v : Mir.Section} (mem : v ∈ a.outputs.map TlsStage.view) (h : Holds v) : ∃ (k : Nat) (t : Step.Section), ss'[k]? = some t ∧ local_ t ∧
      v.addr = t.addr.val ∧ v.align = t.align.val := by
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp mem
    have bit : o.flags.val.testBit 10 := by
      have h : o.flags.val &&& 1024 ≠ 0 := h.1
      have e := Nat.and_two_pow o.flags.val 10
      cases b : o.flags.val.testBit 10
      · rw [b] at e; exact absurd e h
      · rfl
    have size : o.size.val ≠ 0 := h.2
    obtain ⟨t,mt,l,e,-⟩ := covers.listed o mo (alloc o mo bit (by omega))
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mt
    exact ⟨k,t,f,⟨l,by rw [show t.flags = o.flags by rw [e]; rfl]; exact bit⟩,by show o.addr.val = _; rw [e]; rfl,by show o.align.val = _; rw [e]; rfl⟩
  have kind (x : Step.Section) (lx : local_ x) : LoadPlace.overlay x = true ↔ x.sh_type.val = 8 := by
    unfold LoadPlace.overlay
    rw [lx.2,Bool.true_and]; exact zero_bits x
  intro v mv hv lowest w mw hw
  obtain ⟨k,s,f,ls,ea,-⟩ := find mv hv
  obtain ⟨m,t,g,lt,-,el⟩ := find mw hw
  -- The first thread-local section of the order.
  obtain ⟨i,x,fx,lx,first_⟩ : ∃ (i : Nat) (x : Step.Section), ss'[i]? = some x ∧ local_ x ∧ ∀ (j : Nat) u, j < i → ss'[j]? = some u → ¬u.flags.val.testBit 10 := by
    have ex : ∃ i, ∃ x : Step.Section, ss'[i]? = some x ∧ x.flags.val.testBit 10 := ⟨k,s,f,ls.2⟩
    classical
    obtain ⟨x,fx,tx⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex,x,fx,⟨?_,tx⟩,fun j u lt h t => Nat.find_min ex lt ⟨u,h,t⟩⟩
    rcases Nat.lt_or_eq_of_le (Nat.find_min' ex ⟨s,f,ls.2⟩) with lt|e
    · exact N₀ _ k x s lt fx f ls.1
    · rw [e] at fx; cases fx.symm.trans f; exact ls.1
  -- It comes before all others.
  have before {j : Nat} {u : Step.Section} (lt' : i < j) (h : ss'[j]? = some u) (lu : local_ u) : x.addr.val + x.size.val ≤ u.addr.val := by
    cases o : LoadPlace.overlay u with
    | false =>
      refine N.ahead i j x u lt' fx h lx.1 lu.1 ?_ o
      cases o' : LoadPlace.overlay x with
      | false => rfl
      | true => rw [(kind u lu).mpr (B.zeros i j x u lt' fx h lx lu ((kind x lx).mp o'))] at o; cases o
    | true =>
      refine N.threads i j x u lt' fx h (fun q p r => ?_) o (.inr fun q y p e => ?_)
      · obtain ⟨y,fy,ly,ay⟩ := B.run i j x u (Nat.le_of_lt lt') fx h lx lu q p r
        refine ⟨y,fy,ly.1,?_,ay⟩
        show (y.flags &&& 1024#u64 != 0#u64) = true
        rw [SectionStep.flag y.flags 1024#u64 10 rfl]; exact ly.2
      · have := first_ q y p e
        unfold LoadPlace.overlay
        rw [Bool.eq_false_iff.mpr this]; rfl
  have same : k = i := by
    by_contra ne
    have lt' : i < k := by
      by_contra no
      exact first_ k s (by omega) f ls.2
    have a := before lt' f ls
    have b := full x (List.mem_of_getElem? fx) lx
    -- The first one is an output section, too.
    obtain ⟨o,mo,e⟩ := covers.shown x (List.mem_of_getElem? fx) lx.1
    have fl : o.flags = x.flags := by rw [e]; rfl
    have sz : o.size = x.size := by rw [e]; rfl
    have ad : o.addr = x.addr := by rw [e]; rfl
    have := lowest (TlsStage.view o) (List.mem_map_of_mem mo) ⟨by
      show o.flags.val &&& 1024 ≠ 0
      rw [fl]
      have t : x.flags.val.testBit 10 = true := lx.2
      have := Nat.and_two_pow x.flags.val 10
      rw [t] at this
      have this : x.flags.val &&& 1024 = 1024 := this
      rw [this]; decide,by show o.size.val ≠ 0; rw [sz]; omega⟩
    rw [ea] at this
    have this : s.addr.val ≤ o.addr.val := this
    rw [ad] at this
    omega
  subst same
  cases fx.symm.trans f
  rw [ea,el]
  have mx := List.mem_of_getElem? f
  have mt := List.mem_of_getElem? g
  have div : t.align.val ∣ s.align.val := LinkReference.Tls.Audit.power_dvd (power t mt lt) (power s mx ls) (Nat.le_trans (below t mt lt) (raised k s f ls first_))
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero (N.level s mx ls.1)))

#print axioms threads
#print axioms discrete
#print axioms leading
end ThreadStage
