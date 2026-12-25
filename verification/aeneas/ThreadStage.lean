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

/-- Every output section with thread-local data has its place in the order. Only offsets of sections without memory differ. -/
def Listed (ss' : List Step.Section) (a : BaldStage.Addresses) : Prop :=
  ∀ o ∈ a.outputs, o.flags.val.testBit 1 → ∃ t ∈ ss', loaded t ∧ o = { staged t with offset := o.offset } ∧ (Lives o → o = staged t)

theorem threads (N : Near rules T order ss ss' n low top) (R : Runs (ss'.map staged) a) (B : Block ss')
    (N₀ : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → loaded t → loaded s) (listed : Listed ss' a)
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
    obtain ⟨t,mt,l,e,same⟩ := listed o mo (alloc o mo bit (by omega))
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

#print axioms threads
end ThreadStage
