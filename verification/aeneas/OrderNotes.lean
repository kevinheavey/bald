import NotePlaces
import RankFits
import PaddedBss
import SortLevels

/-! The final order of an x86-64 link in GNU mode without a script: the notes move after the sort, and the order still has all that
the layout and RELRO need. -/
open Aeneas Aeneas.Std Result
namespace OrderNotes
open bald_layout_builtin_order.bald_layout_merge_types (OutputSection OutputSectionId)
variable {σ : Type} [bald_layout_builtin_order.Foreign σ]

abbrev Placed := bald_layout_gnu_notes.bald_layout_merge_types.OutputSection

/-- The same section, for the crate that moves the notes. -/
def moved (s : OutputSection) : Placed :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

/-- A relation that holds without some elements holds with them, if they are in relation to everything. -/
theorem with_quiet {α : Type} {R : α → α → Prop} {p : α → Bool} : ∀ {l : List α}, (l.filter p).Pairwise R →
    (∀ a ∈ l, p a = false → ∀ b, R a b ∧ R b a) → l.Pairwise R
  | [], _, _ => .nil
  | a :: l, h, quiet => by
    have rest : ∀ b ∈ l, p b = false → ∀ c, R b c ∧ R c b := fun b m => quiet b (List.mem_cons_of_mem a m)
    cases e : p a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [e])] at h
      exact List.pairwise_cons.mpr ⟨fun b _ => (quiet a (List.mem_cons_self) e b).1,with_quiet h rest⟩
    | true =>
      rw [List.filter_cons_of_pos e,List.pairwise_cons] at h
      refine List.pairwise_cons.mpr ⟨fun b m => ?_,with_quiet h.2 rest⟩
      cases k : p b with
      | true => exact h.1 b (List.mem_filter.mpr ⟨m,k⟩)
      | false => exact (rest b m k a).2

theorem find {secs : Slice OutputSection} {secs' : Slice Placed} (same : secs'.val = secs.val.map moved) (i : Nat) :
    secs'.val[i]? = (secs.val[i]?).map moved := by rw [same,List.getElem?_map]

/-- What `SectionOrder.Final` and `NotePlaces.Final` say is the same. -/
theorem final_iff {secs : Slice OutputSection} {secs' : Slice Placed} (same : secs'.val = secs.val.map moved) (order : List OutputSectionId) :
    SectionOrder.Final secs order ↔ NotePlaces.Final secs' order := by
  constructor
  · refine fun f => ⟨f.front.imp fun h s t hs ht => ?_,f.threads.imp fun h s t hs ht => ?_⟩ <;>
    · rw [find same,Option.map_eq_some_iff] at hs ht
      obtain ⟨u,hu,rfl⟩ := hs
      obtain ⟨v,hv,rfl⟩ := ht
      exact h u v hu hv
  · refine fun f => ⟨f.front.imp fun h s t hs ht => ?_,f.threads.imp fun h s t hs ht => ?_⟩ <;>
    exact h (moved s) (moved t) (by rw [find same,hs]; rfl) (by rw [find same,ht]; rfl)

/-- Loaded sections after a writable one are writable. -/
def Behind (secs : Slice OutputSection) (order : List OutputSectionId) : Prop :=
  order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t → SectionKeys.memory s → SectionKeys.memory t →
    s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64

theorem behind_iff {secs : Slice OutputSection} {secs' : Slice Placed} (same : secs'.val = secs.val.map moved) (order : List OutputSectionId) :
    Behind secs order ↔ NotePlaces.Behind secs' order := by
  constructor
  · refine fun f => f.imp fun h s t hs ht => ?_
    rw [find same,Option.map_eq_some_iff] at hs ht
    obtain ⟨u,hu,rfl⟩ := hs
    obtain ⟨v,hv,rfl⟩ := ht
    exact h u v hu hv
  · exact fun f => f.imp fun h s t hs ht => h (moved s) (moved t) (by rw [find same,hs]; rfl) (by rw [find same,ht]; rfl)

/-- What lies between two members of `P` is one too. -/
def Convex {α : Type} (P : α → Prop) (l : List α) : Prop :=
  ∀ (i k j : Nat) x y z, i < k → k < j → l[i]? = some x → l[k]? = some y → l[j]? = some z → P x → P z → P y

theorem Convex.left {α : Type} {P : α → Prop} {l m : List α} (h : Convex P l) (no : ∀ x ∈ m, ¬P x) : Convex P (l ++ m) := by
  intro i k j x y z lo hi f g f' p q
  have lt : j < l.length := by
    by_contra out
    rw [List.getElem?_append_right (by omega)] at f'
    exact no z (List.mem_of_getElem? f') q
  rw [List.getElem?_append_left (by omega)] at f g f'
  exact h i k j x y z lo hi f g f' p q

theorem Convex.right {α : Type} {P : α → Prop} {l m : List α} (h : Convex P l) (no : ∀ x ∈ m, ¬P x) : Convex P (m ++ l) := by
  intro i k j x y z lo hi f g f' p q
  have le : m.length ≤ i := by
    by_contra out
    rw [List.getElem?_append_left (by omega)] at f
    exact no x (List.mem_of_getElem? f) p
  rw [List.getElem?_append_right (by omega)] at f g f'
  exact h _ _ _ x y z (by omega) (by omega) f g f' p q

theorem Convex.congr {α : Type} {P Q : α → Prop} {l : List α} (h : Convex P l) (same : ∀ x ∈ l, P x ↔ Q x) : Convex Q l :=
  fun i k j x y z lo hi f g f' p q => (same y (List.mem_of_getElem? g)).mp (h i k j x y z lo hi f g f' ((same x (List.mem_of_getElem? f)).mpr p)
    ((same z (List.mem_of_getElem? f')).mpr q))

/-- A loaded section with code that a program can't write. -/
def Code (secs : Slice OutputSection) (i : OutputSectionId) : Prop :=
  ∃ s, secs.val[i.val]? = some s ∧ SectionKeys.memory s ∧ s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 ≠ 0#u64

/-- Sections in the order of their levels have their code in one run. -/
theorem convex {secs : Slice OutputSection} {l : List OutputSectionId} (final : SectionOrder.Final secs l)
    (known : ∀ i ∈ l, ∃ s, secs.val[i.val]? = some s)
    (levels : l.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
      SectionKeys.memory s → SectionKeys.memory t → SortLevels.level s ≤ SortLevels.level t ∧ (SortLevels.level s = SortLevels.level t → SortLevels.Tail s → SortLevels.Tail t)) :
    Convex (Code secs) l := by
  intro i k j x y z lo hi f g f' ⟨s,hs,ms,ws,cs⟩ ⟨t,ht,mt,wt,ct⟩
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp f
  obtain ⟨lk,rfl⟩ := List.getElem?_eq_some_iff.mp g
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp f'
  obtain ⟨u,hu⟩ := known _ (List.getElem_mem lk)
  have mu := List.pairwise_iff_getElem.mp final.front k j lk lj hi u t hu ht mt
  have a := (List.pairwise_iff_getElem.mp levels i k li lk lo s u hs hu ms mu).1
  have b := (List.pairwise_iff_getElem.mp levels k j lk lj hi u t hu ht mu mt).1
  have one := (SortLevels.level_code ws).mp cs
  have one' := (SortLevels.level_code wt).mp ct
  have wu : u.flags &&& 1#u64 = 0#u64 := by
    by_contra w
    have := (SortLevels.level_writes u).mp w
    omega
  exact ⟨u,hu,mu,wu,(SortLevels.level_code wu).mpr (by omega)⟩

/-- The sort and the moves return an order of the same sections. Sections without memory are last, `.tbss` comes before other zero-filled
data, and writable sections are in the order of their ranks, after all others that are loaded. The notes that move are read-only data. A LOAD
can end only between two of 20 phases: six levels in each of the three parts between the notes, and both places of notes. -/
theorem arranged (total : SectionKeys.Total σ)
    {now : Bool} {rules : bald_layout_builtin_step.plain.Rules} {T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits}
    (on : rules.relro = true)
    (tests : ∀ s, bald_layout_builtin_step.relro.in_relro_for s now false = ok (T s).relro ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    (secs : Slice OutputSection) (secs' : Slice Placed) (same : secs'.val = secs.val.map moved) (order : Slice OutputSectionId)
    (ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ SectionKeys.Ranked s ∧ SectionKeys.Sound s ∧ SectionKeys.Usual s)
    (all : ∀ (i : Nat) (s : LoadStage.Step.Section), secs.val[i]? = some (OrderStage.sorted s) → RankFits.Ordinary now s)
    (readonly : ∀ i ∈ order.val, NotePlaces.moves secs' i = true → ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 = 0#u64)
    (rodata : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → SectionKeys.memory s → NameTests.bytes s.name = Relr.Dynamic.Merge.str ".rodata" →
      s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 = 0#u64)
    (fair : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → SortLevels.Fair s)
    (data : ∀ i ∈ order.val, NotePlaces.moves secs' i = true → ∀ s, secs.val[i.val]? = some s → s.flags &&& 4#u64 = 0#u64)
    {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (inputs : F)
    (ranks : NotePlaces.Total (inst.call_once inputs ())) (shared : Bool) :
    ∃ mid out, bald_layout_builtin_order.sort false secs order none 62#u16 = ok mid ∧
      bald_layout_gnu_notes.place inst secs' mid shared inputs = ok out ∧ out.val.Perm order.val ∧
      SectionOrder.Final secs out.val ∧ RankFits.Placed secs out.val ∧ Behind secs out.val ∧
      Phases.Phased (SortLevels.Live secs) (SortLevels.Fits secs) 20 out.val ∧ Convex (Code secs) out.val := by
  have ready' : SectionOrder.Ready secs order.val := fun i m => by
    obtain ⟨s,hs,r,o,-⟩ := ready i m; exact ⟨s,hs,r,o⟩
  obtain ⟨mid,run,perm,final⟩ := SectionOrder.sort_exact false secs order ready' fun _ => ⟨total,fun i m s hs => by
    obtain ⟨t,ht,-,-,u⟩ := ready i m
    rw [hs] at ht; cases ht; exact u⟩
  have pairs := RankFits.placed total on tests secs order mid ready all run
  have inside : NotePlaces.Known secs' mid.val := fun i m => by
    obtain ⟨s,hs,-⟩ := ready i (perm.subset m)
    rw [same,List.length_map]; exact (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨out,go,perm',stay,final',behind,a,b,c,n,m,parts,whole,notes,clear,clear'⟩ := NotePlaces.place_exact inst inputs ranks secs' mid shared inside ((final_iff same _).mp final)
  refine ⟨mid,out,run,go,perm'.trans perm,(final_iff same _).mpr final',?_,?_,?_⟩
  · refine with_quiet (p := fun i => !NotePlaces.moves secs' i) (by rw [stay]; exact pairs.sublist List.filter_sublist) fun a m quiet b => ?_
    have calm := readonly a ((perm'.trans perm).subset m) (by simpa using quiet)
    exact ⟨fun s t hs _ ws _ => absurd (calm s hs) ws,fun s t _ ht _ wt => absurd (calm t ht) wt⟩
  · have side : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → WritableLast.Sides s := fun i _ s hs => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact WritableLast.sides (all i.val t hs)
    have before : Behind secs mid.val := WritableLast.written_last total secs order mid ready (fun i _ s hs w => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact (RankFits.fits on tests t (all i.val t hs)).2 w) side run
    refine (behind_iff same _).mpr (behind ((behind_iff same _).mp before) fun i m s' hs' why mem => ?_)
    have m := perm.subset m
    rw [find same,Option.map_eq_some_iff] at hs'
    obtain ⟨s,hs,rfl⟩ := hs'
    rcases why with mv|low|named
    · exact readonly i m mv s hs
    · by_contra w
      have := ((side i m s hs).high mem w).1
      have low : s.rank.val ≤ 3 := low
      omega
    · exact (rodata i m s hs mem ((NotePlaces.rodata_named named).trans (by decide))).1
  · have known_ : ∀ i ∈ mid.val, ∀ s, secs.val[i.val]? = some s → SectionKeys.Sound s := fun i m s hs => by
      obtain ⟨t,ht,-,o,-⟩ := ready i (perm.subset m)
      rw [hs] at ht; cases ht; exact o
    have levels := SortLevels.by_level total secs order mid ready (fun i _ s hs w => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact (RankFits.fits on tests t (all i.val t hs)).2 w) (fun i m s hs => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact ⟨WritableLast.sides (all i.val t hs),SortLevels.ranges (all i.val t hs),fair i m _ hs⟩) run
    -- A part of the sorted list has six phases, and notes that go to one place have one.
    have part {l : List OutputSectionId} (sub : l.Sublist (a ++ b ++ c)) : Phases.Phased (SortLevels.Live secs) (SortLevels.Fits secs) 6 l := by
      have sub := sub.trans (whole ▸ List.filter_sublist)
      exact SortLevels.phased (fun i h => known_ i (sub.subset h)) (levels.sublist sub)
    have quiet {l : List OutputSectionId} (sub : ∀ i ∈ l, i ∈ n ++ m) : Phases.Phased (SortLevels.Live secs) (SortLevels.Fits secs) 1 l := by
      have plain : ∀ i ∈ l, ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 = 0#u64 ∧ ¬SortLevels.Tail s := by
        intro i h s hs
        obtain ⟨mv,h⟩ := notes i (sub i h)
        have h := perm.subset h
        obtain ⟨u,hu,-,ty⟩ := NotePlaces.moves_noted mv
        rw [find same,hs] at hu
        obtain rfl := Option.some.inj hu
        refine ⟨readonly i h mv s hs,data i h mv s hs,fun t => ?_⟩
        have ty : s.sh_type = 7#u32 := ty
        exact absurd (ty.symm.trans t.1) (by decide)
      refine Phases.single fun i hi j hj s t hs ht => ?_
      obtain ⟨w,x,z⟩ := plain i hi s hs
      obtain ⟨w',x',-⟩ := plain j hj t ht
      rw [w,x,w',x']
      exact ⟨Iff.rfl,Iff.rfl,fun h => absurd h z⟩
    -- The code of the sorted list is in one of its three parts.
    have sorted_ : ∀ i ∈ a ++ b ++ c, i ∈ order.val := fun i h => perm.subset ((whole ▸ List.filter_sublist (l := mid.val)).subset h)
    have levels' := levels.sublist (whole ▸ List.filter_sublist : (a ++ b ++ c).Sublist mid.val)
    have final₀ : SectionOrder.Final secs (a ++ b ++ c) := by
      have sub : (a ++ b ++ c).Sublist mid.val := whole ▸ List.filter_sublist
      exact ⟨final.front.sublist sub,final.threads.sublist sub⟩
    have codes : ∀ i ∈ a ++ b ++ c, Code secs i → ∃ s, secs.val[i.val]? = some s ∧ NotePlaces.Coded (moved s) ∧ SortLevels.level s = 1 := by
      rintro i h ⟨s,hs,mem,w,x⟩
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      have r := (SortLevels.ranges (all i.val t hs)).code mem w x
      obtain ⟨u,hu,-,sound,-⟩ := ready i (sorted_ i h)
      rw [hs] at hu; cases hu
      exact ⟨_,hs,⟨mem,w,x,fun z => sound.writable mem z w,r.1,r.2⟩,(SortLevels.level_code w).mp x⟩
    have cut {p q : List OutputSectionId} (is : a ++ b ++ c = p ++ q) (clear : NotePlaces.Clear secs' (a ++ b ++ c) p.length) :
        (∀ i ∈ p, ¬Code secs i) ∨ ∀ i ∈ q, ¬Code secs i := by
      rcases clear with near|far
      · -- The section in front of the notes is on one side of the code.
        cases size : p.length with
        | zero => left; rw [List.eq_nil_of_length_eq_zero size]; simp
        | succ k =>
          obtain ⟨i,s',f,hs',mem,sided⟩ := near k size
          have mi := List.mem_of_getElem? f
          rw [find same,Option.map_eq_some_iff] at hs'
          obtain ⟨s,hs,rfl⟩ := hs'
          have mem : SectionKeys.memory s := mem
          rw [is] at f levels'
          have fk : k < (p ++ q).length := (List.getElem?_eq_some_iff.mp f).1
          have ek : (p ++ q)[k] = i := (List.getElem?_eq_some_iff.mp f).2
          have none_ : SortLevels.level s ≠ 1 := fun one => by
            have w : s.flags &&& 1#u64 = 0#u64 := by
              by_contra w
              have := (SortLevels.level_writes s).mp w
              omega
            have x := (SortLevels.level_code w).mpr one
            obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
            have r := (SortLevels.ranges (all i.val t hs)).code mem w x
            rcases sided with low|own|named
            · have low : (OrderStage.sorted t).rank.val ≤ 3 := low
              omega
            · have own : (OrderStage.sorted t).rank.val = 27 := own
              omega
            · exact x (rodata i (sorted_ i mi) _ hs mem ((NotePlaces.rodata_named named).trans (by decide))).2
          rcases Nat.lt_or_ge (SortLevels.level s) 1 with low|high
          · left
            intro j mj code
            obtain ⟨t,ht,cod,one⟩ := codes j (by rw [is]; exact List.mem_append_left _ mj) code
            obtain ⟨n,ln,rfl⟩ := List.mem_iff_getElem.mp mj
            have fn : (p ++ q)[n]'(by rw [List.length_append]; omega) = p[n] := List.getElem_append_left ln
            rcases Nat.lt_or_eq_of_le (show n ≤ k by omega) with o|rfl
            · have := (List.pairwise_iff_getElem.mp levels' n k _ fk o t s (by rw [fn]; exact ht) (by rw [ek]; exact hs) cod.1 mem).1
              omega
            · rw [fn] at ek; rw [ek,hs] at ht; cases ht; omega
          · right
            intro j mj code
            obtain ⟨t,ht,cod,one⟩ := codes j (by rw [is]; exact List.mem_append_right _ mj) code
            obtain ⟨n,ln,rfl⟩ := List.mem_iff_getElem.mp mj
            have fn : (p ++ q)[p.length + n]'(by rw [List.length_append]; omega) = q[n] := by rw [List.getElem_append_right (by omega)]; simp
            have := (List.pairwise_iff_getElem.mp levels' k (p.length + n) fk _ (by omega) s t (by rw [ek]; exact hs) (by rw [fn]; exact ht) mem cod.1).1
            omega
      · right
        intro i mi code
        obtain ⟨s,hs,cod,-⟩ := codes i (by rw [is]; exact List.mem_append_right _ mi) code
        obtain ⟨n,ln,rfl⟩ := List.mem_iff_getElem.mp mi
        refine far (p.length + n) q[n] (moved s) (by omega) ?_ (by rw [find same,hs]; rfl) cod
        rw [is,List.getElem?_append_right (by omega)]
        simp [ln]
    have data_ : ∀ i ∈ n ++ m, ¬Code secs i := by
      rintro i h ⟨s,hs,-,-,x⟩
      obtain ⟨mv,h⟩ := notes i h
      exact x (data i (perm.subset h) mv s hs)
    have hull {l : List OutputSectionId} (sub : l.Sublist (a ++ b ++ c)) : Convex (Code secs) l :=
      convex ⟨final₀.front.sublist sub,final₀.threads.sublist sub⟩ (fun i h => by
        obtain ⟨s,hs,-⟩ := ready i (sorted_ i (sub.subset h)); exact ⟨s,hs⟩) (levels'.sublist sub)
    refine ⟨?_,?_⟩
    rotate_left
    · rw [parts]
      have one := cut (p := a) (q := b ++ c) (by simp) (by simpa using clear)
      have two := cut (p := a ++ b) (q := c) rfl clear'
      have ha := hull ((List.sublist_append_left a b).trans (List.sublist_append_left _ c))
      have hb := hull ((List.sublist_append_right a b).trans (List.sublist_append_left _ c))
      have hc := hull (List.sublist_append_right (a ++ b) c)
      have mem {l : List OutputSectionId} (h : ∀ i ∈ l, ¬Code secs i) := h
      rcases one with a₀|bc₀
      · rcases two with ab₀|c₀
        · refine hc.right fun i h => ?_
          simp only [List.mem_append] at h ab₀ data_
          grind
        · have : a ++ n ++ b ++ m ++ c = (a ++ n) ++ (b ++ (m ++ c)) := by simp
          rw [this]
          refine (hb.left fun i h => ?_).right fun i h => ?_ <;> simp only [List.mem_append] at h data_ <;> grind
      · have : a ++ n ++ b ++ m ++ c = a ++ (n ++ (b ++ (m ++ c))) := by simp
        rw [this]
        refine ha.left fun i h => ?_
        simp only [List.mem_append] at h bc₀ data_
        grind
    rw [parts]
    have ab : (a ++ b).Sublist (a ++ b ++ c) := List.sublist_append_left _ _
    exact ((((part ((List.sublist_append_left a b).trans ab)).append (quiet fun i h => List.mem_append_left _ h)).append
      (part ((List.sublist_append_right a b).trans ab))).append (quiet fun i h => List.mem_append_right _ h)).append
      (part (List.sublist_append_right _ c))

#print axioms arranged

open LoadStage in
/-- `RelroPlace.Ahead` for such an order. `headed` gives `padded`, and only a `.bss` grows. -/
theorem ahead
    {now : Bool} {rules : bald_layout_builtin_step.plain.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    (on : rules.relro = true)
    (tests : ∀ s, bald_layout_builtin_step.relro.in_relro_for s now false = ok (T s).relro ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    (secs : Slice OutputSection) (order : List OutputSectionId)
    (all : ∀ (i : Nat) (s : Step.Section), secs.val[i]? = some (OrderStage.sorted s) → RankFits.Ordinary now s)
    (pairs : RankFits.Placed secs order) {ss ss' : List Step.Section}
    (row : order.map (fun i => secs.val[i.val]?) = ss.map fun s => some (OrderStage.sorted s))
    (one : ss.Pairwise fun s t => RelroOrder.place (OrderStage.sorted s) = 140 → RelroOrder.place (OrderStage.sorted t) ≠ 140)
    {numbers : Slice LoadBody.Id} (padded : Padded rules numbers ss ss')
    {outsecs : Slice Step.Section} (ordered : LoadBody.Ordered outsecs numbers ss) {word : Std.U64}
    (chosen : bald_layout_builtin_step.plain.padded_bss outsecs word = ok rules.bss)
    (shared : ∀ s ∈ ss, NameTests.bytes s.name = Relr.Dynamic.Merge.str ".bss" → s.flags.val.testBit 10 = false) :
    RelroPlace.Ahead rules T ss ss' := by
  have wrote (s : Step.Section) : s.flags &&& 1#u64 ≠ 0#u64 ↔ s.flags.val.testBit 0 = true := by
    rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
    show ¬ s.flags.val &&& 1 = 0 ↔ _
    rw [(RankFits.bits s.flags.val).1]; cases s.flags.val.testBit 0 <;> decide
  have small (s : Step.Section) (m : s ∈ ss) (g : LoadPlace.Guarded rules (T s)) : s.flags.val.testBit 1 = true ∧ s.flags.val.testBit 0 = true := by
    have mem : some (OrderStage.sorted s) ∈ order.map (fun i => secs.val[i.val]?) := by rw [row]; exact List.mem_map_of_mem m
    obtain ⟨i,-,is⟩ := List.mem_map.mp mem
    have := (all i.val s is).small (by
      rcases g with g|g
      · left; rw [(tests s).1]; simp [on] at g; rw [g]
      · right; rw [(tests s).2,g])
    exact ⟨this.1,this.2.1⟩
  refine ⟨fun s m _ g => (small s m g).2,fun i j s t lt hs ht _ own w guard => ?_,fun i s s' f f' k => padded i s s' f f' fun g => ?_⟩
  rotate_left
  · have name_ := PaddedBss.named ordered chosen g f
    have own := shared s (List.mem_of_getElem? f) name_
    have a := (tests s).1.symm.trans (RelroNames.bss_free s now name_ own)
    have : (T s).relro = false := by simpa using a
    rw [this,Bool.and_false] at k; cases k
  have lives : loaded t := (OrderStage.memory t).mp (by
    show t.flags &&& 2#u64 ≠ 0#u64
    rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
    show ¬ t.flags.val &&& 2 = 0
    rw [(RankFits.bits t.flags.val).2.1,(small t (List.mem_of_getElem? ht) guard).1]; decide)
  exact RankFits.protected_first on tests secs order all pairs row one i j s t lt hs ht lives own ((wrote s).mpr w) guard

#print axioms ahead
end OrderNotes
