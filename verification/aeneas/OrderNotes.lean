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

/-- The sort and the moves return an order of the same sections. Sections without memory are last, `.tbss` comes before other zero-filled
data, and writable sections are in the order of their ranks, after all others that are loaded. The notes that move are read-only data. A LOAD
can end only between two of 20 phases: six levels in each of the three parts between the notes, and both places of notes. -/
theorem arranged (total : SectionKeys.Total σ)
    (known : ∀ n, NameTests.bytes n ∈ RankFits.tails → bald_layout_builtin_order.bald_layout_default_names.named_by_default_script n = ok true)
    {now : Bool} {rules : bald_layout_builtin_step.plain.Rules} {T : LoadStage.Step.Section → bald_layout_builtin_step.plain.Traits}
    (on : rules.relro = true)
    (tests : ∀ s, bald_layout_builtin_step.relro.in_relro_for s now false = ok (T s).relro ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    (secs : Slice OutputSection) (secs' : Slice Placed) (same : secs'.val = secs.val.map moved) (order : Slice OutputSectionId)
    (ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ SectionKeys.Ranked s ∧ SectionKeys.Sound s ∧ SectionKeys.Usual s)
    (all : ∀ (i : Nat) (s : LoadStage.Step.Section), secs.val[i]? = some (OrderStage.sorted s) → RankFits.Ordinary now s)
    (readonly : ∀ i ∈ order.val, NotePlaces.moves secs' i = true → ∀ s, secs.val[i.val]? = some s → s.flags &&& 1#u64 = 0#u64)
    (rodata : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → SectionKeys.memory s → NameTests.bytes s.name = Relr.Dynamic.Merge.str ".rodata" →
      s.flags &&& 1#u64 = 0#u64)
    (fair : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → SortLevels.Fair s)
    (data : ∀ i ∈ order.val, NotePlaces.moves secs' i = true → ∀ s, secs.val[i.val]? = some s → s.flags &&& 4#u64 = 0#u64)
    {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (inputs : F)
    (ranks : NotePlaces.Total (inst.call_once inputs ())) (shared : Bool) :
    ∃ mid out, bald_layout_builtin_order.sort false secs order none 62#u16 = ok mid ∧
      bald_layout_gnu_notes.place inst secs' mid shared inputs = ok out ∧ out.val.Perm order.val ∧
      SectionOrder.Final secs out.val ∧ RankFits.Placed secs out.val ∧ Behind secs out.val ∧
      Phases.Phased (SortLevels.Live secs) (SortLevels.Fits secs) 20 out.val := by
  have ready' : SectionOrder.Ready secs order.val := fun i m => by
    obtain ⟨s,hs,r,o,-⟩ := ready i m; exact ⟨s,hs,r,o⟩
  obtain ⟨mid,run,perm,final⟩ := SectionOrder.sort_exact false secs order ready' fun _ => ⟨total,fun i m s hs => by
    obtain ⟨t,ht,-,-,u⟩ := ready i m
    rw [hs] at ht; cases ht; exact u⟩
  have pairs := RankFits.placed total known on tests secs order mid ready all run
  have inside : NotePlaces.Known secs' mid.val := fun i m => by
    obtain ⟨s,hs,-⟩ := ready i (perm.subset m)
    rw [same,List.length_map]; exact (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨out,go,perm',stay,final',behind,a,b,c,n,m,parts,whole,notes⟩ := NotePlaces.place_exact inst inputs ranks secs' mid shared inside ((final_iff same _).mp final)
  refine ⟨mid,out,run,go,perm'.trans perm,(final_iff same _).mpr final',?_,?_,?_⟩
  · refine with_quiet (p := fun i => !NotePlaces.moves secs' i) (by rw [stay]; exact pairs.sublist List.filter_sublist) fun a m quiet b => ?_
    have calm := readonly a ((perm'.trans perm).subset m) (by simpa using quiet)
    exact ⟨fun s t hs _ ws _ => absurd (calm s hs) ws,fun s t _ ht _ wt => absurd (calm t ht) wt⟩
  · have side : ∀ i ∈ order.val, ∀ s, secs.val[i.val]? = some s → WritableLast.Sides s := fun i _ s hs => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact WritableLast.sides (all i.val t hs)
    have before : Behind secs mid.val := WritableLast.sorted total secs order mid ready (fun i _ s hs w => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact (RankFits.fits known on tests t (all i.val t hs)).2 w) side run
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
    · exact rodata i m s hs mem ((NotePlaces.rodata_named named).trans (by decide))
  · have known_ : ∀ i ∈ mid.val, ∀ s, secs.val[i.val]? = some s → SectionKeys.Sound s := fun i m s hs => by
      obtain ⟨t,ht,-,o,-⟩ := ready i (perm.subset m)
      rw [hs] at ht; cases ht; exact o
    have levels := SortLevels.sorted total secs order mid ready (fun i _ s hs w => by
      obtain ⟨t,rfl⟩ := RankFits.sorted_onto s
      exact (RankFits.fits known on tests t (all i.val t hs)).2 w) (fun i m s hs => by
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
    rw [parts]
    have ab : (a ++ b).Sublist (a ++ b ++ c) := List.sublist_append_left _ _
    exact ((((part ((List.sublist_append_left a b).trans ab)).append (quiet fun i h => List.mem_append_left _ h)).append
      (part ((List.sublist_append_right a b).trans ab))).append (quiet fun i h => List.mem_append_right _ h)).append
      (part (List.sublist_append_right _ c))

#print axioms arranged

open LoadStage in
/-- `RelroPlace.Ahead` for such an order. `headed` gives `padded`, and only a `.bss` grows. -/
theorem ahead (known : ∀ n, NameTests.bytes n ∈ RankFits.tails → bald_layout_builtin_order.bald_layout_default_names.named_by_default_script n = ok true)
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
  exact RankFits.protected_first known on tests secs order all pairs row one i j s t lt hs ht lives own ((wrote s).mpr w) guard

#print axioms ahead
end OrderNotes
