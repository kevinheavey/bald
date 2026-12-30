import PeSectionDiscovery
import PartialLoop
import SliceParts

/-! Discovery lists each kept section of an object once, in order, but for those that identical-code folding removed. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_discovery PartialLoop
open bald_pe_write_types (InputSectionRef)
namespace PeListed

/-- By file, then by number. -/
def Before (a b : InputSectionRef) : Prop := a.object.val < b.object.val ∨ a.object.val = b.object.val ∧ a.section.val < b.section.val

theorem Before.trans {a b c : InputSectionRef} (h : Before a b) (k : Before b c) : Before a c := by unfold Before at *; omega
theorem Before.irrefl (a : InputSectionRef) : ¬Before a a := by unfold Before; omega
theorem Before.total (a b : InputSectionRef) : Before a b ∨ a = b ∨ Before b a := by
  by_cases h : a.object.val = b.object.val ∧ a.section.val = b.section.val
  · exact .inr (.inl (by
    have o := UScalar.eq_of_val_eq h.1
    have n := UScalar.eq_of_val_eq h.2
    cases a; cases b; simp_all))
  · unfold Before; omega

private theorem less (a b : InputSectionRef) : Gives (core.cmp.PartialOrd.lt.trait_default bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialOrdInputSectionRef a b) fun r =>
    r = true ↔ Before a b := by
  have order : bald_pe_write_types.InputSectionRef.Insts.CoreCmpOrd.cmp a b = ok ((compare a.object.val b.object.val).then (compare a.section.val b.section.val)) := by
    unfold bald_pe_write_types.InputSectionRef.Insts.CoreCmpOrd.cmp
    refine (Straight.pass (x := compare a.object.val b.object.val) rfl _).trans ?_
    cases compare a.object.val b.object.val <;> rfl
  have known : bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialOrdInputSectionRef.partial_cmp a b = ok (some ((compare a.object.val b.object.val).then (compare a.section.val b.section.val))) := by
    unfold bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialOrdInputSectionRef.partial_cmp
    rw [order]
    exact Straight.pass rfl _
  intro r h
  simp only [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,known,bind_tc_ok] at h
  unfold Before
  rcases Nat.lt_trichotomy a.object.val b.object.val with c | c | c
  · rw [Nat.compare_eq_lt.mpr c] at h
    simp at h; subst h; simp; omega
  · rw [Nat.compare_eq_eq.mpr c] at h
    rcases Nat.lt_trichotomy a.section.val b.section.val with d | d | d
    · rw [Nat.compare_eq_lt.mpr d] at h
      simp at h; subst h; simp; omega
    · rw [Nat.compare_eq_eq.mpr d] at h
      simp at h; subst h; simp; omega
    · rw [Nat.compare_eq_gt.mpr d] at h
      simp at h; subst h; simp; omega
  · rw [Nat.compare_eq_gt.mpr c] at h
    simp at h; subst h; simp; omega

private theorem equal (a b : InputSectionRef) : Gives (bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialEqInputSectionRef.eq a b) fun r => r = true ↔ a = b := by
  unfold bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialEqInputSectionRef.eq
  refine Gives.step fun x h => ?_
  obtain rfl := SliceParts.ok_same (show ok (decide (a.object = b.object)) = ok x from h)
  split
  · rename_i same
    refine Gives.ret (x := decide (a.section = b.section)) ?_
    have same : a.object = b.object := of_decide_eq_true same
    cases a; cases b; simp_all
  · rename_i other
    exact Gives.ret ⟨fun h => (by cases h),fun h => (other (by rw [h]; simp)).elim⟩

/-- The loop leaves out what comes before `input`. -/
private theorem passed_ok (all : Slice (InputSectionRef × InputSectionRef)) (input : InputSectionRef) : Gives (Listed.folds_loop all input) fun s =>
    (∃ gone, all.val = gone ++ s.val ∧ ∀ g ∈ gone, Before g.1 input) ∧ ∀ f, s.val.head? = some f → ¬Before f.1 input := by
  unfold Listed.folds_loop
  refine Gives.loops (fun s : Slice (InputSectionRef × InputSectionRef) => ∃ gone, all.val = gone ++ s.val ∧ ∀ g ∈ gone, Before g.1 input) ?_ ⟨[],rfl,by simp⟩
  intro s ⟨gone,all_,past⟩
  unfold Listed.folds_loop.body
  refine Gives.step fun o h1 => Gives.step fun b h2 => ?_
  obtain rfl := SliceParts.ok_same (show ok s.val.head? = ok o from h1)
  cases e : s.val with
  | nil =>
    rw [e] at h2
    obtain rfl := SliceParts.ok_same (show ok false = ok b from h2)
    exact Gives.ret ⟨⟨gone,all_,past⟩,by simp [e]⟩
  | cons first rest =>
    rw [e] at h2
    have h2 := less first.1 input b h2
    split
    · rename_i before
      refine Gives.step fun ⟨_,s1⟩ h3 => Gives.ret ⟨gone++[first],?_,fun g m => ?_⟩
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (SliceParts.ok_same h3)
        rw [all_,Slice.from_val,e]
        simp
      · rcases List.mem_append.mp m with m | m
        · exact past g m
        · obtain rfl := List.mem_singleton.mp m
          exact h2.mp before
    · rename_i no
      refine Gives.ret ⟨⟨gone,all_,past⟩,fun f hf => ?_⟩
      obtain rfl : first = f := by simpa [e] using hf
      exact fun h => no (h2.mpr h)

theorem folds_ok (x : Listed) (input : InputSectionRef) (sorted : (x.folded.val.map (·.1)).Pairwise Before) :
    Gives (x.folds input) fun r => (r.1 = true ↔ input ∈ x.folded.val.map (·.1)) ∧ r.2.contributions = x.contributions ∧ r.2.long_names = x.long_names ∧
      ∃ gone, x.folded.val = gone ++ r.2.folded.val ∧ ∀ g ∈ gone, ¬Before input g.1 := by
  unfold Listed.folds
  refine Gives.step (m := Listed.folds_loop x.folded input) fun s h => Gives.step fun o h1 => Gives.step fun b h2 => ?_
  obtain ⟨⟨gone,all,past⟩,next⟩ := passed_ok x.folded input s h
  refine Gives.ret ⟨?_,rfl,rfl,gone,all,fun g m h => Before.irrefl _ (h.trans (past g m))⟩
  have passed : input ∉ gone.map (·.1) := fun m => by
    obtain ⟨g,mg,e⟩ := List.mem_map.mp m
    exact Before.irrefl input (e ▸ past g mg)
  obtain rfl := SliceParts.ok_same (show ok s.val.head? = ok o from h1)
  rw [all,List.map_append] at sorted ⊢
  rw [List.mem_append,or_iff_right passed]
  cases e : s.val with
  | nil =>
    rw [e] at h2
    obtain rfl := SliceParts.ok_same (show ok false = ok b from h2)
    simp
  | cons first rest =>
    rw [e] at h2 sorted next
    have rest_ := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
    have h2 := equal first.1 input b h2
    refine h2.trans ⟨fun h => by simp [h],fun m => ?_⟩
    rcases List.mem_cons.mp m with same | m
    · exact same.symm
    · exact (next first rfl (rest_ _ m)).elim

open Classical in
/-- What is listed after the sections `calls`, each with whether it has a long name. -/
structure Lists (folded : List (InputSectionRef × InputSectionRef)) (calls : List ((InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) × Bool)) (x : Listed) : Prop where
  contributions : x.contributions.val = (calls.map (·.1)).filter fun c => decide (c.1 ∉ folded.map (·.1))
  long : ∀ c ∈ calls, c.2 = true → c.1.1 ∉ folded.map (·.1) → c.1.2.2 ∈ x.long_names.val
  folded : ∃ gone, folded = gone ++ x.folded.val ∧ ∀ g ∈ gone, ∃ c ∈ calls, ¬Before c.1.1 g.1

theorem Lists.none (folded : Slice (InputSectionRef × InputSectionRef)) : Lists folded.val [] ⟨folded,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ :=
  ⟨by simp,by simp,[],rfl,by simp⟩

private theorem has (v : Slice Std.U64) (k : Std.U64) : Gives (core.slice.Slice.contains core.cmp.PartialEqU64 v k) fun b => b = true → k ∈ v.val := by
  unfold core.slice.Slice.contains
  induction v.val with
  | nil => exact Gives.ret fun h => nomatch h
  | cons a l ih =>
    rw [List.anyM_cons]
    refine Gives.step fun b h => ?_
    obtain rfl := SliceParts.ok_same (show ok (decide (k = a)) = ok b from h)
    split
    · rename_i same
      exact Gives.ret fun _ => by simp [show k = a by simpa using same]
    · exact ih.imp fun _ h t => List.mem_cons_of_mem _ (h t)

/-- **One section more** is listed, unless another one takes its place. -/
theorem add_ok {folded : List (InputSectionRef × InputSectionRef)} {calls : List ((InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) × Bool)} {x : Listed}
    (sorted : (folded.map (·.1)).Pairwise Before) (h : Lists folded calls x) (c : InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) (long : Bool)
    (after : ∀ d ∈ calls, Before d.1.1 c.1) : Gives (x.add c long) (Lists folded (calls++[(c,long)])) := by
  obtain ⟨gone,all,past⟩ := h.folded
  -- What is gone is not this one.
  have other : c.1 ∉ gone.map (·.1) := fun m => by
    obtain ⟨g,mg,e⟩ := List.mem_map.mp m
    obtain ⟨d,md,no⟩ := past g mg
    exact no (e ▸ after d md)
  have here : c.1 ∈ x.folded.val.map (·.1) ↔ c.1 ∈ folded.map (·.1) := by
    rw [all,List.map_append,List.mem_append]
    exact ⟨.inr,fun h => h.resolve_left other⟩
  unfold Listed.add
  obtain ⟨input,out,key⟩ := c
  refine Gives.step fun ⟨b,y⟩ h1 => ?_
  obtain ⟨found,same,longs,more,rest,passed⟩ := folds_ok x input (by rw [all,List.map_append] at sorted; exact (List.pairwise_append.mp sorted).2.1) _ h1
  dsimp only at found same longs rest passed here
  have folded_ : ∃ gone, folded = gone ++ y.folded.val ∧ ∀ g ∈ gone, ∃ d ∈ calls++[((input,out,key),long)], ¬Before d.1.1 g.1 :=
    ⟨gone++more,by rw [all,rest,List.append_assoc],fun g m => by
      rcases List.mem_append.mp m with m | m
      · obtain ⟨d,md,no⟩ := past g m; exact ⟨d,by simp [md],no⟩
      · exact ⟨((input,out,key),long),by simp,passed g m⟩⟩
  have old : ∀ d ∈ calls, d.2 = true → d.1.1 ∉ folded.map (·.1) → d.1.2.2 ∈ y.long_names.val := longs ▸ h.long
  cases b with
  | true =>
    have m := here.mp (found.mp rfl)
    refine Gives.ret ⟨?_,fun d md is no => ?_,folded_⟩
    · rw [same,h.contributions,List.map_append,List.filter_append]
      simp [m]
    · rcases List.mem_append.mp md with md | md
      · exact old d md is no
      · obtain rfl := List.mem_singleton.mp md; exact (no m).elim
  | false =>
    have m : input ∉ folded.map (·.1) := fun m => nomatch found.mpr (here.mpr m)
    refine Gives.step fun z h2 => ?_
    have z_ : z.contributions = y.contributions ∧ z.folded = y.folded ∧ (∀ k ∈ y.long_names.val, k ∈ z.long_names.val) ∧ (long = true → key ∈ z.long_names.val) := by
      cases long with
      | false => obtain rfl := SliceParts.ok_same (show ok y = ok z from h2); simp
      | true =>
        revert h2
        refine (?_ : Gives _ fun z : Listed => z.contributions = y.contributions ∧ z.folded = y.folded ∧ (∀ k ∈ y.long_names.val, k ∈ z.long_names.val) ∧ (true = true → key ∈ z.long_names.val)) z
        rw [ite_eq_left rfl]
        refine Gives.step fun b h3 => Gives.step fun w h4 => Gives.ret ⟨rfl,rfl,?_⟩
        cases b with
        | true =>
          obtain rfl := SliceParts.ok_same (show ok y.long_names = ok w from h4)
          exact ⟨fun _ m => m,fun _ => (show y.long_names.deref.val = y.long_names.val from Slice.from_val _ _) ▸ has y.long_names.deref key true h3 rfl⟩
        | false =>
          have h4 := pushed w h4
          exact ⟨fun _ m => by rw [h4]; simp [m],fun _ => by rw [h4]; simp⟩
    refine Gives.step fun v h3 => Gives.ret ⟨?_,fun d md is no => ?_,?_⟩
    · rw [pushed _ h3,z_.1,same,h.contributions,List.map_append,List.filter_append]
      simp [m]
    · rcases List.mem_append.mp md with md | md
      · exact z_.2.2.1 _ (old d md is no)
      · obtain rfl := List.mem_singleton.mp md; exact z_.2.2.2 is
    · rw [z_.2.1]; exact folded_

/-- **Each section is there once, by number,** if discovery goes through them by number. -/
theorem Lists.ordered {folded : List (InputSectionRef × InputSectionRef)} {calls : List ((InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64) × Bool)} {x : Listed}
    (h : Lists folded calls x) (after : (calls.map (·.1.1)).Pairwise Before) : (x.contributions.val.map (·.1)).Pairwise Before := by
  rw [h.contributions,List.pairwise_map]
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map] at after ⊢
  exact after

/-- **No section is there twice,** nor out of order, if the lists of the objects follow one another: `lists[o]` has only sections of object `o`. -/
theorem all_ordered : ∀ {lists : List (List InputSectionRef)} {first : Nat}, (∀ l ∈ lists, l.Pairwise Before) →
    (∀ (o : Nat) (l : List InputSectionRef), lists[o]? = some l → ∀ i ∈ l, i.object.val = first+o) → lists.flatten.Pairwise Before
  | [], _, _, _ => .nil
  | l :: lists, first, each, own => by
    rw [List.flatten_cons,List.pairwise_append]
    refine ⟨each l (by simp),all_ordered (first := first+1) (fun m h => each m (by simp [h])) (fun o m h i hi => ?_),fun a ha b hb => ?_⟩
    · have := own (o+1) m (by simpa using h) i hi; omega
    · obtain ⟨m,hm,hb⟩ := List.mem_flatten.mp hb
      obtain ⟨o,h⟩ := List.mem_iff_getElem?.mp hm
      have one := own 0 l (by simp) a ha
      have two := own (o+1) m (by simpa using h) b hb
      exact .inl (by omega)

/-- So whatever sorts them, each number stands for one section. This is what `Turns.steps` asks for. -/
theorem once {all sorted : List InputSectionRef} (h : all.Pairwise Before) (same : sorted.Perm all) {i j : Nat} (hi : i < sorted.length) (hj : j < sorted.length)
    (e : sorted[i] = sorted[j]) : i = j := by
  have nodup : sorted.Nodup := same.nodup_iff.mpr (h.imp fun {a b} l same_ => by subst same_; exact Before.irrefl _ l)
  exact (List.Nodup.getElem_inj_iff nodup).mp e

#print axioms all_ordered
#print axioms once
#print axioms folds_ok
#print axioms Lists.ordered
#print axioms add_ok
end PeListed
