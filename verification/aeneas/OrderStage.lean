import SectionOrder
import LoadStage

/-! The proved order of output sections is one that `LoadStage` can lay out. The two translations have types of their own for
the same Rust structure. -/
open Aeneas Aeneas.Std Result
namespace OrderStage
open LoadStage

abbrev Sorted := bald_layout_builtin_order.bald_layout_merge_types.OutputSection

def sorted (s : Step.Section) : Sorted :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

theorem memory (s : Step.Section) : SectionKeys.memory (sorted s) ↔ loaded s := by
  unfold SectionKeys.memory loaded SectionLoads.allocated
  exact bne_iff_ne.symm

theorem overlay (s : Step.Section) : LoadPlace.overlay s = true ↔ s.flags &&& 1024#u64 ≠ 0#u64 ∧ s.sh_type = 8#u32 := by
  unfold LoadPlace.overlay LoadPlace.zero
  rw [Bool.and_eq_true,← SectionStep.flag s.flags 1024#u64 10 rfl]
  exact and_congr bne_iff_ne decide_eq_true_iff

/-- `ss` are the sections of a final order. -/
theorem usual {secs : Slice Sorted} {order : List bald_layout_builtin_order.bald_layout_merge_types.OutputSectionId}
    {ss : List Step.Section} (row : order.map (fun i => secs.val[i.val]?) = ss.map fun s => some (sorted s))
    (ready : SectionOrder.Ready secs order) (final : SectionOrder.Final secs order) (aligns : ∀ s ∈ ss, Relr.Dynamic.Place.valid s.align.val) :
    Usual ss := by
  have at_ {k : Nat} {s : Step.Section} (h : ss[k]? = some s) : ∃ i, order[k]? = some i ∧ secs.val[i.val]? = some (sorted s) := by
    have e := congrArg (·[k]?) row
    simp only [List.getElem?_map,h,Option.map_some] at e
    cases o : order[k]? with
    | none => rw [o] at e; cases e
    | some i => rw [o] at e; exact ⟨i,rfl,Option.some.inj e⟩
  have sound {s : Step.Section} (mem : s ∈ ss) : SectionKeys.Sound (sorted s) := by
    obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨i,o,is⟩ := at_ h
    obtain ⟨t,is',-,good⟩ := ready i (List.mem_of_getElem? o)
    obtain rfl := Option.some.inj (is.symm.trans is')
    exact good
  have pair {R : bald_layout_builtin_order.bald_layout_merge_types.OutputSectionId → _ → Prop} (p : order.Pairwise R) {i j : Nat} {a b}
      (lt : i < j) (ha : order[i]? = some a) (hb : order[j]? = some b) : R a b := by
    obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact List.pairwise_iff_getElem.mp p i j x y lt
  refine ⟨aligns,fun i j s t lt hs ht l => ?_,fun s mem l w => ?_,fun s mem l z => ?_,fun i j s t lt hs ht l z o => ?_⟩
  · obtain ⟨a,ha,is⟩ := at_ hs
    obtain ⟨b,hb,it⟩ := at_ ht
    exact (memory s).mp (pair final.front lt ha hb _ _ is it ((memory t).mpr l))
  · exact (sound mem).split ((memory s).mpr l) (bne_iff_ne.mp w)
  · exact bne_iff_ne.mpr ((sound mem).writable ((memory s).mpr l) (of_decide_eq_true z))
  · obtain ⟨a,ha,is⟩ := at_ hs
    obtain ⟨b,hb,it⟩ := at_ ht
    refine Bool.eq_false_iff.mpr fun on => ?_
    obtain ⟨tls,nobits⟩ := (overlay t).mp on
    have ls : loaded s := (memory s).mp (pair final.front lt ha hb _ _ is it ((memory t).mpr l))
    refine pair final.threads lt ha hb _ _ is it ⟨(memory s).mpr ls,of_decide_eq_true z,?_⟩ ⟨(memory t).mpr l,nobits,tls⟩
    by_contra tls'
    exact absurd ((overlay s).mpr ⟨tls',of_decide_eq_true z⟩) (by rw [o]; exact Bool.false_ne_true)

#print axioms usual
end OrderStage
