import NumberedRows
import ConstructorOrder

/-! The order of the command line is the order of Bald's numbers: first the file, then the section in it. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Relr.Elf.Objects (readInfoAs)
open ConstructorOrder (earlier)
variable {x : Settings} {d : Demand} {raw : List ByteArray} {m : Match} {opt : LinkOptions} {i : Input} {ps : List Part}

/-- The part is section `at_.2` of Bald's file `at_.1`, and has contents. -/
structure Stands (raw : List ByteArray) (m : Match) (at_ : Nat × Nat) (p : Part) : Prop where
  id : p.block.id = m.section at_.1 at_.2
  small : at_.2 < 2^32
  real : ∃ a f c, raw[at_.1]? = some a ∧ readInfoAs 8 1 a = .ok f ∧ c ∈ f.sections.toList ∧ c.index = at_.2 ∧ Edited.lasting c = true

/-- **The command order is the order of these numbers.** -/
theorem command_order (same : SameFiles x d raw m i) (decoded : Decoded d opt i ps) {a b : Nat × Nat} {p q : Part}
    (hp : Stands raw m a p) (hq : Stands raw m b q) (h : Order.before d.named p q) : earlier a b := by
  obtain ⟨f,g⟩ := a
  obtain ⟨k,l⟩ := b
  obtain ⟨rp,fp,cp,hrp,readp,mp,ip,lp⟩ := hp.real
  obtain ⟨rq,fq,cq,hrq,readq,mq,iq,lq⟩ := hq.real
  dsimp only at hrp hrq ip iq
  have lf : f < m.slots.length := same.length ▸ (List.getElem?_eq_some_iff.mp hrp).1
  have lk : k < m.slots.length := same.length ▸ (List.getElem?_eq_some_iff.mp hrq).1
  have sp := same.small f g hp.small
  have sq := same.small k l hq.small
  have wide : (2:Nat)^32 < LinkIndex.stride := by unfold LinkIndex.stride; omega
  have slotp : m.slots.getD f 0 = m.slots[f] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lf]
  have slotq : m.slots.getD k 0 = m.slots[k] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lk]
  unfold Order.before at h
  dsimp only at h
  rw [hp.id,hq.id] at h
  unfold Match.section at h
  dsimp only at h
  rw [(LinkIndex.split (by omega : m.place f g < _)).1,(LinkIndex.split (by omega : m.place k l < _)).1,slotp,slotq] at h
  unfold earlier
  dsimp only
  split at h
  · -- Two sections of one file.
    rename_i eq
    obtain rfl : f = k := (List.Nodup.getElem_inj_iff (List.nodup_append.mp same.distinct).1).mp eq
    refine .inr ⟨rfl,?_⟩
    have less : m.place f g < m.place f l := by omega
    obtain ⟨files,contents,readable⟩ := decoded.readable
    cases hrp.symm.trans hrq
    cases readp.symm.trans readq
    obtain ⟨new,there,_,moved⟩ := same.same files contents f rp _ hrp (List.getElem?_eq_getElem lf)
    obtain ⟨o,read'⟩ := readable _ _ there
    have keeps := (moved fp o readp read').order
    rcases Nat.lt_trichotomy g l with lt | eq | gt
    · exact lt
    · subst eq; exact absurd less (Nat.lt_irrefl _)
    · have := keeps cq mq cp mp lq lp (by rw [ip,iq]; exact gt)
      rw [ip,iq] at this
      omega
  · -- Two files that the command names.
    obtain ⟨lt,one,two⟩ := h
    left
    have sorted := List.pairwise_iff_getElem.mp (List.pairwise_filter.mp same.ordered)
    rcases Nat.lt_trichotomy f k with done_ | eq | gt
    · exact done_
    · subst eq; exact absurd lt (Nat.lt_irrefl _)
    · have := sorted k f lk lf gt (by simpa using two) (by simpa using one)
      omega

/-- So nothing that Bald takes in this order is out of order for the reference. -/
theorem in_order (same : SameFiles x d raw m i) (decoded : Decoded d opt i ps) {a b : Nat × Nat} {p q : Part}
    (hp : Stands raw m a p) (hq : Stands raw m b q) (h : earlier a b) : ¬Order.before d.named q p := fun wrong => by
  have := command_order same decoded hq hp wrong
  unfold earlier at h this
  omega

#print axioms command_order
#print axioms in_order
end BaldStage
