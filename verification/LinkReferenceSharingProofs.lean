import LinkReferenceSharing
import LinkReferenceAttributes
import LinkReferenceBoundaryProofs

/-! Establish the contract on the original ELF contributions. The
physical plan has fewer writes. The resolver, symbol identities and
the caller's view of every original field are unchanged. -/
namespace LinkReference.Sharing
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf Relr.Mapping

variable {j : Job} {l : Layout} {b : ByteArray} {xs : List Alias}

theorem verify_iff : verify j xs l b = true ↔ Verified j xs l b := by
  simp only [verify,Verified,Bool.and_eq_true,decide_eq_true_eq,verifyAt_iff,and_assoc]

private theorem eligible_plain {p : Part} (h : eligible p = true) :
    p.flags &&& 16 ≠ 0 ∧ p.zeroFill = false ∧ ∀ a ∈ p.block.sites, a.kind = .literal := by
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,List.all_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1,h.1.1.1.1.1.1.1.2,fun a m => (h.1.1.2 a m).1⟩

theorem overlap (ok : Preserves j xs l) :
    j.parts.Pairwise fun p q => ¬Apart l p q →
      p.flags &&& 16 ≠ 0 ∧ q.flags &&& 16 ≠ 0 ∧ p.zeroFill = false ∧ q.zeroFill = false ∧
      (atId l p.block.id).address + (atId l q.block.id).file =
        (atId l q.block.id).address + (atId l p.block.id).file ∧
      (SameBytes l p q ∨ (p.flags = q.flags ∧ p.stride = q.stride ∧ family p = family q ∧
        (atId l p.block.id).address % p.stride = (atId l q.block.id).address % q.stride)) := by
  apply List.Pairwise.imp _ ok.2.1
  intro p q same touches
  have cond := same.resolve_left touches
  simp only [shared,sharedAt,withBase,compatible,related,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at cond
  rcases cond with ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,name⟩,stride⟩,flags⟩,_⟩,_⟩,delta⟩,offset⟩ | same
  · obtain ⟨m,z,_⟩ := eligible_plain left
    obtain ⟨m',z',_⟩ := eligible_plain right
    exact ⟨m,m',z,z',delta,.inr ⟨flags,stride,name,offset⟩⟩
  · have same : SameBytes l p q := of_decide_eq_true same
    obtain ⟨addr,file,_,left,right,_⟩ := same
    obtain ⟨m,z,_⟩ := eligible_plain left
    obtain ⟨m',z',_⟩ := eligible_plain right
    exact ⟨m,m',z,z',by rw [addr,file],.inl ⟨addr,file,‹_›,left,right,‹_›⟩⟩

/-- Equality of bytes before relocation cannot justify pooling. -/
theorem relocated_apart (ok : Preserves j xs l) :
    j.parts.Pairwise fun p q =>
      (∃ a ∈ p.block.sites, a.kind ≠ .literal) ∨ (∃ a ∈ q.block.sites, a.kind ≠ .literal) →
        Apart l p q := by
  have literals {p : Part} (h : eligible p = true) : ¬∃ a ∈ p.block.sites, a.kind ≠ .literal :=
    fun ⟨a,m,diff⟩ => diff ((eligible_plain h).2.2 a m)
  apply List.Pairwise.imp _ ok.2.1
  intro p q disj has
  refine disj.resolve_right fun overlap => ?_
  simp only [shared,sharedAt,withBase,compatible,related,Bool.and_eq_true,Bool.or_eq_true] at overlap
  rcases overlap with ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ | same
  · exact has.elim (literals left) (literals right)
  · obtain ⟨_,_,_,left,right,_⟩ : SameBytes l p q := of_decide_eq_true same
    exact has.elim (literals left) (literals right)

theorem physical_field (ok : Preserves j xs l)
    {a : Site} (m : a ∈ sites j.source (oracle j.source.input)) :
    place l (oracle j.source.input) a ∈ (observed (physical j xs).source l b).image.fields :=
  ok.2.2 _ (List.mem_map_of_mem m)

/-- All original sites, even the literals on omitted copies, still
describe bytes at their intended virtual and physical addresses. -/
theorem loaded (ok : Verified j xs l b) (scope : Supported j)
    {a : Site} (m : a ∈ sites j.source (oracle j.source.input)) :
    let f := place l (oracle j.source.input) a
    mapRange (segments b) b.size f.place f.width = some f.file ∧
    memory b f.place f.width = f.write.bytes.map some :=
  housed_field ok.2.2.1 ok.2.1 scope m (ok.2.2.2.valid.2 _ (physical_field ok.1 m))

/-- Contributions with different entry sizes that share an address supply
the same byte there, so either one describes what the program reads. -/
theorem same_bytes {p q : Part} (same : SameBytes l p q) (i : Nat) :
    (atId l p.block.id).address + i = (atId l q.block.id).address + i ∧
      (p.block.sites[i]?).map Site.addend = (q.block.sites[i]?).map Site.addend := by
  obtain ⟨addr,_,_,_,_,bytes⟩ := same
  refine ⟨by rw [addr],?_⟩
  rw [← List.getElem?_map,← List.getElem?_map,bytes]

theorem merged_bytes {r : Request} (ok : prepare r = .ok j) (file : Verified j xs l b)
    {inputs p idx input f s} (src : Origin inputs p idx input f s) (mem : p ∈ j.parts)
    (stored : s.kind ≠ 8) : Initialized j l b p idx input f s :=
  merge_bytes_of_load ok (fun _ m => (loaded file (supported ok) m).2) src mem stored

/-- Compare the expanded list in original input order. An executable
that shares constants has exactly the unpooled observations. -/
theorem normalized (ok : Verified j xs l b) :
    observations (observed j.source l b) = expected j.source := by
  simp only [LinkPlan.observations,observed,plan,List.map_map,expected]
  apply List.map_congr_left
  intro a m
  have measured := observe_ok ok.2.2.2.valid (physical_field ok.1 m)
  exact measured

theorem agrees {other : ByteArray} {m : Layout} (ok : Verified j xs l b)
    (plain : Implements j m other) :
    observations (observed j.source l b) = observations (observed j.source m other) :=
  (normalized ok).trans plain.2.observations_eq.symm

theorem audited {r : Request} {stripped : Bool} (ok : audit r b stripped = .ok l) :
    ∃ p, Boundaries.resolve r (some (loads b)) = .ok p ∧
      (Implements p.job l b ∨ Verified p.job (aliases p.job (some l)) l b) := by
  obtain ⟨p,ready,valid⟩ := Boundaries.accepted ok
  refine ⟨p,ready,?_⟩
  simp only [accept] at valid
  split at valid
  · exact .inl ((verifyAt_iff ..).mp valid)
  · exact .inr (verify_iff.mp valid)

end LinkReference.Sharing
