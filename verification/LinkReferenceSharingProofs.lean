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

theorem overlap (ok : Preserves j xs l) :
    j.parts.Pairwise fun p q => ¬Apart l p q →
      p.flags &&& 16 ≠ 0 ∧ q.flags &&& 16 ≠ 0 ∧ (p.flags = q.flags ∨ SameZero l p q) ∧
      p.stride = q.stride ∧ family p = family q ∧ p.zeroFill = false ∧ q.zeroFill = false ∧
      (atId l p.block.id).address + (atId l q.block.id).file =
        (atId l q.block.id).address + (atId l p.block.id).file ∧
      (atId l p.block.id).address % p.stride = (atId l q.block.id).address % q.stride := by
  apply List.Pairwise.imp _ ok.2.1
  intro p q same touches
  have cond := same.resolve_left touches
  simp only [shared,sharedAt,withBase,related,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at cond
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,name⟩,stride⟩,flags⟩,_⟩,_⟩,delta⟩,offset⟩ := cond
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at left right
  exact ⟨left.1.1.1.1.1.1.1.1.1,right.1.1.1.1.1.1.1.1.1,flags.imp_right of_decide_eq_true,stride,name,
    left.1.1.1.1.1.1.1.2,right.1.1.1.1.1.1.1.2,delta,offset⟩

/-- Equality of bytes before relocation cannot justify pooling. -/
theorem relocated_apart (ok : Preserves j xs l) :
    j.parts.Pairwise fun p q =>
      (∃ a ∈ p.block.sites, a.kind ≠ .literal) ∨ (∃ a ∈ q.block.sites, a.kind ≠ .literal) →
        Apart l p q := by
  have literals {p : Part} (h : eligible p) : ¬∃ a ∈ p.block.sites, a.kind ≠ .literal := by
    rintro ⟨a,m,diff⟩
    simp only [eligible,Bool.and_eq_true] at h
    exact diff (beq_iff_eq.mp ((Bool.and_eq_true ..).mp (List.all_eq_true.mp h.1.1.2 a m)).1)
  apply List.Pairwise.imp _ ok.2.1
  intro p q disj has
  refine disj.resolve_right fun overlap => ?_
  simp only [shared,sharedAt,withBase,related,Bool.and_eq_true] at overlap
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := overlap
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

/-- The common range reads back as zero at every byte. This covers
both original sections and entries split after section GC. -/
theorem zero_bytes (ok : Verified j xs l b) (scope : Supported j)
    {p q : Part} (same : SameZero l p q) (live : p.block ∈ kept j.source (oracle j.source.input)) :
    ∀ i < q.size, memory b ((atId l q.block.id).address+i) 1 = [some 0] := by
  obtain ⟨_,size,addr,_,⟨_,_,sitesEq⟩,_⟩ := same
  rw [← size,← addr]
  intro i lt
  have site : zeroSite p.block.id i ∈ sites j.source (oracle j.source.input) := by
    apply List.mem_flatMap.mpr
    exact ⟨p.block,live,by rw [sitesEq]; exact List.mem_map_of_mem (List.mem_range.mpr lt)⟩
  exact (loaded ok scope site).2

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
