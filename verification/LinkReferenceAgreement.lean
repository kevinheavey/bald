import LinkReferenceInput

/-! Compare physical images even when no file offset agrees. Equality of
normalized addends alone cannot distinguish a misplaced call. Require
every live use to have the same *input definition* on both sides. -/
namespace LinkReference
open LinkPlan LinkLayout LinkObjects LinkResolve Relr.Elf

structure Agree (s : Source) (left right : Output) : Prop where
  first : Correct s left
  second : Correct s right
  normalized : observations left = observations right
  targets : ∀ os, Trace s.input.regular s.input.archive os →
    ∀ a k, Active s os a → a.key = some k →
    (⟨k,false⟩ ∈ os.flatMap Object.refs ∨ ordered os k ≠ []) →
    ∃ d, Chosen (ordered os k) d ∧ (∀ e, Chosen (ordered os k) e → e = d) ∧
      Targets s left a d ∧ Targets s right a d
  exact : left.layout = right.layout → ∀ f ∈ left.image.fields,
    Relr.Store.read left.image.bytes f.file f.width =
      Relr.Store.read right.image.bytes f.file f.width

theorem agree {s : Source} {x y : Output} (a : Correct s x) (b : Correct s y) : Agree s x y := by
  refine ⟨a,b,equivalent a b,?_,?_⟩
  · intro os t site k live name demand
    obtain ⟨d,chosen,unique,first⟩ := a.targets t live name demand
    obtain ⟨e,winner,_,second⟩ := b.targets t live name demand
    exact ⟨d,chosen,unique,first,unique e winner ▸ second⟩
  · intro same f m
    have n : f ∈ y.image.fields := by rwa [a.fields,same,← b.fields] at m
    exact (a.valid.2 f m).trans (b.valid.2 f n).symm

/-- The alternate-layout validator recovers placements from the ELF.
The canonical linker never consumes that placement or a candidate. -/
theorem audit_agrees {r : Request} {ref other : ByteArray} {j : Job} {o : Output}
    (built : link r = .ok ref) (parsed : prepare r = .ok j)
    (pass : audit j [] other = .ok o) :
    placements j other = .ok o.layout ∧ o.image.bytes = bytes other ∧
    o.image.size = other.size ∧ Agree j.source (observed j.source (layout j) ref) o := by
  obtain ⟨k,h,cert⟩ := link_correct built
  rw [parsed] at h
  cases h
  obtain ⟨placed,file,size,ok⟩ := audited pass
  exact ⟨placed,file,size,agree cert.2 ok⟩

/-- Supply the reference placement as the permitted full fallback, but
let the incremental planner propose any placement, image and cache.
A fresh success precludes refusal, including on an unusable fast path. -/
def revision (j : Job) (proposed : Layout) (size : Nat) (reuse : Bool) (extra : Cache) : Revision :=
  ⟨j.source,proposed,size,layout j,(directory j).size,reuse,extra⟩

theorem revision_agrees {j : Job} {b : ByteArray} (built : build j = some b)
    (st : State) (proposed : Layout) (size : Nat) (reuse : Bool) (extra : Cache) :
    let rev := revision j proposed size reuse extra
    let res := LinkBindingRepair.stepMir st rev
    res.1 ≠ .refused ∧ (∀ row ∈ res.2.cache, usable j.source.input row.key row) ∧
      Agree j.source (observed j.source (layout j) b) res.2.out := by
  intro rev res
  have cert := (build_correct built).2
  obtain ⟨_,base,packed,wrote⟩ := phases.mp built
  obtain ⟨ref,full,_⟩ := refinement wrote
  rw [LinkBindingRepair.rebuild_eq,(Cell.pack_correct packed).1] at full
  have d : Decision st rev res.1 res.2 := by
    dsimp only [res]
    rw [LinkBindingRepair.step_eq]
    exact step_exact st rev
  unfold Decision at d
  split at d
  · exact False.elim (d.2.elim (fun bad => bad cert.resolved)
      (fun bad => by rw [show rebuild rev.source rev.fallback rev.fullSize = some ref from full] at bad
                     contradiction))
  · rename_i route
    exact ⟨by rw [route]; decide,d.2.1,agree cert d.1⟩
  · rename_i route
    exact ⟨by rw [route]; decide,d.2.1,agree cert d.1⟩

end LinkReference
