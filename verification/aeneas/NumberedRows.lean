import BaldStageSpots
import BaldStageNames

/-! Only one row of Bald's tables is about a section, because the editor of the reference gives each section with
contents a number of its own. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Relr.Elf.Objects (readInfoAs)
variable {σ : Type} [Foreign σ] {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ}
  {opt : LinkOptions} {i : Input} {ps : List Part} {s : Sections}

private theorem mapped_all {α β : Type} {f : α → ResultOf β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [],_,_,_,mx => by cases mx
  | x :: xs,ys,ok,y,my => by
    rw [List.mapM_cons] at ok
    obtain ⟨z,one,more⟩ := bind_read ok
    obtain ⟨zs,rest,_⟩ := bind_read more
    rcases List.mem_cons.mp my with rfl | my
    · exact ⟨z,one⟩
    · exact mapped_all rest y my

/-- The reference reads each file of a request as an object. -/
theorem Decoded.readable (decoded : Decoded d opt i ps) : ∃ files, LinkReference.Equivalence.Contents d files ∧
    ∀ (n : Nat) new, files[n]? = some new → ∃ g, readInfoAs 8 1 new = .ok g := by
  obtain ⟨ms,_,members,read⟩ := decoded.read
  obtain ⟨units,loaded,_⟩ := bind_read read
  obtain ⟨_,mapped,_⟩ := loaded_units loaded
  refine ⟨_,⟨ms,members,rfl⟩,fun n new at_ => ?_⟩
  have mem : (n,new) ∈ (d.request.regular ++ ms).indexed := by
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp at_
    exact List.mem_iff_getElem.mpr ⟨n,by simpa using lt,by rw [List.getElem_indexed,e]⟩
  obtain ⟨u,one⟩ := mapped_all mapped _ mem
  obtain ⟨g,_,info,_⟩ := input_facts one
  exact ⟨g,info⟩

/-- Both linkers have the same files, and the program's parts are some that the reference read. This is the part of `Knows` that is needed here. -/
structure Sees (x : Settings) (d : Demand) (raw : List ByteArray) (m : Match) (t : Target) : Prop where
  world : ∃ opt i ps, Decoded d opt i ps ∧ SameFiles x d raw m i ∧ ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps ∧ p.block.unwind = false

/-- ArrangeWitness has an example, `seen`. -/
theorem Knows.sees {b : Binding σ} {live : Nat → Nat → Bool} (knows : Knows x d raw us m b live t) : Sees x d raw m t := by
  obtain ⟨opt,i,ps,_,decoded,_,same,_,_,start,_,_,kept⟩ := knows.world
  refine ⟨opt,i,ps,decoded,same,fun p mp => ⟨?_,(kept p mp).2⟩⟩
  have := (kept p mp).1
  unfold alive keptBy at this
  exact (List.mem_filter.mp (List.mem_filter.mp this).1).1

/-- What the tables hold. -/
structure Rowed (s : Sections) (m : Match) (b : Binding σ) (us : List (Parsed σ)) (raw : List ByteArray) (i : Input) (ps : List Part) : Prop where
  few : ∀ file sec p, s.placements file sec = some p → sec < 2^32
  /-- Bald places only sections with contents. It drops tables of relocations, symbols and names. -/
  real : ∀ file sec p, s.placements file sec = some p →
    ((∃ o, p.out_sec.output_section = .ok (some o)) ∨ ∃ n, p.checked_merge_map = .ok (some n)) →
      ∃ a f c, raw[file]? = some a ∧ readInfoAs 8 1 a = .ok f ∧ c ∈ f.sections.toList ∧ c.index = sec ∧ Edited.lasting c = true
  /-- The other table is about globals that are COMMON symbols. -/
  commons : ∀ n k off v spelt, (n,k,off) ∈ s.commons → b.globals[n.val]? = some v → bald_resolve_types.Global.impl.name v = .ok spelt →
    ∃ size align, SameDefinition us m i ps (spelt.val.map (·.val)) (.Common size align)

/-- **One row for each section.** -/
theorem numbered_of_rows (same : SameFiles x d raw m i) (decoded : Decoded d opt i ps) (filled : Rowed s m b us raw i ps) : Numbered s m b i := by
  have own (file sec : Nat) (p : bald_layout_placement.Placement) (row : s.placements file sec = some p)
      (kind : (∃ o, p.out_sec.output_section = .ok (some o)) ∨ ∃ n, p.checked_merge_map = .ok (some n)) (n : Nat)
      (eq : m.place file n = m.place file sec) : n = sec := by
    obtain ⟨a,f,c,at_,read,mem,rfl,lasts⟩ := filled.real file sec p row kind
    obtain ⟨files,contents,readable⟩ := decoded.readable
    have slot : file < m.slots.length := same.length ▸ (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨new,there,_,moved⟩ := same.same files contents file a _ at_ (List.getElem?_eq_getElem slot)
    obtain ⟨g,read'⟩ := readable _ _ there
    exact (moved f g read read').own c mem lasts n eq
  exact {
    few := filled.few
    small := same.small
    own := fun file sec p o row out => own file sec p row (.inl ⟨o,out⟩)
    merged := fun file sec p n row map => own file sec p row (.inr ⟨n,map⟩)
    commons := fun n k off v spelt t mem known spells found => by
      obtain ⟨_,_,t',found',_,_,id,_⟩ := filled.commons n k off v spelt mem known spells
      cases found.symm.trans found'
      rw [id,(LinkIndex.split (by unfold LinkIndex.stride LinkIndex.inputCommon; omega)).2]
      unfold LinkIndex.inputCommon; omega }

#print axioms Decoded.readable
#print axioms numbered_of_rows
end BaldStage
