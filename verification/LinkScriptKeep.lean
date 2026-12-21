import LinkPlan

/-! GNU KEEP scans all members of a matched COMDAT group, including
a discarded copy. The scan can retain a reference target without
installing a second definition or writing any of the losing bytes. -/
namespace LinkPlan.ScriptKeep
open LinkResolve

def watched (s : Source) (matches' : List Block) :=
  let os := select s.input
  let removed := losers [] (os.flatMap Object.groups)
  matches'.flatMap fun b =>
    if removed.contains b.id && os.contains b.object then
      (b.object.groups.filter fun g => g.sections.contains b.id).flatMap Group.sections
    else []

def outgoing (b : Block) :=
  (if b.unwind then [] else b.sites.filterMap Site.key) ++ b.markers.map Ref.key

def targets (s : Source) (matches' : List Block) :=
  let ids := watched s matches'
  let available := (selected s).map Block.id
  let keys := (s.blocks.filter fun b => ids.contains b.id).flatMap outgoing
  (keys.filterMap fun k => (lookup s.input k).map Defn.sectionId).filter available.contains

theorem member {s : Source} {bs : List Block} {id : Nat} :
    id ∈ watched s bs ↔ ∃ b ∈ bs, b.id ∈ discarded s.input ∧ b.object ∈ select s.input ∧
      ∃ g ∈ b.object.groups, b.id ∈ g.sections ∧ id ∈ g.sections := by
  simp only [watched,List.mem_flatMap,discarded]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  split
  · rename_i match'
    simp only [Bool.and_eq_true,List.contains_iff_mem] at match'
    simp only [List.mem_flatMap,List.mem_filter,List.contains_iff_mem,
      match'.1,match'.2,true_and,and_assoc]
  · rename_i miss
    simp only [Bool.and_eq_true,List.contains_iff_mem,not_and] at miss
    simp only [List.not_mem_nil,false_iff]
    exact fun h => miss h.1 h.2.1

theorem target {s : Source} {bs : List Block} {id : Nat} :
    id ∈ targets s bs ↔
    (∃ b ∈ s.blocks, b.id ∈ watched s bs ∧ ∃ k ∈ outgoing b,
      ∃ d, lookup s.input k = some d ∧ d.sectionId = id) ∧
      id ∈ (selected s).map Block.id := by
  simp only [targets,List.mem_filter,List.contains_iff_mem,List.mem_filterMap,
    List.mem_flatMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k,⟨b,⟨mem,watch⟩,use⟩,win⟩,kept⟩
    exact ⟨⟨b,mem,watch,k,use,win⟩,kept⟩
  · rintro ⟨⟨b,mem,watch,k,use,win⟩,kept⟩
    exact ⟨⟨k,⟨b,⟨mem,watch⟩,use⟩,win⟩,kept⟩

end LinkPlan.ScriptKeep
