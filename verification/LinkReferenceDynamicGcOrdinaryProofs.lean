import LinkResolveCorrect
import LinkReferenceDynamicGcOrdinary
import LinkReferenceDynamicGcRuntimeProofs

/-! Roots and physical edges of an ordinary link. Reusing the runtime
collector preserves the input snapshots, symbol numbering and exactly
the live per-function frame records. -/
namespace LinkReference.Dynamic.GcOrdinary
open Relr.Elf Relr.Dynamic.Gc LinkObjects

variable {p : Input} {required : List Pie.Demand} {f : Batch.ObjectFile} {a : Part}

theorem exported {e : Export} (mem : e ∈ p.exports) (live : root p required e) :
    Reach (graph p required) e.sect :=
  .root (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,live⟩)))

theorem pin (hf : f ∈ p.files) (ha : a ∈ f.parts) (fixed : pinned f a) :
    Reach (graph p required) a.block.id :=
  .root (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨f,hf,List.mem_map_of_mem (List.mem_filter.mpr ⟨ha,fixed⟩)⟩))

theorem edge (hf : f ∈ p.files) (ha : a ∈ f.parts) (live : Reach (graph p required) a.block.id)
    {row dst : Nat} {s : Objects.Symbol} (hr : row ∈ rows f a)
    (sym : f.info.symbols[number f.data (row+12) 4]? = some s)
    (hit : target p.exports (Batch.Index.lookup p.defs) (a.block.id/LinkIndex.stride) s = some dst) :
    Reach (graph p required) dst := by
  refine .edge live (List.mem_flatMap.mpr ⟨f,hf,List.mem_flatMap.mpr ⟨a,ha,
    List.mem_append_right _ (List.mem_filterMap.mpr ⟨row,hr,?_⟩)⟩⟩)
  simp [sym,hit]

/-- A live allocated member retains every other member, including
data without any relocation to it. -/
theorem together (hf : f ∈ p.files) (ha : a ∈ f.parts)
    (live : Reach (graph p required) a.block.id)
    {g : LinkResolve.Group} (group : g ∈ f.owner.sectionGroups)
    (owner : a.block.id ∈ g.sections) {id : Nat} (member : id ∈ g.sections) :
    Reach (graph p required) id :=
  .edge live (List.mem_flatMap.mpr ⟨f,hf,List.mem_flatMap.mpr ⟨a,ha,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨g,List.mem_filter.mpr ⟨group,by simpa using owner⟩,List.mem_map.mpr ⟨id,member,rfl⟩⟩))⟩⟩)

/-- A discarded contribution or frame must belong to a later COMDAT
group with the same signature. Ordinary groups never compete. -/
theorem selected {fs : List Batch.ObjectFile} {idx : Nat} {k : Batch.ObjectFile}
    (orig : fs[idx]? = some f) (chosen : (Batch.selectGroups fs)[idx]? = some k) :
    k.data = f.data ∧ k.info = f.info ∧
    (∀ t, t ∈ k.parts ↔ t ∈ f.parts ∧ ¬LinkResolve.Masked [] (Batch.competingGroups fs) t.block.id) ∧
    (∀ r, r ∈ k.frames ↔ r ∈ f.frames ∧ ¬LinkResolve.Masked [] (Batch.competingGroups fs) r.code) := by
  simp [Batch.selectGroups,orig] at chosen
  subst k
  simp [Batch.dropGroups,LinkResolve.losers_exact]

theorem collected {k : Batch.ObjectFile} {idx : Nat}
    (orig : p.files[idx]? = some f) (kept : (retained p required)[idx]? = some k) :
    k.data = f.data ∧ k.info = f.info ∧
    (∀ t, t ∈ k.parts ↔ t ∈ f.parts ∧ Reach (graph p required) t.block.id ∧ !isExceptionTable t.name) ∧
    (∀ r, r ∈ k.frames ↔ r ∈ f.frames ∧ Reach (graph p required) r.code) := by
  simp [retained,orig] at kept
  subst k
  exact GcRuntime.retained _ _ []

theorem strong_iff {key : Selection.Key} :
    key ∈ strong f ↔ ∃ s ∈ Batch.globals f, s.sect = 0 ∧ Batch.strong s ∧
      s.name ∈ GcData.names f ∧ ∃ v, (spelling s.name).toOption = some (key.1,v) ∧
        v.map (·.name) = key.2 := by
  simp only [strong,List.mem_filterMap]
  constructor
  · rintro ⟨s,hs,h⟩
    cases dec : (spelling s.name).toOption with
    | none => simp [dec,guard] at h
    | some pair =>
      obtain ⟨n,v⟩ := pair
      simp only [dec,guard] at h
      split at h
      · rename_i live
        simp at live h
        subst key
        exact ⟨s,hs,live.1.1,live.1.2,live.2,v,dec,rfl⟩
      · contradiction
  · rintro ⟨s,hs,undef,required,live,v,ver,eq⟩
    exact ⟨s,hs,by simp [undef,required,live,ver,eq,guard]⟩

end LinkReference.Dynamic.GcOrdinary
