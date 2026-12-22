import LinkReferenceDynamicGcRuntime

/-! Exact section and per-function liveness. Repacking preserves the
ordered live records and their payloads, including typed field alignment. -/
namespace LinkReference.Dynamic
open Relr.Dynamic.Gc (Graph mark Reach fixed)
open Relr.Elf

namespace GcRuntime

theorem retained (g : Graph) (f : Batch.ObjectFile) (es : List Exceptions.Input) :
    let k := keep es (mark g) f
    k.data = f.data ∧ k.info = f.info ∧
    (∀ p, p ∈ k.parts ↔ p ∈ f.parts ∧ Reach g p.block.id ∧ !isExceptionTable p.name) ∧
    (∀ r, r ∈ k.frames ↔ r ∈ f.frames ∧ Reach g r.code) := by
  simp [keep,List.partition_eq_filter_filter,(fixed g).2]

theorem exceptional (g : Graph) (es : List Exceptions.Input) (r : Exceptions.Record) :
    r ∈ active (mark g) es ↔
      (∃ e ∈ es, r ∈ e.records) ∧ Reach g r.frame.code := by
  simp [active,(fixed g).2]

theorem cell (g : Graph) (es : List Exceptions.Input) (f : Batch.ObjectFile) (row : Nat) :
    let k := keep es (mark g) f
    row ∈ k.omitted ↔ ∃ p ∈ k.parts, ∃ users, (row,users) ∈ owners es f p ∧
      ∀ code ∈ users, ¬Reach g code := by
  dsimp only
  change row ∈ List.filterMap _ _ ↔ _
  simp [List.mem_filterMap, List.mem_flatMap, Prod.exists, (fixed g).2]
  constructor
  · rintro ⟨_,users,⟨p,hp,mem⟩,dead,rfl⟩
    exact ⟨p,hp,users,mem,dead⟩
  · rintro ⟨p,hp,users,mem,dead⟩
    exact ⟨_,users,⟨p,hp,mem⟩,dead,rfl⟩

/-- Optional helpers come from actual selected members and cannot
account for any FDE whose code was reached by the reference graph. -/
theorem omitted (g : Graph) (fs : List Batch.ObjectFile) (h : GcHelpers.Helper) :
    h ∈ GcHelpers.omitted fs (mark g) ↔
      (∃ e ∈ fs.indexed, ∃ s ∈ e.2.info.symbols.toList, GcHelpers.extract e.1 e.2 s = some h) ∧
      ¬Reach g h.id := by
  simp [GcHelpers.omitted,List.mem_flatMap,List.mem_filterMap,Prod.exists,(fixed g).2]

theorem reachable {p : Libc.Program} {pie exports : Bool} {ns : List Name} {g : Graph}
    (ok : graph p pie exports ns = .ok g)
    {e : Exceptions.Input} (he : e ∈ p.exceptions) {r : Exceptions.Record}
    (hr : r ∈ e.records) (live : Reach g r.frame.code) :
    Reach g r.table ∧ (∀ s ∈ e.slots, Reach g s.id) ∧ (∀ t ∈ r.types, Reach g t.slot.id) := by
  unfold graph at ok
  obtain ⟨base,_,ok⟩ := Relr.Dynamic.Dir.bound ok
  cases ok
  have step : ∀ x ∈ r.table :: (e.slots.map (·.id) ++ r.types.map (·.slot.id)),
      Reach {base with edges := base.edges ++ p.exceptions.flatMap exceptionEdges} x := by
    intro x hx
    apply Reach.edge live
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e,he,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨x,hx,rfl⟩⟩⟩)
  exact ⟨step _ (by simp),fun s hs => step _ (by simp; grind),
    fun t ht => step _ (by simp; grind)⟩

end GcRuntime

namespace GcTables
open Exceptions

theorem preserved (id pos : Nat) (rs : List Exceptions.Record) :
    (relocate id pos rs).map (fun r => (r.frame,r.language,r.types,r.payload)) =
      rs.map (fun r => (r.frame,r.language,r.types,r.payload)) := by
  induction rs generalizing pos with
  | nil => rfl
  | cons r rs ih => simp only [relocate,List.map_cons,ih]

theorem placed (id pos : Nat) (rs : List Exceptions.Record)
    {r : Exceptions.Record} (h : r ∈ relocate id pos rs) :
    r.table = id ∧ pos ≤ r.addend ∧ r.addend + r.payload.length ≤ pos + (content pos rs).length ∧
    (r.types ≠ [] → (r.addend+r.payload.length)%4 = 0) ∧
    ((content pos rs).drop (r.addend-pos)).take r.payload.length = r.payload := by
  induction rs generalizing pos with
  | nil => simp [relocate] at h
  | cons a rs ih =>
    simp only [relocate,List.mem_cons] at h
    rcases h with rfl|h
    · simp only [content,List.length_append,List.length_replicate, Nat.add_sub_cancel_left]
      refine ⟨trivial,by omega,by omega,?_,?_⟩
      · intro ht
        simp [pad,ht]
        omega
      · rw [List.append_assoc,List.drop_left' (by simp),List.take_left]
    · obtain ⟨table,lo,hi,align,data⟩ := ih _ h
      simp only [content,List.length_append,List.length_replicate]
      unfold next at lo hi data ⊢
      refine ⟨table,by omega,by omega,align,?_⟩
      rw [List.drop_append,List.drop_eq_nil_of_le (by simp; omega),List.nil_append]
      simp only [List.length_append,List.length_replicate]
      rwa [show r.addend-pos-(pad pos a + a.payload.length) =
        r.addend-(pos+pad pos a+a.payload.length) by omega]

theorem ordered (id pos : Nat) (rs : List Exceptions.Record) :
    (relocate id pos rs).Pairwise (fun x y => x.addend+x.payload.length ≤ y.addend) := by
  induction rs generalizing pos with
  | nil => simp [relocate]
  | cons a rs ih =>
    rw [relocate,List.pairwise_cons]
    exact ⟨fun _ h => (placed _ _ _ h).2.1,ih _⟩

theorem compacted {parts : List LinkObjects.Part} {rs kept : List Exceptions.Record}
    {g : Batch.Group} (ok : compact parts rs = .ok (some g,kept)) :
    (kept.map (·.frame) = rs.map (·.frame)) ∧
    kept.Pairwise (fun x y => x.addend+x.payload.length ≤ y.addend) ∧
    ∀ r ∈ kept, r.addend + r.payload.length ≤ g.piece.content.length ∧
      (g.piece.content.drop r.addend).take r.payload.length = r.payload := by
  unfold compact at ok
  split at ok
  · cases ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Relr.Dynamic.Dir.bound ok
    cases ok
    refine ⟨?_,ordered _ _ _,fun r hr => ?_⟩
    · simpa [Function.comp_def] using
        congrArg (List.map Prod.fst) (preserved _ 0 rs)
    · have h := placed _ _ _ hr
      simpa using And.intro h.2.2.1 h.2.2.2.2
  · cases ok

end GcTables
end LinkReference.Dynamic
