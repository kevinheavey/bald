import LinkReferenceDynamicChainMemory

namespace LinkReference.Dynamic.Compare.Chain
open Relr.Elf Relr.Dynamic

variable {src : Source} {files : List Source} {g : Loaded src files} {a : Catalog}
    {p q : Address} {k : Label} {e : Edit} {changes : List Edit}

/-- Each exported byte belongs to exactly one physical address. An
address can have several labels even when the alias extents differ. -/
theorem namedByte : k ∈ namesAt a p ↔ locate a k = some p := by
  simp only [namesAt,List.mem_mergeSort,List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,base,n⟩,_,h⟩
    simp only at h
    split at h
    · rename_i eq
      cases h
      exact eq_of_beq eq
    contradiction
  · intro atByte
    cases h : a.lookup k.symbol with
    | none => simp [locate,h] at atByte
    | some pair =>
      obtain ⟨base,size⟩ := pair
      obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp h
      have mem : (k.symbol,base,size) ∈ a := by rw [eq]; simp
      refine ⟨_,mem,?_⟩
      have pos := atByte
      simp only [locate,h,Option.bind_eq_bind,Option.bind_some,guard] at pos
      split at pos <;> try contradiction
      have hp : (k.symbol.owner,base+k.offset) = p := Option.some.inj pos
      have off : p.2-base = k.offset := by rw [← hp]; simp
      simp only [off,atByte,beq_self_eq_true,ite_true]

theorem shared {l : Label} (x : locate a k = some p) (y : locate a l = some q) :
    k ∈ namesAt a q ↔ l ∈ namesAt a p := by
  rw [namedByte,namedByte,x,y,Option.some.injEq,Option.some.injEq,eq_comm]

theorem approved (h : Approved g e) :
    ∃ p, e.position (catalog g) = some p ∧ e.names = namesAt (catalog g) p ∧
      e.byte < 256 ∧ ∃ o ∈ g.objects, o.dir.soname = p.1 ∧ Writable o p.2 1 := by
  obtain ⟨bound,p,eq,names,writable⟩ := h
  exact ⟨p,by simpa using eq,names,bound,writable⟩

private theorem physicalEdit {x : Nat}
    (ok : Approved g ⟨namesAt (catalog g) p,x⟩) :
    Edit.physical (catalog g) ⟨namesAt (catalog g) p,x⟩ = some (p,x) := by
  obtain ⟨q,eq,_⟩ := approved ok
  cases h : (namesAt (catalog g) p).head? with
  | none => simp [Edit.position,h] at eq
  | some k =>
    have loc : locate (catalog g) k = some p :=
      namedByte.mp (List.mem_of_mem_head? (by simp [h]))
    simp [Edit.physical,Edit.position,h,loc]

/-- Normalizing and then materializing a store preserves its exact
little-endian bytes and consecutive addresses. -/
theorem physicalStore {owner : Name} {off n v : Nat}
    (ok : ∀ e ∈ edits (catalog g) owner off n v, Approved g e) :
    (edits (catalog g) owner off n v).filterMap (Edit.physical (catalog g)) =
      (Relr.octets n v).indexed.map (fun (i,x) => ((owner,off+i),x)) := by
  unfold edits at ok ⊢
  generalize (Relr.octets n v).indexed = xs at ok ⊢
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i,x⟩ := pair
    rw [List.map_cons] at ok ⊢
    rw [List.filterMap_cons,physicalEdit (ok _ List.mem_cons_self)]
    rw [List.map_cons]
    exact congrArg (_ :: ·) (ih (fun e he => ok e (List.mem_cons_of_mem _ he)))

private theorem editsAt (ok : ∀ e ∈ changes, Approved g e) (k : Label) :
    (changes.findSome? fun e => if k ∈ e.names then some e.byte else none) =
      (locate (catalog g) k).bind fun p =>
        (changes.filterMap (Edit.physical (catalog g))).lookup p := by
  induction changes with
  | nil => simp
  | cons e es ih =>
    obtain ⟨p,pos,names,_⟩ := approved (ok _ List.mem_cons_self)
    have eq := ih (fun z hz => ok _ (List.mem_cons_of_mem _ hz))
    have belongs : k ∈ e.names ↔ locate (catalog g) k = some p := by rw [names,namedByte]
    rw [List.findSome?_cons,List.filterMap_cons]
    simp only [Edit.physical,pos,Option.map_some,belongs,eq]
    cases h : locate (catalog g) k with
    | none => simp
    | some q =>
      by_cases same : p = q
      · simp [same]
      simp [List.lookup_cons,Ne.symm same,beq_eq_false_iff_ne.mpr (Ne.symm same)]

/-- The complete newest-first physical write log and the normalized
trace agree on the last value of every named byte, including a name
which is absent or has not been written. -/
theorem lastWrite (ok : ∀ e ∈ changes, Approved g e) (k : Label) :
    stored changes k = (locate (catalog g) k).bind fun p =>
      (commit (catalog g) changes []).lookup p := by
  simpa only [stored,commit,List.append_nil] using
    editsAt (changes := changes.reverse) (fun e he => ok e (List.mem_reverse.mp he)) k

theorem readAlias (ok : ∀ e ∈ changes, Approved g e) (value : stored changes k = some v) :
    ∃ p, locate (catalog g) k = some p ∧
      ∀ prior, (commit (catalog g) changes prior).lookup p = some v := by
  rw [lastWrite ok] at value
  cases h : locate (catalog g) k with
  | none => simp [h] at value
  | some p =>
    simp [h,commit] at value
    exact ⟨p,rfl,fun prior => by simp [commit,List.lookup_append,value]⟩

theorem unchanged (ok : ∀ e ∈ changes, Approved g e)
    (absent : stored changes k = none) (pos : locate (catalog g) k = some p) (prior : Heap) :
    (commit (catalog g) changes prior).lookup p = prior.lookup p := by
  rw [lastWrite ok] at absent
  simp only [pos,commit,List.append_nil,Option.bind_some] at absent
  rw [commit,List.lookup_append,absent]; rfl

end LinkReference.Dynamic.Compare.Chain
