import LinkReferenceDynamicExceptionObjects
import LinkReferenceDynamicExceptionProofs

/-! Section identity is file-relative. Weak hidden references, in
contrast, are shared by signature across all the linked objects. -/
namespace LinkReference.Dynamic.Exceptions

variable {slots : List Slot} {s t : Slot}

theorem fileId {i j : Nat} (lo : s.id < LinkIndex.stride) (hi : t.id < LinkIndex.stride) :
    (s.inFile i).id = (t.inFile j).id ↔ i = j ∧ s.id = t.id := by
  simp only [Slot.inFile]
  unfold LinkIndex.stride at *
  omega

theorem firstSlot (mem : s ∈ slots) :
    (winner slots s).reference = s.reference ∧
    ∃ pre post, slots = pre ++ winner slots s :: post ∧
      ∀ r ∈ pre, r.reference ≠ s.reference := by
  unfold winner
  cases h : slots.find? (fun r => r.reference == s.reference) with
  | none =>
    have miss := List.find?_eq_none.mp h s mem
    simp at miss
  | some w =>
    simpa using List.find?_eq_some_iff_append.mp h

theorem sameSlot (other : t ∈ slots) (eq : s.reference = t.reference) :
    winner slots s = winner slots t := by
  unfold winner
  rw [eq]
  cases h : slots.find? (fun r => r.reference == t.reference) with
  | none => have miss := List.find?_eq_none.mp h t other; simp at miss
  | some => rfl

/-- LLVM section-relative pointers never enter the competition
between named GNU references, including other words in the same file. -/
theorem localSlot (localRef : s.reference = []) (named : ∀ t ∈ slots, t.reference ≠ []) :
    winner slots s = s := by
  have miss : slots.find? (fun t => t.reference == s.reference) = none := by
    apply List.find?_eq_none.mpr
    intro t mem
    simp [localRef,named t mem]
  simp [winner,miss]

/-- Every original reference has exactly one surviving pointer
identity, independent of the number of copies in other objects. -/
theorem retained (mem : s ∈ slots) :
    t ∈ chosen slots ∧ t.reference = s.reference ↔ t = winner slots s := by
  constructor
  · rintro ⟨hit,name⟩
    obtain ⟨live,kept⟩ := List.mem_filter.mp hit
    exact (beq_iff_eq.mp kept).symm.trans (sameSlot mem name)
  · rintro rfl
    obtain ⟨name,pre,post,hs,_⟩ := firstSlot mem
    have live : winner slots s ∈ slots := by
      exact List.mem_iff_append.mpr ⟨pre,post,hs⟩
    exact ⟨List.mem_filter.mpr ⟨live,beq_iff_eq.mpr (sameSlot mem name)⟩,name⟩

/-- A handler's original index is unchanged. Following its reference
and dropping duplicate groups identify the very same selected slot. -/
theorem handlerSlot {r : Record} {i : Nat} {h : Handler} (row : r.types[i]? = some h)
    (live : h.slot ∈ slots) (consistent : slots.all fun s => (winner slots s).target == s.target) :
    ∃ d, (bindTypes slots r).types[i]? = some d ∧ d.index = h.index ∧
      d.slot.target = h.slot.target ∧ ∀ q, q ∈ chosen slots ∧
        q.reference = h.slot.reference ↔ q = d.slot := by
  refine ⟨⟨h.index,winner slots h.slot⟩,?_,rfl,?_,fun _ => retained live⟩
  · simp [bindTypes,row]
  · exact beq_iff_eq.mp (List.all_eq_true.mp consistent _ live)

open LinkObjects (bind_read checked)

private theorem distinct (xs : List Language) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons lang langs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem groups {rs : List Record} {langs : List Language} {plain : List Frames.Record}
    {off : Nat} {xs : List Input} (ok : byLanguage slots rs langs off plain = .ok xs) :
    xs.map Input.language = langs ∧ ∀ x ∈ xs,
      x.records = position (x.origin+32) (rs.filter (·.language == x.language)) ∧
      ∃ ref, x.slots = [ref] ∧ ref.target = x.language.personality ∧
        slots.filter (·.reference == x.language.reference) = [ref] := by
  induction langs generalizing xs off plain with
  | nil =>
    simp [byLanguage,pure,Except.pure] at ok
    simp [ok]
  | cons lang langs ih =>
    rw [byLanguage] at ok
    split at ok
    · next ref eq =>
      obtain ⟨_,test,ok⟩ := bind_read ok
      obtain ⟨rest,more,ok⟩ := bind_read ok
      cases ok
      obtain ⟨order,each⟩ := ih more
      rw [List.map_cons,order,List.forall_mem_cons]
      exact ⟨rfl,⟨rfl,ref,rfl,beq_iff_eq.mp (checked test),eq⟩,each⟩
    · contradiction

/-- After COMDAT selection each language has exactly one CIE. Its
records are the stable subsequence of the original rows for that
language, with only their stream offsets recomputed. -/
theorem groupedLanguages {rs : List Record} {plain : List Frames.Record}
    {xs : List Input} (ok : groupInputs slots plain rs = .ok xs) :
    (xs.map Input.language).Nodup ∧
    ∀ r ∈ rs, ∃ x ∈ xs, x.language = r.language ∧
      x.records = position (x.origin+32) (rs.filter (·.language == r.language)) ∧
      ∃ ref, x.slots = [ref] ∧ ref.target = r.language.personality ∧
        slots.filter (·.reference == r.language.reference) = [ref] := by
  obtain ⟨order,each⟩ := groups ok
  rw [order]
  refine ⟨distinct _,?_⟩
  intro r mem
  have hit : r.language ∈ xs.map Input.language := by
    rw [order]
    exact List.mem_eraseDups.mpr (List.mem_map_of_mem mem)
  obtain ⟨x,m,name⟩ := List.mem_map.mp hit
  exact ⟨x,m,name,by rw [← name]; exact each x m⟩

end LinkReference.Dynamic.Exceptions
