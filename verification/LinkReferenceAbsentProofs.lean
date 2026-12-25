import LinkReferenceAbsent

/-! A zero endpoint needs an exact C section name, no selected
contribution or definition, and exclusively weak declarations. -/
namespace LinkReference.SectionBounds.Absent
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

variable {k : Nat} {s : Edge} {opt : LinkOptions} {i : Input} {ps : List Part}
  {es : List Edge} {b : ByteArray}

theorem roundtrip (xs : List Nat) (small : ∀ x ∈ xs, x < 256) :
    digits (key xs) [] = xs := by
  suffices ∀ ys : List Nat, (∀ x ∈ ys, x < 256) →
      ∀ acc, digits (key ys.reverse) acc = ys.reverse ++ acc by
    simpa using this xs.reverse (by simpa using small) []
  intro ys
  induction ys with
  | nil =>
    intro _ acc
    rw [digits]
    rfl
  | cons x ys ih =>
    intro valid acc
    have lt := valid x List.mem_cons_self
    have rest := ih (fun y h => valid y (List.mem_cons_of_mem _ h))
    have here : key (ys.reverse ++ [x]) = key ys.reverse * 257 + x + 1 := by
      simp [key,List.foldl_append]
    rw [List.reverse_cons,here,digits,ite_eq_right (by omega)]
    rw [show (key ys.reverse * 257 + x + 1) / 257 = key ys.reverse by omega,
        show (key ys.reverse * 257 + x + 1) % 257 - 1 = x by omega,rest]
    simp

theorem decoded (h : candidate k = some s) :
    sectionIdentifier s.secName ∧ s.name.bytes = spelling s.secName s.stop ∧
    s.ids = [] ∧ key s.name.bytes = k := by
  unfold candidate at h
  dsimp only at h
  generalize List.drop _ _ = sec at h
  split at h <;> try contradiction
  rename_i good
  split at h <;> try contradiction
  rename_i t made
  split at h <;> try contradiction
  rename_i equal
  cases h
  have exactKey := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp equal).2
  dsimp only [edge] at made
  split at made <;> try contradiction
  cases made
  exact ⟨good,rfl,rfl,exactKey⟩

theorem missing (h : s ∈ find opt i ps es) :
    opt.script = none ∧ (sectionIdentifier s.secName ∧
    s.name.bytes = spelling s.secName s.stop ∨ s.name ∈ lacking opt.flavor) ∧ s.ids = [] ∧
    lookup i (key s.name.bytes) = none ∧
    (∀ p ∈ surviving i ps opt, LinkArrays.canonical p.name ≠ s.secName) ∧
    ⟨key s.name.bytes,true⟩ ∈ (select i).flatMap Object.refs ∧
    weakOnly i (key s.name.bytes) ∧
    ∀ e ∈ es, e.name.bytes ≠ s.name.bytes := by
  unfold find at h
  split at h
  · contradiction
  rename_i ordinary
  obtain ⟨possible,ok⟩ := List.mem_filter.mp h
  obtain ⟨n,used,c⟩ := List.mem_filterMap.mp possible
  have ids : s.ids = [] := (either_ids c).elim id fun c => (decoded c).2.2.1
  obtain ⟨name,equal⟩ : (sectionIdentifier s.secName ∧ s.name.bytes = spelling s.secName s.stop ∨ s.name ∈ lacking opt.flavor) ∧
      key s.name.bytes = n := by
    rcases either c with c | ⟨same,mem⟩
    · obtain ⟨id,spell,_,equal⟩ := decoded c
      exact ⟨.inl ⟨id,spell⟩,equal⟩
    · exact ⟨.inr mem,same⟩
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp used)
  obtain ⟨mem,weak⟩ := List.mem_filter.mp m
  simp only [eligible,Bool.and_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',
    List.any_eq_false,beq_iff_eq] at ok
  refine ⟨by simpa using ordinary,name,ids,ok.1.1.1,ok.1.1.2,?_,ok.2,ok.1.2⟩
  rw [equal,← weak]
  exact mem

theorem undefined (h : check (.audit b false) es = true) (m : s ∈ es) :
    ∃ f, readInfoAs 8 2 b = .ok f ∧
      ∀ a ∈ f.symbols, a.name = s.name.bytes → a.binding ≠ 0 →
        a.binding = 2 ∧ a.sect = 0 ∧ a.value = 0 ∧ a.size = 0 := by
  have nonempty := List.ne_nil_of_mem m
  simp only [check,List.isEmpty_iff,nonempty,Bool.or_eq_true,false_or] at h
  unfold directory at h
  split at h <;> try contradiction
  rename_i f found
  refine ⟨f,found,?_⟩
  intro a mem named global
  obtain ⟨idx,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  let a := f.symbols[idx]
  have row := Array.all_eq_true.mp h idx lt
  have hit : es.any (fun e => e.name.bytes == a.name) = true := List.any_eq_true.mpr
    ⟨s,m,beq_iff_eq.mpr named.symm⟩
  dsimp only [a] at hit
  simpa [hit,global,and_assoc] using row

end LinkReference.SectionBounds.Absent
