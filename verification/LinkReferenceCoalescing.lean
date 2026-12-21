import LinkReferenceInput

/-! A packable class has exactly one section in input order. Default
links with ordinary alignments need at most one load per permission class.
Scripted links also combine all compatible neighbors. -/
namespace LinkReference.Packing
open LinkObjects

theorem join_order {p q : Part} (same : joins p q) : isOrderedPart p = isOrderedPart q := by
  simp only [joins,alike,Bool.and_eq_true,beq_iff_eq] at same
  have mask (k : Nat) (hk : outputMask &&& k = k) : p.flags &&& k = q.flags &&& k := by
    simpa only [Nat.and_assoc,hk] using congrArg (· &&& k) same.1.1.1.1
  simp only [isOrderedPart,mask 0x80 (by decide)]

private theorem symmetric {p q : Part} (h : joins p q) : joins q p := by
  simp only [joins,alike,Bool.and_eq_true,beq_iff_eq] at *
  obtain ⟨⟨⟨⟨flags,kind,note⟩,name⟩,left⟩,right⟩ := h
  exact ⟨⟨⟨⟨flags.symm,kind.symm,note.symm⟩,name.symm⟩,right⟩,left⟩

private theorem same {p q : Part} (h : joins p q) : joins p = joins q := by
  simp only [joins,alike,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨flags,kind,note⟩,name⟩,left⟩,right⟩ := h
  funext x
  simp only [joins,alike,flags,kind,note,name,left,right]

private theorem skip {p q : Part} (h : joins p q = false) (ps : List Part) :
    (ps.filter fun x => !joins q x).filter (joins p) = ps.filter (joins p) := by
  rw [List.filter_filter]
  congr 1
  funext x
  cases m : joins p x with
  | false => simp
  | true =>
    have no : joins q x = false := by
      cases e : joins q x with
      | false => rfl
      | true =>
        rw [same m,symmetric e] at h
        contradiction
    simp [no]

private theorem gathered_class (p : Part) (ps : List Part) :
    let xs := ps.filter (joins p)
    ((gather ps).filter fun g => joins p g.first).map Group.parts =
      if xs.isEmpty then [] else [xs] := by
  match ps with
  | [] => simp [gather]
  | q :: qs =>
    have ih := gathered_class p (qs.filter fun x => !joins q x)
    cases h : joins p q with
    | false =>
      simp only [skip h] at ih
      simpa [gather,h] using ih
    | true =>
      have empty : (qs.filter fun x => !joins q x).filter (joins p) = [] := by
        rw [same h,List.filter_filter]
        simp
      simp only [empty,List.isEmpty_nil,↓reduceIte] at ih
      simp only [gather,List.filter_cons,h,↓reduceIte,List.map_cons,ih]
      simp [Group.parts,← same h]
termination_by ps.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- All packable occurrences with matching name, permissions and storage
class occur in one section, in stable priority order. -/
theorem coalesced {p : Part} {ps : List Part} (m : p ∈ ps) (ok : packable p) :
    ((ordinary ps).filter fun g => joins p g.first).map Group.parts = [(arrangedInputs ps).filter (joins p)] := by
  have member : p ∈ (arrangedInputs ps).filter (joins p) :=
    List.mem_filter.mpr ⟨(arranged_perm ps).mem_iff.mpr m,by simp [joins,alike,ok]⟩
  have h := gathered_class p (arrangedInputs ps)
  have nonempty : ((arrangedInputs ps).filter (joins p)).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    rw [he] at member
    contradiction
  simp only [nonempty,Bool.false_eq_true,↓reduceIte] at h
  apply List.Perm.eq_singleton
  rw [← h]
  exact ((List.mergeSort_perm _ _).filter _).map Group.parts

def Run.last (r : Run) : Group := r.groups.getLast (by simp [Run.groups])

/-- A change of load needs an incompatible neighbor, a wide alignment
or a script-selected gap that skips an entire page. -/
def Maximal : List Run → Prop
  | [] | [_] => True
  | r :: s :: rs => ¬ (Before r.last s.first ∧ nearby r.last s.first) ∧ Maximal (s :: rs)

/-- Applies to both default and scripted layouts, regardless of order. -/
theorem maximal (gs : List Group) : Maximal (runs gs) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    change Maximal (prepend g (runs gs))
    cases e : runs gs with
    | nil => trivial
    | cons r rs =>
      rw [e] at ih
      rw [prepend]
      split
      · cases rs with
        | nil => trivial
        | cons s ss =>
          simpa only [Maximal,Run.last,Run.groups,List.getLast_cons_cons] using ih
      next h => exact ⟨h,ih⟩

private theorem first_mem {gs : List Group} {r : Run} (m : r ∈ runs gs) :
    r.first ∈ gs := by
  rw [← grouped gs]
  exact List.mem_flatMap.mpr ⟨r,m,List.mem_cons_self⟩

private theorem plain {ps : List Part} {g : Group} (m : g ∈ gather ps) :
    g.requested = none ∧ g.exponent = 0 := by
  match ps with
  | [] => simp [gather] at m
  | p :: ps =>
    rw [gather] at m
    rcases List.mem_cons.mp m with rfl | tail
    · exact ⟨rfl,rfl⟩
    exact plain tail
termination_by ps.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem ordinary_fit {ps : List Part} (small : ∀ p ∈ ps, p.alignment ≤ page)
    (g : Group) (m : g ∈ ordinary ps) : g.requested = none ∧ g.align ≤ page := by
  obtain ⟨noRequest,noAlign⟩ := plain ((List.mergeSort_perm _ _).mem_iff.mp m)
  refine ⟨noRequest,?_⟩
  have fits : ∀ p ∈ g.parts, p.alignment ≤ page := fun p h =>
    small p ((ordinary_perm ps).mem_iff.mp (List.mem_flatMap.mpr ⟨g,m,h⟩))
  rw [Group.align,noAlign]
  suffices g.natural ≤ page by
    have : 1 ≤ page := by decide
    omega
  unfold Group.natural
  generalize g.parts = xs at fits ⊢
  induction xs with
  | nil => decide
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at fits
    rw [List.foldr_cons]
    have := ih fits.2
    omega

private theorem change_perm {g h : Group} (plain : g.requested = none) (order : rank g ≤ rank h)
    (fit : h.requested = none ∧ h.align ≤ page) (split : ¬ (Before g h ∧ nearby g h)) :
    g.perm < h.perm := by
  have ne : ¬ Before g h := fun b => split ⟨b,by simp [nearby,fit.1,fit.2]⟩
  simp only [Before,Group.delta,fit.1,plain,and_true] at ne
  unfold rank at order
  cases a : g.zero <;> cases b : h.zero <;> simp [a,b] at ne order <;> omega

private theorem increasing {gs : List Group}
    (sorted : gs.Pairwise fun g h => rank g ≤ rank h)
    (fit : ∀ g ∈ gs, g.requested = none ∧ g.align ≤ page) :
    (runs gs).Pairwise (fun r t => r.first.perm < t.first.perm) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨before,ordered⟩ := List.pairwise_cons.mp sorted
    have fits := (List.forall_mem_cons.mp fit).2
    have tail := ih ordered fits
    change (prepend g (runs gs)).Pairwise _
    cases e : runs gs with
    | nil => exact List.pairwise_singleton ..
    | cons r rs =>
      have m := first_mem (r := r) (gs := gs) (by rw [e]; exact List.mem_cons_self)
      rw [e] at tail
      have less := (List.pairwise_cons.mp tail).1
      rw [prepend]
      split
      next h =>
        exact List.pairwise_cons.mpr ⟨fun t inRs => h.1.1 ▸ less t inRs,
          (List.pairwise_cons.mp tail).2⟩
      next h =>
        have lt := change_perm (fit g List.mem_cons_self).1 (before r.first m) (fits _ m) h
        refine List.pairwise_cons.mpr ⟨?_,tail⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | later
        · exact lt
        exact Nat.lt_trans lt (less t later)

/-- With at most page alignment the ordinary planner never returns
to a permission class, even across the initialized/NOBITS boundary. -/
theorem ascending {ps : List Part} (small : ∀ p ∈ ps, p.alignment ≤ page) :
    (runs (ordinary ps)).Pairwise (fun r t => r.first.perm < t.first.perm) := by
  apply increasing _ (ordinary_fit small)
  have trans : ∀ a b c : Group, decide (rank a ≤ rank b) → decide (rank b ≤ rank c) →
      decide (rank a ≤ rank c) := by simp; omega
  have total : ∀ a b : Group, (decide (rank a ≤ rank b) || decide (rank b ≤ rank a)) :=
    by simp; omega
  simpa [ordinary] using List.pairwise_mergeSort (le := fun a b => decide (rank a ≤ rank b))
    trans total (gather (arrangedInputs ps))

private theorem count {rs : List Run} (lo : Nat) (bound : lo ≤ 7)
    (order : rs.Pairwise (fun r t => r.first.perm < t.first.perm))
    (within : ∀ r ∈ rs, lo ≤ r.first.perm ∧ r.first.perm ≤ 6) :
    rs.length + lo ≤ 7 := by
  induction rs generalizing lo with
  | nil => simpa using bound
  | cons r rs ih =>
    obtain ⟨next,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨⟨start,last⟩,later⟩ := List.forall_mem_cons.mp within
    have tail := ih (r.first.perm+1) (by omega) rest fun t m => ⟨next t m,(later t m).2⟩
    rw [List.length_cons]
    omega

/-- A bound on the planner itself, before checking the program table limit. -/
theorem runs_bound {ps : List Part} (small : ∀ p ∈ ps, p.alignment ≤ page)
    (perm : ∀ p ∈ ps, partPermissions p = 4 ∨ partPermissions p = 5 ∨ partPermissions p = 6) :
    (runs (ordinary ps)).length ≤ 3 := by
  have bound : (runs (ordinary ps)).length + 4 ≤ 7 := by
    apply count _ (by decide) (ascending small)
    intro r m
    have p : r.first.first ∈ ps :=
      (ordinary_perm _).mem_iff.mp (List.mem_flatMap.mpr ⟨r.first,first_mem m,List.mem_cons_self⟩)
    have flags := perm _ p
    unfold Group.perm
    omega
  omega

/-- An ordinary image with no alignment larger than a page uses at most
three payload loads. The ELF header mapping and GNU stack add two more
program headers. The note segments account for the remaining headers. -/
theorem program_bound {j : Job} {b : ByteArray} (ok : Supported j) (image : Executable j b)
    (plain : j.options.script = none) (small : ∀ p ∈ j.parts, p.alignment ≤ page) :
    Relr.Elf.number b 56 2 ≤ 5 + j.propertyCount + noteCount j := by
  have bound := runs_bound small fun p m => (ok.2.2.2.1 p m).1
  have ph : Relr.Elf.number b 56 2 = (programs j).length :=
    headRead (c := ⟨56,2,(programs j).length⟩) image (by simp [elfHeader])
  rw [ph,program_count]
  simp only [phCount,batches,design,proposed,plain]
  omega

end LinkReference.Packing
