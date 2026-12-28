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
  obtain ⟨⟨⟨⟨flags,kind,note⟩,name⟩,left⟩,right,align⟩ := h
  exact ⟨⟨⟨⟨flags.symm,kind.symm,note.symm⟩,name.symm⟩,right⟩,left,align.symm⟩

private theorem same {p q : Part} (h : joins p q) : joins p = joins q := by
  simp only [joins,alike,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨flags,kind,note⟩,name⟩,left⟩,right,align⟩ := h
  funext x
  simp only [joins,alike,flags,kind,note,name,left,right,align]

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

private theorem group_alignment_bound {g : Group} {k : Nat} (pos : 1 ≤ k)
    (noAlign : g.exponent = 0) (fits : ∀ p ∈ g.parts, p.alignment ≤ k) :
    g.align ≤ k := by
  rw [Group.align,noAlign]
  refine Nat.max_le.mpr ⟨pos,?_⟩
  unfold Group.natural
  generalize g.parts = xs at fits ⊢
  induction xs with
  | nil => exact pos
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at fits
    rw [List.foldr_cons]
    exact Nat.max_le.mpr ⟨fits.1,ih fits.2⟩

private theorem ordinary_fit {ps : List Part} {g : Group} {k : Nat} (pos : 1 ≤ k)
    (m : g ∈ ordinary ps) (small : ∀ p ∈ ps, p.zeroFill = g.zero → p.alignment ≤ k) :
    g.requested = none ∧ g.align ≤ k := by
  obtain ⟨noRequest,noAlign⟩ := plain ((List.mergeSort_perm _ _).mem_iff.mp m)
  refine ⟨noRequest,?_⟩
  have fits : ∀ p ∈ g.parts, p.alignment ≤ k := fun p h =>
    small p ((ordinary_perm ps).mem_iff.mp (List.mem_flatMap.mpr ⟨g,m,h⟩))
      (g.attributes h).2.1.symm
  exact group_alignment_bound pos noAlign fits

-- Both ranks append a Boolean as the low bit. Dropping it preserves order.
private theorem high_le {a b : Nat} {x y : Bool} (h : 2*a + x.toNat ≤ 2*b + y.toNat) : a ≤ b := by
  have := Bool.toNat_le y
  omega

private theorem rank_le {g h : Group} (order : rank g ≤ rank h) :
    g.loadRank ≤ h.loadRank :=
  high_le order

/-- For default sections, equal load ranks force a join. A wide
NOBITS section may cross a page boundary without extending the file. -/
private theorem change_rank {g h : Group} (plain : g.requested = none) (order : rank g ≤ rank h)
    (fit : h.requested = none ∧ (h.zero = false → h.align ≤ fileAlignment))
    (split : ¬ (Before g h ∧ nearby g h)) : g.loadRank < h.loadRank := by
  rcases Nat.lt_or_eq_of_le (rank_le order) with less | eq
  · exact less
  have same : g.perm = h.perm ∧ g.separateZero = h.separateZero := by
    unfold Group.loadRank at eq
    have perm := Nat.le_antisymm (high_le (Nat.le_of_eq eq)) (high_le (Nat.le_of_eq eq.symm))
    rw [perm] at eq
    have bit := Nat.add_left_cancel eq
    refine ⟨perm,?_⟩
    cases z : h.separateZero <;> simpa [z] using bit
  have tail : g.zero → h.zero := by
    unfold rank at order
    rw [eq] at order
    intro zero
    rw [zero] at order
    exact Bool.toNat_eq_one.mp (Nat.le_antisymm (Bool.toNat_le _) (Nat.le_of_add_le_add_left order))
  apply False.elim
  refine split ⟨⟨same.1,tail,by simp [Group.delta,plain,fit.1]⟩,?_⟩
  have safe : (g.zero || !h.zero || h.perm != 4) = true := by
    by_cases hz : h.zero = true
    · by_cases ro : h.perm = 4
      · have gz : g.separateZero = true := same.2.trans (by simp [Group.separateZero,hz,ro])
        simp [((Bool.and_eq_true ..).mp gz).1]
      · simp [ro]
    · simp [hz]
  rw [nearby,safe,plain,fit.1]
  cases zero : h.zero with
  | false => simp [fit.2 zero]
  | true =>
    by_cases small : h.align ≤ page
    · simp [small]
    have wide : h.separateZero = true := by simp [Group.separateZero,zero,Nat.lt_of_not_ge small]
    simp [same.2,wide]

private theorem increasing {gs : List Group}
    (sorted : gs.Pairwise fun g h => rank g ≤ rank h)
    (fit : ∀ g ∈ gs, g.requested = none) :
    (runs gs).Pairwise (fun r t =>
      (t.first.zero = false → t.first.align ≤ fileAlignment) → r.first.loadRank < t.first.loadRank) := by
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
      · exact List.pairwise_cons.mpr ⟨fun t inRs small =>
          Nat.lt_of_le_of_lt (rank_le (before r.first m)) (less t inRs small),
          (List.pairwise_cons.mp tail).2⟩
      next h =>
        refine List.pairwise_cons.mpr ⟨?_,tail⟩
        intro t ht small
        rcases List.mem_cons.mp ht with rfl | later
        · exact change_rank (fit g List.mem_cons_self) (before _ m) ⟨fits _ m,small⟩ h
        exact Nat.lt_of_le_of_lt (rank_le (before r.first m)) (less t later small)

/-- A repeated rank requires an initialized input beyond the gap limit
at the start of the later load. NOBITS never consumes this allowance. -/
theorem load_boundary (ps : List Part) :
    (runs (ordinary ps)).Pairwise (fun r t =>
      (∀ p ∈ t.first.parts, p.zeroFill = false → p.alignment ≤ fileAlignment) →
        r.first.loadRank < t.first.loadRank) := by
  have sorted : (ordinary ps).Pairwise (fun g h => rank g ≤ rank h) := by
    have trans : ∀ a b c : Group, decide (rank a ≤ rank b) → decide (rank b ≤ rank c) →
        decide (rank a ≤ rank c) :=
      fun _ _ _ ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
    have total : ∀ a b : Group, (decide (rank a ≤ rank b) || decide (rank b ≤ rank a)) := by
      intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact Nat.le_total _ _
    simpa [ordinary] using List.pairwise_mergeSort (le := fun a b => decide (rank a ≤ rank b))
      trans total (gather (arrangedInputs ps))
  have ordinaryGroup := fun (g : Group) (m : g ∈ ordinary ps) =>
    plain ((List.mergeSort_perm _ _).mem_iff.mp m)
  apply List.Pairwise.imp_of_mem _ (increasing sorted fun g m => (ordinaryGroup g m).1)
  intro r t _ tm next small
  apply next
  intro file
  refine group_alignment_bound (by decide) (ordinaryGroup _ (first_mem tm)).2 ?_
  intro p mem
  exact small p mem ((t.first.attributes mem).2.1.symm.trans file)

/-- The planner never returns to a permission and alignment class.
Only file-backed contributions need the file alignment bound. -/
theorem load_order {ps : List Part}
    (small : ∀ p ∈ ps, p.zeroFill = false → p.alignment ≤ fileAlignment) :
    (runs (ordinary ps)).Pairwise (fun r t => r.first.loadRank < t.first.loadRank) := by
  apply List.Pairwise.imp_of_mem _ (load_boundary ps)
  intro r t _ tm next
  exact next fun p mem => small p ((ordinary_perm _).mem_iff.mp
    (List.mem_flatMap.mpr ⟨_,first_mem tm,mem⟩))

def readOnlyZero (ps : List Part) := ps.any fun p => p.zeroFill && partPermissions p == 4

/-- Only a read-only reservation can add a second ordinary load for the
same permission class. Give its file-backed predecessor a separate rank. -/
def loadClass (ps : List Part) (g : Group) :=
  if readOnlyZero ps ∧ g.perm = 4 ∧ g.zero = false then 3 else g.perm

theorem ascending {ps : List Part} (small : ∀ p ∈ ps, p.alignment ≤ page) :
    (runs (ordinary ps)).Pairwise (fun r t => loadClass ps r.first < loadClass ps t.first) := by
  apply List.Pairwise.imp_of_mem _ (load_order (ps := ps) (fun p m _ => Nat.le_trans (small p m) (by decide)))
  intro r t _ tm ordered
  have fit := (ordinary_fit (k := page) (by decide) (first_mem tm) fun p m _ => small p m).2
  have lower : 4 ≤ r.first.perm := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  unfold Group.loadRank at ordered
  unfold loadClass
  cases a : t.first.separateZero
  · rw [a] at ordered
    have less : r.first.perm < t.first.perm := by simp only [Bool.toNat_false] at ordered; omega
    have high := Nat.lt_of_le_of_lt lower less
    have no : ¬(readOnlyZero ps ∧ t.first.perm = 4 ∧ t.first.zero = false) :=
      fun h => Nat.ne_of_lt high h.2.1.symm
    rw [ite_eq_right no]
    split
    · exact Nat.lt_trans (by decide : 3 < 4) high
    · exact less
  have tzero : t.first.zero ∧ t.first.perm = 4 := by
    simpa [Group.separateZero,Nat.not_lt_of_le fit] using a
  have member : t.first.first ∈ ps :=
    (ordinary_perm _).mem_iff.mp (List.mem_flatMap.mpr ⟨t.first,first_mem tm,List.mem_cons_self⟩)
  have extra : readOnlyZero ps :=
    List.any_eq_true.mpr ⟨_,member,Bool.and_eq_true _ _ |>.mpr ⟨tzero.1,beq_iff_eq.mpr tzero.2⟩⟩
  have base : r.first.perm = 4 ∧ r.first.separateZero = false := by
    rw [a,tzero.2] at ordered
    simp only [Bool.toNat_true] at ordered
    rw [← Bool.toNat_eq_zero]
    omega
  have file : r.first.zero = false := by
    simpa [Group.separateZero,base.1] using base.2
  simp [extra,base.1,file,tzero.1,tzero.2]

private theorem count {rs : List Run} (key : Run → Nat) (lo hi : Nat) (bound : lo ≤ hi)
    (order : rs.Pairwise (fun r t => key r < key t))
    (within : ∀ r ∈ rs, lo ≤ key r ∧ key r < hi) :
    rs.length + lo ≤ hi := by
  induction rs generalizing lo with
  | nil => simpa using bound
  | cons r rs ih =>
    obtain ⟨next,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨⟨start,last⟩,later⟩ := List.forall_mem_cons.mp within
    have tail := ih (key r+1) last rest fun t m => ⟨next t m,(later t m).2⟩
    rw [List.length_cons,Nat.succ_add]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left start _)) tail

/-- A bound on the planner itself, before checking the program table limit. -/
theorem runs_bound {ps : List Part} (small : ∀ p ∈ ps, p.alignment ≤ page)
    (perm : ∀ p ∈ ps, partPermissions p = 4 ∨ partPermissions p = 5 ∨ partPermissions p = 6) :
    (runs (ordinary ps)).length ≤ 3 + (readOnlyZero ps).toNat := by
  have bound : (runs (ordinary ps)).length + (4 - (readOnlyZero ps).toNat) ≤ 7 := by
    apply count (fun r => loadClass ps r.first) _ 7 (Nat.le_trans (Nat.sub_le ..) (by decide)) (ascending small)
    intro r m
    have p : r.first.first ∈ ps :=
      (ordinary_perm _).mem_iff.mp (List.mem_flatMap.mpr ⟨r.first,first_mem m,List.mem_cons_self⟩)
    have flags := perm _ p
    change r.first.perm = 4 ∨ r.first.perm = 5 ∨ r.first.perm = 6 at flags
    dsimp only [loadClass]
    split
    · rename_i h
      rw [h.1]
      decide
    · refine ⟨Nat.le_trans (Nat.sub_le ..) ?_,?_⟩ <;>
        rcases flags with h | h | h <;> rw [h] <;> decide
  omega

private theorem header_count {j : Job} {b : ByteArray} (image : Executable j b)
    (plain : j.options.script = none) :
    Relr.Elf.number b 56 2 = (runs (ordinary j.parts)).length + j.extraHeaders + noteCount j + 2 := by
  have ph : Relr.Elf.number b 56 2 = (programs j).length :=
    headRead (c := ⟨56,2,(programs j).length⟩) image (by simp [elfHeader])
  rw [ph,program_count]
  simp only [phCount,batches,design,proposed,plain]

/-- An ordinary image with no alignment larger than a page uses at most
three payload loads plus one for read-only zero storage, if present.
The ELF header mapping and GNU stack add two more
program headers. The note segments account for the remaining headers. -/
theorem program_bound {j : Job} {b : ByteArray} (ok : Supported j) (image : Executable j b)
    (plain : j.options.script = none) (small : ∀ p ∈ j.parts, p.alignment ≤ page) :
    Relr.Elf.number b 56 2 ≤ 5 + (readOnlyZero j.parts).toNat + j.extraHeaders + noteCount j := by
  have bound := runs_bound small fun p m => (ok.2.2.2.1 p m).1
  rw [header_count image plain]
  omega

def wideFile (p : Part) := !p.zeroFill && decide (fileAlignment < p.alignment)

private def withinFileLimit (r : Run) := !(r.first.parts.any wideFile)

/-- Each excluded load has a separate witness among the original
contributions. Count occurrences, even if the inputs have equal names. -/
private theorem wide_load_count (rs : List Run) :
    rs.length ≤ (rs.filter withinFileLimit).length +
      (((rs.flatMap Run.groups).flatMap Group.parts).filter wideFile).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons,List.flatMap_cons,Run.groups,List.flatMap_append,List.filter_append,
      List.length_append,List.filter_cons]
    cases h : r.first.parts.any wideFile
    · simp only [withinFileLimit,h,Bool.not_false,↓reduceIte,List.length_cons]
      omega
    · obtain ⟨p,m,w⟩ := List.any_eq_true.mp h
      have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,w⟩)
      simp only [withinFileLimit,h,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      omega

/-- Count the headers of a default executable with no alignment
hypotheses. Each initialized input above the 64 KiB cap can require
at most one extra LOAD. The bound covers every NOBITS alignment. -/
theorem wide_program_bound {j : Job} {b : ByteArray} (ok : Supported j) (image : Executable j b)
    (plain : j.options.script = none) :
    Relr.Elf.number b 56 2 ≤ 8 + j.extraHeaders + noteCount j + (j.parts.filter wideFile).length := by
  have bound : ((runs (ordinary j.parts)).filter withinFileLimit).length + 8 ≤ 14 := by
    apply count (fun r => r.first.loadRank) 8 14 (by decide)
    · apply List.Pairwise.imp_of_mem _ ((load_boundary j.parts).filter withinFileLimit)
      intro r t _ tm next
      have small := (List.mem_filter.mp tm).2
      simp [withinFileLimit,wideFile] at small
      exact next fun p m file => by simpa [file] using small p m
    intro r m
    have p : r.first.first ∈ j.parts :=
      (ordinary_perm _).mem_iff.mp
        (List.mem_flatMap.mpr ⟨r.first,first_mem (List.mem_filter.mp m).1,List.mem_cons_self⟩)
    have flags := (ok.2.2.2.1 _ p).1
    change 8 ≤ r.first.loadRank ∧ r.first.loadRank < 14
    unfold Group.loadRank Group.perm
    have lo : 4 ≤ partPermissions r.first.first := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hi : partPermissions r.first.first ≤ 6 := by
      rcases flags with h | h | h <;> rw [h] <;> decide
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left 2 lo) (Nat.le_add_right ..),
      Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left 2 hi) (Bool.toNat_le _))⟩
  have total := wide_load_count (runs (ordinary j.parts))
  rw [grouped,((ordinary_perm j.parts).filter wideFile).length_eq] at total
  rw [header_count image plain]
  omega

/-- Allow any NOBITS alignment. At most one additional zero-only
load per permission class can separate wide reservations from data. -/
theorem zero_program_bound {j : Job} {b : ByteArray} (ok : Supported j) (image : Executable j b)
    (plain : j.options.script = none)
    (small : ∀ p ∈ j.parts, p.zeroFill = false → p.alignment ≤ fileAlignment) :
    Relr.Elf.number b 56 2 ≤ 8 + j.extraHeaders + noteCount j := by
  have none : j.parts.filter wideFile = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p m
    cases hz : p.zeroFill <;> simp [wideFile,hz,small p m]
  simpa [none] using wide_program_bound ok image plain

end LinkReference.Packing
