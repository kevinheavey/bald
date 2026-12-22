import LinkReferenceCommon

/-! Bound the file space within each default LOAD, even when a single
input requests alignment far above the limit for coalescing. -/
namespace LinkReference.Packing
open LinkObjects

/-- Charge at most one alignment gap per initialized contribution. -/
def fileBudget (p : Part) := if p.zeroFill then 0 else p.size + (fileAlignment - 1)

private theorem default_group {ps : List Part} {g : Group} (m : g ∈ gather ps) :
    g.requested = none ∧ g.padding = [] ∧ g.exponent = 0 ∧
    ∀ p ∈ g.rest, p.zeroFill = false → p.alignment ≤ fileAlignment := by
  match ps with
  | [] => simp [gather] at m
  | p :: ps =>
    rw [gather] at m
    rcases List.mem_cons.mp m with rfl | tail
    · refine ⟨rfl,rfl,rfl,?_⟩
      intro q mem file
      have h := (List.mem_filter.mp mem).2
      simp only [joins,packable,file,Bool.and_eq_true,Bool.false_or,decide_eq_true_eq] at h
      exact h.2.1.2
    exact default_group tail
termination_by ps.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- A section whose alignment exceeds the limit can start a fresh
mapping, never a file-backed gap in the middle of an existing one. -/
private theorem followers {gs : List Group} (plain : ∀ g ∈ gs, g.requested = none) :
    ∀ r ∈ runs gs, ∀ g ∈ r.rest, g.zero = false → g.align ≤ fileAlignment := by
  induction gs with
  | nil => simp [runs]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp plain
    have tail := ih rest
    change ∀ r ∈ prepend x (runs xs), _
    cases h : runs xs with
    | nil => simp [prepend]
    | cons r rs =>
      have mem : r.first ∈ xs := by
        rw [← grouped xs,h]
        exact List.mem_flatMap.mpr ⟨r,List.mem_cons_self,List.mem_cons_self⟩
      rw [h] at tail
      rw [prepend]
      split
      · rename_i join
        intro t mt g mg file
        rcases List.mem_cons.mp mt with rfl | later
        · rcases List.mem_cons.mp mg with rfl | after
          · simpa [nearby,first,rest _ mem,file] using join.2
          exact tail _ List.mem_cons_self _ after file
        exact tail _ (List.mem_cons_of_mem _ later) _ mg file
      · simpa using tail

private theorem natural_divides {ps : List Part}
    (powers : ∀ p ∈ ps, max 1 p.alignment ∣ maxAlignment) :
    max 1 (ps.foldr (fun p a => max p.alignment a) 1) ∣ maxAlignment := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp powers
    rw [List.foldr_cons,← Nat.max_assoc]
    rw [show max (max 1 p.alignment) _ = max (max 1 p.alignment)
      (max 1 (ps.foldr (fun q a => max q.alignment a) 1)) from by omega]
    rw [Nat.max_def]
    split
    · exact ih rest
    exact first

private theorem fixed {a n : Nat} (pos : 0 < a) (div : a ∣ n) : roundTo a n = n := by
  obtain ⟨k,rfl⟩ := div
  rw [roundTo,show a*k+a-1 = a-1+a*k by omega,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt (by omega : a-1 < a),Nat.zero_add]

private theorem within_group (n : Nat) (ps : List Part)
    (fits : ∀ p ∈ ps, p.zeroFill = false ∧ p.alignment ≤ fileAlignment) :
    finish n ps [] ≤ n + (ps.map fileBudget).sum := by
  induction ps generalizing n with
  | nil => simp [finish]
  | cons p ps ih =>
    obtain ⟨⟨file,small⟩,tail⟩ := List.forall_mem_cons.mp fits
    simp only [finish,List.headD_nil,List.tail_nil,Nat.add_zero,List.map_cons,List.sum_cons,
      fileBudget,file,Bool.false_eq_true,↓reduceIte]
    have step := (slot_start p n).2.2
    have last := ih (start p n+p.size) tail
    have : 1 ≤ fileAlignment := by decide
    omega

private theorem section_bound {ps : List Part} {g : Group} (mem : g ∈ gather ps)
    (powers : ∀ p ∈ g.parts, max 1 p.alignment ∣ maxAlignment)
    (file : g.zero = false) (n : Nat) :
    (locate n g).stop ≤ (locate n g).addr + g.first.size + (g.rest.map fileBudget).sum := by
  obtain ⟨_,padding,exp,rest⟩ := default_group mem
  have div : g.align ∣ maxAlignment := by
    rw [Group.align,exp,Nat.pow_zero]
    exact natural_divides powers
  have d := alignment_divides (powers _ List.mem_cons_self) div (g.alignment List.mem_cons_self)
  have hit : start g.first (locate n g).addr = (locate n g).addr :=
    fixed (by omega) (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero (locate_spec n g).2))
  change finish (locate n g).addr g.parts g.padding ≤ _
  rw [padding,Group.parts,finish]
  simp only [List.headD_nil,List.tail_nil,Nat.add_zero,hit]
  apply within_group
  intro p m
  have backing := (g.attributes (List.mem_cons_of_mem _ m)).2.1.symm.trans file
  exact ⟨backing,rest _ m backing⟩

private theorem remaining {ps : List Part} {gs : List Group}
    (subset : ∀ g ∈ gs, g ∈ gather ps)
    (powers : ∀ p ∈ ps, max 1 p.alignment ∣ maxAlignment)
    (fits : ∀ g ∈ gs, g.zero = false → g.align ≤ fileAlignment) (n : Nat) :
    limit true n (arrange n gs) ≤ n + ((gs.flatMap Group.parts).map fileBudget).sum := by
  induction gs generalizing n with
  | nil => simp [arrange,limit]
  | cons g gs ih =>
    obtain ⟨m,rest⟩ := List.forall_mem_cons.mp subset
    obtain ⟨cap,tail⟩ := List.forall_mem_cons.mp fits
    rw [arrange,limit]
    cases file : g.zero with
    | true => simp [locate,file]
    | false =>
      have last := ih rest tail (locate n g).stop
      have stop := section_bound m (fun p h =>
        powers p ((gathered ps).mem_iff.mp (List.mem_flatMap.mpr ⟨g,m,h⟩))) file n
      have gap : (locate n g).addr < n + g.align := by
        simpa [locate,(default_group m).1] using (rounded g.positive n).2.2
      have := cap file
      have cost : fileBudget g.first = g.first.size + (fileAlignment-1) := by
        unfold Group.zero at file; simp [fileBudget,file]
      simp only [show (locate n g).group = g from rfl,file,Bool.and_false,
        Bool.false_eq_true,↓reduceIte,List.flatMap_cons,List.map_append,List.sum_append,
        Group.parts,List.map_cons,List.sum_cons,cost]
      omega

private def Budgeted (r : Region) :=
  r.run.first.requested = none ∧ r.run.first.align ∣ maxAlignment ∧
  r.fileStop + (if r.run.first.zero then 0 else fileAlignment-1) ≤
    r.file + ((r.run.groups.flatMap Group.parts).map fileBudget).sum

/-- The first initialized contribution in a run has no internal
alignment gap. Keep its allowance for rounding the load's end. -/
private theorem budgeted {j : Job} (ok : Supported j) (plain : j.options.script = none)
    {r : Region} (m : r ∈ regions j) : Budgeted r := by
  have run := List.mem_map_of_mem (f := Region.run) m
  simp only [regions,inventory,batches,design,proposed,plain] at run
  let ps := arrangedInputs j.parts
  have subset (g : Group) (mg : g ∈ r.run.groups) : g ∈ gather ps := by
    apply (List.mergeSort_perm _ (fun a b => decide (rank a ≤ rank b))).mem_iff.mp
    change g ∈ ordinary j.parts
    rw [← grouped (ordinary j.parts)]
    exact List.mem_flatMap.mpr ⟨_,run,mg⟩
  have powers (p : Part) (mp : p ∈ ps) := (ok.2.2.2.1 _ ((arranged_perm _).mem_iff.mp mp)).2
  have fit := followers (gs := ordinary j.parts)
    (fun _ h => (default_group ((List.mergeSort_perm _ _).mem_iff.mp h)).1) _ run
  have m₀ := subset _ List.mem_cons_self
  have firstDiv (p) (h : p ∈ r.run.first.parts) :=
    powers p ((gathered ps).mem_iff.mp (List.mem_flatMap.mpr ⟨_,m₀,h⟩))
  refine ⟨(default_group m₀).1,?_,?_⟩
  · rw [Group.align,(default_group m₀).2.2.1,Nat.pow_zero]
    exact natural_divides firstDiv
  have stop := section_bound m₀ firstDiv
  have last := remaining (fun g mg => subset g (List.mem_cons_of_mem _ mg)) powers fit
    (locate r.cursor r.run.first).stop
  rw [Region.fileStop,Nat.add_assoc,Nat.add_le_add_iff_left,Region.backed,Region.sections,Run.groups,arrange,limit]
  cases file : r.run.first.zero with
  | true => simp [locate,file]
  | false =>
    have first := stop file r.cursor
    have cost : fileBudget r.run.first.first = r.run.first.first.size + (fileAlignment-1) := by
      unfold Group.zero at file; simp [fileBudget,file]
    simp only [Region.addr,show (locate r.cursor r.run.first).group = r.run.first from rfl,
      file,Bool.and_false,Bool.false_eq_true,↓reduceIte,List.flatMap_cons,
      List.map_append,List.sum_append,Group.parts,List.map_cons,List.sum_cons,cost]
    omega

/-- Every default load stores at most the initialized input bytes
plus 65,535 bytes per such input. No assumption on input alignments
beyond ELF power-of-two alignment is needed. -/
theorem file_bound {j : Job} (ok : Supported j) (plain : j.options.script = none)
    {r : Region} (m : r ∈ regions j) :
    r.fileStop ≤ r.file + ((r.run.groups.flatMap Group.parts).map fileBudget).sum := by
  exact Nat.le_trans (Nat.le_add_right ..) (budgeted ok plain m).2.2

private theorem aligned_start {r : Region} (shape : Budgeted r)
    (ram : r.cursor % page = 0) (disk : r.disk % page = 0) : r.file = r.disk := by
  have pageDiv : page ∣ maxAlignment := by decide
  have base : r.addr % page = 0 := by
    rcases Nat.le_total r.run.first.align page with small | large
    · have div := alignment_divides shape.2.1 pageDiv small
      have round := fixed r.run.first.positive (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero ram))
      simpa [Region.addr,locate,shape.1,round] using ram
    have div := alignment_divides pageDiv shape.2.1 large
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero (locate_spec ..).2))
  simp [Region.file,disk,base]

private theorem rounded_end {r : Region} (shape : Budgeted r)
    (ram : r.cursor % page = 0) (disk : r.disk % page = 0) :
    up r.fileStop ≤ r.disk + ((r.run.groups.flatMap Group.parts).map fileBudget).sum := by
  have start := aligned_start shape ram disk
  cases zero : r.run.first.zero with
  | true =>
    have empty : r.fileStop = r.disk := by
      simp [Region.fileStop,Region.backed,Region.sections,Run.groups,arrange,limit,locate,zero,start]
    rw [empty]
    have := up_spec r.disk
    unfold page at disk this
    omega
  | false =>
    have limit := shape.2.2
    simp only [zero,Bool.false_eq_true,↓reduceIte,start] at limit
    have gap := (up_spec r.fileStop).2.1
    have : page ≤ fileAlignment := by decide
    omega

private theorem total_bound (n f : Nat) (as : List Run)
    (ram : n % page = 0) (disk : f % page = 0)
    (shape : ∀ r ∈ allocate n f as, Budgeted r) :
    extent true n f as ≤ f + (((as.flatMap Run.groups).flatMap Group.parts).map fileBudget).sum := by
  induction as generalizing n f with
  | nil => simp [extent]
  | cons a as ih =>
    let r : Region := ⟨a,n,f⟩
    rw [allocate] at shape
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp shape
    have next : r.resume as = (up r.stop,up r.fileStop) := by
      cases as with
      | nil => rfl
      | cons a as =>
        rw [allocate] at tail
        have req : a.first.requested = none := (tail _ List.mem_cons_self).1
        simp [Region.resume,req]
    change ∀ x ∈ allocate (r.resume as).1 (r.resume as).2 as, Budgeted x at tail
    rw [next] at tail
    have rest := ih (up r.stop) (up r.fileStop) (up_spec _).2.2 (up_spec _).2.2 tail
    have first : up r.fileStop ≤ f + ((a.groups.flatMap Group.parts).map fileBudget).sum :=
      rounded_end head ram disk
    rw [extent]
    change extent true (r.resume as).1 (r.resume as).2 as ≤ _
    rw [next,List.flatMap_cons,List.flatMap_append,List.map_append,List.sum_append,← Nat.add_assoc]
    exact Nat.le_trans rest (Nat.add_le_add_right first _)

/-- A bound on the whole payload area, including all inter-load
alignment and trailing page rounding. Zero-fill costs no file space. -/
theorem file_end_bound {j : Job} (ok : Supported j) (plain : j.options.script = none) :
    fileEnd j ≤ beginAt j + (j.parts.map fileBudget).sum := by
  have disk : beginAt j % page = 0 := (up_spec _).2.2
  have ram : (headerBase j + beginAt j) % page = 0 := by
    simp [Nat.add_mod,headerBase_aligned,disk]
  have cap := total_bound _ _ (batches j) ram disk (fun _ m => budgeted ok plain m)
  unfold batches at cap
  rw [grouped,((design j).perm.map fileBudget).sum_nat] at cap
  exact cap

end LinkReference.Packing
