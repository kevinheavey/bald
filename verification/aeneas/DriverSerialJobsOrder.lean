import JobSchedule

/-! Retain each copy's payload through the dense schedule. The ordinal in
a scatter tag counts live copies, not section headers. In particular a
deleted section must not shift the payload of the next live copy. -/
open Aeneas Aeneas.Std Result bald_output_build
namespace DriverSerialJobs

abbrev Chunks := List (List (List Input))

structure Copy where
  file : Nat
  ordinal : Nat
  input : Input

def Copy.tag (c : Copy) : Tag := ((c.file,c.ordinal),c.input.target.val)

def enumerate : Nat → List (List Input) → List Copy
  | _, [] => []
  | i, xs :: rest =>
    (xs.filter (·.size.val ≠ 0)).zipIdx.map (fun x => ⟨i,x.2,x.1⟩) ++
      enumerate (i+1) rest

private theorem from_file (start : Nat) (xs : List (List Input)) (x : Copy)
    (mem : x ∈ enumerate start xs) : start ≤ x.file := by
  induction xs generalizing start with
  | nil => simp [enumerate] at mem
  | cons file rest ih =>
    rw [enumerate,List.mem_append] at mem
    rcases mem with here | later
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih _ later)

theorem occurs (start i : Nat) (xs : List (List Input)) (e : Input) :
    (∃ k, (⟨start+i,k,e⟩ : Copy) ∈ enumerate start xs) ↔
      ∃ row, xs[i]? = some row ∧ e ∈ row ∧ e.size.val ≠ 0 := by
  induction xs generalizing start i with
  | nil => simp [enumerate]
  | cons file rest ih =>
    cases i with
    | zero =>
      have no (k : Nat) : (⟨start,k,e⟩ : Copy) ∉ enumerate (start+1) rest :=
        fun mem => Nat.not_succ_le_self _ (from_file _ _ _ mem)
      simp only [enumerate,Nat.add_zero,List.mem_append,no,or_false,List.mem_map,
        Prod.exists,Copy.mk.injEq,List.mem_zipIdx_iff_getElem?,List.getElem?_cons_zero]
      simp [← List.mem_iff_getElem?]
    | succ i =>
      have no : start ≠ start + i.succ := by omega
      simp only [enumerate,List.mem_append,List.mem_map,Copy.mk.injEq,no,false_and,
        and_false,exists_false,false_or,List.getElem?_cons_succ]
      rw [show start + i.succ = start + 1 + i by omega,ih]

theorem tagged (i : Nat) (xs : List (List Input)) :
    (enumerate i xs).map Copy.tag = tags i (xs.map copies) := by
  induction xs generalizing i with
  | nil => rfl
  | cons file rest ih =>
    rw [enumerate,List.map_append,ih,List.map_cons,tags,copies,List.zipIdx_map,List.map_map,List.map_map]
    rfl

def grouped (order : List Nat) (xs : List Copy) : List Copy :=
  order.flatMap fun s => xs.filter (·.input.target.val = s)

theorem grouped_tags (order : List Nat) (xs : List Copy) :
    (grouped order xs).map Copy.tag = bald_output_build.serial order (xs.map Copy.tag) := by
  simp only [grouped,bald_output_build.serial,List.map_flatMap,List.filter_map]
  rfl

theorem grouped_perm (order : List Nat) (xs : List Copy) (once : order.Nodup)
    (covers : ∀ x ∈ xs, x.input.target.val ∈ order) : (grouped order xs).Perm xs := by
  induction order generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .refl _
    | cons x xs => exact False.elim (List.not_mem_nil (covers x (by simp)))
  | cons s order ih =>
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
    let rest := xs.filter fun x => !decide (x.input.target.val = s)
    have same : grouped order xs = grouped order rest := by
      simp only [grouped,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro t mem
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases eq : x.input.target.val = t
      · have ne : t ≠ s := by rintro rfl; exact fresh mem
        simp [eq,ne]
      · simp [eq]
    change (xs.filter (·.input.target.val = s) ++ grouped order xs).Perm xs
    rw [same]
    refine (List.Perm.append_left _ (ih rest once ?_)).trans (List.filter_append_perm _ xs)
    intro x hx
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hx
    exact (List.mem_cons.mp (covers x mem)).resolve_left (by simpa using ne)

/-- Read the actual output section ids from the returned spans. Re-sorting
by offset here would need an extra hypothesis about ties. -/
def orderOf (spans : alloc.vec.Vec Span) := spans.val.map (·.output_section.val)

def inputs (chunks : Chunks) := enumerate 0 chunks.flatten

def ordered (chunks : Chunks) (spans : alloc.vec.Vec Span) :=
  grouped (orderOf spans) (inputs chunks)

private theorem ids (g : Nat → Nat) (order : List Nat) (start : Nat) :
    (layout g order start).map Prod.fst = order := by
  induction order generalizing start with
  | nil => rfl
  | cons s order ih => rw [layout,List.map_cons,ih]

structure Scheduled (chunks : Chunks) (files : List Staged) (spans : alloc.vec.Vec Span)
    (total : Std.Usize) : Prop where
  complete : (ordered chunks spans).Perm (inputs chunks)
  count : (ordered chunks spans).length = total.val
  scatter : AllLand (orderOf spans) (tags 0 (chunks.flatten.map copies)) 0
    (chunks.flatten.map copies) files
  slots : (ordered chunks spans).map Copy.tag =
    bald_output_build.serial (orderOf spans) (tags 0 (chunks.flatten.map copies))

theorem scheduled {T : Type} (inst : core.ops.function.Fn T Std.U32 Std.U64)
    (offset : T) (place : Std.U32 → Std.U64) (gives : ∀ s, inst.call offset s = ok (place s))
    (n : Std.Usize) (small : n.val ≤ 2 ^ 32) (chunks : Chunks)
    (valid : ∀ c ∈ chunks, ∀ f ∈ c, Valid n.val f)
    (room : (chunks.flatten.map copies).flatten.length ≤ Std.U32.max) :
    ∃ files spans total, schedule inst offset n chunks = ok (files,spans,total) ∧
      Scheduled chunks files spans total := by
  obtain ⟨order,files,spans,total,run,_,perm,keys,num,land⟩ :=
    schedule_is_the_serial_order inst offset place gives n small chunks valid room
  have eq : orderOf spans = order.map (·.val) := by
    have h := congrArg (List.map Prod.fst) keys
    rw [List.map_map,ids] at h
    exact h
  rw [← eq] at perm land
  have all : (ordered chunks spans).Perm (inputs chunks) := by
    apply grouped_perm _ _ (perm.nodup_iff.mpr (List.nodup_range.sublist List.filter_sublist))
    intro x hx
    have hit := List.mem_map_of_mem (f := Copy.tag) hx
    unfold inputs at hit
    rw [tagged] at hit
    have pos : 0 < jobs (chunks.flatten.map copies).flatten x.input.target.val := by
      rw [← tags_count _ _ 0,List.countP_pos_iff]
      exact ⟨_,hit,by simp [Copy.tag]⟩
    obtain ⟨key,mem,at_⟩ := List.countP_pos_iff.mp pos
    obtain ⟨ks,hks,hkey⟩ := List.mem_flatten.mp mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hks
    obtain ⟨c,hc,hf⟩ := List.mem_flatten.mp hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hkey
    have bound := ((valid c hc f hf).2 e (List.mem_filter.mp he).1).1
    have eq : e.target.val = x.input.target.val := of_decide_eq_true at_
    rw [eq] at bound
    exact perm.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr bound,by simpa using pos⟩)
  refine ⟨files,spans,total,run,all,?_,land,?_⟩
  · rw [all.length_eq,num]
    unfold inputs
    generalize chunks.flatten = xs
    suffices ∀ i, (enumerate i xs).length = (xs.map copies).flatten.length from this 0
    intro i
    induction xs generalizing i with
    | nil => rfl
    | cons f rest ih =>
      rw [enumerate,List.length_append,List.length_map,List.length_zipIdx,ih,
        List.map_cons,List.flatten_cons,List.length_append,copies,List.length_map]
  · unfold ordered inputs
    rw [grouped_tags,tagged]

#print axioms occurs
#print axioms tagged
#print axioms grouped_perm
#print axioms scheduled
end DriverSerialJobs
