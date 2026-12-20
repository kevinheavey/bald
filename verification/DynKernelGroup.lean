import DynKernel

/-! A single virtual address space for all PT_LOAD segments of a group.
The guard compares actual page events against other segments, including
segments in other files. No ordering of the file list is required. -/
namespace Relr.Dynamic.Kernel

open Store Mapping Relr.Dynamic.Mixed Relr.Dynamic.Runtime

structure Region where
  o : Image
  seg : Segment

def plan (os : List Image) :=
  os.flatMap fun o => (loads o.dir.ss).map (fun s => Region.mk o s)

def Region.quiet (s t : Region) :=
  (events t.o.src.bias t.seg).all fun ev =>
    let (a,n) := boundsOf (envAt t.o.src.bias t.seg) ev
    let p := s.o.src.bias+s.seg.vaddr
    decide (a+n ≤ p ∨ p+s.seg.memsz ≤ a)

def Region.apart (s t : Region) := s.quiet t = true ∧ t.quiet s = true

instance (s t : Region) : Decidable (s.apart t) := by unfold Region.apart; infer_instance

def Region.bounded (r : Region) :=
  let s := r.seg
  let hint := r.o.src.bias + s.vaddr
  offset s.vaddr == offset s.offset &&
    decide (s.offset+s.filesz ≤ r.o.src.bytes.size) &&
    @decide (room (envAt r.o.src.bias s) s hint 0) (by unfold room; infer_instance)

def accept (os : List Image) :=
  (os.all fun o => offset o.src.bias == 0 && o.dir.ss.all fun s =>
      s.kind != 1 || (offset s.vaddr ≤ s.offset && o.src.bias+s.vaddr+s.memsz < 2^64)) &&
    (decide ((plan os).Pairwise Region.apart) && (plan os).all Region.bounded)

theorem checked_bounds {os : List Image} (h : accept os) (r : Region) (hr : r ∈ plan os) :
    offset r.seg.vaddr = offset r.seg.offset ∧
    r.seg.offset+r.seg.filesz ≤ r.o.src.bytes.size ∧
    room (envAt r.o.src.bias r.seg) r.seg (r.o.src.bias+r.seg.vaddr) 0 := by
  have bound := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h).2).2 r hr
  simp only [Region.bounded,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at bound
  exact ⟨bound.1.1,bound.1.2,bound.2⟩

theorem accepted {os : List Image} (h : accept os) :
    (∀ o ∈ os, admitted o.dir.ss o.src.bias) ∧ (plan os).Pairwise Region.apart := by
  obtain ⟨objs,sep⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨?_,of_decide_eq_true ((Bool.and_eq_true _ _).mp sep).1⟩
  intro o ho
  have a := List.all_eq_true.mp objs o ho
  obtain ⟨bias,sub⟩ := (Bool.and_eq_true _ _).mp a
  refine ⟨eq_of_beq bias,?_⟩
  intro s hs k
  simpa [k] using List.all_eq_true.mp sub s hs

def Region.apply (m : Space) (t : Region) :=
  run (envAt t.o.src.bias t.seg) (Elf.bytes t.o.src.bytes) m (events t.o.src.bias t.seg)

def residentAt (os : List Image) (p : Nat) :=
  os.find? fun o => o.src.bias ≤ p && holds o (p-o.src.bias) 1

def project (os : List Image) (xs : List Region) (m : Space) : File :=
  let whole := xs.foldl Region.apply m
  fun p => if (residentAt os p).isSome then (whole p).getD 0 else 0

private theorem unaffected (s t : Region) (quiet : s.quiet t) (p : Nat)
    (lo : s.o.src.bias+s.seg.vaddr ≤ p) (hi : p < s.o.src.bias+s.seg.vaddr+s.seg.memsz)
    (m : Space) : Region.apply m t p = m p := by
  have protectedRange := List.all_eq_true.mp quiet
  unfold Region.apply
  generalize events t.o.src.bias t.seg = es at protectedRange ⊢
  induction es generalizing m with
  | nil => rfl
  | cons ev rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp protectedRange
    change run _ _ _ rest _ = _
    rw [ih _ tail]
    cases ev <;> simp only [boundsOf,applyEvent,covers] at head ⊢
    all_goals
      have disjoint := of_decide_eq_true head
      erw [ite_eq_right (by simp; omega)]

private theorem laterRegions (s : Region) (p : Nat) (post : List Region)
    (safe : ∀ t ∈ post, s.apart t)
    (lo : s.o.src.bias+s.seg.vaddr ≤ p) (hi : p < s.o.src.bias+s.seg.vaddr+s.seg.memsz)
    (m : Space) : post.foldl Region.apply m p = m p := by
  induction post generalizing m with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp safe
    rw [List.foldl_cons,ih tail,unaffected s t head.1 p lo hi]

theorem placement {os : List Image} {xs : List Region} (m : Space)
    (ok : ∀ o ∈ os, admitted o.dir.ss o.src.bias)
    (safe : (plan os).Pairwise Region.apart) (pm : xs.Perm (plan os))
    {o : Image} {p : Nat} (found : residentAt os p = some o) :
    xs.foldl Region.apply m p = loadedByte o.dir.ss (Elf.bytes o.src.bytes) (p-o.src.bias) := by
  have ho := List.mem_of_find?_eq_some found
  have result := List.find?_some found
  obtain ⟨bias,hs⟩ := (Bool.and_eq_true _ _).mp result
  have yes := of_decide_eq_true bias
  obtain ⟨s,mem,hit⟩ := List.any_eq_true.mp hs
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  cases hs' : o.dir.ss.find? (resident (p-o.src.bias)) with
  | none =>
    have no := List.find?_eq_none.mp hs' s mem
    simp only [resident,decide_eq_true_eq] at no
    omega
  | some t =>
    have valid := List.find?_some hs'
    simp only [resident,decide_eq_true_eq] at valid
    have hl : t ∈ loads o.dir.ss := List.mem_filter.mpr
      ⟨List.mem_of_find?_eq_some hs',by simp [valid.1]; omega⟩
    have hm : Region.mk o t ∈ xs := pm.mem_iff.mpr
      (List.mem_flatMap.mpr ⟨o,ho,List.mem_map.mpr ⟨t,hl,rfl⟩⟩)
    have pair := pm.symm.pairwise safe (fun h => ⟨h.2,h.1⟩)
    obtain ⟨pre,post,eq⟩ := List.append_of_mem hm
    rw [eq] at pair ⊢
    have after := (List.pairwise_cons.mp (List.pairwise_append.mp pair).2.1).1
    rw [List.foldl_append,List.foldl_cons,laterRegions _ p _ after (by dsimp; omega) (by dsimp; omega)]
    rw [← realized (ok o ho) _ (pre.foldl Region.apply m)]
    unfold initial
    rw [hs']
    change Region.apply _ ⟨o,t⟩ p = Region.apply _ ⟨o,t⟩ (o.src.bias+(p-o.src.bias))
    rw [Nat.add_sub_of_le yes]

theorem memory_eq {os : List Image} {xs : List Region} (m : Space)
    (ok : ∀ o ∈ os, admitted o.dir.ss o.src.bias)
    (safe : (plan os).Pairwise Region.apart) (pm : xs.Perm (plan os)) :
    project os xs m = mapped os := by
  funext p
  unfold project mapped
  change (if (residentAt os p).isSome then _ else _) =
    ((residentAt os p).map fun o => memory o.src o.dir (p-o.src.bias)).getD 0
  cases found : residentAt os p with
  | none => rfl
  | some o =>
    rw [placement m ok safe pm found]
    rfl

theorem execution {cfg : Config} {root : Image} {files : List Image} {xs : List Region}
    (g : Group cfg root files) (m : Space)
    (ok : ∀ o ∈ g.os, admitted o.dir.ss o.src.bias)
    (safe : (plan g.os).Pairwise Region.apart) (pm : xs.Perm (plan g.os)) (h : List Call) :
    loaded (project g.os xs m) g.batches.flatten (if cfg.policy == .noCache then [] else h) =
      g.mem h := by
  rw [memory_eq m ok safe pm]
  rfl

end Relr.Dynamic.Kernel
