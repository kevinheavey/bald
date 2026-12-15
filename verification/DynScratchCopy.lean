import DynScratch

namespace Relr.Dynamic.Scratch.Plan
open Store
variable (p : Plan)

def disk (i : Nat) := (p.sec i).base

def separate (dst : Nat → Nat) :=
  ∀ i ∈ p.live, ∀ j ∈ p.live, i ≠ j →
    dst i + (p.sec i).size ≤ dst j ∨ dst j + (p.sec j).size ≤ dst i

theorem scratch_separate : p.separate p.pos := by
  intro i hi j hj hne
  have h := p.disjoint ((p.included i).mp hi).1 ((p.included j).mp hj).1 hne
  have a := p.backed hi
  have b := p.backed hj
  omega

def move (src dst : Nat → Nat) (input : File) (i : Nat) : Write :=
  ⟨dst i, read input (src i) (p.sec i).size⟩

def copy (src dst : Nat → Nat) (input target : File) (ids : List Nat) :=
  queue target (ids.map (p.move src dst input))

def seed (f : File) := p.copy p.disk p.pos f (fun _ => 0) p.live
def restore (f scratch : File) := p.copy p.pos p.disk scratch f (p.jobs Mir.restore)

theorem copied (src dst : Nat → Nat) (input target : File) (sep : p.separate dst)
    {i : Nat} (hi : i ∈ p.live) :
    read (p.copy src dst input target p.live) (dst i) (p.sec i).size =
      read input (src i) (p.sec i).size := by
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem hi
  have unique := p.unique
  change List.Pairwise (· ≠ ·) _ at unique
  rw [eq,List.pairwise_append,List.pairwise_cons] at unique
  have aux := read_last target (xs.map (p.move src dst input)) (ys.map (p.move src dst input))
    (p.move src dst input i) (by
      intro b hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      have ne : j ≠ i := fun e => unique.2.1.1 j hj e.symm
      simpa [move] using sep j (by rw [eq]; simp [hj]) i hi ne)
  simpa [copy,eq,move] using aux

theorem slice {m n : File} {u v len : Nat} (h : read m u len = read n v len)
    (k width : Nat) (within : k + width ≤ len) : read m (u+k) width = read n (v+k) width := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [read_at,read_at,Nat.add_assoc,Nat.add_assoc]
  rw [read_length] at hi
  have x := congrArg (fun xs => xs[k+i]?) h
  simp [show k+i < len by omega] at x
  rwa [read_at,read_at] at x

theorem restored (f scratch : File) (sep : p.separate p.disk) {i : Nat} (hi : i ∈ p.live)
    (k width : Nat) (within : k + width ≤ (p.sec i).size) :
    read (p.restore f scratch) (p.disk i+k) width = read scratch (p.pos i+k) width :=
  slice (p.copied _ _ _ _ sep hi) k width within

theorem padding (f : File) (writes : List Write) (sep : p.separate p.disk)
    {i : Nat} (hi : i ∈ p.live) (k width : Nat) (within : k + width ≤ (p.sec i).size)
    (unused : ∀ w ∈ writes, w.offset+w.bytes.length ≤ p.pos i+k ∨ p.pos i+k+width ≤ w.offset) :
    read (p.restore f (queue (p.seed f) writes)) (p.disk i+k) width =
      read f (p.disk i+k) width := by
  rw [p.restored f _ sep hi k width within,read_frame _ _ _ _ unused]
  exact slice (p.copied _ _ _ _ p.scratch_separate hi) k width within

theorem outside (f scratch : File) (x : Nat)
    (off : ∀ i ∈ p.live, x < p.disk i ∨ p.disk i + (p.sec i).size ≤ x) :
    p.restore f scratch x = f x := by
  apply frame
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  simpa [move] using off i hi

def valid (limit size : Nat) :=
  decide (p.total ≤ limit) && p.live.all (fun i => p.disk i + (p.sec i).size ≤ size)

def run (limit size : Nat) (f : File) (payload : File → Option File) : File × Bool :=
  if Mir.skip p.live.isEmpty then (f,true)
  else if p.valid limit size then
    let result := payload (p.seed f)
    if Mir.resume result.isNone then (p.restore f (result.getD f),true) else (f,false)
  else (f,false)

theorem all_omitted (f : File) (payload : File → Option File) (limit size : Nat)
    (none : ∀ i, p.used i → (p.sec i).omitted) :
    p.run limit size f payload = (f,true) := by
  have h : p.live = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro i hi
    have pair := (p.included i).mp hi
    exact Bool.false_ne_true (pair.2.symm.trans (none i pair.1)))
  simp [run,h,Mir.skip]

theorem no_partial (f : File) (payload : File → Option File) (limit size : Nat)
    (err : (p.run limit size f payload).2 = false) : (p.run limit size f payload).1 = f := by
  unfold run at *
  split at err <;> simp_all
  split at err <;> simp_all
  split at err <;> simp_all

theorem valid_iff (limit size : Nat) :
    p.valid limit size ↔ p.total ≤ limit ∧ ∀ i ∈ p.live, p.disk i + (p.sec i).size ≤ size ∧
      p.pos i + (p.sec i).size ≤ p.total := by
  simp only [valid,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,fun i hi => ⟨h.2 i hi,Nat.le_trans (Nat.add_le_add_left (p.backed hi) _)
    (p.extent ((p.included i).mp hi).1)⟩⟩,fun h => ⟨h.1,fun i hi => (h.2 i hi).1⟩⟩

end Relr.Dynamic.Scratch.Plan
