import DynKernelC
import DynRuntimeElf

/-! Page operations of Linux elf_map, elf_load and padzero. The trace
uses the selected mmap result, which may differ from the requested hint. -/
namespace Relr.Dynamic.Kernel

open Mapping Store

abbrev Space := Nat → Option Nat

def covers (a n p : Nat) := decide (a ≤ p ∧ p < a+n)

def applyEvent (e : Env) (f : File) (m : Space) : Event → Space
  | .file _ n off => fun p =>
    if covers e.returned n p then some (f (off + (p-e.returned))) else m p
  | .unmap a n => fun p => if covers a n p then none else m p
  | .clear a n | .anon a n _ => fun p => if covers a n p then some 0 else m p

def run (e : Env) (f : File) (m : Space) (es : List Event) := es.foldl (applyEvent e f) m

def extent (s : Segment) := up (s.filesz + offset s.vaddr)
def base (e : Env) (s : Segment) := e.returned + offset s.vaddr

private theorem positive (s : Segment) (h : s.filesz ≠ 0) :
    up (s.filesz + offset s.vaddr) ≠ 0 := by unfold up; omega

theorem file_range (e : Env) (s : Segment) (hint total : Nat)
    (live : s.filesz ≠ 0) (ok : e.returned < e.taskSize)
    (enough : total = 0 ∨ extent s ≤ up total) (congruent : offset s.vaddr ≤ s.offset)
    (f : File) (m : Space) (i : Nat) (hi : i < s.filesz) :
    (elf_map e s hint total).1 = e.returned ∧
    run e f m (elf_map e s hint total).2 (base e s+i) = some (f (s.offset+i)) := by
  have lo : base e s+i < e.returned+extent s := by unfold base extent up; omega
  have map : ∀ n, extent s ≤ n →
      applyEvent e f m (.file (down hint) n (s.offset-offset s.vaddr)) (base e s+i) =
        some (f (s.offset+i)) := by
    intro n hn
    unfold base at *
    simp only [applyEvent,covers,decide_eq_true_eq]
    rw [ite_eq_left (by omega),show s.offset-offset s.vaddr+(e.returned+offset s.vaddr+i-e.returned)
      = s.offset+i by omega]
  have good : bad e e.returned = false := by simp [bad,ok]
  unfold elf_map
  dsimp only
  split
  · rename_i h; exact False.elim (h (positive s live))
  simp only [good,Bool.false_eq_true,not_false_eq_true,and_true,true_and]
  split
  · rename_i nz
    have no : covers (e.returned+extent s) (up total-extent s) (base e s+i) = false := by
      simp only [covers,decide_eq_false_iff_not]; omega
    change (if covers (e.returned+extent s) (up total-extent s) (base e s+i) then none else
      applyEvent e f m (.file (down hint) (up total) (s.offset-offset s.vaddr)) (base e s+i)) = _
    rw [no]
    exact map _ (enough.resolve_left nz)
  · exact map _ (Nat.le_refl _)

theorem map_error (e : Env) (s : Segment) (hint total : Nat)
    (live : s.filesz ≠ 0) (err : e.taskSize ≤ e.returned) :
    elf_load e s hint total = (e.returned,
      [.file (down hint) (if total = 0 then extent s else up total) (s.offset-offset s.vaddr)]) := by
  by_cases h : total = 0 <;> simp [elf_load,elf_map,live,positive s live,bad,err,h,extent]

theorem clear_error (e : Env) (s : Segment) (hint total : Nat)
    (live : s.filesz ≠ 0) (ok : e.returned < e.taskSize) (tail : s.memsz > s.filesz)
    (partialPage : offset (base e s+s.filesz) ≠ 0) (fail : e.clearFails = true) :
    (elf_load e s hint total).1 = if e.write then fault else
      if e.brkError ≠ 0 then e.brkError else e.returned := by
  have hm : (elf_map e s hint total).1 = e.returned := by
    by_cases h : total = 0 <;> simp [elf_map,positive s live,h,bad,ok]
  have nz : fault ≠ 0 := by decide
  have good : bad e e.returned = false := by simp [bad,ok]
  unfold base at partialPage
  simp only [elf_load,extend,ite_eq_left live,ite_true,hm,good,Bool.false_eq_true,ite_false,tail,padzero,
    ite_eq_left partialPage,fail,List.nil_append]
  by_cases hw : e.write <;> by_cases be : e.brkError = 0 <;> simp [hw,be,nz]

theorem brk_error (e : Env) (s : Segment) (hint total : Nat)
    (ok : e.returned < e.taskSize) (tail : s.memsz > s.filesz)
    (clear : e.clearFails = false) (fail : e.brkError ≠ 0) :
    (elf_load e s hint total).1 = e.brkError := by
  by_cases live : s.filesz ≠ 0
  · have hm : (elf_map e s hint total).1 = e.returned := by
      by_cases h : total = 0 <;> simp [elf_map,positive s live,h,bad,ok]
    have good : bad e e.returned = false := by simp [bad,ok]
    simp only [elf_load,extend,ite_eq_left live,ite_true,hm,good,Bool.false_eq_true,ite_false,tail,padzero,clear]
    split <;> simp
  · simp [elf_load,extend,live,tail,fail]

private theorem zeroTail (e : Env) (ok : e.clearFails = false)
    (f : File) (m : Space) (a b p : Nat) (hp : p < b) :
    (padzero e a).1 = 0 ∧
    run e f m ((padzero e a).2 ++ [.anon (up a) (up b-up a) (if e.execute then 1 else 0)]) p =
      if p < a then m p else some 0 := by
  by_cases h : offset a = 0
  · simp only [padzero,h,ne_eq,not_true,ite_false,List.nil_append,run,List.foldl_cons,
      List.foldl_nil,applyEvent,covers,decide_eq_true_eq,true_and]
    unfold offset at h
    unfold up
    split <;> split <;> first | rfl | omega
  · simp only [padzero,h,ne_eq,not_false_eq_true,ite_true,ok,Bool.false_eq_true,ite_false,
      List.nil_append,List.cons_append,run,List.foldl_cons,List.foldl_nil,applyEvent,covers,
      decide_eq_true_eq,true_and]
    unfold offset up
    unfold offset at h
    repeat' first | rfl | split | omega

/-- For every byte of an admitted segment, executing the generated C
trace agrees with the ELF file/zero-fill specification. -/
theorem segment (e : Env) (s : Segment) (hint total : Nat)
    (ok : e.returned < e.taskSize) (alignedBase : offset e.returned = 0)
    (fixed : s.filesz = 0 → down hint = e.returned)
    (enough : total = 0 ∨ extent s ≤ up total) (congruent : offset s.vaddr ≤ s.offset)
    (clear : e.clearFails = false) (brk : e.brkError = 0)
    (f : File) (m : Space) (i : Nat) (hi : i < s.memsz) :
    (elf_load e s hint total).1 = e.returned ∧
    run e f m (elf_load e s hint total).2 (base e s+i) =
      some (if i < s.filesz then f (s.offset+i) else 0) := by
  by_cases live : s.filesz ≠ 0
  · have good : bad e e.returned = false := by simp [bad,ok]
    have mapped := file_range e s hint total live ok enough congruent f m
    have hm := (mapped 0 (by omega)).1
    unfold elf_load extend
    rw [ite_eq_left live]
    simp only [hm,good,Bool.false_eq_true,ite_false]
    split
    · have tail := zeroTail e clear f (run e f m (elf_map e s hint total).2)
        (base e s+s.filesz) (base e s+s.memsz) (base e s+i) (by omega)
      simp only [base,run,List.foldl_append] at tail
      simp only [base,tail.1,brk,ne_eq,not_true,false_and,ite_false,run,List.foldl_append,tail.2,
        Nat.add_lt_add_iff_left,true_and]
      split
      · exact (mapped i (by assumption)).2
      · rfl
    · exact ⟨rfl,by rw [ite_eq_left (by omega)]; exact (mapped i (by omega)).2⟩
  · have emp := Nat.eq_zero_of_not_pos (by omega : ¬0 < s.filesz)
    have hu : up e.returned = e.returned := by unfold up; unfold offset at alignedBase; omega
    simp only [elf_load,extend,emp,ne_eq,not_true,ite_false,fixed emp,show s.memsz > 0 by omega,
      ite_true,hu,brk,List.nil_append,run,List.foldl_cons,List.foldl_nil,applyEvent,covers,
      decide_eq_true_eq,true_and]
    unfold base up
    rw [ite_eq_left (by omega),ite_eq_right (by omega)]


/-- No natural-number saturation or unsigned wrap in placement arithmetic.
The VM returns a page strictly below the user limit. -/
def room (e : Env) (s : Segment) (hint total : Nat) :=
  s.filesz ≤ s.memsz ∧ s.memsz + 8192 < 2^64 ∧
  offset s.vaddr ≤ s.offset ∧ s.offset + s.filesz < 2^64 ∧
  e.returned + offset s.vaddr + s.memsz + 4096 < 2^64 ∧
  hint < 2^64 ∧ total + 4096 < 2^64 ∧
  (total = 0 ∨ extent s ≤ up total) ∧ e.returned + up total < 2^64

theorem bounds {e : Env} {s : Segment} {hint total : Nat} (h : room e s hint total) :
    (s.offset-offset s.vaddr)+offset s.vaddr = s.offset ∧
    s.filesz+offset s.vaddr+4096 < 2^64 ∧
    e.returned + extent s < 2^64 ∧
    up (base e s+s.memsz) < 2^64 ∧
    up (base e s+s.filesz) ≤ up (base e s+s.memsz) ∧
    (total ≠ 0 → extent s + (up total - extent s) = up total) := by
  unfold room at h
  unfold base extent up offset at *
  omega

def envAt (bias : Nat) (s : Segment) : Env :=
  ⟨down (bias+s.vaddr),2^64,0,false,true,false⟩

def events (bias : Nat) (s : Segment) :=
  (elf_load (envAt bias s) s (bias+s.vaddr) 0).2

def initial (ss : List Segment) (f : File) (bias : Nat) (m : Space) : Space := fun p => do
  let s ← ss.find? (resident p)
  run (envAt bias s) f m (events bias s) (bias+p)

def admitted (ss : List Segment) (bias : Nat) : Prop :=
  offset bias = 0 ∧ ∀ s ∈ ss, s.kind = 1 →
    offset s.vaddr ≤ s.offset ∧ bias+s.vaddr+s.memsz < 2^64

/-- Selecting a resident virtual byte after the kernel's operations
agrees with the byte interface used by the ordinary and mixed loaders. -/
theorem realized {ss : List Segment} {bias : Nat} (h : admitted ss bias)
    (f : File) (m : Space) : initial ss f bias m = loadedByte ss f := by
  funext p
  unfold initial loadedByte
  cases hs : ss.find? (resident p) with
  | none => rfl
  | some s =>
    have hit := List.find?_some hs
    simp only [resident,decide_eq_true_eq] at hit
    obtain ⟨load,lo,hi⟩ := hit
    obtain ⟨off,fit⟩ := h.2 s (List.mem_of_find?_eq_some hs) load
    have ha := h.1
    unfold offset at ha
    let e := envAt bias s
    have loc : base e s = bias + s.vaddr := by
      simp only [base,e,envAt,down,offset]; omega
    have spec := (segment e s (bias+s.vaddr) 0
      (by simp only [e,envAt,down]; omega)
      (by simp only [e,envAt,offset,down]; omega) (fun _ => rfl)
      (.inl rfl) off rfl rfl f m (p-s.vaddr) (by omega)).2
    rw [loc,show bias+s.vaddr+(p-s.vaddr) = bias+p by omega] at spec
    change run e f m _ (bias+p) =
      some (if p < s.vaddr+s.filesz then f (s.offset+(p-s.vaddr)) else 0)
    unfold events
    rw [spec]
    simp only [show p-s.vaddr < s.filesz ↔ p < s.vaddr+s.filesz by omega]

open Relr.Dynamic.Mixed Relr.Dynamic.Runtime in
def kernelMap (os : List Image) (m : Space) : File := fun p =>
  ((os.find? fun o => o.src.bias ≤ p && holds o (p-o.src.bias) 1).map fun o =>
    (initial o.dir.ss (Elf.bytes o.src.bytes) o.src.bias m (p-o.src.bias)).getD 0).getD 0

open Relr.Dynamic.Mixed Relr.Dynamic.Runtime in
theorem mixed {cfg : Config} {root : Image} {files : List Image}
    (g : Group cfg root files) (m : Space)
    (ok : ∀ o ∈ g.os, admitted o.dir.ss o.src.bias) (h : List Call) :
    loaded (kernelMap g.os m) g.batches.flatten (if cfg.policy == .noCache then [] else h) =
      g.mem h := by
  have eq : kernelMap g.os m = mapped g.os := by
    funext p
    unfold kernelMap mapped
    cases hs : g.os.find? (fun o => o.src.bias ≤ p && holds o (p-o.src.bias) 1) with
    | none => rfl
    | some o =>
      change (initial o.dir.ss (Elf.bytes o.src.bytes) o.src.bias m (p-o.src.bias)).getD 0 = memory o.src o.dir (p-o.src.bias)
      rw [realized (ok o (List.mem_of_find?_eq_some hs))]
      rfl
  rw [eq]; rfl

def boundsOf (e : Env) : Event → Nat × Nat
  | .file _ n _ => (e.returned,n)
  | .unmap a n | .clear a n | .anon a n _ => (a,n)

def away (bias : Nat) (s t : Segment) :=
  (events bias t).all fun ev =>
    let (a,n) := boundsOf (envAt bias t) ev
    decide (a+n ≤ bias+s.vaddr ∨ bias+s.vaddr+s.memsz ≤ a)

def loads (ss : List Segment) := ss.filter fun s => s.kind == 1 && s.memsz > 0

def schedule (bias : Nat) (f : File) (ss : List Segment) (m : Space) :=
  ss.foldl (fun st t => run (envAt bias t) f st (events bias t)) m

private theorem later (bias : Nat) (f : File) (s : Segment) (p : Nat)
    (lo : s.vaddr ≤ p) (hi : p < s.vaddr+s.memsz)
    (xs : List Segment) (safe : ∀ t ∈ xs, away bias s t) (m : Space) :
    schedule bias f xs m (bias+p) = m (bias+p) := by
  induction xs generalizing m with
  | nil => rfl
  | cons t ts ih =>
    have pr := List.forall_mem_cons.mp safe
    change schedule bias f ts _ _ = _
    rw [ih pr.2]
    change run (envAt bias t) f m (events bias t) (bias+p) = _
    have protectedRange := List.all_eq_true.mp pr.1
    generalize events bias t = es at protectedRange ⊢
    clear pr safe ih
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

def noAlias (ss : List Segment) (bias : Nat) :=
  (loads ss).all fun s => (loads ss).all fun t => s == t || away bias s t

theorem scheduled {ss : List Segment} {bias p : Nat} (h : admitted ss bias)
    (clear : noAlias ss bias) (nd : (loads ss).Nodup)
    (f : File) (m : Space) (order : List Segment) (pm : order.Perm (loads ss))
    {s : Segment} (found : ss.find? (resident p) = some s) :
    schedule bias f order m (bias+p) = loadedByte ss f p := by
  have hm := List.mem_of_find?_eq_some found
  have hp := List.find?_some found
  simp only [resident,decide_eq_true_eq] at hp
  have hs : s ∈ loads ss := List.mem_filter.mpr ⟨hm,by simp [hp.1]; omega⟩
  have nodup := pm.nodup_iff.mpr nd
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (pm.mem_iff.mpr hs)
  rw [eq] at nodup ⊢
  have notin := (List.nodup_cons.mp (List.pairwise_append.mp nodup).2.1).1
  have keep (t : Segment) (ht : t ∈ post) : away bias s t := by
    have inAll := pm.mem_iff.mp (show t ∈ order by simp [eq,ht])
    have yes := List.all_eq_true.mp (List.all_eq_true.mp clear _ hs) _ inAll
    have diff : s ≠ t := by intro he; exact notin (he.symm ▸ ht)
    simpa [diff] using yes
  unfold schedule
  rw [List.foldl_append,List.foldl_cons]
  change schedule bias f post (run _ _ (schedule bias f pre m) _) (bias+p) = _
  rw [later _ _ _ _ hp.2.1 hp.2.2 post keep]
  rw [← realized h f (schedule bias f pre m)]
  unfold initial
  rw [found]
  rfl

end Relr.Dynamic.Kernel
