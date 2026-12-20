import DynMixedElf

/-! One virtual address space for all objects. Compute provider words before
reading COPY sources. A lazy binding changes exactly one reserved slot. -/
namespace Relr.Dynamic.Runtime
open Store Elf Relr.Dynamic.Mixed

inductive Action where
  | data (bytes : List Nat)
  | copy (source capacity supplied : Nat)
  | jump (trampoline : Nat) (plan : Option Ifunc.Plan)
  deriving DecidableEq

structure Cell where
  site : Nat
  action : Action
  deriving DecidableEq

structure Call where
  site : Nat
  answer : Ifunc.Returns

def word (v : Nat) := order false (octets 8 (v % 2^64))

@[simp] theorem width (v : Nat) : (word v).length = 8 := word_size ..

def Cell.size (c : Cell) :=
  match c.action with
  | .data bs => bs.length
  | .copy _ n m => min n m
  | .jump .. => 8

def apart (c d : Cell) := c.site + c.size ≤ d.site ∨ d.site + d.size ≤ c.site

def valid (cs : List Cell) :=
  decide (cs.map Cell.site).Nodup && cs.all fun c => cs.all fun d =>
    c.site == d.site || decide (c.site + c.size ≤ d.site ∨ d.site + d.size ≤ c.site)

def first (site : Nat) (history : List Call) :=
  history.find? fun e => e.site == site

/-- Immediate binding is a data write. Deferred jumps use the first
successful demand in the current scope. An unresolved import stays pending. -/
def content (src : File) (history : List Call) (c : Cell) :=
  match c.action with
  | .data bs => bs
  | .copy a n m => read src a (min n m)
  | .jump stub p =>
    match p, first c.site history with
    | some plan, some e => word (plan.value e.answer c.site)
    | _, _ => word stub

@[simp] theorem content_size (src : File) (h : List Call) (c : Cell) :
    (content src h c).length = c.size := by
  unfold content Cell.size
  split <;> try simp
  split <;> simp

def write (src : File) (h : List Call) (c : Cell) : Write := ⟨c.site,content src h c⟩

def ordinary (c : Cell) :=
  match c.action with
  | .copy .. => false
  | _ => true

def relocated (m : File) (cs : List Cell) :=
  queue m ((cs.filter ordinary).map (write m []))

def loaded (m : File) (cs : List Cell) (h : List Call) :=
  queue m (cs.map (write (relocated m cs) h))

theorem scheduled {cs schedule : List Cell} (safe : valid cs) (pm : schedule.Perm cs)
    (m src : File) (h : List Call) (c : Cell) (hc : c ∈ cs) :
    read (queue m (schedule.map (write src h))) c.site c.size = content src h c := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    beq_iff_eq] at safe
  have nd := (pm.map Cell.site).nodup_iff.mpr safe.1
  obtain ⟨pre,post,hp⟩ := List.append_of_mem (pm.mem_iff.mpr hc)
  rw [hp,List.map_append,List.map_cons] at nd ⊢
  have ht := (List.pairwise_cons.mp (List.pairwise_append.mp nd).2.1).1
  have back := read_last m (pre.map (write src h)) (post.map (write src h)) (write src h c)
  simp only [write,content_size] at back
  apply back
  intro w hw
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  have hd' := pm.mem_iff.mp (show d ∈ schedule by simp [hp,hd])
  have ne := ht d.site (List.mem_map.mpr ⟨d,hd,rfl⟩)
  simpa only [write,content_size] using (safe.2 d hd' c hc).resolve_left (Ne.symm ne)

theorem effect {cs : List Cell} (safe : valid cs) (m : File) (h : List Call)
    (c : Cell) (hc : c ∈ cs) :
    read (loaded m cs h) c.site c.size = content (relocated m cs) h c :=
  scheduled safe (List.Perm.refl _) _ _ _ _ hc

theorem preserved (m : File) (cs : List Cell) (h : List Call) (p : Nat)
    (outside : ∀ c ∈ cs, p < c.site ∨ c.site + c.size ≤ p) : loaded m cs h p = m p := by
  apply Store.frame
  intro w hw
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  simpa only [write,content_size] using outside c hc

theorem provider {cs : List Cell} (safe : valid cs) (m : File)
    (c : Cell) (hc : c ∈ cs) (ho : ordinary c) :
    read (relocated m cs) c.site c.size = content m [] c := by
  have hs : valid (cs.filter ordinary) := by
    simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe ⊢
    exact ⟨safe.1.sublist (List.filter_sublist.map _),
      fun x hx y hy => safe.2 x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1⟩
  exact scheduled hs (List.Perm.refl _) _ _ _ _ (List.mem_filter.mpr ⟨hc,ho⟩)

/-- A pointer inside a copied object is taken from its relocated provider.
Even a later call through a different site cannot change the copied value. -/
theorem copied {cs : List Cell} (safe : valid cs) (m : File) (h : List Call)
    (dst src cap n : Nat) (cp : Cell.mk dst (.copy src cap n) ∈ cs)
    (ptr value i : Nat) (hp : Cell.mk ptr (.data (word value)) ∈ cs)
    (atSrc : ptr = src+i) (fit : i+8 ≤ min cap n) :
    read (loaded m cs h) (dst+i) 8 = word value := by
  have a : read (loaded m cs h) dst (min cap n) = read (relocated m cs) src (min cap n) :=
    effect safe m h _ cp
  have b := provider safe m _ hp rfl
  simp only [Cell.size,width,content] at b
  rw [← b,atSrc]
  apply List.ext_getElem (by simp)
  intro j hj hk
  rw [read_length] at hj
  have eq := congrArg (fun xs => xs[i+j]?) a
  simp only [List.getElem?_eq_getElem (show i+j < (read (loaded m cs h) dst (min cap n)).length
    by rw [read_length]; omega),List.getElem?_eq_getElem
    (show i+j < (read (relocated m cs) src (min cap n)).length by rw [read_length]; omega),
    Option.some.injEq,read_at] at eq
  simpa only [read_at,Nat.add_assoc] using eq

theorem uniqueCell {cs : List Cell} {c d : Cell} (nd : (cs.map Cell.site).Nodup)
    (hc : c ∈ cs) (hd : d ∈ cs) (same : c.site = d.site) : c = d := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hc with rfl | hc <;> rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact absurd (List.mem_map.mpr ⟨_,hd,same.symm⟩) nd.1
    · apply False.elim; apply nd.1; apply List.mem_map.mpr; exact ⟨_,by assumption,same⟩
    · exact ih nd.2 hc hd

/-- Appending a first demand has exactly the physical effect of one patch,
including on bytes outside all the relocation sites. -/
theorem bind {cs : List Cell} (safe : valid cs) (m : File) (h : List Call)
    (e : Call) (stub : Nat) (plan : Ifunc.Plan)
    (hc : Cell.mk e.site (.jump stub (some plan)) ∈ cs)
    (fresh : first e.site h = none) :
    loaded m cs (h ++ [e]) =
      applyWrite (loaded m cs h) ⟨e.site,word (plan.value e.answer e.site)⟩ := by
  funext p
  by_cases inside : ∃ c ∈ cs, c.site ≤ p ∧ p < c.site + c.size
  · obtain ⟨c,hm,hlo,hhi⟩ := inside
    have point (l : List Call) :
        loaded m cs l p = (content (relocated m cs) l c)[p-c.site]'(by simp; omega) := by
      have a := effect safe m l c hm
      have k := read_at (loaded m cs l) c.site c.size (p-c.site) (by simp; omega)
      rw [Nat.add_sub_of_le hlo] at k
      rw [← k]
      simp only [a]
    by_cases same : c.site = e.site
    · have eq : c = ⟨e.site,.jump stub (some plan)⟩ := by
        have nd := (Bool.and_eq_true _ _ |>.mp safe).1
        exact uniqueCell (of_decide_eq_true nd) hm hc same
      subst c
      simp only [Cell.size] at hlo hhi
      rw [point,changed _ _ _ (by simp; omega)]
      simp [content, first,List.find?_append,show h.find? (fun x => x.site == e.site) = none from fresh]
    · have sep := (List.all_eq_true.mp (List.all_eq_true.mp
        (Bool.and_eq_true _ _ |>.mp safe).2 c hm) _ hc)
      have room : c.site + c.size ≤ e.site ∨ e.site + 8 ≤ c.site := by
        rcases (Bool.or_eq_true ..).mp sep with eq | h
        · exact False.elim (same (eq_of_beq eq))
        · exact of_decide_eq_true h
      rw [unchanged _ _ _ (by simp; omega),point,point]
      have eq : first c.site (h ++ [e]) = first c.site h := by
        simp [first,List.find?_append,Ne.symm same]
      simp only [content,eq]
  · simp only [not_exists,not_and] at inside
    have outside (c : Cell) (hc : c ∈ cs) : p < c.site ∨ c.site + c.size ≤ p := by
      have := inside c hc
      omega
    have no := outside _ hc
    simp only [Cell.size] at no
    rw [unchanged _ _ _ (by simpa using no),preserved _ _ _ _ outside,preserved _ _ _ _ outside]

end Relr.Dynamic.Runtime
