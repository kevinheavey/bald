import LinkRoutes

/-! Fresh static output, before identification. Model successful file extension
and mapping at the OS boundary. The file starts empty, extension
reads as zero, and any early page touches have finished before the writers.
Only the requested prefix of a possibly larger mapping is visible to them.
No reused file or separate tail overlay. -/
namespace DriverFreshZeros
open LinkRoutes

/-- File contents after sizing. Existing bytes survive and newly exposed
bytes read as zero, including sparse pages. -/
def resize (file : ByteArray) (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => file.data[i.val]?.getD 0⟩

/-- Each helper touch writes zero. It need not visit all pages. -/
def touch (file : ByteArray) (touches : List Nat) : ByteArray :=
  write file (touches.map fun i => (i,0))

def mapped (capacity n : Nat) (touches : List Nat) : Option ByteArray :=
  if n ≤ capacity ∧ touches.all (· < capacity) then
    some ((touch (resize ByteArray.empty capacity) touches).extract 0 n)
  else none

private theorem initialized (n : Nat) (touches : List Nat) :
    touch (zeros n) touches = zeros n := by
  induction touches with
  | nil => rfl
  | cons i rest ih =>
    have same : store (zeros n) (i,0) = zeros n := by
      unfold store zeros
      congr 1
      apply Array.ext_getElem?
      simp
    change touch (store (zeros n) (i,0)) rest = _
    rw [same,ih]

theorem mapped_eq {capacity n touches} (covers : n ≤ capacity)
    (safe : ∀ i ∈ touches, i < capacity) :
    mapped capacity n touches = some (zeros n) := by
  have empty : resize ByteArray.empty capacity = zeros capacity := by
    unfold resize zeros
    congr 1
    apply Array.ext <;> simp
  rw [mapped,ite_eq_left ⟨covers,List.all_eq_true.mpr fun i m => decide_eq_true (safe i m)⟩,empty,initialized]
  apply congrArg some
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  unfold zeros
  apply Array.ext <;> simp [covers]

/-- No store addresses the half-open interval. -/
def Gap (jobs : List Stores) (off len : Nat) : Prop :=
  ∀ w ∈ jobs, ∀ x ∈ w, x.1 < off ∨ off + len ≤ x.1

private theorem unchanged (b : ByteArray) (jobs : List Stores) (i : Nat)
    (free : ∀ w ∈ jobs, ∀ x ∈ w, x.1 ≠ i) :
    (jobs.foldl write b).data[i]? = b.data[i]? := by
  induction jobs generalizing b with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih _ (fun v m => free v (by simp [m]))]
    have avoid := free w List.mem_cons_self
    clear free
    induction w generalizing b with
    | nil => rfl
    | cons x xs step =>
      change (write (store b x) xs).data[i]? = _
      rw [step _ (fun y m => avoid y (by simp [m]))]
      simp [store,avoid x List.mem_cons_self]

variable {n : Nat} {jobs : List Stores}

/-- The actual slice, including padding inside a writer's room. -/
theorem gap {off len : Nat} (fits : off + len ≤ n) (hole : Gap jobs off len) :
    (jobs.foldl write (zeros n)).extract off (off + len) = zeros len := by
  have size : (jobs.foldl write (zeros n)).data.size = n := by
    suffices ∀ b : ByteArray, (jobs.foldl write b).data.size = b.data.size by
      rw [this]
      exact Array.size_replicate
    intro b
    clear hole
    induction jobs generalizing b with
    | nil => rfl
    | cons w ws ih =>
      rw [List.foldl_cons,ih]
      induction w generalizing b with
      | nil => rfl
      | cons x xs step =>
        change (write (store b x) xs).data.size = _
        rw [step]
        simp [store]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext
  · have lenEq : (jobs.foldl write (zeros n)).size = n := size
    simp [lenEq,fits]
    exact Array.size_replicate.symm
  · intro i hi _
    simp [size,fits] at hi
    have bound : off + i < n := by omega
    have read := unchanged (zeros n) jobs (off+i) fun w m x h => by
      have := hole w m x h
      omega
    rw [show (zeros n).data[off+i]? = some 0 by simp [zeros,bound]] at read
    obtain ⟨_,eq⟩ := Array.getElem?_eq_some_iff.mp read
    simpa [zeros] using eq

def Bounded (n : Nat) (jobs : List Stores) : Prop :=
  ∀ w ∈ jobs, ∀ x ∈ w, x.1 < n

/-- At every writer boundary the remaining targets still read zero.
Repeated stores within one writer are allowed. -/
def Before (jobs : List Stores) (initial : ByteArray) : Prop :=
  ∀ done todo, jobs = done ++ todo → ∀ w ∈ todo, ∀ x ∈ w,
    (done.foldl write initial).data[x.1]? = some 0

theorem before (fits : Bounded n jobs) (apart : Apart jobs) : Before jobs (zeros n) := by
  intro done todo split w mem x hit
  subst jobs
  have bound := fits w (List.mem_append_right _ mem) x hit
  have separate := (List.pairwise_append.mp apart).2.2
  rw [unchanged _ _ _ (fun v m y h => separate v m w mem y h x hit)]
  simp [zeros,bound]

/-- The mapping, every pre-writer state and the holes in the bytes passed
to identify all refer to the same extent and store lists. -/
structure Replay (n : Nat) (jobs : List Stores) (initial out : ByteArray) : Prop where
  fresh : initial = zeros n
  ready : Before jobs initial
  written : out = jobs.foldl write initial
  holes : ∀ off len, off + len ≤ n → Gap jobs off len → out.extract off (off + len) = zeros len

theorem replay {capacity touches} {initial : ByteArray}
    (map : mapped capacity n touches = some initial)
    (fits : Bounded n jobs) (apart : Apart jobs) :
    Replay n jobs initial (jobs.foldl write initial) := by
  have fresh : initial = zeros n := by
    have ok : n ≤ capacity ∧ ∀ i ∈ touches, i < capacity := by
      simpa [mapped] using congrArg Option.isSome map
    exact Option.some.inj (map.symm.trans (mapped_eq ok.1 ok.2))
  subst initial
  exact ⟨rfl,before fits apart,rfl,fun _ _ => gap⟩

/-- Specialize to the static calls, with no dynamic stores. The second
contents call supplies notes from the very same successful result. -/
theorem staticReplay {T : Types} {c : Calls T} {p : Program T} {o : T.Sections} {a : T.Addresses}
    {capacity touches} {one : Content} {unwind tables headers : Stores}
    (extent : Stage.extent c p o a = some n)
    (covers : n ≤ capacity) (safe : ∀ i ∈ touches, i < capacity)
    (content : c.contents p.settings p.files p.binding o a = some one)
    (empty : c.dynamic p.settings p.files p.binding o a = some [])
    (frames : c.unwind p.settings p.files p.binding o a = some unwind)
    (tail : c.tables p.settings p.files p.binding o a = some tables)
    (front : c.headers p.settings p.files p.binding o a = some headers)
    (fits : Bounded n [one.inputs,[],unwind,one.notes,tables,headers])
    (apart : Apart [one.inputs,[],unwind,one.notes,tables,headers]) :
    ∃ initial out,
      (Stage.extent c p o a >>= fun size => mapped capacity size touches) = some initial ∧
      (Stage.apply c p o a initial >>= Stage.rewrite c p o a >>= Stage.headers c p o a) = some out ∧
      Replay n [one.inputs,[],unwind,one.notes,tables,headers] initial out := by
  have map := mapped_eq covers safe
  refine ⟨_,_,?_,?_,replay map fits apart⟩
  · rw [extent]
    exact map
  · simp [Stage.apply,Stage.rewrite,Stage.headers,content,empty,frames,tail,front]

#print axioms staticReplay
end DriverFreshZeros
