import LinkAllocationMir

/-! The unpinned replacement branch of lay_out. Room lists are BTreeSet
iteration order (size, start). Missing kinds have empty lists. -/
namespace LinkAllocation
open Mir

def First (x a p : Nat) := x ≤ p ∧ p % a = 0 ∧ ∀ y, x ≤ y → y % a = 0 → p ≤ y

def Fits (x stop : Nat) (q : Request) :=
  ∃ p, x ≤ p ∧ p % q.a = 0 ∧ p + q.size ≤ stop

private theorem first_of_close {x a p : Nat} (low : x ≤ p) (align : p % a = 0)
    (high : p < x + a) : First x a p := by
  refine ⟨low,align,fun y ge mod => ?_⟩
  by_cases smaller : p ≤ y
  · exact smaller
  have h : p % a = p - y := by
    calc
      _ = (y + (p - y)) % a := by rw [Nat.add_sub_of_le (by omega : y ≤ p)]
      _ = _ := by rw [← Nat.mod_add_mod,mod,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  omega

theorem padding_first (x : Nat) (q : Request) (small : x < bound) :
    First x q.a (x + padding x q.a) := by
  have pos : 0 < q.a := by unfold Request.a; omega
  unfold padding
  split
  · rename_i pow
    obtain ⟨eq,log⟩ := of_decide_eq_true pow
    have dvd : q.a ∣ bound := by rw [eq]; exact Nat.pow_dvd_pow 2 (by omega)
    have mod : ((bound - x) % bound) &&& (q.a - 1) = (bound - x) % q.a := by
      rw [← Nat.mod_mod_of_dvd (bound - x) dvd,eq,Nat.and_two_pow_sub_one_eq_mod]
    rw [mod]
    apply first_of_close (by omega)
    · rw [Nat.add_comm,Nat.mod_add_mod,Nat.sub_add_cancel (Nat.le_of_lt small),Nat.mod_eq_zero_of_dvd dvd]
    · have := Nat.mod_lt (bound - x) pos
      omega
  · split
    · rename_i mod
      exact first_of_close (by omega) (by simpa) (by omega)
    · have lt := Nat.mod_lt x pos
      apply first_of_close (by omega) _ (by omega)
      rw [← Nat.mod_add_mod x q.a, Nat.add_sub_of_le (Nat.le_of_lt lt), Nat.mod_self]

private theorem floor_aligned (x a : Nat) : (x - x % a) % a = 0 := by
  have eq : x - x % a = a * (x / a) := by have := Nat.div_add_mod x a; omega
  rw [eq,Nat.mul_mod_right]

/-- The fixed-width complement of the low mask clears exactly the
remainder bits. The operand reaching this block passed checked_add. -/
theorem mask_down {x a : Nat} (small : x < bound) (pow : power a) :
    x &&& ((bound - 1) ^^^ (a - 1)) = x - x % a := by
  obtain ⟨eq,_⟩ := of_decide_eq_true pow
  rw [bound,Nat.and_xor_distrib_left,Nat.and_two_pow_sub_one_of_lt_two_pow small,eq,Nat.and_two_pow_sub_one_eq_mod]
  let n := a.log2
  have decomp : 2 ^ n * (x / 2 ^ n) + x % 2 ^ n = x := Nat.div_add_mod _ _
  have high : x - x % 2 ^ n = 2 ^ n * (x / 2 ^ n) := by omega
  rw [high]
  apply Nat.eq_of_testBit_eq
  intro i
  have h := Nat.testBit_two_pow_mul_add (x / 2 ^ n) (Nat.mod_lt x (Nat.two_pow_pos n)) i
  rw [decomp] at h
  rw [Nat.testBit_xor,Nat.testBit_two_pow_mul,h]
  by_cases low : i < n
  · simp [low,Nat.not_le_of_lt low,n]
  · have top := Nat.le_of_not_lt low
    simp [low,top,n]

theorem aligned_exact (x : Nat) (q : Request) (small : x < bound) :
    aligned x q.a =
      if x + padding x q.a < bound then some (x + padding x q.a) else none := by
  have pos : 0 < q.a := by unfold Request.a; omega
  have first := padding_first x q small
  have uniq : ∀ y, First x q.a y → y = x + padding x q.a :=
    fun y h => Nat.le_antisymm (h.2.2 _ first.1 first.2.1) (first.2.2 _ h.1 h.2.1)
  unfold aligned
  split
  · rename_i pow
    obtain ⟨eq,log⟩ := of_decide_eq_true pow
    have dvd : q.a ∣ bound := by rw [eq]; exact Nat.pow_dvd_pow 2 (by omega)
    let y := x + (q.a - 1)
    have lt := Nat.mod_lt y pos
    have h := uniq _ (first_of_close (by omega)
      (floor_aligned y q.a) (by omega))
    dsimp only
    rw [← h]
    split
    · rename_i low
      rw [ite_eq_left (by omega), mask_down low pow]
    · rename_i high
      have ge : bound ≤ y - y % q.a := by
        by_cases g : bound ≤ y - y % q.a
        · exact g
        have d := first_of_close (x := y - y % q.a) (by omega)
          (Nat.mod_eq_zero_of_dvd dvd) (by omega)
        have := d.2.2 _ (Nat.le_refl _) (floor_aligned y q.a)
        omega
      rw [ite_eq_right (by omega)]
  · split
    · rename_i zero
      subst x
      rw [← uniq 0 (first_of_close (by omega) (by simp) (by omega)),ite_eq_left small]
    · have lt := Nat.mod_lt (x-1) pos
      have h := uniq _ (first_of_close (x := x) (a := q.a) (p := x-1-(x-1)%q.a+q.a)
        (by omega) (by rw [Nat.add_mod_right,floor_aligned]) (by omega))
      dsimp only
      rw [h]

theorem cursor_exact (q : Request) (c : Cursor) (ok : c.next ≤ c.stop) (endOK : c.stop < bound) :
    (append c q).1 = none ↔ ¬ Fits c.next c.stop q := by
  have small : c.next < bound := by omega
  obtain ⟨lo,d,first⟩ := padding_first _ q small
  rw [Mir.append,aligned_exact _ _ small]
  constructor
  · rintro no ⟨p,low,aligned,hi⟩
    have := first p low aligned
    rw [ite_eq_left (by omega),advance,ite_eq_left (by omega)] at no
    contradiction
  · intro no
    have high : c.stop < c.next + padding c.next q.a + q.size := by
      apply Nat.lt_of_not_ge; intro h
      exact no ⟨_,lo,d,by omega⟩
    split
    · rw [advance,ite_eq_right (by omega)]
    · rfl

theorem cursor_safe (q : Request) (c : Cursor) (ok : c.next ≤ c.stop) (endOK : c.stop < bound) :
    match append c q with
    | (none,next) => next = c
    | (some p,next) => First c.next q.a p ∧ next.next = p + q.size ∧
        next.next ≤ next.stop ∧ next.stop = c.stop := by
  have small : c.next < bound := by omega
  rw [Mir.append,aligned_exact _ _ small]
  by_cases h : c.next + padding c.next q.a < bound
  · rw [ite_eq_left h,advance]
    by_cases hi : c.next + padding c.next q.a + q.size ≤ c.stop
    · rw [ite_eq_left (by omega)]
      exact ⟨padding_first _ q small,rfl,hi,rfl⟩
    · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    rfl

def Safe (q : Request) (r : Room) (s : Cut) :=
  s.source = r ∧ First r.start q.a s.base ∧
  s.tail.start = s.base + q.size ∧
  s.tail.start + s.tail.size = r.start + r.size

theorem room_safe {q : Request} {r : Room} {s : Cut}
    (ok : r.start + r.size < bound) (cut : place q r = some s) : Safe q r s := by
  unfold place split at cut
  split at cut
  · contradiction
  split at cut
  · contradiction
  cases cut
  exact ⟨rfl,padding_first _ q (by omega),rfl,by simp; omega⟩

theorem room_exact (q : Request) (r : Room) (ok : r.start + r.size < bound) :
    place q r = none ↔ ¬ Fits r.start (r.start + r.size) q := by
  obtain ⟨_,_,first⟩ := padding_first r.start q (by omega)
  constructor
  · rintro no ⟨p,l,a,h⟩
    have := first p l a
    rw [place,ite_eq_right (by omega),split,ite_eq_right (by omega),ite_eq_right (by omega)] at no
    contradiction
  · intro no
    cases cut : place q r with
    | none => rfl
    | some s =>
      obtain ⟨_,⟨low,d,_⟩,tail,finish⟩ := room_safe ok cut
      exact False.elim (no ⟨_,low,d,by omega⟩)

structure Bucket where
  rooms : List Room
  miss : Option Request
  deriving Repr

-- Ordered set insertion ignores duplicate rooms.
def insertRoom (r : Room) : List Room → List Room
  | [] => [r]
  | x :: xs =>
    if r = x then x :: xs
    else if r.size < x.size ∨ (r.size = x.size ∧ r.start < x.start) then r :: x :: xs
    else x :: insertRoom r xs

def give (b : Bucket) (r : Room) : Bucket :=
  if r.start + r.size < bound then
    ⟨insertRoom r b.rooms,if b.miss.any (invalidate r) then none else b.miss⟩
  else b

def candidates (q : Request) (rooms : List Room) :=
  (rooms.filter (fun r => eligible r q)).take limit

def scan (q : Request) (rooms : List Room) :=
  (candidates q rooms).findSome? (place q)

def Valid (b : Bucket) := ∀ q, b.miss = some q → scan q b.rooms = none

private theorem small_insert {r : Room} {q : Request} (small : r.size < q.size) (xs : List Room) :
    (insertRoom r xs).filter (fun s => eligible s q) = xs.filter (fun s => eligible s q) := by
  have no : eligible r q = false := by simp [eligible,small]
  induction xs with
  | nil => simp [insertRoom,no]
  | cons x xs ih =>
    rw [insertRoom]
    split
    · rfl
    split <;> simp only [List.filter_cons,no,ih,Bool.false_eq_true,↓reduceIte]

theorem give_valid {b : Bucket} (h : Valid b) (r : Room) : Valid (give b r) := by
  intro q eq
  unfold give at eq ⊢
  split
  · split at eq
    · dsimp at eq ⊢
      split at eq
      · contradiction
      rename_i no
      rw [eq] at no
      have small : r.size < q.size := by simpa [invalidate] using no
      unfold scan candidates
      rw [small_insert small]
      exact h q eq
    · contradiction
  · split at eq
    · contradiction
    exact h q eq

-- The ordered set minimum is tried before the bounded iterator.
def search (q : Request) (xs : List Room) :=
  match xs with
  | [] => none
  | x :: _ =>
    match place q x with
    | some s => some s
    | none => scan q xs

theorem search_eq (q : Request) (xs : List Room) : search q xs = scan q xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [search]
    cases h : place q x with
    | none => rfl
    | some s =>
      have yes : eligible x q = true := by
        unfold place at h
        split at h
        · contradiction
        simp [eligible]; omega
      simp [scan,candidates,yes,limit,h]

def take (b : Bucket) (q : Request) : Option Cut × Bucket :=
  if b.miss = some q then (none,b)
  else if b.rooms.isEmpty then (none,b)
  else match search q b.rooms with
    | none => (none,{ b with miss := some q })
    | some s =>
      let rest := b.rooms.erase s.source
      (some s,⟨if retain s.tail then insertRoom s.tail rest else rest,none⟩)

theorem take_exact {b : Bucket} (valid : Valid b) (q : Request) :
    (take b q).1 = scan q b.rooms ∧ Valid (take b q).2 := by
  rw [take]
  split
  · rename_i hit
    exact ⟨(valid q hit).symm,valid⟩
  split
  · rename_i empty
    exact ⟨by rw [List.isEmpty_iff.mp empty]; rfl,valid⟩
  rw [search_eq]
  cases h : scan q b.rooms with
  | none =>
    refine ⟨rfl,fun x eq => ?_⟩
    cases eq
    exact h
  | some s => exact ⟨rfl,by intro x eq; contradiction⟩

-- Kinds are supplied in request order. A hit stops the search, a miss
-- leaves the room list unchanged and may refresh the cached miss.
def own (q : Request) : List Bucket → Option Cut × List Bucket
  | [] => (none,[])
  | b :: bs =>
    let (result,after) := take b q
    match result with
    | some s => (some s,after :: bs)
    | none =>
      let (hit,rest) := own q bs
      (hit,after :: rest)

private theorem find_append (q : Request) (xs ys : List Room) :
    (xs ++ ys).findSome? (place q) =
      match xs.findSome? (place q) with
      | none => ys.findSome? (place q)
      | some s => some s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : place q x <;> simp [List.findSome?,h,ih]

theorem own_eq (q : Request) (bs : List Bucket) (ok : ∀ b ∈ bs, Valid b) :
    (own q bs).1 = (bs.flatMap fun b => candidates q b.rooms).findSome? (place q) ∧
    ∀ b ∈ (own q bs).2, Valid b := by
  induction bs with
  | nil => simp [own]
  | cons b bs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨chosen,valid⟩ := take_exact ok.1 q
    obtain ⟨rest,validRest⟩ := ih ok.2
    rw [own,List.flatMap_cons,find_append]
    unfold scan at chosen
    rw [← chosen]
    cases h : take b q with
    | mk res after =>
      rw [h] at valid
      cases res
      · exact ⟨rest,List.forall_mem_cons.mpr ⟨valid,validRest⟩⟩
      · exact ⟨rfl,List.forall_mem_cons.mpr ⟨valid,ok.2⟩⟩

def pool (bytes : Bool) (q : Request) (bs : List Bucket) :=
  if bypass bytes q.size then [] else bs.flatMap fun b => candidates q b.rooms

def attempt (bytes : Bool) (q : Request) (bs : List Bucket) :=
  if bypass bytes q.size then (none,bs) else own q bs

def allocate (bytes : Bool) (q : Request) (bs : List Bucket) (c : Cursor) :=
  match (attempt bytes q bs).1 with
  | some s => (some s.base,c)
  | none => append c q

def Miss (q : Request) (xs : List Room) :=
  ∀ r ∈ xs, ¬ Fits r.start (r.start + r.size) q

def Ready (bs : List Bucket) :=
  ∀ b ∈ bs, Valid b ∧ ∀ r ∈ b.rooms, r.start + r.size < bound

private theorem first_cut (q : Request) (xs : List Room)
    (ok : ∀ r ∈ xs, r.start + r.size < bound) :
    match xs.findSome? (place q) with
    | none => Miss q xs
    | some s => ∃ pre post, xs = pre ++ s.source :: post ∧ Miss q pre ∧ Safe q s.source s := by
  induction xs with
  | nil => simp [Miss,List.findSome?]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    cases h : place q x with
    | none =>
      have miss := (room_exact _ _ ok.1).mp h
      have step := ih ok.2
      simp only [List.findSome?,h]
      cases e : xs.findSome? (place q) <;> rw [e] at step
      · exact List.forall_mem_cons.mpr ⟨miss,step⟩
      · obtain ⟨pre,post,eq,before,safe⟩ := step
        exact ⟨x :: pre,post,by rw [eq]; rfl,List.forall_mem_cons.mpr ⟨miss,before⟩,safe⟩
    | some s =>
      have safe := room_safe ok.1 h
      simp only [List.findSome?,h]
      exact ⟨[],xs,by simp [safe.1],by simp [Miss],safe.1.symm ▸ safe⟩

/-- Laying out a non-pinned contribution that reaches this decision always
picks the first fitting room of the ordered bounded searches. A miss says
nothing about eligible rooms beyond that budget. -/
theorem choice (bytes : Bool) (q : Request) (bs : List Bucket) (ok : Ready bs) :
    match (attempt bytes q bs).1 with
    | none => Miss q (pool bytes q bs)
    | some s => ∃ pre post, pool bytes q bs = pre ++ s.source :: post ∧
        Miss q pre ∧ Safe q s.source s := by
  unfold attempt pool
  by_cases skip : bypass bytes q.size = true
  · simp [skip,Miss]
  rw [ite_eq_right skip,ite_eq_right skip,(own_eq q bs (fun b m => (ok b m).1)).1]
  apply first_cut
  intro r mem
  obtain ⟨b,bm,rm⟩ := List.mem_flatMap.mp mem
  exact (ok b bm).2 r (List.mem_filter.mp (List.mem_of_mem_take rm)).1

/-- Refusal means no allowed old room and no aligned reservation in
the unused patch segment. It leaves the cursor unchanged. -/
theorem refusal (bytes : Bool) (q : Request) (bs : List Bucket) (ok : Ready bs)
    (c : Cursor) (valid : c.next ≤ c.stop) (endOK : c.stop < bound) :
    ((allocate bytes q bs c).1 = none ↔
      Miss q (pool bytes q bs) ∧ ¬ Fits c.next c.stop q) ∧
    ((allocate bytes q bs c).1 = none → (allocate bytes q bs c).2 = c) := by
  have witness := choice bytes q bs ok
  unfold allocate
  cases h : (attempt bytes q bs).1 <;> rw [h] at witness
  · change Miss q (pool bytes q bs) at witness
    simp only [cursor_exact q c valid endOK,witness,true_and,iff_self]
    intro no
    have safe := cursor_safe q c valid endOK
    have bad := (cursor_exact q c valid endOK).mpr no
    cases eq : append c q with
    | mk found next =>
      rw [eq] at safe bad
      cases found
      · exact safe
      · contradiction
  · obtain ⟨pre,post,eq,_,_,⟨lo,d,_⟩,tail,finish⟩ := witness
    refine ⟨⟨by intro; contradiction,fun ⟨miss,_⟩ => ?_⟩,by intro; contradiction⟩
    exact False.elim (miss _ (by rw [eq]; exact List.mem_append.mpr (.inr (by simp)))
      ⟨_,lo,d,by omega⟩)

private def Bounded (xs : List Room) := ∀ r ∈ xs, r.start + r.size < bound

private theorem insert_bounded {r : Room} (ok : r.start + r.size < bound) (xs : List Room)
    (h : Bounded xs) : Bounded (insertRoom r xs) := by
  induction xs with
  | nil => exact List.forall_mem_cons.mpr ⟨ok,h⟩
  | cons x xs ih =>
    rw [insertRoom]
    split
    · exact h
    split
    · exact List.forall_mem_cons.mpr ⟨ok,h⟩
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

theorem give_ready {b : Bucket} (h : Ready [b]) (r : Room) : Ready [give b r] := by
  obtain ⟨valid,cap⟩ := h b (by simp)
  intro a mem
  cases List.mem_singleton.mp mem
  refine ⟨give_valid valid r,?_⟩
  unfold give
  split
  · exact insert_bounded (by assumption) b.rooms cap
  · exact cap

private theorem take_bounded {b : Bucket} (h : Bounded b.rooms) (q : Request) :
    Bounded (take b q).2.rooms := by
  rw [take]
  split
  · exact h
  split
  · exact h
  rw [search_eq]
  have ready : Bounded (candidates q b.rooms) :=
    fun _ m => h _ (List.mem_filter.mp (List.mem_of_mem_take m)).1
  have safe := first_cut q _ ready
  cases found : scan q b.rooms with
  | none => exact h
  | some s =>
    unfold scan at found
    rw [found] at safe
    obtain ⟨_,_,eq,_,_,_,_,finish⟩ := safe
    have source := ready s.source (by rw [eq]; simp)
    have rest : Bounded (b.rooms.erase s.source) :=
      fun _ m => h _ (List.mem_of_mem_erase m)
    dsimp only
    split
    · exact insert_bounded (by omega) _ rest
    · exact rest

/-- Cached-miss correctness and representable exclusive ends are
inductive. No assumption of successful requests is needed. -/
theorem attempt_ready (bytes : Bool) (q : Request) (bs : List Bucket) (h : Ready bs) :
    Ready (attempt bytes q bs).2 := by
  unfold attempt
  split
  · exact h
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨⟨valid,cap⟩,tail⟩ := List.forall_mem_cons.mp h
    have after := And.intro (take_exact valid q).2 (take_bounded cap q)
    rw [own]
    cases v : take b q with
    | mk hit next =>
      rw [v] at after
      cases hit
      · exact List.forall_mem_cons.mpr ⟨after,ih tail⟩
      · exact List.forall_mem_cons.mpr ⟨after,tail⟩

end LinkAllocation
