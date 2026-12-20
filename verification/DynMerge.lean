import DynTlsLayout
import DynMergeRust

/-! From ordered input claims to packed output sections. Coordinates are relative
to the start of the output section until the address assignment pass. -/
namespace Relr.Dynamic.Merge

structure Input where
  file : Nat
  index : Nat
  name : Name
  flags : Nat
  kind : Nat
  align : Nat
  size : Nat
  deleted : Nat := 0
  off : Nat := 0
  deriving DecidableEq, Repr

inductive Order where
  | keep | byName | byAlign | byNameAlign | byAlignName | reverseName
  deriving DecidableEq, Repr

structure Rule where
  pattern : Name
  exact : Bool
  out : Option Name
  order : Order
  deriving DecidableEq, Repr

def Rule.claim (r : Rule) (s : Input) :=
  if r.exact then s.name == r.pattern else r.pattern.isPrefixOf s.name

def builtin (lld : Bool) (name : Name) :=
  if lld && (str ".gnu.linkonce.").isPrefixOf name then name
  else if lld && dotted (str ".ltext") name then str ".ltext"
  else if lld && dotted (str ".bss.rel.ro") name then str ".bss.rel.ro"
  else if lld && (dotted (str ".sbss") name || name == str ".scommon") then str ".sbss"
  else if lld && dotted (str ".sdata") name then str ".sdata"
  else if !lld && name == str ".stub" then str ".text"
  else if !lld && (str ".gnu_extab").isPrefixOf name then str ".gnu_extab"
  else if !lld && ((str ".debug_line.").isPrefixOf name || name == str ".debug_line_end")
    then str ".debug_line"
  else Rust.canonical name

def groupRank (name : Name) : Nat :=
  if ((str ".text.").isPrefixOf name && (str "_unlikely").isSuffixOf name) ||
      dotted (str ".text.unlikely") name then 0
  else if dotted (str ".text.exit") name then 1
  else if dotted (str ".text.startup") name then 2
  else if dotted (str ".text.hot") name then 3
  else if (str ".text.sorted.").isPrefixOf name then 4
  else 5

def winner (rs : List Rule) (s : Input) := rs.find? (fun r => r.claim s)

theorem first (rs : List Rule) (s : Input) (r : Rule) :
    winner rs s = some r ↔ r.claim s ∧ ∃ pre post, rs = pre ++ r::post ∧
      ∀ x ∈ pre, x.claim s = false := by
  induction rs with
  | nil => simp [winner]
  | cons a rs ih =>
    constructor
    · intro h
      cases e : a.claim s with
      | true =>
        have eq : a = r := by simpa [winner,e] using h
        subst a
        exact ⟨e,[],rs,rfl,by simp⟩
      | false =>
        obtain ⟨hit,pre,post,order,no⟩ := ih.mp (by simpa [winner,e] using h)
        exact ⟨hit,a::pre,post,by simp [order],List.forall_mem_cons.mpr ⟨e,no⟩⟩
    · rintro ⟨hit,pre,post,order,no⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at order
        simp [winner,order.1,hit]
      | cons b pre =>
        simp only [List.cons_append,List.cons.injEq] at order
        obtain ⟨no1,no2⟩ := List.forall_mem_cons.mp no
        have h := ih.mpr ⟨hit,pre,post,order.2,no2⟩
        simpa [winner,order.1,no1] using h

structure Claim where
  input : Input
  out : Name
  priority : Nat
  order : Order
  deriving DecidableEq, Repr

def route (lld : Bool) (rs : List Rule) (s : Input) : Option Claim :=
  match winner rs s with
  | some r => r.out.map fun n => ⟨s,n,rs.idxOf r,r.order⟩
  | none =>
    let name := if rs.isEmpty then builtin lld s.name else s.name
    some ⟨s,name,if rs.isEmpty && !lld then groupRank s.name else rs.length,.keep⟩

theorem discard (lld : Bool) (rs : List Rule) (s : Input) :
    route lld rs s = none ↔ ∃ r, winner rs s = some r ∧ r.out = none := by
  cases h : winner rs s <;> simp [route,h]

def compareInputs (k : Order) (a b : Input) : Bool :=
  match k with
  | .keep => true
  | .byName => a.name ≤ b.name
  | .reverseName => b.name ≤ a.name
  | .byAlign => b.align ≤ a.align
  | .byAlignName => b.align < a.align || (b.align == a.align && a.name ≤ b.name)
  | .byNameAlign => decide (a.name < b.name) || (b.name == a.name && b.align ≤ a.align)

def before (a b : Claim) :=
  a.priority < b.priority ||
    (a.priority == b.priority && compareInputs a.order a.input b.input)

section Sorting
variable {α : Type} (le : α → α → Bool)

def insertBy (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y::insertBy x ys

def stable : List α → List α
  | [] => []
  | x::xs => insertBy le x (stable xs)

private theorem inserted (x : α) (xs : List α) : (insertBy le x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insertBy]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

theorem permuted (xs : List α) : (stable le xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (inserted le x _).trans (ih.cons x)

theorem ordered (xs : List α) (total : ∀ a b, le a b ∨ le b a)
    (trans : ∀ a b c, le a b → le b c → le a c) :
    (stable le xs).Pairwise (fun a b => le a b) := by
  have aux (x : α) (ys : List α) (ord : ys.Pairwise (fun a b => le a b)) :
      (insertBy le x ys).Pairwise (fun a b => le a b) := by
    induction ys with
    | nil => simp [insertBy]
    | cons y ys ih =>
      obtain ⟨low,tail⟩ := List.pairwise_cons.mp ord
      rw [insertBy]
      split
      · rename_i h
        exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
          ⟨h,fun z hz => trans x y z h (low z hz)⟩,ord⟩
      · rename_i h
        refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro z hz
        rcases List.mem_cons.mp ((inserted le x ys).mem_iff.mp hz) with e|m
        · subst z; exact (total x y).resolve_left h
        · exact low z m
  induction xs with
  | nil => simp [stable]
  | cons x xs ih => exact aux _ _ ih

theorem ties (p : α → Bool) (tie : ∀ a b, p a → p b → le a b) (xs : List α) :
    (stable le xs).filter p = xs.filter p := by
  have aux (x : α) (ys : List α) :
      (insertBy le x ys).filter p = (x::ys).filter p := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [insertBy]
      split
      · rfl
      · rename_i h
        rw [List.filter_cons,ih]
        cases a : p x <;> cases b : p y <;> simp [a,b]
        exact False.elim (h (tie x y a b))
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [stable,aux,List.filter_cons,ih,← List.filter_cons]

end Sorting

/-- Grouping by the first appearance of each output key. -/
def distinct : List Name → List Name
  | [] => []
  | n::ns => n :: (distinct ns).filter (· != n)

theorem keys (ns : List Name) : (distinct ns).Nodup ∧ ∀ n, n ∈ distinct ns ↔ n ∈ ns := by
  induction ns with
  | nil => simp [distinct]
  | cons n ns ih =>
    rw [distinct]
    refine ⟨List.nodup_cons.mpr ⟨by simp,ih.1.filter _⟩,?_⟩
    intro x
    by_cases h : x = n <;> simp [h,ih.2]

def bucket (xs : List Claim) (n : Name) := stable before (xs.filter (·.out == n))

theorem members (xs : List Claim) (n : Name) (x : Claim) :
    x ∈ bucket xs n ↔ x ∈ xs ∧ x.out = n := by
  simp [bucket,(permuted before _).mem_iff]

theorem partition (xs : List Claim) (ns : List Name) (nodup : ns.Nodup)
    (cover : ∀ x ∈ xs, x.out ∈ ns) : (ns.flatMap (bucket xs)).Perm xs := by
  induction ns generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .refl _
    | cons x xs => exact False.elim (by simpa using cover x (by simp))
  | cons n ns ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    let rest := xs.filter (fun x => !(x.out == n))
    have c : ∀ x ∈ rest, x.out ∈ ns := by
      intro x hx
      obtain ⟨m,ne⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (cover x m)).resolve_left (by simpa using ne)
    have eq : ns.flatMap (bucket xs) = ns.flatMap (bucket rest) := by
      unfold List.flatMap
      congr 1
      apply List.map_congr_left
      intro k hk
      unfold bucket
      dsimp only [rest]
      rw [List.filter_filter]
      congr 2
      funext x
      by_cases h : x.out = k
      · have ne : k ≠ n := by intro e; apply fresh; simpa [e] using hk
        simp [h,ne]
      · simp [h]
    rw [List.flatMap_cons,eq]
    exact ((permuted before _).append (ih _ nd c)).trans (List.filter_append_perm _ _)


structure Slot where
  claim : Claim
  start : Nat
  deriving DecidableEq, Repr

def Claim.len (x : Claim) := Rust.bytes x.input.size x.input.deleted

def Claim.room (x : Claim) (inc : Bool) :=
  if inc then Rust.room x.input.kind x.input.flags x.out x.len else x.len

theorem reserve (n : Nat) : n ≤ Rust.reserve n := by
  unfold Rust.reserve
  split
  · exact Nat.le_refl _
  · have h := Nat.lt_log2_self (n := n+n/2+48-1)
    rw [Nat.pow_succ] at h
    dsimp only
    split <;> omega

theorem space (x : Claim) (inc : Bool) : x.len ≤ x.room inc := by
  unfold Claim.room Rust.room
  split
  · split
    · exact reserve _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

open TlsLayout.Mir in
def start (p : Nat) (x : Claim) := roundUp p x.input.align

def next (inc : Bool) (p : Nat) (x : Claim) := Rust.advance (start p x) (x.room inc)

def pack (inc : Bool) : Nat → List Claim → List Slot
  | _,[] => []
  | p,x::xs => ⟨x,start p x⟩ :: pack inc (next inc p x) xs

def size (inc : Bool) (p : Nat) (xs : List Claim) := xs.foldl (next inc) p

def valid (inc : Bool) : Nat → List Claim → Bool
  | p,[] => p < 2^64
  | p,x::xs =>
    x.input.align == 2^x.input.align.log2 && x.input.align < 2^64 &&
    x.input.deleted ≤ x.input.size && x.input.size < 2^64 &&
    p + (x.input.align-1) < 2^64 && valid inc (next inc p x) xs

theorem origins (inc : Bool) (p : Nat) (xs : List Claim) : (pack inc p xs).map Slot.claim = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [pack,ih]

theorem aligned {inc : Bool} {p : Nat} {x : Claim} {xs : List Claim}
    (ok : valid inc p (x::xs)) :
    p ≤ start p x ∧ start p x % x.input.align = 0 ∧
    (∀ q, p ≤ q → q % x.input.align = 0 → start p x ≤ q) ∧
    valid inc (next inc p x) xs := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,_⟩,_⟩,_⟩,w⟩,v⟩ := ok
  have h := TlsLayout.placement ⟨p,0,0,0,0,x.input.align⟩ (n := x.input.align.log2) a w
  exact ⟨h.1,h.2.2.1,h.2.2.2.2,v⟩

theorem extent {inc : Bool} {p : Nat} {xs : List Claim} (ok : valid inc p xs) :
    p ≤ size inc p xs ∧ size inc p xs < 2^64 ∧
    ∀ r ∈ pack inc p xs, p ≤ r.start ∧ r.start % r.claim.input.align = 0 ∧
    r.start + r.claim.len ≤ size inc p xs := by
  induction xs generalizing p with
  | nil => simpa [size,pack,valid] using ok
  | cons x xs ih =>
    obtain ⟨low,al,_,v⟩ := aligned ok
    obtain ⟨last,bound,rows⟩ := ih v
    have step : start p x + x.len ≤ next inc p x := Nat.add_le_add_left (space x inc) _
    rw [pack,List.forall_mem_cons]
    exact ⟨by change p ≤ size inc (next inc p x) xs; omega,bound,
      ⟨low,al,Nat.le_trans step last⟩,fun r hr =>
        ⟨Nat.le_trans (by omega) (rows r hr).1,(rows r hr).2⟩⟩

theorem disjoint {inc : Bool} {p : Nat} {xs : List Claim} (ok : valid inc p xs) :
    (pack inc p xs).Pairwise (fun a b => a.start + a.claim.len ≤ b.start) := by
  induction xs generalizing p with
  | nil => simp [pack]
  | cons x xs ih =>
    obtain ⟨_,_,_,v⟩ := aligned ok
    refine List.pairwise_cons.mpr ⟨?_,ih v⟩
    intro r hr
    exact Nat.le_trans (Nat.add_le_add_left (space x inc) _) ((extent v).2.2 r hr).1

def alignment (xs : List Claim) : Nat := xs.foldr (fun x a => max x.input.align a) 1

theorem maximum (xs : List Claim) (a : Nat) :
    alignment xs ≤ a ↔ 1 ≤ a ∧ ∀ x ∈ xs, x.input.align ≤ a := by
  induction xs with
  | nil => simp [alignment]
  | cons x xs ih =>
    change max x.input.align (alignment xs) ≤ a ↔ _
    rw [List.forall_mem_cons,Nat.max_le,ih]
    exact and_left_comm

def classify (rs : List Rule) (name : Name) (xs : List Claim) :=
  match rs.find? (fun r => r.out == some name) with
  | some rule => rs.idxOf rule
  | none =>
    let flags := xs.foldl (fun (f : Nat) (x : Claim) => f ||| x.input.flags) 0
    let kind := if xs.all (·.input.kind == 8) then 8 else 1
    rs.length + Rust.rank name flags kind

def bins (rs : List Rule) (xs : List Claim) :=
  let key := fun name => classify rs name (bucket xs name)
  stable (fun a b => decide (key a ≤ key b)) (distinct (xs.map Claim.out))

theorem bins_ordered (rs : List Rule) (xs : List Claim) :
    (bins rs xs).Pairwise (fun a b =>
      classify rs a (bucket xs a) ≤ classify rs b (bucket xs b)) := by
  unfold bins
  dsimp only
  simpa using ordered (fun a b => decide (classify rs a (bucket xs a) ≤
    classify rs b (bucket xs b))) (distinct (xs.map Claim.out))
      (by intro a b; simp; omega)
      (by intro a b c; simp; omega)

/-- Every selected contribution, with its original occurrence count. -/
theorem complete (inc : Bool) (rs : List Rule) (xs : List Claim) :
    ((bins rs xs).flatMap fun n => (pack inc 0 (bucket xs n)).map Slot.claim).Perm xs := by
  simp only [origins]
  have hp : (bins rs xs).Perm (distinct (xs.map Claim.out)) := permuted _ _
  obtain ⟨nd,cover⟩ := keys (xs.map Claim.out)
  apply partition _ _ (hp.symm.nodup nd)
  intro x hx
  exact hp.mem_iff.mpr ((cover _).mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))


/-- The maximum of a list of powers of two is divisible by each contributor's
alignment. This is what makes rebasing a placed input or a packed chunk safe. -/
theorem rebasing {inc : Bool} {xs : List Claim} {v p : Nat}
    (ok : valid inc p xs) (base : v % alignment xs = 0) {r : Slot}
    (present : r ∈ pack inc p xs) :
    (v+r.start) % r.claim.input.align = 0 := by
  have pow (q : Nat) (ys : List Claim) (good : valid inc q ys) :
      (∃ n, alignment ys = 2^n) ∧ ∀ x ∈ ys, x.input.align = 2^x.input.align.log2 := by
    induction ys generalizing q with
    | nil => exact ⟨⟨0,rfl⟩,by simp⟩
    | cons y ys ih =>
      have tail := ih _ (aligned good).2.2.2
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at good
      have e := good.1.1.1.1.1
      refine ⟨?_,List.forall_mem_cons.mpr ⟨e,tail.2⟩⟩
      change ∃ n, max y.input.align (alignment ys) = 2^n
      rcases Nat.le_total y.input.align (alignment ys) with lo|hi
      · rw [Nat.max_eq_right lo]; exact tail.1
      · rw [Nat.max_eq_left hi]; exact ⟨_,e⟩
  have hx : r.claim ∈ xs := by
    rw [← origins inc p xs]; exact List.mem_map_of_mem present
  have h := ((maximum xs _).mp (Nat.le_refl _)).2 r.claim hx
  obtain ⟨⟨n,a⟩,all⟩ := pow p xs ok
  have d : r.claim.input.align ∣ alignment xs := by
    rw [a,all r.claim hx] at h ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero base))
    (Nat.dvd_of_mod_eq_zero ((extent ok).2.2 r present).2.1))

/-- A checked total order including ties, even for a user-supplied comparator. -/
def inOrder {α : Type} (le : α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => xs.all (le x) && inOrder le xs

theorem checkedOrder {α : Type} (le : α → α → Bool) (xs : List α) :
    inOrder le xs ↔ xs.Pairwise (fun a b => le a b) := by
  induction xs with
  | nil => simp [inOrder]
  | cons x xs ih => simp [inOrder,List.pairwise_cons,ih]

end Relr.Dynamic.Merge
