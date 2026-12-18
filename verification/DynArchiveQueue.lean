import DynArchive
import DynArchiveQueueMir
/-! Order-independent publication and ordered arbitration of speculative
member claims. Rows retain their causes through all projections. -/
namespace Relr.Dynamic.Archive.Queue

abbrev Key := Nat
structure Entry where
  key : Key
  member : Nat
  why : Nat
  multi : Bool
  first : Bool
  blocked : Bool
  shadow : Bool
  hidden : Bool
  late : Bool
  expr : Bool
  upgrade : Bool
  definitions : List Key
  deriving Repr, DecidableEq

structure Fact where
  regular : Nat
  shared : Nat
  lld : Bool
  held : Bool
  reopen : Bool
  hiddenByDso : Bool
  dso : Bool
  conditional : Bool
  strongBefore : Bool
  sharedBefore : Bool

def state (e : Entry) (f : Fact) :=
  Mir.merge e.hidden e.upgrade f.lld f.regular (max f.regular f.shared)

def keep (e : Entry) (f : Fact) :=
  Mir.seed f.held e.expr (Mir.keeps e.hidden e.upgrade f.regular (state e f))
    e.hidden (f.regular == 2) f.reopen f.hiddenByDso f.dso f.lld f.conditional

theorem visibility (e : Entry) (f : Fact) : state e f =
    if e.hidden ∨ e.upgrade ∧ f.lld then f.regular else max f.regular f.shared := by
  cases a : e.hidden <;> cases b : e.upgrade <;> simp [state,a,b,Mir.merge]

theorem seed_filter (e : Entry) (f : Fact) :
    keep e f ↔ (¬f.held ∨ e.expr) ∧
      (Mir.keeps e.hidden e.upgrade f.regular (state e f) ∨
        e.hidden ∧ f.regular = 2 ∧ f.reopen) ∧
      ¬f.hiddenByDso ∧ ¬(f.dso ∧ ¬e.expr ∧ ¬f.lld ∧ f.conditional) := by
  unfold keep
  generalize Mir.keeps _ _ _ _ = kept
  cases e.expr <;> cases f.held <;> cases kept <;>
    cases f.dso <;> cases f.lld <;> simp [Mir.seed,and_assoc]

theorem seed_merge (runs : List (List Entry)) (facts : Entry → Fact) :
    (runs.bind fun xs => xs.filter (fun e => keep e (facts e))) =
      runs.join.filter (fun e => keep e (facts e)) := by
  induction runs with
  | nil => rfl
  | cons a runs ih => simp [List.filter_append,ih]

/-- A Real writer can use a relaxed load followed by a conditional store.
Other workers may raise the value between those operations. Even a stale
lower observation leads to a store of the greatest possible value. -/
theorem real_publication (observed current : Nat)
    (monotone : observed ≤ current) (bounded : current ≤ 3) :
    (if 3 > observed then 3 else current) = Mir.publish current 3 := by
  unfold Mir.publish
  split <;> omega

/-- One logical update per definition (including a second event for
a default version's plain alias). Events may be interleaved freely. -/
abbrev Event := Key × Nat

def write (k : Key) (v : Nat) (e : Event) :=
  if e.1 == k then Mir.publish v e.2 else v

theorem exchange (k : Key) (v : Nat) (a b : Event) :
    write k (write k v a) b = write k (write k v b) a := by
  unfold write Mir.publish
  split <;> split <;> simp_all <;> omega

theorem workers (k : Key) (xs ys : List Event) (order : xs.Perm ys) (v : Nat) :
    xs.foldl (write k) v = ys.foldl (write k) v := by
  induction order generalizing v with
  | nil => rfl
  | cons a _ ih => exact ih _
  | swap a b rest => simp only [List.foldl_cons,exchange k v a b]
  | trans _ _ i j => exact (i _).trans (j _)

theorem no_loss (k : Key) (xs : List Event) (v d : Nat) :
    d ≤ xs.foldl (write k) v ↔ d ≤ v ∨ ∃ e ∈ xs, e.1 = k ∧ d ≤ e.2 := by
  induction xs generalizing v with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp only [write,Mir.publish,List.exists_mem_cons]
    have mx : d ≤ max v a.2 ↔ d ≤ v ∨ d ≤ a.2 := by omega
    by_cases h : a.1 = k <;> simp [h,or_assoc,mx]

/-- An interleaving that invalidates a load followed by a conditional
store, even though both threads only attempted promotions. -/
theorem split_store_loss :
    let initial := 0
    let strong := if 3 > initial then 3 else initial
    let weak := if 1 > initial then 1 else strong
    weak < Mir.publish (Mir.publish initial 3) 1 := by decide

structure Claim where
  member : Nat
  lld : Bool

structure Snapshot where
  owners : Key → Option Claim
  live : Nat → Bool

def admits (s : Snapshot) (e : Entry) :=
  let prior := (s.owners e.key).getD ⟨e.member,false⟩
  Mir.admits e.upgrade e.multi (prior.member == e.member) prior.lld
    (Mir.scan e.upgrade e.multi e.first)

theorem admission (s : Snapshot) (e : Entry) :
    admits s e ↔ e.upgrade ∨ ¬e.multi ∨
      ∀ c, s.owners e.key = some c → c.member = e.member ∨ (c.lld ∧ e.first) := by
  cases h : s.owners e.key <;> cases u : e.upgrade <;> cases m : e.multi <;>
    simp [admits,h,u,m,Mir.admits,Mir.scan]

def settle (e : Entry) (f : Fact) :=
  Mir.settled e.blocked e.shadow e.late e.expr (state e f != 0)

def eligible (s : Snapshot) (e : Entry) (f : Fact) :=
  Archive.Mir.commit e.upgrade true (Mir.prior f.strongBefore f.lld f.sharedBefore)
    (state e f == 2) (settle e f) true (s.live e.member) false (admits s e)

theorem gate (s : Snapshot) (e : Entry) (f : Fact) :
    eligible s e f ↔ ¬s.live e.member ∧ admits s e ∧
      (if e.upgrade then ¬f.strongBefore ∧ (f.lld ∨ ¬f.sharedBefore) ∧ state e f = 2
       else ¬e.blocked ∧ ¬e.shadow ∧ ((e.late ∨ e.expr) → state e f = 0)) := by
  unfold eligible
  rw [Archive.serial]
  cases e.upgrade <;> cases f.lld <;> cases late : e.late <;> cases x : e.expr <;>
    simp [Mir.prior,settle,Mir.settled,and_assoc,or_imp,late,x]

/-- A granted claim records the winner of a contested key. Other
provided names are installed only when vacant, as in claim_names. -/
def install (s : Snapshot) (e : Entry) : Snapshot :=
  ⟨fun k =>
    if e.multi && !e.upgrade && k == e.key then
      match s.owners k with
      | some old => if old.member == e.member then some old else some ⟨e.member,false⟩
      | none => some ⟨e.member,false⟩
    else if e.definitions.contains k then
      (s.owners k).orElse (fun _ => some ⟨e.member,!Mir.scan e.upgrade e.multi e.first⟩)
    else s.owners k,
   fun i => i == e.member || s.live i⟩

theorem live (s : Snapshot) (e : Entry) (i : Nat) :
    (install s e).live i ↔ i = e.member ∨ s.live i := by simp [install]

def serial (facts : Entry → Fact) : Snapshot → List Entry → List Entry
  | _,[] => []
  | s,e::es => if eligible s e (facts e) then e::serial facts (install s e) es else serial facts s es

def tentative (snap : Snapshot) (facts : Entry → Fact) (e : Entry) :=
  Mir.tentative (settle e (facts e)) (snap.live e.member)

def arbitrate : Snapshot → List Entry → List Entry
  | _,[] => []
  | s,e::es => if Mir.claim (s.live e.member) (admits s e) then
      e::arbitrate (install s e) es else arbitrate s es

/-- A segment before the next COMMON upgrade. Late and script
references must retain their settled decision throughout this segment. -/
theorem segment (s snap : Snapshot) (facts current : Entry → Fact) (xs : List Entry)
    (prior : ∀ i, snap.live i → s.live i)
    (plain : ∀ e ∈ xs, e.upgrade = false)
    (fixed : ∀ e ∈ xs, settle e (facts e) = settle e (current e)) :
    arbitrate s (xs.filter (tentative snap facts)) = serial current s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,rest⟩ := List.forall_mem_cons.mp plain
    obtain ⟨eq,tail⟩ := List.forall_mem_cons.mp fixed
    have next : ∀ i, snap.live i → (install s e).live i :=
      fun i h => (live s e i).mpr (.inr (prior i h))
    have ih1 := ih s prior rest tail
    have ih2 := ih (install s e) next rest tail
    rw [List.filter_cons,serial]
    have gateEq : eligible s e (current e) =
        (tentative snap facts e && Mir.claim (s.live e.member) (admits s e)) := by
      have prev := prior e.member
      unfold eligible tentative
      rw [eq,u]
      cases a : snap.live e.member <;> cases b : s.live e.member <;>
        simp [Archive.Mir.commit,Mir.tentative,Mir.claim] at prev ⊢ <;>
        try contradiction
      exact False.elim (by have bad := prev a; rw [b] at bad; contradiction)
    rw [gateEq]
    cases tentative snap facts e <;> simp [arbitrate,ih1,ih2]

/-- References discovered with the segment snapshot are filtered by
the earliest claim index publishing each definition. -/
def earliest (key : Key) (limit : Nat) (defs : List (Key × Nat)) :=
  defs.foldl (fun prior d => if d.1 == key then min prior d.2 else prior) limit

theorem retain_exact (key : Key) (limit i : Nat) (defs : List (Key × Nat)) :
    Mir.retain (earliest key limit defs) i ↔ i < limit ∧
      ∀ d ∈ defs, d.1 = key → i < d.2 := by
  induction defs generalizing limit with
  | nil => simp [earliest,Mir.retain]
  | cons d ds ih =>
    change Mir.retain (earliest key (if d.1 == key then min limit d.2 else limit) ds) i ↔ _
    rw [ih,List.forall_mem_cons]
    have h : i < min limit d.2 ↔ i < limit ∧ i < d.2 := by omega
    by_cases e : d.1 = key <;> simp [h,e,and_assoc]

theorem filtered_references (defs workerOrder : List (Key × Nat)) (i n : Nat)
    (inside : i < n) (perm : workerOrder.Perm defs) (rows : List Entry) :
    rows.filter (fun e => Mir.retain (earliest e.key n workerOrder) i) =
      rows.filter (fun e => !(defs.any fun d => d.1 == e.key && d.2 ≤ i)) := by
  have eq : (fun e : Entry => Mir.retain (earliest e.key n workerOrder) i) =
      (fun e => !(defs.any fun d => d.1 == e.key && d.2 ≤ i)) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp [retain_exact,inside,perm.mem_iff,← Bool.not_eq_true,List.any_eq_true]
  rw [eq]


/-- The worker snapshot and serial fold may see different definition
tables for each reference. Plain, non-late member references make the
settled decision independent of either table. -/
theorem ordinary (s : Snapshot) (before after : Entry → Fact) (xs : List Entry)
    (plain : ∀ e ∈ xs, e.upgrade = false ∧ e.late = false ∧ e.expr = false) :
    arbitrate s (xs.filter (tentative s before)) = serial after s xs := by
  refine segment s s before after xs (fun _ h => h) (fun e mem => (plain e mem).1) ?_
  intro e mem
  obtain ⟨_,late,expr⟩ := plain e mem
  simp [settle,Mir.settled,late,expr]

theorem fresh (s : Snapshot) (xs : List Entry) (k : Nat) (prior : s.live k) :
    k ∉ (arbitrate s xs).map Entry.member := by
  induction xs generalizing s with
  | nil => simp [arbitrate]
  | cons e es ih =>
    rw [arbitrate]
    split
    · rename_i claim
      have notLive : s.live e.member = false := by
        cases h : s.live e.member <;> simp_all [Mir.claim]
      have ne : k ≠ e.member := fun eq => by subst k; simp_all
      exact List.not_mem_cons_of_ne_of_not_mem ne
        (ih _ ((live _ _ _).mpr (.inr prior)))
    · exact ih s prior

theorem one_claim (s : Snapshot) (xs : List Entry) :
    ((arbitrate s xs).map Entry.member).Nodup := by
  induction xs generalizing s with
  | nil => simp [arbitrate]
  | cons e es ih =>
    rw [arbitrate]
    split
    · exact List.nodup_cons.mpr ⟨fresh _ _ _ ((live _ _ _).mpr (.inl rfl)),ih _⟩
    · exact ih s
end Relr.Dynamic.Archive.Queue
