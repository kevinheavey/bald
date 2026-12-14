import LinkAdoptionMir
import LinkClosure

/-! The movement loop for stable, distinct direct ET_REL keys. The service
provides parse and placement outcomes, the caller supplies movement requests.
A refusal has no successor for this planner, including refusal after a push.
This projection says nothing about rollback of the Rust scratch vector. -/
namespace LinkAdoption

structure Env where
  image : Nat
  rust : Bool
  ordinary : Bool
  x86 : Bool
  pie : Bool
  dynamic : Bool
  complete : Bool
  direct : Bool
  required : List Nat
  size : Nat → Nat
  users : List Nat → Option (List Nat)

inductive Move where
  | addresses (keys : List Nat)
  | promote (key : Nat)

def Move.keys : Move → List Nat
  | .addresses ks => ks
  | .promote k => [k]

structure Round where
  move : Move
  oldError : Nat → Bool
  parseError : Nat → Bool

structure Objects where
  held : List Nat
  whole : List Nat

structure State extends Objects where
  rounds : Nat
  names : List Nat
  promotions : List Nat

def initial (o : Objects) : State := ⟨o,0,[],[]⟩

def request (c : Env) (s : State) (m : Move) : Mir.Request :=
  let promoted := match m with | .promote _ => true | _ => false
  Mir.request s.rounds promoted c.ordinary c.x86 c.pie c.dynamic
    (m.keys.any s.promotions.contains) c.complete c.direct (m.keys.any c.required.contains)

def promote (s : State) : Move → List Nat
  | .promote k => s.promotions ++ [k]
  | _ => s.promotions

def fresh (o : Objects) (us : List Nat) := us.filter (fun x => decide (x ∉ o.held))

def cost (c : Env) : List Nat → Nat
  | [] => 0
  | x :: xs => c.size x + cost c xs

theorem cost_append (c : Env) (xs ys : List Nat) :
    cost c (xs ++ ys) = cost c xs + cost c ys := by
  induction xs <;> simp [cost, *,Nat.add_assoc]

def budget (c : Env) (o : Objects) (us : List Nat) :=
  let more := fresh o us
  Mir.budget false (o.held.length + more.length) (cost c more + cost c o.held) c.image c.rust

theorem budget_exact (c : Env) (o : Objects) (us : List Nat) :
    budget c o us = .iterate ↔
      (o.held ++ fresh o us).length ≤ Mir.objects c.image c.rust ∧
      cost c (o.held ++ fresh o us) ≤ Mir.bytes c.image c.rust := by
  simp only [Bool.false_eq_true, if_false,budget,Mir.budget,Mir.tooLarge,decide_eq_true_eq,cost_append,List.length_append]
  split <;> simp <;> try omega

theorem object_ceiling (image : Nat) (rust : Bool) :
    64 ≤ Mir.objects image rust ∧ Mir.objects image rust ≤ 2048 := by
  unfold Mir.objects
  omega

def one (r : Round) (o : Objects) (x : Nat) : Option Objects :=
  match Mir.action (decide (x ∈ o.held ∧ x ∈ o.whole)) true (decide (x ∈ o.held))
      (r.oldError x) (r.parseError x) (o.held.length + 1) with
  | .skip => some o
  | .error => none
  | .replace => some {o with whole := x :: o.whole}
  | .append => some ⟨o.held ++ [x],x :: o.whole⟩

def consume (r : Round) (o : Objects) : List Nat → Option Objects
  | [] => if Mir.loop false false == .done then some o else none
  | x :: xs =>
    let result := one r o x
    if Mir.loop true result.isNone == .again then
      result.bind (fun next => consume r next xs)
    else none

theorem consume_cons (r : Round) (o : Objects) (x : Nat) (xs : List Nat) :
    consume r o (x :: xs) = (one r o x).bind (fun next => consume r next xs) := by
  rw [consume]
  cases one r o x <;> rfl

variable {r : Round} {o p : Objects} {x : Nat} {us : List Nat}

theorem one_success (ok : one r o x = some p) :
    p.held = (if x ∈ o.held then o.held else o.held ++ [x]) ∧
    ∀ k, k ∈ p.whole ↔ k = x ∨ k ∈ o.whole := by
  by_cases member : x ∈ o.held
  · by_cases done : x ∈ o.whole
    · simp [one,Mir.action,member,done] at ok
      cases ok
      simp only [member,if_true,true_and]
      exact fun _ => ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ done) id⟩
    · cases h : r.oldError x <;> simp [one,Mir.action,member,done,h] at ok
      cases ok
      simp [member]
  · cases h : r.oldError x <;> cases q : r.parseError x <;>
      simp [one,Mir.action,member,h,q] at ok
    by_cases over : 2048 < o.held.length + 1 <;> simp [over] at ok
    cases ok
    simp [member]

theorem consume_exact (ok : consume r o us = some p) (distinct : us.Nodup) :
    p.held = o.held ++ fresh o us ∧
    ∀ k, k ∈ p.whole ↔ k ∈ us ∨ k ∈ o.whole := by
  induction us generalizing o with
  | nil =>
    change some o = some p at ok
    cases ok
    simp [fresh]
  | cons x xs ih =>
    rw [consume_cons] at ok
    cases h : one r o x with
    | none => rw [h] at ok; contradiction
    | some q =>
      rw [h] at ok
      obtain ⟨held,whole⟩ := one_success h
      obtain ⟨final,all⟩ := ih ok (List.nodup_cons.mp distinct).2
      have rest : fresh q xs = fresh o xs := by
        apply List.filter_congr
        intro y mem
        have ne : y ≠ x := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ mem)
        rw [held]
        split <;> simp [ne]
      rw [rest,held] at final
      constructor
      · by_cases member : x ∈ o.held <;> simpa [fresh,List.filter_cons,member] using final
      · intro k
        rw [all,whole,List.mem_cons,or_assoc,or_left_comm]

def dependents (c : Env) (r : Round) (s : State) : Option Objects := do
  let users ← c.users (s.names ++ r.move.keys)
  if budget c s.toObjects users == .iterate then consume r s.toObjects users else none

def advance (c : Env) (s : State) (r : Round) : Option State := do
  if request c s r.move == .lookup then
    let after := dependents c r s
    let rounds ← Mir.finish s.rounds after.isNone
    let objects ← after
    return ⟨objects,rounds,s.names ++ r.move.keys,promote s r.move⟩
  else none

def run (c : Env) (s : State) : List Round → Option State
  | [] => some s
  | r :: rs => (advance c s r).bind fun next => run c next rs

variable {c : Env} {s t : State} {rs : List Round}

def allowed (c : Env) (s : State) (m : Move) : Prop :=
  s.rounds ≠ 3 ∧ (∀ k ∈ m.keys, k ∉ c.required) ∧
    match m with
    | .addresses _ => True
    | .promote k => c.ordinary ∧ c.x86 ∧ c.pie = false ∧ c.dynamic = false ∧
        k ∉ s.promotions ∧ c.complete ∧ c.direct

theorem request_exact (c : Env) (s : State) (m : Move) :
    request c s m = .lookup ↔ allowed c s m := by
  cases m with
  | addresses ks =>
    simp [request,Move.keys,Mir.request,allowed]
    split <;> simp_all
  | promote k =>
    by_cases hit : s.rounds = 3
    · simp [request,Mir.request,hit,allowed]
    simp [request,Move.keys,Mir.request,hit,allowed]
    repeat first | split | simp_all

theorem advance_exact :
    advance c s r = some t ↔
      allowed c s r.move ∧
      ∃ us, c.users (s.names ++ r.move.keys) = some us ∧
        budget c s.toObjects us = .iterate ∧
        consume r s.toObjects us = some t.toObjects ∧
        t.rounds = s.rounds + 1 ∧ t.names = s.names ++ r.move.keys ∧
        t.promotions = promote s r.move := by
  by_cases ask : request c s r.move = .lookup
  · have yes := (request_exact _ _ _).mp ask
    cases t with
    | mk obj n ns ps =>
      cases u : c.users (s.names ++ r.move.keys) with
      | none => simp [advance,dependents,ask,yes,u,Mir.finish]
      | some users =>
        by_cases fits : budget c s.toObjects users = .iterate
        · cases update : consume r s.toObjects users <;>
            simp [advance,dependents,ask,yes,u,Mir.finish,fits,update]
          intro _
          exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩,fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
        · simp [advance,dependents,ask,yes,u,Mir.finish,fits]
  · simp [advance,ask,← request_exact]

/-- After successfully consuming a movement, the measured object and
byte totals are exactly the cost of the resulting vector. A partial
placement upgraded to whole has no extra charge. -/
structure Fits (c : Env) (s : State) : Prop where
  objects : s.held.length ≤ Mir.objects c.image c.rust
  bytes : cost c s.held ≤ Mir.bytes c.image c.rust

def Distinct (c : Env) := ∀ keys us, c.users keys = some us → us.Nodup

theorem reached (ok : advance c s r = some t) (distinct : Distinct c) :
    Fits c t ∧ ∃ us, c.users t.names = some us ∧
      t.held = s.held ++ fresh s.toObjects us ∧
      ∀ k, k ∈ t.whole ↔ k ∈ us ∨ k ∈ s.whole := by
  obtain ⟨_,us,lookup,lim,used,_,keys,_⟩ := advance_exact.mp ok
  obtain ⟨held,whole⟩ := consume_exact used (distinct _ _ lookup)
  have bound := (budget_exact _ _ _).mp lim
  rw [← held] at bound
  exact ⟨⟨bound.1,bound.2⟩,us,keys.symm ▸ lookup,held,whole⟩

inductive Steps (c : Env) : State → List Round → State → Prop
  | nil (s) : Steps c s [] s
  | cons {s t u r rs} : advance c s r = some t → Fits c t →
      Steps c t rs u → Steps c s (r :: rs) u

theorem all_rounds (ok : run c s rs = some t) (distinct : Distinct c) :
    Steps c s rs t := by
  induction rs generalizing s with
  | nil => cases ok; exact .nil _
  | cons r rs ih =>
    rw [run] at ok
    cases h : advance c s r with
    | none => rw [h] at ok; contradiction
    | some u =>
      rw [h] at ok
      exact .cons h (reached h distinct).1 (ih ok)

/-- At most three successful Movement inclusions, irrespective of the
sizes of the incoming requests or which users were already placed. -/
theorem length_bound (ok : run c s rs = some t) (start : s.rounds ≤ 3) :
    t.rounds = s.rounds + rs.length ∧ t.rounds ≤ 3 ∧
    t.names = s.names ++ rs.bind (fun q => q.move.keys) := by
  induction rs generalizing s with
  | nil => cases ok; simp [start]
  | cons r rs ih =>
    rw [run] at ok
    cases h : advance c s r with
    | none => rw [h] at ok; contradiction
    | some u =>
      rw [h] at ok
      obtain ⟨⟨less,_⟩,_,_,_,_,n,ns,_⟩ := advance_exact.mp h
      obtain ⟨a,b,d⟩ := ih ok (by omega)
      exact ⟨by simp; omega,b,by simp [d,ns]⟩

theorem decline (tooMany : 3 < rs.length) : run c (initial o) rs = none := by
  cases done : run c (initial o) rs with
  | none => rfl
  | some t =>
    obtain ⟨eq,le,_⟩ := length_bound done (by simp [initial])
    omega

open LinkClosure
variable {os : List LinkResolve.Object} {e : Edit}

/-- The coverage obligation for the users service. Extra users are safe
and may cause an earlier budget refusal. -/
def Covers (c : Env) (os : List LinkResolve.Object) :=
  ∀ keys us, c.users keys = some us → ∀ k ∈ expected os keys, k ∈ us

theorem covered (ok : run c s rs = some t) (distinct : Distinct c) (complete : Covers c os)
    (started : rs ≠ []) :
    ∀ k ∈ expected os t.names, k ∈ t.whole := by
  induction rs generalizing s with
  | nil => contradiction
  | cons r rest ih =>
    rw [run] at ok
    cases h : advance c s r with
    | none => rw [h] at ok; contradiction
    | some u =>
      rw [h] at ok
      by_cases empty : rest = []
      · subst rest
        change some u = some t at ok
        cases ok
        obtain ⟨_,us,users,_,whole⟩ := reached h distinct
        exact fun k mem => (whole k).mpr (.inl (complete _ _ users k mem))
      · exact ih ok empty

theorem owners (ok : run c s rs = some t) (distinct : Distinct c) (complete : Covers c os)
    (started : rs ≠ []) (requestedAll : ∀ k ∈ requested e, k ∈ t.names) :
    ∀ i ∈ expected os (requested e), i ∈ t.whole := by
  intro i member
  apply covered ok distinct complete started
  obtain ⟨p,m,eq⟩ := List.mem_map.mp member
  obtain ⟨mem,row⟩ := List.mem_filter.mp m
  obtain ⟨k,key,hit⟩ := List.any_eq_true.mp row
  have earlier : k ∈ requested e := by simpa using hit
  exact List.mem_map.mpr ⟨p,List.mem_filter.mpr
    ⟨mem,List.any_eq_true.mpr ⟨k,key,by simpa using requestedAll _ earlier⟩⟩,eq⟩

private theorem same_selection {users changed : List Nat}
    (all : ∀ i ∈ users, i ∈ changed) :
    keep e changed users = keep e changed [] := by
  have eq : omitted e (adopt e changed users) = omitted e (adopt e changed []) := by
    unfold omitted
    congr 1
    apply List.filter_congr
    intro x _
    apply congrArg Bool.not
    rw [Bool.eq_iff_iff]
    by_cases h : owner x ∈ users
    · simp [adopt,List.mem_append,all _ h]
    · simp [adopt,List.mem_append,h]
  funext f
  simp only [keep,eq]

open LinkLayout Relr.Store

/-- Start with actual old bytes. Revisit the objects adopted by the
successful rounds, plus any new or relocated sites. There is no further
reverse lookup in the writer. This covers forwarding transitions when
the corresponding public name was among the movement requests. -/
theorem repair {old now : Image} (prior : Prior e old) (current : Valid now)
    (ok : run c s rs = some t) (distinct : Distinct c) (complete : Covers c os)
    (index : indexed e os) (started : rs ≠ [])
    (requestedAll : ∀ k ∈ requested e, k ∈ t.names) :
    let selected := writes (keep e t.whole []) now.fields
    LinkRepair.repairs old now.size now.fields =
      some ⟨now.size,now.fields,queue old.bytes selected⟩ ∧
    ∀ f ∈ now.fields, read (queue old.bytes selected) f.file f.width =
      read now.bytes f.file f.width := by
  have checked : check e os (expected os (requested e)) := by simp [check,index]
  have idem := same_selection (e := e) (owners ok distinct complete started requestedAll)
  have result := physical_eq prior current checked t.whole
  rw [idem] at result
  exact result


/-- Once both preliminary budgets passed, the extra check after a push
cannot cause a failure. Only parsing a new object and recovering a whole
placement remain fallible. -/
def readable (r : Round) (o : Objects) (x : Nat) :=
  (x ∈ o.held ∧ x ∈ o.whole) ∨
    (r.oldError x = false ∧ (x ∈ o.held ∨ r.parseError x = false))

private theorem one_iff (room : x ∉ o.held → o.held.length + 1 ≤ 2048) :
    (one r o x).isSome ↔ readable r o x := by
  by_cases member : x ∈ o.held
  · by_cases whole : x ∈ o.whole <;> cases h : r.oldError x <;>
      simp [one,Mir.action,readable,member,whole,h]
  · have fits := room member
    cases h : r.oldError x <;> cases q : r.parseError x <;>
      simp [one,Mir.action,readable,member,h,q,Nat.not_lt.mpr fits]

private theorem consume_iff (room : (o.held ++ fresh o us).length ≤ 2048)
    (distinct : us.Nodup) : (consume r o us).isSome ↔ ∀ k ∈ us, readable r o k := by
  induction us generalizing o with
  | nil => simp [consume,Mir.loop]
  | cons x xs ih =>
    have enough : x ∉ o.held → o.held.length + 1 ≤ 2048 := by
      intro absent
      simp [fresh,List.filter_cons,absent] at room
      omega
    rw [List.forall_mem_cons,← one_iff enough,consume_cons]
    cases h : one r o x with
    | none => simp
    | some p =>
      obtain ⟨held,whole⟩ := one_success h
      obtain ⟨absent,disjoint⟩ := List.nodup_cons.mp distinct
      have same : ∀ k ∈ xs, k ∈ p.held ↔ k ∈ o.held := by
        intro k mem
        have ne : k ≠ x := fun eq => absent (eq ▸ mem)
        rw [held]
        split <;> simp [ne]
      have tail : (p.held ++ fresh p xs).length ≤ 2048 := by
        have eq : fresh p xs = fresh o xs :=
          List.filter_congr (fun k m => decide_eq_decide.mpr (not_congr (same k m)))
        rw [eq,held]
        by_cases old : x ∈ o.held <;>
          simp [fresh,List.filter_cons,old] at room ⊢ <;> omega
      simp only [Option.bind_some,Option.isSome_some,true_and]
      change (consume r p xs).isSome ↔ _
      rw [ih tail disjoint]
      exact forall_congr' fun k => forall_congr' fun m => by
        have ne : k ≠ x := fun eq => absent (eq ▸ m)
        simp [readable,same k m,whole,ne]

/-- A decision criterion independent of the adoption loop, accounting
for the distinction between held partial and held whole objects. -/
theorem succeeds (distinct : Distinct c) :
    (advance c s r).isSome ↔
      allowed c s r.move ∧
      ∃ us, c.users (s.names ++ r.move.keys) = some us ∧
        (s.held ++ fresh s.toObjects us).length ≤ Mir.objects c.image c.rust ∧
        cost c (s.held ++ fresh s.toObjects us) ≤ Mir.bytes c.image c.rust ∧
        ∀ k ∈ us, readable r s.toObjects k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨admitted,us,found,fits,used,_⟩ := advance_exact.mp ok
    obtain ⟨count,bytes⟩ := (budget_exact _ _ _).mp fits
    have fits' := Nat.le_trans count (object_ceiling _ _).2
    exact ⟨admitted,us,found,count,bytes,(consume_iff fits' (distinct _ _ found)).mp
      (Option.isSome_iff_exists.mpr ⟨_,used⟩)⟩
  · rintro ⟨admitted,us,found,count,bytes,services⟩
    have fits' := Nat.le_trans count (object_ceiling _ _).2
    obtain ⟨obj,done⟩ := Option.isSome_iff_exists.mp
      ((consume_iff fits' (distinct _ _ found)).mpr services)
    exact ⟨⟨obj,s.rounds + 1,s.names ++ r.move.keys,promote s r.move⟩,
      advance_exact.mpr ⟨admitted,us,found,(budget_exact _ _ _).mpr ⟨count,bytes⟩,done,rfl,rfl,rfl⟩⟩

/-- The cardinality of the held hash set continues to equal the
changed vector length, for all subsequent successful calls. -/
theorem no_alias (ok : run c s rs = some t) (distinct : Distinct c) (start : s.held.Nodup) :
    t.held.Nodup := by
  have chain := all_rounds ok distinct
  clear ok
  induction chain with
  | nil => exact start
  | cons step _ _ ih =>
    apply ih
    obtain ⟨_,us,lookup,held,_⟩ := reached step distinct
    rw [held]
    apply List.pairwise_append.mpr
    refine ⟨start,(distinct _ _ lookup).sublist (List.filter_sublist us),?_⟩
    intro a ma b mb eq
    exact (of_decide_eq_true (List.mem_filter.mp mb).2) (eq ▸ ma)
end LinkAdoption
