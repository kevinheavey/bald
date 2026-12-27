import DriverBindNumberingCalls
import DriverBindNumberingFresh
import DriverBindRegionsCalls
import DriverNumberedOriginsLocal

/-! The two MIR cuts meet at the serial Vec of triples. The first cut
observes HashTable extensionally. Recover the finite graph of that very
table from number_names, leaving bucket traversal order arbitrary.
The second cut consumes the counts and the corresponding ShardEntry list. -/
open Aeneas Aeneas.Std Result LinkReference.Keys
open KeyNumbers.bald_resolve_names (ShardEntry)
open DriverBindNumbering
open bald_resolve_names (Name)

namespace DriverNumberedOrigins
set_option maxHeartbeats 1200000
variable {H A G : Type}

abbrev Order := Nat → (xs : List ShardEntry) → {ys : List ShardEntry // ys.Perm xs}

def Graph (n : Std.U32) (t : Shard H) (xs : List Name) :=
  xs.Nodup ∧ xs.length = n.val ∧ ∀ q k, lookup t q = some k ↔ xs[k]? = some q

open Classical in
noncomputable def names (n : Std.U32) (t : Shard H) :=
  if h : ∃ xs, Graph n t xs then h.choose else []

def entryAt (x : Name × Nat) : ShardEntry := ⟨x.1.1,x.1.2,narrow x.2⟩

noncomputable def project (order : Order) (s : Nat) (r : Row H) : DriverBindRegions.Row :=
  (r.1.1,r.1.2.1,(order s ((names r.1.2.1 r.1.2.2).zipIdx.map entryAt)).val)

variable {n : Std.U32} {t : Shard H} {w : Walk} {s : Nat}
  {order : Order}

/-- In particular, no machine-key lookup or local-ID bound on an
iterated entry is required from the caller. -/
theorem projected (graph : ∃ xs, Graph n t xs) (order : Order) (s : Nat) (w : Walk) :
    let r := project order s ((0#u32,n,t),w)
    DriverBindRegions.Local r ∧ ∀ q k, lookup t q = some k ↔
      ∃ e ∈ r.2.2, (e.confirm,e.name_len) = q ∧ e.global_index.val = k := by
  have exact_ : Graph n t (names n t) := by
    rw [names,dite_eq_left graph]
    exact graph.choose_spec
  obtain ⟨_,len,keys⟩ := exact_
  intro r
  have member (e : ShardEntry) :
      e ∈ r.2.2 ↔ ∃ i q, (names n t)[i]? = some q ∧ entryAt (q,i) = e := by
    rw [show r.2.2 = (order s ((names n t).zipIdx.map entryAt)).val from rfl,
        (order s _).property.mem_iff,List.mem_map]
    constructor
    · rintro ⟨⟨q,i⟩,mem,rfl⟩
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
      rw [List.getElem?_zipIdx] at get
      obtain ⟨a,h,eq⟩ := Option.map_eq_some_iff.mp get
      cases eq
      exact ⟨j,q,h,by simp⟩
    · rintro ⟨i,q,at_,rfl⟩
      exact ⟨(q,i),List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,at_]⟩,rfl⟩
  have small {i q} (at_ : (names n t)[i]? = some q) : i < n.val :=
    (List.getElem?_eq_some_iff.mp at_).1.trans_eq len
  have value {i q} (at_ : (names n t)[i]? = some q) :
      (entryAt (q,i)).global_index.val = i :=
    narrow_val ((small at_).trans n.bv.isLt)
  constructor
  · intro e mem
    obtain ⟨i,q,at_,rfl⟩ := (member e).mp mem
    change 0 ≤ _ ∧ _ < 0 + n.val
    rw [value at_,Nat.zero_add]
    exact ⟨Nat.zero_le _,small at_⟩
  intro q k
  rw [keys]
  constructor
  · intro get
    exact ⟨_,(member _).mpr ⟨k,q,get,rfl⟩,rfl,value get⟩
  · rintro ⟨e,mem,rfl,rfl⟩
    obtain ⟨i,a,at_,rfl⟩ := (member e).mp mem
    rw [value at_]
    exact at_

structure Scan (H A : Type) where
  storage : H
  files : Slice A
  occ : Occurrences
  estimates : Std.Array Std.Usize 16#usize
  ahead : Nat → Bool

namespace Scan

def phase (c : Scan H A) : Phase1 :=
  phase1_success c.occ c.estimates none (fun _ => false) (fun _ => false)
    (fun _ => none) (fun _ => false)

def seed (c : Scan H A) (s : Nat) := symbols c.phase s (c.ahead s)

def run (c : Scan H A) := numbered 1 c.storage c.files c.phase c.ahead

def call (c : Scan H A) (s : Nat) (cap : Std.Usize) :=
  bald_resolve_names.number.number_names (callbacks (c.seed s)) shardNames initial
    (with_capacity_in cap c.storage) c.files.len 0#u32

/-- The successful child calls and the actual numbers_fit guard.
No collection, initial table law or reservation supplied. -/
def Successful (c : Scan H A) : Prop :=
  ∀ s < 16, ∀ cap, c.estimates.val[s]? = some cap →
    ∃ n w t, c.call s cap = ok (n,w,t) ∧ n.val ≤ 2^28

variable {c : Scan H A} {rs : List (Row H)}

theorem collect (h : c.Successful) : ∃ rs, c.run = some rs := by
  obtain ⟨rs,ran,_⟩ := fresh c.storage c.files c.occ c.estimates (fun _ => false)
    (fun _ => false) (fun _ => none) (fun _ => false) c.ahead h
  exact ⟨rs,ran⟩

theorem length (run : c.run = some rs) : rs.length = 16 :=
  (ordered c.storage c.files c.phase c.ahead rfl run).1

theorem child (run : c.run = some rs) (hs : s < 16) :
    ∃ cap n t w, c.estimates.val[s]? = some cap ∧ rs[s]? = some ((0#u32,n,t),w) ∧
      c.call s cap = ok (n,w,t) ∧ n.val ≤ 2^28 ∧
      bald_resolve_names.number.number_names methods shardNames (c.seed s)
        (with_capacity_in cap c.storage) c.files.len 0#u32 = ok (n,view (c.seed s) w,t) := by
  obtain ⟨cap,n,t,w,get,call,fit,pos⟩ :=
    (ordered c.storage c.files c.phase c.ahead rfl run).2 s hs
  obtain ⟨cap',n',t',w',get',raw,_,pos'⟩ :=
    (actual c.storage c.files c.phase c.ahead rfl run).2 s hs
  cases Option.some.inj (get.symm.trans get')
  cases Option.some.inj (pos.symm.trans pos')
  exact ⟨cap,n,t,w,get,pos,call,fit,raw⟩

end Scan

noncomputable def rows (order : Order) (rs : List (Row H)) :=
  DriverBindRegions.number rs (project order)

variable {c : Scan H A} {rs : List (Row H)}

theorem indexed {r : Row H} (pos : rs[s]? = some r) :
    (rows order rs)[s]? = some (project order s r) := by
  simp [rows,DriverBindRegions.number,List.getElem?_zipIdx,pos]

/-- The allocator is queried only at the capacity computed from these
actual counts. For fresh keyless numbering there are no key windows. -/
def Fits (order : Order) (alloc : Nat → Option (List G)) (rs : List (Row H)) :=
  let amount := sum (rows order rs)
  amount < 2^32 ∧ ∃ spare, alloc (DriverBindRegions.reserve amount) = some spare ∧
    DriverBindRegions.reserve amount ≤ spare.length

theorem regions (run : c.run = some rs) (room : ∀ i < 16, Room (c.seed i) c.files.len)
    (enabled : Bool) {alloc : Nat → Option (List G)} (fit : Fits order alloc rs) :
    ∃ ns : Slice DriverBindRegions.Row, ∃ trace buf, ns.val = rows order rs ∧
      DriverBindRegions.resolveMid ns [] enabled alloc = some trace ∧
      DriverBindRegions.Bound ns buf enabled [] trace ∧
      trace.calls.map DriverBindRegions.Walk.shard = List.range 16 ∧
      ∀ i r, rs[i]? = some r →
        DriverBindRegions.Local (project order i r) ∧
        ∀ q k, lookup r.1.2.2 q = some k ↔ ∃ e ∈ (project order i r).2.2,
          (e.confirm,e.name_len) = q ∧ e.global_index.val = k := by
  have size := Scan.length run
  have len : (rows order rs).length = 16 := by simp [rows,DriverBindRegions.number,size]
  let ns : Slice DriverBindRegions.Row := .from (rows order rs) (by rw [len]; scalar_tac)
  have all : ∀ i r, rs[i]? = some r →
      DriverBindRegions.Local (project order i r) ∧
      ∀ q k, lookup r.1.2.2 q = some k ↔ ∃ e ∈ (project order i r).2.2,
        (e.confirm,e.name_len) = q ∧ e.global_index.val = k := by
    intro i r pos
    have lt := (List.getElem?_eq_some_iff.mp pos).1.trans_eq size
    obtain ⟨_,n,t,w,_,get,call,_,_⟩ := Scan.child run lt
    cases Option.some.inj (get.symm.trans pos)
    exact projected (n := n) (t := t) (support (canonical _) (room i lt) call) order i w
  obtain ⟨bound,spare,made,enough⟩ := fit
  have eq : ns.val = rows order rs := by simp [ns]
  rw [← eq] at bound made enough len
  obtain ⟨trace,ok_,h,_⟩ := DriverBindRegions.handoff (ns := ns) rs (project order)
    size eq bound (fun i r hit => (all i r hit).1) enabled [] made enough
  exact ⟨ns,trace,_,eq,ok_,h,h.order.trans (congrArg List.range len),all⟩

#print axioms projected
#print axioms Scan.collect
#print axioms Scan.child
#print axioms regions
end DriverNumberedOrigins
