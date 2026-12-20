import DynLayout
import DynSelectMir
import DynLayoutWriter
import DynMixedElf

/-! Link-time DSO selection from the retained list through version publication.
The input order is the link order, not the runtime lookup scope. -/
namespace Relr.Dynamic.Select

structure Export where
  ordinal : Nat
  kind : Nat
  size : Nat
  version : Option NameBytes
  deriving DecidableEq, Repr

structure Ref where
  needed : Bool
  name : NameBytes
  kind : Nat
  deriving DecidableEq, Repr

structure Library where
  id : Nat
  soname : NameBytes
  used : Bool
  defs : List (NameBytes × Export)
  refs : List Ref
  indirect : Bool := false
  copied : Bool := false
  deriving DecidableEq, Repr

structure Meta where
  provider : Option Nat
  kind : Nat
  size : Nat
  deriving DecidableEq, Repr

structure Query where
  name : NameBytes
  lld : Bool
  strong : Bool
  undefType : Nat
  original : Option Meta
  deriving DecidableEq, Repr

/-- First occurrence used for the groups::identities key, irrespective of use. -/
def identity (ds : List Library) (d : Library) :=
  (ds.find? (fun a => a.soname == d.soname)).map Library.id

theorem same_identity {ds : List Library} (uniq : (ds.map Library.id).Nodup)
    {a b : Library} (ha : a ∈ ds) (hb : b ∈ ds) :
    identity ds a = identity ds b ↔ a.soname = b.soname := by
  constructor
  · intro eq
    unfold identity at eq
    cases h : ds.find? (fun x => x.soname == a.soname) with
    | none => exact False.elim (List.find?_eq_none.mp h a ha (by simp))
    | some x =>
      cases k : ds.find? (fun y => y.soname == b.soname) with
      | none => exact False.elim (List.find?_eq_none.mp k b hb (by simp))
      | some y =>
        have hx := List.mem_of_find?_eq_some h
        have hy := List.mem_of_find?_eq_some k
        have pair := List.pairwise_map.mp uniq
        simp [h,k] at eq
        have p : ds.Pairwise (fun i j => i.id = j.id → i = j) :=
          pair.imp (fun n k => False.elim (n k))
        have e : x = y :=
          List.Pairwise.forall_of_forall_of_flip (R := fun i j : Library => i.id = j.id → i = j)
            (fun _ _ _ => rfl) p (p.imp fun h k => (h k.symm).symm) hx hy eq
        have l := List.find?_some h
        have r := List.find?_some k
        simp [e] at l r
        exact l.symm.trans r
  · intro same; simp only [identity,same]

def keep (prior : List Library) (d : Library) :=
  if Mir.retain d.used (prior.any (fun a => a.soname == d.soname)) then prior ++ [d]
  else prior

def retained (ds : List Library) := ds.foldl keep []

private theorem extend (ds : List Library) (d : Library) :
    retained (ds ++ [d]) = keep (retained ds) d := by simp [retained]

private theorem byLast {motive : List Library → Prop} (ds : List Library)
    (nil : motive []) (append_singleton : ∀ xs x, motive xs → motive (xs ++ [x])) :
    motive ds := by
  rw [← List.reverse_reverse ds]
  generalize ds.reverse = xs
  induction xs with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem unique (ds : List Library) : ((retained ds).map Library.soname).Nodup := by
  induction ds using byLast with
  | nil => simp [retained]
  | append_singleton xs x ih =>
    rw [extend]
    unfold keep
    split
    · rename_i h
      simp [Mir.retain] at h
      rw [List.map_append,List.map_singleton]
      exact List.pairwise_append.mpr ⟨ih,by simp,by
        intro n hn m hm
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
        obtain rfl := List.mem_singleton.mp hm
        exact h.2 a ha⟩
    · exact ih

theorem first (ds : List Library) (n : NameBytes) :
    (retained ds).find? (fun a => a.soname == n) =
      ds.find? (fun a => a.used && a.soname == n) := by
  induction ds using byLast with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [extend,List.find?_append,← ih]
    unfold keep
    by_cases same : x.soname = n
    · subst n
      cases h : (retained xs).find? (fun a => a.soname == x.soname) with
      | none =>
        have no := List.find?_eq_none.mp h
        have miss : (retained xs).any (fun a => a.soname == x.soname) = false := by
          apply Bool.eq_false_iff.mpr; intro hit
          obtain ⟨a,ha,bad⟩ := List.any_eq_true.mp hit
          exact no a ha bad
        cases hu : x.used <;> simp [Mir.retain,miss,hu,List.find?_append,h]
      | some a =>
        have hit := List.any_eq_true.mpr ⟨a,List.mem_of_find?_eq_some h,List.find?_some h⟩
        simp [Mir.retain,hit,h]
    · split <;> simp [same,List.find?_append]

/-- Return the position of the first double at sign. -/
def marker : NameBytes → Option Nat
  | [] => none
  | c::cs => if c == 64 && cs.head? == some 64 then some 0 else (marker cs).map Nat.succ

theorem split_name {xs : NameBytes} {i : Nat} (h : marker xs = some i) :
    xs = xs.take i ++ [64,64] ++ xs.drop (i+2) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [marker] at h
    split at h
    · rename_i p
      cases h
      cases xs <;> simp_all
    · cases e : marker xs with
      | none => simp [e] at h
      | some j =>
        rw [e] at h
        cases h
        exact congrArg (List.cons x) (ih e)

def definition (d : Library) (name : NameBytes) : Option Export :=
  (d.defs.lookup name).orElse fun _ => do
    let i ← marker name
    let s ← d.defs.lookup (name.take i)
    if s.version == some (name.drop (i+2)) then some s else none

theorem default_version (d : Library) (name : NameBytes) (s : Export) :
    definition d name = some s ↔ d.defs.lookup name = some s ∨
      (d.defs.lookup name = none ∧ ∃ i, marker name = some i ∧
        d.defs.lookup (name.take i) = some s ∧ s.version = some (name.drop (i+2))) := by
  unfold definition Option.orElse
  cases d.defs.lookup name with
  | some v => simp
  | none =>
    cases m : marker name with
    | none => simp
    | some i =>
      cases k : d.defs.lookup (name.take i) with
      | none => simp [k]
      | some v =>
        by_cases e : v = s
        · subst v; simp [k] <;> split <;> simp_all
        · simp [k,e] <;> split <;> simp_all

def resolve (ds : List Library) (q : Query) :=
  ds.findSome? fun d => (definition d q.name).map fun s => (d,s)

def refType (ds : List Library) (q : Query) :=
  ((ds.filter (fun _ => Mir.refs q.lld)).findSome? fun d =>
    (d.refs.find? fun r => Mir.accept r.needed (r.name == q.name) r.kind).map Ref.kind).getD q.undefType

def route (ds : List Library) (q : Query) :=
  let prior := q.original.bind Meta.provider
  Mir.route q.original.isSome q.lld q.strong
    (prior.any fun i => (ds.map Library.id).contains i)
    (prior.any fun i => !(ds.map Library.id).contains i)

def missing (q : Query) : Meta := ⟨none,q.undefType,0⟩

def metadata (ds : List Library) (q : Query) : Meta :=
  match route ds q with
  | .original => q.original.getD (missing q)
  | .drop => missing q
  | .search =>
    let hit := resolve ds q
    if Mir.hit hit.isSome then
      (hit.map fun (d,s) => Meta.mk (some d.id) (Mir.importType s.kind) s.size).getD (missing q)
    else ⟨none,refType ds q,0⟩

theorem gnu_keeps (ds : List Library) (q : Query) (m : Meta) (i : Nat)
    (policy : q.lld = false) (old : q.original = some m) (provider : m.provider = some i)
    (kept : i ∈ ds.map Library.id) : metadata ds q = m := by
  rw [List.mem_map] at kept
  simp [metadata,route,Mir.route,old,policy,provider,kept]

theorem lld_drops (ds : List Library) (q : Query) (m : Meta) (i : Nat)
    (policy : q.lld = true) (old : q.original = some m) (provider : m.provider = some i)
    (weak : q.strong = false) (gone : i ∉ ds.map Library.id) :
    metadata ds q = ⟨none,q.undefType,0⟩ := by
  simp at gone
  simp [metadata,route,Mir.route,old,policy,provider,weak,missing]
  rw [ite_eq_left gone]

theorem winner (ds : List Library) (q : Query) (d : Library) (s : Export) :
    resolve ds q = some (d,s) ↔ definition d q.name = some s ∧
      ∃ pre post, ds = pre ++ d :: post ∧ ∀ x ∈ pre, definition x q.name = none := by
  induction ds with
  | nil => simp [resolve]
  | cons a ds ih =>
    unfold resolve at ih ⊢
    rw [List.findSome?_cons]
    constructor
    · intro h
      cases e : definition a q.name with
      | some u =>
        simp [e] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨e,[],ds,rfl,by simp⟩
      | none =>
        obtain ⟨f,pre,post,k,l⟩ := ih.mp (by simpa [e] using h)
        exact ⟨f,a::pre,post,by simp [k],List.forall_mem_cons.mpr ⟨e,l⟩⟩
    · rintro ⟨f,pre,post,k,l⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at k
        rw [k.1,f]; rfl
      | cons b pre =>
        simp only [List.cons_append,List.cons.injEq] at k
        obtain ⟨e,rest⟩ := List.forall_mem_cons.mp l
        rw [k.1,e]
        exact ih.mpr ⟨f,pre,post,k.2,rest⟩


theorem absent (ds : List Library) (q : Query) :
    resolve ds q = none ↔ ∀ d ∈ ds, definition d q.name = none := by
  unfold resolve
  induction ds with
  | nil => simp
  | cons x xs ih =>
    rw [List.findSome?_cons,List.forall_mem_cons]
    cases definition x q.name <;> simp [ih]

theorem selected (ds : List Library) (q : Query) (d : Library) (s : Export)
    (search : route ds q = .search) (found : resolve ds q = some (d,s)) :
    metadata ds q = ⟨some d.id, if s.kind = 10 then 2 else s.kind,s.size⟩ ∧
      definition d q.name = some s ∧
      ∃ pre post, ds = pre ++ d :: post ∧ ∀ x ∈ pre, definition x q.name = none := by
  refine ⟨?_,(winner ds q d s).mp found⟩
  simp [metadata,search,found,Mir.hit,Mir.importType]

def typed (q : Query) (r : Ref) :=
  decide (r.needed = false ∧ r.name = q.name ∧ r.kind ≠ 0)

theorem fallback (ds : List Library) (q : Query)
    (search : route ds q = .search) (miss : ∀ d ∈ ds, definition d q.name = none) :
    metadata ds q = ⟨none,if q.lld then q.undefType else
      (((ds.flatMap Library.refs).find? (typed q)).map Ref.kind).getD q.undefType,0⟩ := by
  have eq : (fun r : Ref => Mir.accept r.needed (r.name == q.name) r.kind) = typed q := by
    funext r
    apply Bool.eq_iff_iff.mpr; cases h : r.needed <;> simp [h,typed,Mir.accept]
  simp only [metadata,search,(absent ds q).mpr miss,Mir.hit,Option.isSome_none,
    Bool.false_eq_true,ite_false,refType,eq,Mir.refs]
  have filters (a : Bool) : ds.filter (fun _ => a) = if a then ds else [] := by
    clear search miss; induction ds with
    | nil => cases a <;> rfl
    | cons x xs ih => cases a <;> simp_all
  cases q.lld
  · simp only [Bool.not_false,Bool.false_eq_true,ite_false,ite_true,filters]
    have flat : ds.findSome? (fun d => (d.refs.find? (typed q)).map Ref.kind) =
        ((ds.flatMap Library.refs).find? (typed q)).map Ref.kind := by
      clear search miss filters
      induction ds with
      | nil => rfl
      | cons x xs ih =>
        rw [List.findSome?_cons,List.flatMap_cons,List.find?_append,ih]
        cases x.refs.find? (typed q) <;> rfl
    rw [flat]
  · simp [filters]

def demand (ds : List Library) (q : Query) : Option Layout.Demand := do
  let i ← (metadata ds q).provider
  let d ← ds.find? (fun a => a.id == i)
  if Mir.version q.lld d.indirect d.copied then
    let s ← definition d q.name
    let v ← s.version
    some ⟨(i,v),Layout.Mir.weakImport q.lld q.strong⟩
  else none

private theorem by_id (ds : List Library) (d : Library) (ids : (ds.map Library.id).Nodup)
    (mem : d ∈ ds) : ds.find? (fun a => a.id == d.id) = some d := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp mem with h | h
    · subst a; simp
    · have ne : a.id ≠ d.id := fun eq => notin (List.mem_map.mpr ⟨d,h,eq.symm⟩)
      rw [List.find?_cons_of_neg (by simp [ne])]
      exact ih tail h

theorem requirement (ds : List Library) (q : Query) (d : Library) (s : Export)
    (ids : (ds.map Library.id).Nodup)
    (search : route ds q = .search) (hit : resolve ds q = some (d,s)) :
    demand ds q =
      if q.lld || (!d.indirect && !d.copied) then
        s.version.map (fun v => ⟨(d.id,v),q.lld && !q.strong⟩)
      else none := by
  obtain ⟨met,found,pre,post,order,_⟩ := selected ds q d s search hit
  have mem : d ∈ ds := by simp [order]
  have policy : Mir.version q.lld d.indirect d.copied = (q.lld || (!d.indirect && !d.copied)) := by
    cases q.lld <;> cases d.indirect <;> cases d.copied <;> rfl
  simp only [demand,met,Option.bind_eq_bind,Option.bind_some,by_id ds d ids mem,
    policy,found]
  cases s.version <;> cases q.lld <;> simp [Layout.Mir.weakImport]

def item (ds : List Library) (q : Query) : LayoutWriter.Item :=
  match demand ds q with
  | some d => .imported d
  | none => if q.lld && (metadata ds q).provider.isNone then .localSlot
    else .definition false false none none

open LayoutWriter in
theorem publication (ds : List Library) (q : Query) (d : Library) (s : Export)
    (v : NameBytes) (ids : (ds.map Library.id).Nodup)
    (search : route ds q = .search) (hit : resolve ds q = some (d,s))
    (version : s.version = some v) (allowed : q.lld || (!d.indirect && !d.copied))
    (count : Nat) (base : Bool) (f : Store.File) (p : Nat) (before after : List Item)
    (ok : ∀ y ∈ before ++ item ds q::after, admissible count y)
    (fit : Layout.Mir.fits (final count (before ++ item ds q::after)).next) :
    let xs := before ++ item ds q::after
    ∃ i, (final count xs).rows (d.id,v) =
      some (i,if Layout.strength (demands xs) (d.id,v) then 2 else 0) ∧ count+2 ≤ i ∧
      (readbackAt f p (words count base xs))[1+LayoutWriter.slots before]? = some i := by
  have eq : item ds q = .imported ⟨(d.id,v),q.lld && !q.strong⟩ := by
    unfold item
    rw [requirement ds q d s ids search hit,ite_eq_left allowed,version]
    rfl
  exact imported base f p before after ⟨(d.id,v),q.lld && !q.strong⟩
    (by rw [eq]) ok fit

end Relr.Dynamic.Select
