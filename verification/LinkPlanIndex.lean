import LinkHistory
import LinkDefinitionIndex

/-! Look up owners and resolved targets in a single pass over the layout.
The list specification is first-match, including for duplicate IDs.
Validation still rejects duplicate IDs, even if no site uses them. -/
namespace LinkPlan
open LinkLayout LinkResolve Std

/-- The independent validator searches each bucket for its first
strong candidate. The emitter still folds the binding rules. -/
def oracleTable (i : Input) : Winners := ⟨oracle i⟩

private def indexedOracle (i : Input) : Winners :=
  let t := LinkBuckets.build Defn.key (surviving i)
  ⟨fun k =>
    let ds := LinkBuckets.get t k
    (strong ds).head?.or ds.head?⟩

@[csimp] theorem oracle_exact : oracleTable = indexedOracle := by
  funext i
  unfold oracleTable indexedOracle
  congr 1
  funext k
  simp only [oracle,candidates,LinkBuckets.exact_rows]

namespace AddressIndex

structure Table where
  rows : HashMap Nat Base := {}
  unique : Bool := true

def build (l : Layout) : Table :=
  l.foldr (fun b t =>
    -- Finish reading the old table before updating it so Lean can reuse its storage.
    let unique := t.unique && !t.rows.contains b.id
    ⟨t.rows.insert b.id b, unique⟩) {}

theorem lookup (l : Layout) (id : Nat) :
    (build l).rows[id]? = l.find? (fun b => b.id == id) := by
  induction l with
  | nil => simp [build]
  | cons b l ih =>
    simp only [build,List.foldr_cons,HashMap.getElem?_insert,List.find?_cons] at *
    by_cases h : b.id = id
    · simp [h]
    · simp [ih,show (b.id == id) = false by simpa using h]

theorem member (l : Layout) (id : Nat) :
    (build l).rows.contains id = (l.map Base.id).contains id := by
  induction l with
  | nil => simp [build]
  | cons b l ih =>
    simp only [build,List.foldr_cons,HashMap.contains_insert,List.map_cons,List.contains_cons] at *
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact or_congr eq_comm Iff.rfl

theorem distinct (l : Layout) :
    (build l).unique = decide (l.map Base.id).Nodup := by
  induction l with
  | nil => simp [build]
  | cons b l ih =>
    change ((build l).unique && !(build l).rows.contains b.id) = _
    apply Bool.eq_iff_iff.mpr
    simp [ih,member,and_comm]

def atBase (t : Table) (id : Nat) : Base :=
  t.rows[id]?.getD ⟨id,0,0⟩

theorem atBase_build (l : Layout) : atBase (build l) = atId l := by
  funext id
  simp only [atBase,atId,lookup]

def placed (t : Table) (r : Resolve) (a : Site) : Field :=
  let b := atBase t a.owner
  let value := if a.kind.isSize then Defn.size else
    fun d => (atBase t d.sectionId).address + d.value
  ⟨a.kind, b.file + a.offset, b.address + a.offset,
    ((a.key.bind r).map value).getD 0, a.addend⟩

def fields (s : Source) (l : Layout) (r : Resolve) :=
  (sites s r).map (placed (build l) r)

@[csimp] theorem plan_fields : plan = fields := by
  funext s l r
  have same : placed (build l) r = place l r := by
    funext a
    simp only [placed,atBase_build,place,targetFor]
    rfl
  rw [plan,fields,same]

def checked (s : Source) (l : Layout) :=
  let t := build l
  let r := (oracleTable s.input).find
  t.unique && (sites s r).all fun a =>
    t.rows.contains a.owner && match a.key with
      | none => !a.weakUndef
      | some k => a.kind != .literal &&
          match r k with
          | some d => t.rows.contains d.sectionId
          | none => a.weakUndef && weakOnly s.input k

@[csimp] theorem covered_checked : covered = checked := by
  funext s l
  simp only [covered,covers,checked,oracleTable,distinct,member]
  rfl

end AddressIndex
end LinkPlan
