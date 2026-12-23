import IndexedList
import LinkClosureMir
import LinkBindingRepair
import LinkLayoutClosure
import LinkForward

/-!
Static movement for regular objects and archive members. A request is generated
from the two source resolutions and layouts. Check the production
Tables::users answer independently against each object's decoded names.
Prove whole-object adoption suffices without reading the old field bytes.
-/
namespace LinkClosure
open LinkPlan LinkLayout LinkResolve Relr.Store

def Sorted (rs : List Mir.Row) :=
  rs.Pairwise (fun a b => a.1 ≤ b.1)

private theorem run_eq {rs : List Mir.Row} {h : Nat}
    (order : Sorted rs) (low : ∀ r ∈ rs, h ≤ r.1) :
    rs.takeWhile (fun r => decide (r.1 = h)) = rs.filter (fun r => decide (r.1 = h)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [Sorted,List.pairwise_cons] at order
    rw [List.forall_mem_cons] at low
    by_cases same : r.1 = h
    · simp [same,ih order.2 low.2]
    · have empty : rs.filter (fun a => decide (a.1 = h)) = [] := by
        cases eq : rs.filter (fun a => decide (a.1 = h)) with
        | nil => rfl
        | cons a tail =>
          have mem := List.mem_filter.mp (eq.symm ▸ List.mem_cons_self (a := a) (l := tail))
          have next := order.1 a mem.1
          have stop := of_decide_eq_true mem.2
          omega
      simp [same,empty]

theorem matching_eq {rs : List Mir.Row} (order : Sorted rs) (h : Nat) :
    Mir.matching rs h = (rs.filter (fun r => decide (r.1 = h))).map Prod.snd := by
  unfold Mir.matching
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have s := List.pairwise_cons.mp order
    by_cases before : r.1 < h
    · have diff : r.1 ≠ h := by omega
      simpa [List.dropWhile_cons,List.filter_cons,before,diff] using ih s.2
    · have lower : ∀ a ∈ r :: rs, h ≤ a.1 := by
        rw [List.forall_mem_cons]
        exact ⟨by omega,fun a m => Nat.le_trans (by omega : h ≤ r.1) (s.1 a m)⟩
      simp only [List.dropWhile_cons,decide_eq_true_eq,ite_eq_right before,run_eq order lower]

structure Edit where
  prior : Source
  before : Layout
  next : Source
  after : Layout
  force : List Nat

def liveSites (s : Source) := sites s (oracle s.input)

-- LinkObjects.unitFile allocates a separate range of section IDs to each file.
def owner (a : Site) := a.owner / LinkIndex.stride

def address (s : Source) (l : Layout) (k : Nat) :=
  (oracle s.input k).map (target l)

def moved (e : Edit) (k : Nat) : Bool :=
  decide (address e.prior e.before k ≠ address e.next e.after k ∨
    oracle e.prior.input k ≠ oracle e.next.input k ∨ k ∈ e.force)

def requested (e : Edit) :=
  ((liveSites e.next).filterMap Site.key).filter (moved e)

def names (o : Object) := o.defs.map Defn.key ++ o.refs.map Ref.key

def expected (os : List Object) (ks : List Nat) :=
  (os.indexed.filter fun p => (names p.2).any (fun k => ks.contains k)).map Prod.fst

/-- Check the association between each named use and its owner's symbol
table independently of which names have changed on this revision. -/
def indexed (e : Edit) (os : List Object) : Bool :=
  (liveSites e.next).all fun a => a.key.toList.all fun k =>
    os.indexed.any fun p => p.1 == owner a && (names p.2).contains k

def check (e : Edit) (os : List Object) (users : List Nat) : Bool :=
  indexed e os && decide (users = expected os (requested e))

variable {e : Edit} {os : List Object} {users : List Nat} {a : Site} {k : Nat}

/-- One lookup must discover every live use of a moved name. -/
theorem discovered (ok : check e os users) (mem : a ∈ liveSites e.next)
    (key : a.key = some k) (move : moved e k) : owner a ∈ users := by
  have ⟨ix,eq⟩ := (Bool.and_eq_true _ _).mp ok
  have row := List.all_eq_true.mp ix a mem
  simp only [key, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at row
  obtain ⟨p,mp,id,use⟩ := row
  have ask : k ∈ requested e := by
    simp only [requested, List.mem_filter, List.mem_filterMap]
    exact ⟨⟨a,mem,key⟩,move⟩
  rw [of_decide_eq_true eq]
  refine List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mp,?_⟩,id⟩
  exact List.any_eq_true.mpr ⟨k,by simpa using use,by simpa using ask⟩

/-- A complete sorted index returns every live reference to a moved
name. Keep the exact spelling witness even when all hashes collide. -/
theorem indexed_hit (ok : check e os users) (mem : a ∈ liveSites e.next)
    (key : a.key = some k) (move : moved e k)
    (hash : Nat → Nat) (spelling : Nat → Nat → Option Nat) {rs : List Mir.Row}
    (sorted : Sorted rs)
    (complete : ∀ p ∈ os.indexed, ∀ name ∈ names p.2,
      ∃ i, (hash name,p.1,i) ∈ rs ∧ spelling p.1 i = some name) :
    owner a ∈ users ∧ ∃ i, (owner a,i) ∈ Mir.matching rs (hash k) ∧ spelling (owner a) i = some k := by
  have row := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 a mem
  simp only [key, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at row
  obtain ⟨p,mp,id,use⟩ := row
  obtain ⟨i,inIndex,same⟩ := complete p mp k (by simpa using use)
  refine ⟨discovered ok mem key move,i,?_,id ▸ same⟩
  rw [matching_eq sorted]
  exact List.mem_map.mpr ⟨(hash k,p.1,i),List.mem_filter.mpr ⟨inIndex,by simp⟩,by simp [id]⟩

-- Also adopt edits and every object with a new site or a changed
-- placement. An unchanged caller can still be reached through users.
def adopt (e : Edit) (changed users : List Nat) : List Nat :=
  let old := liveSites e.prior
  let relocated := (liveSites e.next).filter fun a =>
    decide (a ∉ old ∨ atId e.before a.owner ≠ atId e.after a.owner)
  changed ++ users ++ relocated.map owner

def omitted (e : Edit) (adopted : List Nat) :=
  ((liveSites e.next).filter fun a => !(adopted.contains (owner a))).map
    (place e.after (oracle e.next.input))

variable {changed : List Nat}

/-- Once the base is fixed, a named field depends only on the particular
quantity it uses (address or size). A literal field needs no target. -/
theorem place_fixed {before after : Layout} {r r' : Resolve}
    (base : atId before a.owner = atId after a.owner)
    (same : ∀ k, a.key = some k →
      (r k).map (targetFor before a.kind) = (r' k).map (targetFor after a.kind)) :
    place after r' a = place before r a := by
  unfold place
  rw [base]
  cases key : a.key with
  | none => rfl
  | some k =>
    simp only [Option.bind,same k key]

/-- Unselected uses retain their original addresses, bytes and field
forms, including any literal sites. No assumption about name hashes. -/
theorem retained (ok : check e os users) (mem : a ∈ liveSites e.next)
    (skip : owner a ∉ adopt e changed users) :
    a ∈ liveSites e.prior ∧
    place e.after (oracle e.next.input) a = place e.before (oracle e.prior.input) a := by
  have no : owner a ∉ users := fun h => skip (by simp [adopt,h])
  have fixed : ¬(a ∉ liveSites e.prior ∨ atId e.before a.owner ≠ atId e.after a.owner) := by
    intro diff
    apply skip
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨mem,decide_eq_true diff⟩,rfl⟩)
  simp at fixed
  refine ⟨fixed.1,place_fixed fixed.2 ?_⟩
  intro k key
  have static : ¬moved e k := fun moved => no (discovered ok mem key moved)
  simp only [moved,decide_eq_true_eq,not_or,ne_eq,Classical.not_not] at static
  cases h : a.kind.isSize <;> simp only [targetFor,h,Bool.false_eq_true,ite_false,ite_true]
  · exact static.1
  · exact congrArg (Option.map Defn.size) static.2.1

def keep (e : Edit) (changed users : List Nat) (f : Field) : Bool :=
  decide (f ∈ omitted e (adopt e changed users))

theorem unchanged (ok : check e os users) {f : Field} (yes : keep e changed users f) :
    f ∈ plan e.prior e.before (oracle e.prior.input) := by
  obtain ⟨a,selected,rfl⟩ := List.mem_map.mp (of_decide_eq_true yes)
  simp only [List.mem_filter, Bool.not_eq_true'] at selected
  have skip : owner a ∉ adopt e changed users := by simpa using selected.2
  obtain ⟨prior,eq⟩ := retained ok selected.1 skip
  rw [eq]
  exact List.mem_map_of_mem prior

/-- The primary result. Write the fields in adopted objects, omitting
the others without looking at the old bytes. This gives the same entire
file as cached planning with the translated Rust binder and writer.
Any additional changed objects are safe to adopt. -/
theorem closure_eq {prior : Source} {st : State} {j : Revision} {out : Output}
    (old : Correct prior st.out)
    (ok : check ⟨prior,st.out.layout,j.source,j.proposed,[]⟩ os users)
    (patched : LinkBindingRepair.patchMir st j = some out) (extra : List Nat) :
    let e : Edit := ⟨prior,st.out.layout,j.source,j.proposed,[]⟩
    let fs := plan j.source j.proposed (oracle j.source.input)
    queue st.out.image.bytes (writes (keep e extra users) fs) = out.image.bytes := by
  intro _edit _plan
  rw [LinkBindingRepair.patch_eq] at patched
  cases h : covered j.source j.proposed with
  | false => simp [patch,h,guard, failure] at patched
  | true =>
    simp [patch,cache_independent,h,guard] at patched
    cases r : repair st.out.image j.size _plan with
    | none => simp [_plan] at r; simp [r] at patched
    | some image =>
      have found : out = ⟨j.proposed,image⟩ := by
        simp [_plan] at r
        simpa [r] using patched.symm
      subst out
      change _ = image.bytes
      rw [repair_bytes _ r]
      apply from_cache old.valid (fs := _plan)
      · have a := (repair_correct r).1.1.2
        rw [(repair_correct r).2.1] at a
        exact a
      · intro f _ missing
        cases skip : keep _edit extra users f with
        | false => rfl
        | true =>
          rw [old.fields] at missing
          exact False.elim (missing (unchanged ok skip))

/-- At a forwarding boundary, ask for every user of the retained entry.
Only non-redirected sites need to match the prior direct plan. -/
structure Prior (e : Edit) (i : Image) : Prop where
  valid : Valid i
  includes : ∀ a ∈ liveSites e.prior, (∀ k ∈ a.key.toList, k ∉ e.force) →
    place e.before (oracle e.prior.input) a ∈ i.fields

theorem direct_prior {o : Output} (correct : Correct e.prior o) (layout : o.layout = e.before) :
    Prior e o.image :=
  ⟨correct.valid,fun _ mem _ => layout ▸ correct.field mem⟩

open LinkObjects

theorem thunk_prior {j : Job} {b : ByteArray} {w : Forward.Thunk}
    (ok : Forward.Checked j e.before b w) (source : j.source = e.prior)
    (ask : Forward.name ∈ e.force) : Prior e (Forward.physical j e.before b w) := by
  refine ⟨ok.1,?_⟩
  intro a mem free
  rw [← source] at mem ⊢
  have other : ¬(a.key = some Forward.name ∧ a.kind = .plt32) := by
    intro ⟨named,_⟩
    exact free _ (by simp [named]) ask
  have here := Forward.member (j := j) e.before b w mem
  simp only [Forward.field, ite_eq_right other] at here
  exact here

/-- This includes transitions into, out of and between forwarding layouts.
The current physical fields include the opcode and displacement. The
identity concerns the repair of the same starting bytes, including holes. -/
theorem physical_eq {old now : Image} (prior : Prior e old) (current : Valid now)
    (ok : check e os users) (extra : List Nat) :
    let selected := writes (keep e extra users) now.fields
    LinkRepair.repairs old now.size now.fields =
      some ⟨now.size,now.fields,queue old.bytes selected⟩ ∧
    ∀ f ∈ now.fields, read (queue old.bytes selected) f.file f.width =
      read now.bytes f.file f.width := by
  intro _selected
  have safe : ∀ f ∈ now.fields, keep e extra users f → Holds old.bytes f := by
    intro f _ yes
    apply prior.valid.2
    obtain ⟨a,selected,rfl⟩ := List.mem_map.mp (of_decide_eq_true yes)
    simp only [List.mem_filter, Bool.not_eq_true'] at selected
    have skip : owner a ∉ adopt e extra users := by simpa using selected.2
    obtain ⟨prev,eq⟩ := retained ok selected.1 skip
    rw [eq]
    apply prior.includes a prev
    intro k named force
    have use : a.key = some k := by
      cases h : a.key <;> simp [h] at named
      rw [named]
    have member := discovered ok selected.1 use (decide_eq_true (Or.inr (Or.inr force)))
    exact skip (by simp [adopt,member])
  constructor
  · rw [LinkRepair.repairs_eq,repair,publish,ite_eq_left current.1]
    have same := full_bytes _ current.1.2 safe
    have minimal := full_bytes (keep := reuse old) old.bytes current.1.2
      (fun _ _ h => (of_decide_eq_true h).2)
    change some _ = some (Image.mk _ _ (queue _ (writes _ _)))
    rw [same,minimal]
  · intro f mem
    exact (selective _ _ current.1.2 safe f mem).trans (current.2 f mem).symm

end LinkClosure
