import LinkReferenceDynamicCatch
import LinkReferenceDynamicVirtualPath

namespace LinkReference.Dynamic.Rtti

/-- Reachability is independent of the traversal order and fuel.
It includes every edge, even a private one. -/
inductive Visit (ds : List Entry) : BaseId → Candidate → Prop
  | here {id d} (read : descriptor ds id = some d) : Visit ds id ⟨id,true,[]⟩
  | step {id d i a c} (read : descriptor ds id = some d)
      (edge : (i,a) ∈ d.parents.indexed) (next : Visit ds (id.via a) c) :
      Visit ds id (c.prepend d i a)

private theorem children {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,row,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨zs,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨l,r⟩ := ih tail
    constructor
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨y,by simp,row⟩
      obtain ⟨b,hb,eq⟩ := l _ rest
      exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨x,by simp,row⟩
      obtain ⟨a,ha,eq⟩ := r _ rest
      exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

variable {ds : List Entry} {id : BaseId} {cs : List Candidate} {c : Candidate} {n : Nat}

theorem paths_exact (ok : paths ds n id = some cs) : c ∈ cs ↔ Visit ds id c := by
  induction n generalizing id cs c with
  | zero => simp [paths] at ok
  | succ n ih =>
    rw [paths] at ok
    obtain ⟨d,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rows,found,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨forward,back⟩ := children found
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with rfl | sub
      · exact .here read
      obtain ⟨row,hrow,member⟩ := List.mem_flatten.mp sub
      obtain ⟨⟨i,a⟩,edge,eq⟩ := back _ hrow
      obtain ⟨tail,ok,eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
      exact .step read edge ((ih ok).mp hv)
    · intro visit
      cases visit with
      | here => exact List.mem_cons_self
      | step source edge next =>
        cases Option.some.inj (source.symm.trans read)
        obtain ⟨row,hrow,eq⟩ := forward _ edge
        obtain ⟨tail,ok,eq⟩ := Option.bind_eq_some_iff.mp eq
        cases eq
        exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
          ⟨_,hrow,List.mem_map.mpr ⟨_,(ih ok).mpr next,rfl⟩⟩)

/-- The existence of a public path alone does not suffice. Every
path to the named type must end at this very same subobject. -/
def Match (ds : List Entry) (id : BaseId) (name : Name) (c : Candidate) :=
  Visit ds id c ∧ c.target.name = name ∧ c.visible = true ∧
    ∀ other, Visit ds id other → other.target.name = name → other.target = c.target

variable {name : Name}

theorem selected (ok : paths ds n id = some cs) (pick : selectBase cs name = some c) :
    Match ds id name c := by
  unfold selectBase at pick
  obtain ⟨x,found,pick⟩ := Option.bind_eq_some_iff.mp pick
  obtain ⟨_,all,pick⟩ := Option.bind_eq_some_iff.mp pick
  cases pick
  have h := List.mem_filter.mp (List.mem_of_find?_eq_some found)
  refine ⟨(paths_exact ok).mp h.1,beq_iff_eq.mp h.2,List.find?_some found,?_⟩
  intro other visit same
  unfold guard at all
  split at all
  · rename_i eq
    exact beq_iff_eq.mp (List.all_eq_true.mp eq other
      (List.mem_filter.mpr ⟨(paths_exact ok).mpr visit,beq_iff_eq.mpr same⟩))
  · cases all

theorem selection_exact (ok : paths ds n id = some cs) :
    (selectBase cs name).isSome ↔ ∃ v, Match ds id name v := by
  constructor
  · intro h
    obtain ⟨v,pick⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v,selected ok pick⟩
  · rintro ⟨v,visit,same,pub,unique⟩
    let xs := cs.filter (·.target.name == name)
    have mem : v ∈ xs := List.mem_filter.mpr ⟨(paths_exact ok).mpr visit,beq_iff_eq.mpr same⟩
    have found : (xs.find? Candidate.visible).isSome := List.find?_isSome.mpr ⟨v,mem,pub⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp found
    have eq : ∀ w ∈ xs, w.target = v.target := by
      intro w hw
      obtain ⟨m,e⟩ := List.mem_filter.mp hw
      exact unique w ((paths_exact ok).mp m) (beq_iff_eq.mp e)
    have all : xs.all (·.target == x.target) := List.all_eq_true.mpr fun w hw =>
      beq_iff_eq.mpr ((eq w hw).trans (eq x (List.mem_of_find?_eq_some hx)).symm)
    unfold selectBase
    change (do let c ← xs.find? Candidate.visible; guard (xs.all (·.target == c.target)); pure c).isSome
    rw [hx]
    simp [-List.all_eq_true,guard,all]

theorem ambiguous {x y : Candidate} (ok : paths ds n id = some cs)
    (a : Visit ds id x) (b : Visit ds id y)
    (left : x.target.name = name) (right : y.target.name = name)
    (different : x.target ≠ y.target) : selectBase cs name = none := by
  cases h : selectBase cs name with
  | none => rfl
  | some v =>
    have same := (selected ok h).2.2.2
    exact False.elim (different ((same _ a left).trans (same _ b right).symm))

theorem converted {src} (ok : conversion ds src name = some (some c)) :
    Match ds ⟨src,[]⟩ name c := by
  unfold conversion at ok
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  exact selected read (Option.some.inj ok)

/-- External object memory supplies the address points and signed
virtual offsets. The descriptor sequence, row numbers and access
rights come from the search, not the memory observations. -/
def Observed (mem : Relr.Store.File) : List (Entry × Nat) → Nat → Nat → Prop
  | [], obj, out => obj = out
  | (d,i)::rest, obj, out => ∀ a, (i,a) ∈ d.parents.indexed →
    ∃ mid, Subobject mem a obj mid ∧ Observed mem rest mid out

theorem Visit.objectPath {mem obj out} (visit : Visit ds id c) (pub : c.visible = true)
    (seen : Observed mem c.hops obj out) :
    ∃ d z, d.name = id.name ∧ z.name = c.target.name ∧ ObjectPath ds mem d obj c.hops z out := by
  induction visit generalizing obj with
  | @here id d read =>
    have same : d.name = id.name := by simpa using List.find?_some read
    change obj = out at seen
    subst out
    exact ⟨d,d,same,same,.here (List.mem_of_find?_eq_some read)⟩
  | @step id d i a c read edge next ih =>
    have same : d.name = id.name := by simpa using List.find?_some read
    obtain ⟨visible,rest⟩ := Bool.and_eq_true_iff.mp pub
    obtain ⟨mid,sub,seen⟩ := seen a edge
    obtain ⟨e,z,base,target,path⟩ := ih rest seen
    exact ⟨d,z,same,target,.step (List.mem_of_find?_eq_some read) edge base.symm visible sub path⟩

theorem chosenPath {src mem obj out} (ok : conversion ds src name = some (some c))
    (seen : Observed mem c.hops obj out) :
    ∃ d z, d.name = src ∧ z.name = name ∧ ObjectPath ds mem d obj c.hops z out := by
  obtain ⟨visit,same,pub,_⟩ := converted ok
  obtain ⟨d,z,root,target,path⟩ := visit.objectPath pub seen
  exact ⟨d,z,root,target.trans same,path⟩

end LinkReference.Dynamic.Rtti

namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Elf Relr.Store

/-- The handler pointer obtained from the audited LSDA leads to
the chosen object, at every load bias and relocation order. -/
theorem Libc.catchObject {x : Libc.Image} {b : ByteArray} (cert : Libc.Certificate x b)
    (bias : Nat) {scope} (ok : applies scope cert.obj.mem cert.obj.rs)
    {schedule} (pm : List.Perm schedule (cert.obj.rs.map Relr.Dynamic.Request.lower))
    {exc : Exceptions.Expected} (has : exc ∈ x.exceptions)
    {r : Exceptions.Placed} (member : r ∈ exc.records)
    {t : Exceptions.TypeEntry} (typed : t ∈ r.types) (user : Cxx.imported t.name = false)
    {src c mem obj out} (pick : Rtti.conversion x.classes src t.name = some (some c))
    (seen : Rtti.Observed mem c.hops obj out) :
    let m := relocate scope cert.obj.mem cert.obj.rs bias schedule
    ∃ d ∈ x.classes, d.name = src ∧
      Rtti.walk m mem bias (peek 8 m t.slot) c.hops ((bias+d.address) % 2^64) obj = some out := by
  obtain ⟨d,_,root,target,path⟩ := Rtti.chosenPath pick seen
  exact ⟨d,path.live.1,root,Libc.virtualHandler cert bias ok pm has member typed user path target⟩

namespace TlsStartup
open Relr.Dynamic.Runtime (Call Config)
open TlsUse.Runtime (Trace)

theorem catchObject {x : Image} {b : ByteArray} {cert : Certificate x b} {cfg : Config}
    (t : Trace cert.tls cfg) (h : List Call) {bias : Nat} (abi : Rebased t bias)
    {e : Exceptions.Expected} (has : e ∈ x.exceptions) {r : Exceptions.Placed}
    (member : r ∈ e.records) {a : Exceptions.TypeEntry} (typed : a ∈ r.types)
    (user : Cxx.imported a.name = false) {src c mem obj out}
    (pick : Rtti.conversion x.classes src a.name = some (some c))
    (seen : Rtti.Observed mem c.hops obj out) :
    let m := t.mem h
    let site := Relr.Dynamic.PltX86.rip (bias+r.typeField a) (peek 4 m (r.typeField a))
    ∃ d ∈ x.classes, d.name = src ∧
      Rtti.walk m mem bias (peek 8 m (site-bias)) c.hops ((bias+d.address) % 2^64) obj = some out := by
  obtain ⟨d,_,root,target,path⟩ := Rtti.chosenPath pick seen
  exact ⟨d,path.live.1,root,virtualHandler t h abi has member typed user path target⟩

end TlsStartup
end LinkReference.Dynamic
