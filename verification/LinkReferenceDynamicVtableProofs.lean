import LinkReferenceDynamicVtables

/-! Two paths to a shared base agree on its actual displacement.
The paths can have different lengths, rows and address points. -/
namespace LinkReference.Dynamic.Vtables
open LinkObjects Relr.Elf

open Rtti (Route BaseId)

def follow (b : ByteArray) (t : Table) (ps : List Point) :
    Int → List Rtti.Base → Option Int
  | pos, [] => some pos
  | pos, a :: rest => (child b t ps pos a).bind fun next => follow b t ps next rest

variable {b : ByteArray} {t : Table} {ps : List Point} {ds : List Rtti.Node}
    {root target : BaseId} {l : Layout}

theorem closed (ok : placed b t ps ds root = .ok l) : Closed b t ps ds root l := by
  unfold placed at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,guarded,ok⟩ := bind_read ok
  cases ok
  exact of_decide_eq_true (checked guarded)

theorem Closed.route (h : Closed b t ps ds root l) {name pos path}
    (start : (name,pos) ∈ l) (p : Route ds name path target) :
    ∃ offset, (target,offset) ∈ l ∧ l.lookup target = some offset ∧ follow b t ps pos path = some offset := by
  induction p generalizing pos with
  | here => exact ⟨pos,start,(h.2 _ start).1,rfl⟩
  | step source edge _ ih =>
    obtain ⟨_,_,found,rows⟩ := (h.2 _ start).2.2
    rw [source] at found
    cases found
    obtain ⟨⟨n,v⟩,mem,rfl,step⟩ := rows _ edge
    obtain ⟨out,member,lookup,rest⟩ := ih mem
    exact ⟨out,member,lookup,by simp [follow,step,rest]⟩

theorem diamond (ok : placed b t ps ds root = .ok l) {left right}
    (p : Route ds root left target) (q : Route ds root right target) :
    ∃ offset, follow b t ps 0 left = some offset ∧ follow b t ps 0 right = some offset := by
  have h := closed ok
  obtain ⟨x,_,hx,a⟩ := h.route h.1 p
  obtain ⟨y,_,hy,c⟩ := h.route h.1 q
  exact ⟨x,a,c.trans (hy.symm.trans hx)⟩

/-- The virtual edge discards the path to its declaring subobject. -/
theorem shared {a b : Rtti.Base} (same : a.name = b.name)
    (va : a.isVirtual = true) (vb : b.isVirtual = true) (x y : BaseId) :
    x.via a = y.via b := by simp [BaseId.via,same,va,vb]

/-- Independent subobjects of the same type cannot
alias, even if they have equal field values or no data members. -/
theorem distinct (ok : placed b t ps ds root = .ok l) {left right other}
    (p : Route ds root left target) (q : Route ds root right other)
    (same : target.name = other.name) (different : target ≠ other) :
    ∃ x y, follow b t ps 0 left = some x ∧ follow b t ps 0 right = some y ∧ x ≠ y := by
  have h := closed ok
  obtain ⟨x,hx,_,a⟩ := h.route h.1 p
  obtain ⟨y,hy,_,c⟩ := h.route h.1 q
  exact ⟨x,y,a,c,fun eq => different ((h.2 _ hx).2.1 _ hy same eq)⟩

end LinkReference.Dynamic.Vtables
