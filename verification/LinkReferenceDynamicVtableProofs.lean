import LinkReferenceDynamicVtables

/-! Two paths to a shared base agree on its actual displacement.
The paths can have different lengths, rows and address points. -/
namespace LinkReference.Dynamic.Vtables
open LinkObjects Relr.Elf

inductive Route (ds : List Rtti.Node) : Name → List Rtti.Base → Name → Prop
  | here {name} : Route ds name [] name
  | step {name d a rest target}
      (source : Rtti.find ds name = some d) (edge : a ∈ d.parents)
      (tail : Route ds a.name rest target) : Route ds name (a :: rest) target

def follow (b : ByteArray) (t : Table) (ps : List Point) :
    Int → List Rtti.Base → Option Int
  | pos, [] => some pos
  | pos, a :: rest => (child b t ps pos a).bind fun next => follow b t ps next rest

variable {b : ByteArray} {t : Table} {ps : List Point} {ds : List Rtti.Node}
    {root target : Name} {l : Layout}

theorem closed (ok : placed b t ps ds root = .ok l) : Closed b t ps ds root l := by
  unfold placed at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,guarded,ok⟩ := bind_read ok
  cases ok
  exact of_decide_eq_true (checked guarded)

theorem Closed.route (h : Closed b t ps ds root l) {name pos path}
    (start : (name,pos) ∈ l) (p : Route ds name path target) :
    ∃ offset, l.lookup target = some offset ∧ follow b t ps pos path = some offset := by
  induction p generalizing pos with
  | here => exact ⟨pos,(h.2 _ start).1,rfl⟩
  | step source edge _ ih =>
    obtain ⟨_,_,found,rows⟩ := (h.2 _ start).2
    rw [source] at found
    cases found
    obtain ⟨⟨n,v⟩,mem,rfl,step⟩ := rows _ edge
    obtain ⟨out,lookup,rest⟩ := ih mem
    exact ⟨out,lookup,by simp [follow,step,rest]⟩

theorem diamond (ok : placed b t ps ds root = .ok l) {left right}
    (p : Route ds root left target) (q : Route ds root right target) :
    ∃ offset, follow b t ps 0 left = some offset ∧ follow b t ps 0 right = some offset := by
  have h := closed ok
  obtain ⟨x,hx,a⟩ := h.route h.1 p
  obtain ⟨y,hy,c⟩ := h.route h.1 q
  exact ⟨x,a,c.trans (hy.symm.trans hx)⟩

end LinkReference.Dynamic.Vtables
