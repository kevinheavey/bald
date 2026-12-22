import LinkRetainedAgreement

namespace LinkRetained
open LinkObjects LinkPlan LinkReference
open LinkDelta (Answer Update commit result)

def fresh (e : Edit) := LinkReference.link e.request

inductive Matches : State → List Edit → List (Except String ByteArray) → State → Prop where
  | nil (s) : Matches s [] [] s
  | failed {s e es msg xs t}
      (bad : repair s e = .error msg) (same : fresh e = .error msg)
      (tail : Matches s es xs t) :
      Matches s (e::es) (.error msg::xs) t
  | published {s e es j u b xs t}
      (made : repair s e = .ok u) (same : fresh e = .ok b)
      (ok : Installed s e j u b)
      (tail : Matches (commit (.ok u)) es xs t) :
      Matches s (e::es) (.ok u.file::xs) t

/-- Compare all files emitted, matching failures in place. The tail
takes precisely the previous publication's file, binding rows and slots. -/
theorem histories (s : State) (es : List Edit) :
    Matches s es (LinkDelta.run repair s es).1 (LinkDelta.run repair s es).2 := by
  induction es generalizing s with
  | nil => exact .nil _
  | cons e es ih =>
    have step : Step s e (repair s e) (fresh e) := correct s e
    rw [LinkDelta.run]
    generalize made : repair s e = a at step ⊢
    generalize same : fresh e = b at step
    cases step with
    | failed msg => exact .failed made same (ih s)
    | installed ok => exact .published made same ok (ih _)

theorem refusal {s : State} {e : Edit} {msg : String} (bad : fresh e = .error msg) :
    repair s e = .error msg := by
  have step : Step s e (repair s e) (fresh e) := correct s e
  rw [bad] at step
  generalize repair s e = a at step ⊢
  cases step
  rfl

theorem rollback (s : State) (xs ys : List Edit)
    (bad : ∀ e ∈ ys, ∃ msg, fresh e = .error msg) :
    (LinkDelta.run repair s (xs ++ ys)).2 = (LinkDelta.run repair s xs).2 := by
  rw [LinkDelta.append]
  suffices ∀ t, (LinkDelta.run repair t ys).2 = t from this _
  induction ys with
  | nil => exact fun _ => rfl
  | cons y ys ih =>
    intro t
    obtain ⟨msg,err⟩ := bad y (by simp)
    rw [LinkDelta.run,refusal err,ih (fun e m => bad e (List.mem_cons_of_mem _ m))]
    rfl

theorem published {s : State} {e : Edit} {u : Update s} (good : repair s e = .ok u) :
    ∃ j b, fresh e = .ok b ∧ Installed s e j u b := by
  have step : Step s e (repair s e) (fresh e) := correct s e
  rw [good] at step
  generalize fresh e = b at step ⊢
  cases step with
  | installed ok => exact ⟨_,_,rfl,ok⟩

/-- Once published, even the reservation metadata is anchored to the
actual layout. Arbitrary initial metadata need not have this property. -/
def Anchored (m : Memo) := ∀ r ∈ m.rooms, r.base = atId m.placement r.id

theorem anchored {s : State} {e : Edit} {u : Update s} (good : repair s e = .ok u) :
    Anchored u.cache := by
  obtain ⟨_,_,_,ok⟩ := published good
  rw [ok.plan.1]
  intro r mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

/-- No rejected edit changes either coordinate of a surviving slot.
If the next repair retains that slot, it keeps both the original file
offset and the virtual address from the last successful edit. -/
theorem stable {s : State} {e f : Edit} {u : Update s} {failed : List Edit}
    (good : repair s e = .ok u)
    (bad : ∀ x ∈ failed, ∃ msg, fresh x = .error msg)
    {v : Update (LinkDelta.run repair (commit (.ok u)) failed).2}
    (next : repair (LinkDelta.run repair (commit (.ok u)) failed).2 f = .ok v)
    (kept : v.cache.reserved = true)
    {j : Job} (read : prepare f.request = .ok j) {p : Part} (live : p ∈ j.parts)
    {r : Room} (hit : previous u.cache p = some r) :
    atId v.cache.placement p.block.id = atId u.cache.placement p.block.id := by
  obtain ⟨k,_,_,ok⟩ := published next
  have h := ok.parsed
  rw [read] at h
  cases h
  have pin := ok.policy
  rw [ite_eq_left kept] at pin
  have prior : (LinkDelta.run repair (commit (.ok u)) failed).2.cache = u.cache :=
    congrArg LinkDelta.State.cache (rollback (commit (.ok u)) [] failed bad)
  rw [prior] at pin
  have room : u.cache.rooms.find? (·.fits p) = some r := hit
  have id := List.find?_some room
  simp only [Room.fits,Bool.and_eq_true,beq_iff_eq] at id
  have addr := anchored good r (List.mem_of_find?_eq_some room)
  rw [id.1.1.1.1.1.1] at addr
  exact (pin p live r hit).trans addr

end LinkRetained
