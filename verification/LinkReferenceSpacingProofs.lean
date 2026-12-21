import LinkReferenceSpacing

/-! Relate a direct execution of the section body to the ordinary
packer with a list of reserved distances. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

/-- Emit a piece at the location counter after rounding. An assignment
changes only the environment. Assertions observe the counter in place. -/
def interpret (ctx : Globals) (e : Script.Env) : List Event → Option (List Piece × Nat × Bindings)
  | [] => some ([],e.dot,e.symbols)
  | .emit p :: es => do
    let addr := start p (cursor p e.dot)
    let (ps,stop,syms) ← interpret ctx (ctx.insert e p addr) es
    return (⟨p,addr⟩::ps,stop,syms)
  | .assign name t :: es => do interpret ctx (← ScriptWords.assign e name t) es
  | .check t :: es => do
    let v ← Script.eval e t
    guard (v.n != 0)
    interpret ctx e es

theorem scheduled {ctx : Globals} {zero : Bool} {e : Script.Env} {n : Nat} {es : List Event} {ds : Schedule}
    (before : n ≤ e.dot) (fit : e.dot < Relr.Dynamic.Place.bound)
    (ok : schedule ctx zero e n es = some ds) :
    interpret ctx e es = some (place n (inputs es) ds.padding, finish n (inputs es) ds.padding,ds.symbols) := by
  induction es generalizing e n ds with
  | nil =>
    rw [schedule] at ok
    obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
    cases ok
    simp [interpret,inputs,place,finish,Nat.add_sub_of_le before]
  | cons step es ih =>
    cases step with
    | emit p =>
      rw [schedule] at ok
      obtain ⟨_,fits,ok⟩ := Script.bind_ok.mp ok
      have space := of_decide_eq_true ((Bool.and_eq_true ..).mp (Script.guard_ok fits)).2
      obtain ⟨_,valid,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨more,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      have next := (Bool.and_eq_true _ _).mp (Script.guard_ok valid)
      have bound := of_decide_eq_true next.2
      let a := start p (cursor p e.dot)
      have rest := ih (e := ctx.insert e p a) (n := a + p.size)
        (Nat.le_refl _) (Nat.lt_trans bound (by decide : 2^47 < Relr.Dynamic.Place.bound)) pass
      simp [interpret,rest,inputs,Event.part,place,finish,Nat.add_sub_of_le space,a]
    | assign name t =>
      rw [schedule] at ok
      obtain ⟨next,advance,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨le,bound⟩ := ScriptWords.moved advance fit
      simpa [interpret,advance,inputs,List.filterMap_cons,Event.part] using ih (Nat.le_trans before le) bound ok
    | check t =>
      rw [schedule] at ok
      obtain ⟨v,test,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨_,pass,ok⟩ := Script.bind_ok.mp ok
      have truth : v.n ≠ 0 := by simpa using Script.guard_ok pass
      simpa [interpret,test,truth,guard,inputs,List.filterMap_cons,Event.part] using ih before fit ok

/-- A nonempty reservation occupies exactly the distance advanced,
with the final dot unchanged and no unaccounted padding. -/
theorem reservation {p : Part} {prev dot : Nat} (privatePart : reserved p)
    (align : p.alignment = 1) (positive : 0 < p.size)
    (fits : fitsReservation p prev dot) :
    start p (cursor p dot) = prev ∧ prev + p.size = dot := by
  have ne : p.size ≠ 0 := by omega
  have span : prev + p.size = dot := by simpa [fitsReservation,privatePart,ne] using fits
  simp [cursor,privatePart,start,align,roundTo,← span]

end LinkReference.Packing.ScriptLayout
