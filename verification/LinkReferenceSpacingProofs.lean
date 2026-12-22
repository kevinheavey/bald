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
  | .assign name t :: es => do interpret ctx (← ctx.put e name t) es
  | .check t :: es => do
    ctx.test e t
    interpret ctx e es
  | .fill _ :: es => interpret ctx e es

theorem scheduled {ctx : Globals} {zero : Bool} {e : Script.Env} {n : Nat} {es : List Event} {ds : Schedule} {style : Array Nat}
    (before : n ≤ e.dot) (fit : e.dot < Relr.Dynamic.Place.bound)
    (ok : schedule ctx zero e n es style = some ds) :
    interpret ctx e es = some (place n (inputs es) ds.padding, finish n (inputs es) ds.padding,ds.symbols) := by
  induction es generalizing e n ds style with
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
      obtain ⟨more,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      obtain ⟨le,bound⟩ := Globals.moved advance fit
      simpa [interpret,advance,inputs,List.filterMap_cons,Event.part] using ih (Nat.le_trans before le) bound pass
    | check t =>
      rw [schedule] at ok
      obtain ⟨_,test,ok⟩ := Script.bind_ok.mp ok
      simpa [interpret,test,inputs,List.filterMap_cons,Event.part] using ih before fit ok
    | fill t =>
      rw [schedule] at ok
      obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
      simpa [interpret,inputs,List.filterMap_cons,Event.part] using ih before fit ok

def writes (x : Script.Fill.Span) :=
  (List.range x.size).map fun i => (x.addr+i,Script.Fill.byte x.pattern i)

def paint (zero : Bool) (style : Array Nat) (lo hi : Nat) :=
  if zero || style.isEmpty then [] else writes ⟨lo,hi-lo,style⟩

private theorem recorded (zero : Bool) (style : Array Nat) (lo hi : Nat)
    (tail : List Script.Fill.Span) :
    (Script.Fill.record zero style lo hi tail).flatMap writes =
      paint zero style lo hi ++ tail.flatMap writes := by
  by_cases small : hi ≤ lo
  · simp [Script.Fill.record,paint,small,Nat.sub_eq_zero_of_le small,writes]
  simp only [Script.Fill.record,decide_eq_false small,Bool.or_false,paint]
  split <;> simp

/-- Direct execution emits a fresh copy of the pattern for each
advance and each alignment. It never consults the stored padding list. -/
def paintBody (ctx : Globals) (zero : Bool) (e : Script.Env) (style : Array Nat) :
    List Event → Option (List (Nat × Nat))
  | [] => some []
  | .emit p :: es => do
    let a := start p (cursor p e.dot)
    return paint zero style e.dot a ++ (← paintBody ctx zero (ctx.insert e p a) style es)
  | .assign n t :: es => do
    let next ← ctx.put e n t
    return paint zero style e.dot next.dot ++ (← paintBody ctx zero next style es)
  | .fill t :: es => do paintBody ctx zero e (← Script.Fill.pattern e t) es
  | .check _ :: es => paintBody ctx zero e style es

theorem scheduled_fills {ctx : Globals} {zero : Bool} {e : Script.Env} {n : Nat} {es : List Event}
    {ds : Schedule} {style : Array Nat} (ok : schedule ctx zero e n es style = some ds) :
    paintBody ctx zero e style es = some (ds.fills.flatMap writes) := by
  induction es generalizing e n ds style with
  | nil =>
    rw [schedule] at ok
    obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
    cases ok
    rfl
  | cons step es ih =>
    cases step with
    | emit p =>
      rw [schedule] at ok
      obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨tail,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      simp [paintBody,ih pass,recorded]
    | assign name t =>
      rw [schedule] at ok
      obtain ⟨next,advance,ok⟩ := Script.bind_ok.mp ok
      obtain ⟨tail,pass,ok⟩ := Script.bind_ok.mp ok
      cases ok
      simp [paintBody,advance,ih pass,recorded]
    | check t =>
      rw [schedule] at ok
      obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
      exact ih ok
    | fill t =>
      rw [schedule] at ok
      obtain ⟨_,set,ok⟩ := Script.bind_ok.mp ok
      simp [paintBody,set,ih ok]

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
