import LinkEagerOrigin

/-! Compute the destination from the definition returned by the
physical binding fold. Only a synthetic linker assignment needs to
look up its value in the plan. COMMON takes its size from the global. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Extracted.Reader LinkReference.Batch LinkReference.Defining
open Direct.bald_resolve_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4100000

abbrev Answer := Result (Resolution Destination)

def missing (weak : Bool) : Answer :=
  if weak then ok (.resolved Extracted.weakTarget) else ok .missing

def resolved (target : Result Destination) : Answer := do
  let t ← target
  ok (.resolved t)

def deliver (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout) (k : Nat)
    (weak : Bool) (v : Definition) : Answer :=
  match v with
  | .WeakUndef => missing weak
  | .Section id => resolved (fromId mode r j l id)
  | .Common size _ => resolved do
    let addr ← Storage.address (Native.mapFor j l) l (inputCommon + LinkIndex.stride * k)
    ok (GlobalValue.destination addr size)
  | .LinkerDefined =>
    match lookup j.source.input k with
    | some d => ok (.resolved (translated l d))
    | none => fail .panic
  | _ => fail .panic

def expected (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (weak : Bool) (o : Option Defn) : Answer :=
  match o with
  | none => missing weak
  | some d => resolved (GlobalValue.assign mode r j l d)

variable {r : Request} {j : Job} {k : Nat} {v : Definition} {rank : Std.U8} {o : Option Defn}

theorem delivered (mode : GlobalValue.Mode) (l : Layout) (weak : Bool)
    (ready : prepare r = .ok j) (fits : FitsFiles j)
    (win : lookup j.source.input k = o) (view : View r j k o v rank) :
    deliver mode r j l k weak v = expected mode r j l weak o := by
  cases view with
  | missing => rfl
  | regular d origin =>
    rcases origin with ⟨assigned,_⟩ | physical
    · simp [Defining.definition,Defining.symbol,assigned,deliver,win,expected,
        GlobalValue.assign,Winning.physical,inputCommon,resolved]
    obtain ⟨id,fields,run⟩ := from_id mode l ready fits win physical
    rw [fields,deliver,run,expected]
  | common size align =>
    let d := Common.defn ⟨k,[],size,align,false⟩
    have sec : d.sectionId % LinkIndex.stride = inputCommon :=
      (LinkIndex.split (i := k) (s := inputCommon) (by decide)).2
    have raw : Winning.physical d = false := by simp [Winning.physical,sec]
    change _ = expected mode r j l weak (some d)
    rw [expected,GlobalValue.assign,ite_eq_right (by simp [raw]),ite_eq_left sec,deliver]
    rfl

end LinkReference.Eager
