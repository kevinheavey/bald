import Kind

/-! The two sticky flags and the last PIE switch can be recovered from
the public result, including all three conflict variants. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

abbrev Decision := core.result.Result OutputKind Conflict

def flags : Decision → Requests
  | .Ok .Executable => ⟨false,false,false⟩
  | .Ok .Pie => ⟨false,false,true⟩
  | .Ok .Shared => ⟨false,true,false⟩
  | .Ok .Relocatable => ⟨true,false,false⟩
  | .Ok .RelocatableShared => ⟨true,true,false⟩
  | .Err .PieWithShared => ⟨false,true,true⟩
  | .Err .PieWithRelocatable => ⟨true,false,true⟩
  | .Err .PieWithBoth => ⟨true,true,true⟩

def prefer (q : Requests) := q.shared || q.pie

def entry (q : Requests) : Option Str :=
  if q.relocatable then none
  else if q.shared then some (toStr "__wasm_call_ctors") else some (toStr "_start")

theorem outputFlags (q : Requests) :
    ∃ d, output q = ok (prefer q,d) ∧ flags d = q := by
  obtain ⟨r,s,p⟩ := q
  cases r <;> cases s <;> cases p <;>
    simp [output,Requests.prefer_shared_libraries,Requests.resolve,prefer,flags]

theorem properties (k : OutputKind) :
    let q := flags (.Ok k)
    details k = ok (q.relocatable,q.shared,prefer q,entry q) := by
  cases k <;>
    simp [details,OutputKind.relocatable,OutputKind.shared,OutputKind.pic,
      OutputKind.Insts.CoreCmpPartialEqOutputKind.eq,OutputKind.default_entry,
      Discriminant.read_discriminant,OutputKind.read_discriminant,flags,prefer,entry]

def change (q : Requests) : Flag → Requests
  | .Relocatable => { q with relocatable := true }
  | .Shared => { q with shared := true }
  | .Pie => { q with pie := true }
  | .NoPie => { q with pie := false }

theorem stepFlag (q : Requests) (f : Flag) : event q f = ok (change q f) := by
  cases f <;> rfl

def empty : Requests := ⟨false,false,false⟩
theorem start : kind.init = ok empty := by
  simp [kind.init,Requests.Insts.CoreDefaultDefault.default,empty,core.default.DefaultBool.default]

def run : List Flag → Requests → Result Requests
  | [], q => ok q
  | f::fs, q => event q f >>= run fs

def state (xs : List Flag) (q : Requests) : Requests :=
  let pie : Flag → Option Bool := fun f => match f with
    | .Pie => some true
    | .NoPie => some false
    | _ => none
  ⟨q.relocatable || xs.any (fun f => match f with | .Relocatable => true | _ => false),
   q.shared || xs.any (fun f => match f with | .Shared => true | _ => false),
   (xs.reverse.findSome? pie).getD q.pie⟩

theorem history (xs : List Flag) (q : Requests) :
    run xs q = ok (state xs q) := by
  induction xs generalizing q with
  | nil => simp [run,state]
  | cons f xs ih =>
    rw [run,stepFlag,bind_tc_ok,ih]
    cases f <;> simp [state,List.findSome?_append,change]

#print axioms outputFlags
#print axioms properties
#print axioms history

end Wasm.Kind
