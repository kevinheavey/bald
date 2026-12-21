import KindValidate
import KindConnection

/-! Continue the output-kind proof through validation of the options
used for collection, stripping and the linker-defined symbols. The
shared-memory check precedes the mode and section checks. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open Wasm.Kind Wasm.Kind.Link
namespace Wasm.Runtime

def inputs (f : ThreadRequests) (g : Option Bool) (s : Strip) (c : Bool) : LinkOptions :=
  ⟨s,c,false,none,g,false,f.shared_memory,false,false⟩

def tableFor (q : Requests) (f : ThreadRequests) : table.Configured :=
  .Ready (chosen ⟨false,false,false⟩ q f.cooperative)

def invalid (q : Requests) (f : ThreadRequests) (g : Option Bool) (s : Strip) (c : Bool) :=
  (q.pie && (q.relocatable || q.shared)) || (c && keeps s) ||
    (q.relocatable && (g == some true || c || f.shared_memory))

def active (q : Requests) (g : Option Bool) := !q.relocatable && g != some false

theorem checks (q : Requests) (f : ThreadRequests) (g : Option Bool) (s : Strip) (c : Bool) :
    reject (inputs f g s c) q (tableFor q f) = invalid q f g s c := by
  cases h : q.relocatable <;> rcases g with _|_|_ <;>
    simp [reject,inputs,badPartial,gc,compression,ambiguous,badKind,badBase,Link.names,
      invalid,tableFor,h,Bool.or_comm,Bool.or_left_comm,Bool.or_assoc]

theorem enabled (q : Requests) (f : ThreadRequests) (g : Option Bool) (s : Strip) (c : Bool)
    (okMode : invalid q f g s c = false) :
    gc (inputs f g s c) q = active q g := by
  cases h : q.relocatable <;> rcases g with _|_|_ <;>
    simp [gc,inputs,active,h,invalid] at okMode ⊢

theorem gate (q : Requests) (f : ThreadRequests) (g : Option Bool) (s : Strip) (c : Bool) :
    prepare (inputs f g s c) q (tableFor q f) =
      ok (if invalid q f g s c then .Err ⟨inputs f g s c,q,false⟩
        else .Ok ⟨mode q,active q g,(entry q).map .Borrowed,sections s c,
          policyOf (tableFor q f)⟩) := by
  rw [Link.validate,verdict,checks]
  cases h : invalid q f g s c with
  | true => rfl
  | false =>
    rw [enabled q f g s c h]
    simp [Link.select,inputs]

def memoryFor (q : Requests) : memory.Interface Str :=
  if q.shared then .Imported .Standard none
  else if q.relocatable then .PrivateDefinition else .ExportedDefinition .Standard

def tmode (f : ThreadRequests) :=
  if f.shared_memory then Threading.SharedMemory else if f.cooperative then .Cooperative else .Single

theorem connected (q : Requests) (f : ThreadRequests) :
    connection q ⟨none,none⟩ ⟨false,false,false⟩ f =
    ok (if f.shared_memory && f.cooperative then .Err ⟨none,false,true⟩
      else .Ok ⟨memoryFor q,tableFor q f,tmode f⟩) := by
  rw [interfaces]
  have m : binding ⟨none,none⟩ q = some (memoryFor q) := by
    cases h : q.shared <;> cases r : q.relocatable <;> simp [binding,memoryFor,h,r]
  obtain ⟨sh,co⟩ := f
  cases sh <;> cases co <;> simp [join,m,configured,Kind.invalid,faults,threads,tmode,tableFor]

#print axioms checks
#print axioms enabled
#print axioms gate
#print axioms connected
end Wasm.Runtime
