import Variants

/-! One name can have several signature classes but one current entry.
The reference policy uses an exact lookup, even for the current class. -/
open Aeneas Aeneas.Std Result variants Binding
namespace Wasm.Signature

abbrev Entry := Std.U32 × Binding
abbrev Rows := List Entry
abbrev Slot := Std.Usize

def retained : Binding → Bool
  | .Defined _ => true
  | .Undefined _ called => called

def defined : Binding → Bool
  | .Defined _ => true
  | _ => false

def demanded : Binding → Bool
  | .Undefined weak _ => !weak
  | _ => false

def write (i : Slot) (e : Entry) (append := false) : Update := ⟨i,append,some (i,e)⟩
def keep (i : Slot) (append := false) : Update := ⟨i,append,none⟩

def offer (i n : Slot) (p : Entry) (c : Std.U32) (weak : Bool) (hit : Option Slot) : Update :=
  if !retained p.2 then write i (c,Defined weak)
  else match hit with
       | none => keep n true
       | some j => if weak && defined p.2 then keep j else write j (c,Defined weak)

def request (i : Slot) (p : Entry) (c : Std.U32) (weak called : Bool) (hit : Option Slot) : Update :=
  let remember := called && hit.isNone
  match p.2 with
  | Defined _ => keep i remember
  | Undefined wasWeak wasCalled =>
    if !wasCalled && called && c != p.1 then write i (c,Undefined weak true)
    else write i (p.1,Undefined (wasWeak && weak) (wasCalled || called)) remember

def policy (i n : Slot) (old : Option Entry) (e : Entry) (hit : Option Slot) : Update :=
  match old with
  | none => keep n true
  | some p =>
    match e.2 with
    | Defined weak => offer i n p e.1 weak hit
    | Undefined weak called => request i p e.1 weak called hit

def agrees (i : Slot) (old : Option Entry) (c : Std.U32) (hit : Option Slot) :=
  ∀ p ∈ old, c = p.1 → hit = some i

variable {F : Type} (f : core.ops.function.FnOnce F Unit (Option Slot)) (state : F)
  (i n : Slot) (p c : Std.U32) (b : Binding) (hit : Option Slot)

set_option maxHeartbeats 1000000 in
theorem definition (weak : Bool) (run : f.call_once state () = ok hit)
    (same : c = p → hit = some i) :
    transition f (some (i,p,b)) n (c,Defined weak) state = ok (offer i n (p,b) c weak hit) := by
  by_cases eq : c = p
  · subst c
    specialize same rfl
    subst hit
    cases b with
    | Defined w => cases weak <;> simp [transition,offer,retained,defined,keep,write]
    | Undefined w d => cases d <;> simp [transition,offer,retained,defined,write]
  · have ne : c.val ≠ p.val := fun h => eq (UScalar.eq_of_val_eq h)
    cases hit <;> cases b with
    | Defined w => cases weak <;> simp [transition,offer,retained,defined,keep,write,ne,run]
    | Undefined w d => cases d <;> simp [transition,offer,retained,defined,keep,write,ne,run]

set_option maxHeartbeats 1600000 in
theorem reference (weak called : Bool) (run : f.call_once state () = ok hit)
    (same : c = p → hit = some i) :
    transition f (some (i,p,b)) n (c,Undefined weak called) state =
      ok (request i (p,b) c weak called hit) := by
  by_cases eq : c = p
  · subst c
    specialize same rfl
    subst hit
    cases b with
    | Defined w => cases called <;> simp [transition,request,keep]
    | Undefined w d =>
      cases w <;> cases d <;> cases called <;> simp [transition,request,write]
  · have ne : c.val ≠ p.val := fun h => eq (UScalar.eq_of_val_eq h)
    cases b with
    | Defined w => cases called <;> simp [transition,request,keep,ne,run,core.option.Option.is_none]
    | Undefined w d =>
      cases w <;> cases d <;> cases called <;>
        simp [transition,request,write,ne,run,core.option.Option.is_none]

theorem transition_eq (old : Option Entry) (e : Entry)
    (run : f.call_once state () = ok hit) (same : agrees i old e.1 hit) :
    transition f (old.map (i,·)) n e state = ok (policy i n old e hit) := by
  obtain ⟨c,b⟩ := e
  cases old with
  | none => rfl
  | some row =>
    obtain ⟨p,x⟩ := row
    cases b with
    | Defined w => exact definition f state i n p c x hit w run (same _ rfl)
    | Undefined w d => exact reference f state i n p c x hit w d run (same _ rfl)

#print axioms definition
#print axioms reference
#print axioms transition_eq

end Wasm.Signature
