import LinkLayoutClosure

/-!
A body may move and leave a jump, which calls still name. The public address
must be identical across address-taking and PC-relative data, and across all
callers of the same body. It is the body or the place that the E8 call names.
Decode one executable E9 when needed.
-/
namespace LinkLayout

open Relr.Store

structure Probe where
  caller : Nat
  pc : Nat
  pointer : Nat
  pointerAddress : Nat
  delta : Nat
  deltaAddress : Nat
  entry : Nat
  callee : Nat
  body : Nat
  jump : Nat
  deriving Repr

def Probe.extra (p : Probe) : List Field :=
  ⟨.literal,p.caller,p.pc,0,0xe8⟩ ::
    if p.callee = p.body then []
    else [⟨.literal,p.jump,p.callee,0,0xe9⟩, ⟨.pc32,p.jump+1,p.callee+1,p.body,-4⟩]

def Probe.call (p : Probe) : Field := ⟨.plt32,p.caller+1,p.pc+1,p.callee,-4⟩
def Probe.ptr (p : Probe) : Field := ⟨.abs64,p.pointer,p.pointerAddress,p.entry,0⟩
def Probe.relative (p : Probe) : Field := ⟨.pc32,p.delta,p.deltaAddress,p.entry,0⟩

def Probe.Present (p : Probe) (i : Image) :=
  p.call ∈ i.fields ∧ p.ptr ∈ i.fields ∧ p.relative ∈ i.fields ∧
  (∀ f ∈ p.extra, f ∈ i.fields) ∧ (p.jump = 0 ↔ p.callee = p.body) ∧
  (p.entry = p.body ∨ p.entry = p.callee)

instance (p : Probe) (i : Image) : Decidable (p.Present i) := by
  unfold Probe.Present
  infer_instance

def Coherent (i : Image) (ps : List Probe) :=
  Valid i ∧ ∀ p ∈ ps, p.Present i ∧ ∀ q ∈ ps, p.body = q.body → p.entry = q.entry

instance (i : Image) (ps : List Probe) : Decidable (Coherent i ps) := by
  unfold Coherent
  infer_instance

def «public» (i : Image) (p : Probe) := Relr.value (read i.bytes p.pointer 8)

/-- Start at the target read from the call. A supplied nonzero file
offset maps that address to the expected forwarder. -/
def follow (i : Image) (p : Probe) : Option Int := do
  let start ← callAt i p.caller p.pc
  if p.jump = 0 then some start
  else if i.bytes p.jump = 0xe9 then
    some ((start + 5 + Form.signed.extend
      (Relr.value (read i.bytes (p.jump+1) 4))) % modulus)
  else none

variable {p q : Probe} {i : Image} {ps : List Probe}

theorem public_ok (h : Valid i) (ok : p.Present i) : «public» i p = p.entry :=
  pointer_ok (f := p.ptr) h ok.2.1 rfl rfl

theorem called_ok (h : Valid i) (ok : p.Present i) :
    callAt i p.caller p.pc = some (p.callee : Int) :=
  callAt_ok (offset := p.caller) (pc := p.pc) (target := p.callee) (kind := .plt32)
    h (ok.2.2.2.1 _ (by simp [Probe.extra])) (.inr rfl) ok.1

theorem follow_ok (h : Valid i) (ok : p.Present i) : follow i p = some (p.body : Int) := by
  have test := ok.2.2.2.2.1
  rw [follow, called_ok h ok, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i same
    rw [test.mp same]
  · rename_i diff
    have es := ok.2.2.2.1
    simp only [Probe.extra, ite_eq_right (mt test.mpr diff), List.forall_mem_cons] at es
    have opcode : (i.bytes p.jump : Int) = 0xe9 := literal_ok h es.2.1 rfl
    have d := call_ok h es.2.2.1 (.inl rfl) rfl
    simp only [destination, Int.natCast_add, Int.natCast_one] at d
    rw [ite_eq_left (by omega), ← show (p.callee : Int) + 1 + 4 = (p.callee : Int) + 5 by omega]
    exact congrArg some d

/-- The trusted input here is the proposed placement of each field and
body. The certificate checks the bytes, identity and exact target: the
call reaches the body, and the public address is the body or what is called. -/
theorem coherent_ok (h : Coherent i ps) (hp : p ∈ ps) :
    («public» i p = p.body ∨ callAt i p.caller p.pc = some («public» i p : Int)) ∧
    loaded i p.relative = «public» i p ∧
    (∀ q ∈ ps, p.body = q.body → «public» i p = «public» i q) ∧
    follow i p = some (p.body : Int) := by
  have ok := (h.2 p hp).1
  have e := public_ok h.1 ok
  refine ⟨?_, ?_, ?_, follow_ok h.1 ok⟩
  · rw [e, called_ok h.1 ok]
    exact ok.2.2.2.2.2.imp id fun same => by rw [same]
  · rw [e, loaded_ok h.1 ok.2.2.1]
    have cap := (of_decide_eq_true
      ((Bool.and_eq_true _ _).mp (h.1.1.1 p.ptr ok.2.1)).1).2.2.1
    simp only [Probe.ptr] at cap
    simp only [Probe.relative, Int.add_zero]
    exact Int.emod_eq_of_lt (by omega) (by unfold modulus; omega)
  · intro q hq same
    rw [e, public_ok h.1 (h.2 q hq).1, (h.2 p hp).2 q hq same]

end LinkLayout
