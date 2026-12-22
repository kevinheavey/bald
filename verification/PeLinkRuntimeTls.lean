import PeLinkRuntimeMemory

/-! The TLS directory. For each new thread, Windows copies the template,
stores the module's number at the index, and calls the callbacks. -/
namespace PeLink
open CoreLink

/-- A list of pointers that a null pointer ends. -/
def Memory.pointers (m : Memory) : Nat → Nat → Result (List Nat)
  | 0, a => .error s!"unterminated pointer list at {a}"
  | fuel+1, a => do
    match ← m.pointer a with
    | none => return []
    | some p => return p :: (← m.pointers fuel (a+m.width))

/-- The functions that a loop over the loaded list calls, in order. -/
inductive Calls (m : Memory) (at_ : Nat) : Nat → List Nat → Prop where
  | stop {a} : m.loaded at_ a = some 0 → Calls m at_ a []
  | call {a f fs} : m.loaded at_ a = some f → f ≠ 0 → Calls m at_ (a+m.width) fs → Calls m at_ a (f::fs)

theorem Memory.pointers_calls {m : Memory} {fuel a : Nat} {ps : List Nat} (h : m.pointers fuel a = .ok ps)
    {at_ : Nat} (ok : m.Allowed at_) : Calls m at_ a (ps.map (at_+·)) := by
  induction fuel generalizing a ps with
  | zero => cases h
  | succ fuel ih =>
    obtain ⟨v,hv,h⟩ := bind_ok.mp h
    cases v with
    | none => cases h; exact .stop (Memory.pointer_none hv at_)
    | some p =>
      obtain ⟨rest,hr,h⟩ := bind_ok.mp h
      cases h
      exact .call (Memory.pointer_some hv ok) (Nat.ne_of_gt (Nat.add_pos_left ok.2.1 p)) (ih hr)

/-- The callbacks of a directory at `a`, and the address of their list. -/
def Memory.callbacks (m : Memory) (a : Nat) : Result (Option Nat × List Nat) := do
  match ← m.pointer (a+3*m.width) with
  | none => return (none,[])
  | some p => return (some p,← m.pointers (m.size/m.width+1) p)

/-- The TLS directory at `a`. An image without a template has none of the
two addresses, and the range is empty. -/
def Memory.tlsAt (m : Memory) (a : Nat) : Result Tls := do
  let w := m.width
  let start ← m.pointer a
  let stop ← m.pointer (a+w)
  require (start.isSome == stop.isSome) "TLS template has only one end"
  let some index ← m.pointer (a+2*w) | throw "TLS directory without an index"
  let calls ← m.callbacks a
  let flags ← m.number (a+4*w+4) 4
  require (flags/2^20%16 != 15 && flags &&& 0xf00000 == flags) "invalid TLS characteristics"
  return {start := start.getD 0, stop := stop.getD 0, index, callbacks := calls.2
          zeros := ← m.number (a+4*w) 4, align := 2^(flags/2^20-1)}

/-- What the TLS directory at `a` means. -/
structure TlsFacts (m : Memory) (a : Nat) (t : Tls) : Prop where
  read : m.tlsAt a = .ok t
  /-- The loader copies the template from one readable range. -/
  template : t.start ≤ t.stop ∧ (t.start < t.stop → m.mapped t.start (t.stop-t.start) = true)
  /-- Its alignment is the one that each copy gets. -/
  aligned : t.start % t.align = 0
  /-- The loader can store the index without changing the template. -/
  index : m.writable t.index 4 = true ∧ t.index % 4 = 0 ∧ (t.index+4 ≤ t.start ∨ t.stop ≤ t.index)
  callbacks : ∀ f ∈ t.callbacks, m.runs f 1 = true

def Memory.checkTlsAt (m : Memory) (a : Nat) : Result Tls := do
  let t ← m.tlsAt a
  audit [
    (t.start ≤ t.stop && (t.stop ≤ t.start || m.mapped t.start (t.stop-t.start)),"invalid TLS template"),
    (t.start % t.align == 0,"misaligned TLS template"),
    (m.writable t.index 4 && t.index % 4 == 0 && (t.index+4 ≤ t.start || t.stop ≤ t.index),"invalid address of the TLS index"),
    (t.callbacks.all fun f => m.runs f 1,"TLS callback is not code")]
  return t

theorem Memory.checkTlsAt_sound {m : Memory} {a : Nat} {t : Tls} (h : m.checkTlsAt a = .ok t) : TlsFacts m a t := by
  obtain ⟨_,read,h⟩ := bind_ok.mp h
  obtain ⟨_,all,h⟩ := bind_ok.mp h
  cases h
  have all := audit_ok all
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at all
  obtain ⟨template,aligned,index,callbacks⟩ := all
  exact ⟨read,⟨template.1,fun lt => template.2.resolve_left (by omega)⟩,aligned,⟨index.1.1,index.1.2,index.2⟩,callbacks⟩

def Memory.checkTls (m : Memory) : Result (Option Tls) :=
  match m.directory 9 with
  | none => .ok none
  | some (a,n) => do
    require (n == 4*m.width+8) "invalid size of the TLS directory"
    return some (← m.checkTlsAt a)

/-- The loaded directory gives the addresses in `t` at any base, and a loop
over the loaded callback list calls exactly `t.callbacks`. -/
theorem TlsFacts.loaded {m : Memory} {a : Nat} {t : Tls} (h : TlsFacts m a t) {at_ : Nat} (ok : m.Allowed at_) :
    m.loaded at_ (a+2*m.width) = some (at_+t.index) ∧
    (t.start < t.stop → m.loaded at_ a = some (at_+t.start) ∧ m.loaded at_ (a+m.width) = some (at_+t.stop)) ∧
    ((m.loaded at_ (a+3*m.width) = some 0 ∧ t.callbacks = []) ∨
      ∃ p, m.loaded at_ (a+3*m.width) = some (at_+p) ∧ Calls m at_ p (t.callbacks.map (at_+·))) := by
  obtain ⟨start,hs,h⟩ := bind_ok.mp h.read
  obtain ⟨stop,he,h⟩ := bind_ok.mp h
  obtain ⟨_,both,h⟩ := bind_ok.mp h
  obtain ⟨index,hi,h⟩ := bind_ok.mp h
  cases index with
  | none => cases h
  | some index =>
  obtain ⟨calls,hc,h⟩ := bind_ok.mp h
  obtain ⟨flags,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨zeros,_,h⟩ := bind_ok.mp h
  cases h
  refine ⟨Memory.pointer_some hi ok,?_,?_⟩
  · intro lt
    cases start <;> cases stop <;> simp_all [require_ok]
    exact ⟨Memory.pointer_some hs ok,Memory.pointer_some he ok⟩
  · obtain ⟨p,hp,hc⟩ := bind_ok.mp hc
    cases p with
    | none => cases hc; exact .inl ⟨Memory.pointer_none hp at_,rfl⟩
    | some p =>
      obtain ⟨fs,hf,hc⟩ := bind_ok.mp hc
      cases hc
      exact .inr ⟨p,Memory.pointer_some hp ok,Memory.pointers_calls hf ok⟩

end PeLink
