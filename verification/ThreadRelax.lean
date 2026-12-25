import ThreadMeans

/-! Accesses to thread-local variables that a program changes into cheaper ones, for the claim about whole links (`Case.access`). The new code is one of the forms in
`LinkReference.TlsLower`. It adds the distance from the thread pointer itself, or loads it from the GOT. -/
namespace ThreadRelax
open SystemLink SystemLink.Meaning LinkReference.TlsLower
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {next : Option Reloc} {from_ : Option Nat}

/-- Bytes of the input, or none if the section ends before. -/
def input (d : Contribution) (q n : Nat) : List Nat := if q+n ≤ d.size then (List.range n).map (fun i => Relr.Elf.bytes d.data (q+i)) else []
/-- The `n` bytes before the field, and those behind it. -/
def before (d : Contribution) (r : Reloc) (n : Nat) : List Nat := if n ≤ r.offset then input d (r.offset-n) n else []
def after (d : Contribution) (r : Reloc) : List Nat := input d (r.offset+4) (min 15 (d.size-(r.offset+4)))

/-- The next relocation is for the call of `__tls_get_addr`. -/
def Calls (c : Case) (file : Nat) (r : Reloc) (next : Option Reloc) (callee : Callee) : Prop :=
  ∃ y, next = some y ∧ y.offset = r.offset+callee.delta ∧ callee.codes.contains y.code = true ∧ c.label (c.link.key file y.symbol) = "__tls_get_addr"

/-- The file has the code of this form for good, with the number `n` in its field. -/
structure Replaced (c : Case) (base : Nat) (r : Reloc) (f : Form) (n : Int) : Prop where
  far : f.back ≤ r.offset
  still : c.file.still (base+r.offset-f.back) f.code.length = true
  code : match f.imm with
    | none => c.has (base+r.offset-f.back) f.code = true ∧ n = 0
    | some i => c.has (base+r.offset-f.back) (f.code.take i) = true ∧ c.has (base+r.offset-f.back+i+4) (f.code.drop (i+4)) = true ∧ c.displacement (base+r.offset-f.back+i) 4 = some n

/-- What `Case.access` reads as the number of a form. -/
def value (c : Case) (base : Nat) (r : Reloc) (f : Form) : Option Int := do
  guard (f.back ≤ r.offset && c.file.still (base+r.offset-f.back) f.code.length)
  match f.imm with
  | none => if c.has (base+r.offset-f.back) f.code then some 0 else none
  | some i =>
    guard (c.has (base+r.offset-f.back) (f.code.take i) && c.has (base+r.offset-f.back+i+4) (f.code.drop (i+4)))
    c.displacement (base+r.offset-f.back+i) 4

theorem Replaced.value {f : Form} {n : Int} (h : Replaced c base r f n) : ThreadRelax.value c base r f = some n := by
  obtain ⟨far,still,code⟩ := h
  unfold ThreadRelax.value
  cases e : f.imm with
  | none => rw [e] at code; simp [far,still,code.1,code.2,guard]
  | some i => rw [e] at code; simp [far,still,code.1,code.2.1,code.2.2,guard]

/-- The next relocation is for the call, as `Case.access` tests it. -/
def called (c : Case) (file : Nat) (r : Reloc) (next : Option Reloc) (callee : Callee) : Bool := next.any fun y =>
  y.offset == r.offset+callee.delta && callee.codes.contains y.code && c.label (c.link.key file y.symbol) == "__tls_get_addr"

theorem Calls.called {callee : Callee} (h : Calls c file r next callee) : ThreadRelax.called c file r next callee = true := by
  obtain ⟨y,rfl,at_,kind,named⟩ := h
  simp only [ThreadRelax.called,Option.any_some,at_,kind,named,beq_self_eq_true,Bool.and_self]

/-- The instruction with `n` bytes before the field is as in the input. -/
def kept (c : Case) (base : Nat) (d : Contribution) (r : Reloc) (n : Nat) : Bool := n ≤ r.offset && c.has (base+r.offset-n) (before d r n) && c.file.still (base+r.offset) 4

/-- The code that adds a word of the GOT to the thread pointer. -/
def loading (f : Form) : Form := {f with code := loadTP ++ [0x48,0x03,0x05,0,0,0,0] ++ f.code.drop 16}

/-- `Case.access` for `R_X86_64_TLSGD`. -/
theorem access_general (code : r.code = 19) : c.access base file d r next from_ =
    if kept c base d r 3 then some {change := (r.offset,4), ok := (c.leads (base+r.offset)).any (c.general · (c.link.key file r.symbol))} else
      ((gdForm (before d r 4) (after d r)).or (gdForm (before d r 3) (after d r))).bind fun (f,callee) =>
        (guard (called c file r next callee) : Option Unit).bind fun _ => match value c base r f with
          | some n => some {change := (r.offset-f.back,f.code.length), ok := !c.shared && c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) 0, joined := true}
          | none => (value c base r (loading f)).bind fun _ =>
            some {change := (r.offset-f.back,f.code.length), ok := (c.leads (base+r.offset-f.back+12)).any (c.initial · (c.link.key file r.symbol) 0), joined := true} := by
  unfold Case.access
  simp only [code]
  change (if kept c base d r 3 = true then _ else _) = _
  split
  · rfl
  refine congrArg (Option.bind ((gdForm (before d r 4) (after d r)).or (gdForm (before d r 3) (after d r)))) (funext fun (f,callee) => ?_)
  refine congrArg (Option.bind (guard (called c file r next callee))) (funext fun _ => ?_)
  change (match value c base r f with | some n => _ | _ => _) = _
  cases value c base r f <;> rfl

/-- **General dynamic becomes local exec**: the code adds the distance of the variable. The call is gone. -/
theorem general_local {f : Form} {callee : Callee} {n : Int} (code : r.code = 19) (changed : kept c base d r 3 = false)
    (form : (gdForm (before d r 4) (after d r)).or (gdForm (before d r 3) (after d r)) = some (f,callee)) (calls : Calls c file r next callee) (now : Replaced c base r f n)
    (program : c.shared = false) (ok : c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) 0 = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-f.back,f.code.length) ∧ t.joined = true ∧ t.descriptor = none := by
  refine ⟨_,by rw [access_general code,changed,form]; simp only [Option.bind_some,calls.called,now.value,guard,ite_true,Bool.false_eq_true,ite_false]; rfl,?_,rfl,rfl,rfl⟩
  simp [program,ok]

/-- **General dynamic becomes initial exec**: the code adds a word of the GOT with the distance. -/
theorem general_initial {f : Form} {callee : Callee} {n : Int} (code : r.code = 19) (changed : kept c base d r 3 = false)
    (form : (gdForm (before d r 4) (after d r)).or (gdForm (before d r 3) (after d r)) = some (f,callee)) (calls : Calls c file r next callee)
    (other : value c base r f = none) (now : Replaced c base r (loading f) n) (to : c.leads (base+r.offset-f.back+12) = some S)
    (ok : c.initial S (c.link.key file r.symbol) 0 = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-f.back,f.code.length) ∧ t.joined = true ∧ t.descriptor = none := by
  refine ⟨_,by rw [access_general code,changed,form]; simp only [Option.bind_some,calls.called,other,now.value,guard,ite_true,Bool.false_eq_true,ite_false]; rfl,?_,rfl,rfl,rfl⟩
  simp [to,ok]

/-- The number of bytes before the field and the form, for a load of the distance from the GOT. -/
def loadForm (d : Contribution) (r : Reloc) : Nat × Option Form := match r.code with
  | 22 => (3,ieForm (before d r 3))
  | 44 => (4,apxForm 0x8b (before d r 4))
  | _ => (6,evexForm (before d r 6))

theorem access_initial (code : r.code = 22 ∨ r.code = 44 ∨ r.code = 50) : c.access base file d r next from_ =
    if kept c base d r (loadForm d r).1 then some {change := (r.offset,4), ok := (c.leads (base+r.offset)).any (c.initial · (c.link.key file r.symbol) (r.addend+4))} else
      (loadForm d r).2.bind fun f => (value c base r f).bind fun n =>
        some {change := (r.offset-f.back,f.code.length), ok := !c.shared && c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) (r.addend+4)} := by
  unfold Case.access loadForm
  rcases code with code | code | code <;> simp only [code] <;> rfl

/-- **Initial exec becomes local exec**: the instruction has the distance as a number. -/
theorem initial_local {f : Form} {n : Int} (code : r.code = 22 ∨ r.code = 44 ∨ r.code = 50) (changed : kept c base d r (loadForm d r).1 = false)
    (form : (loadForm d r).2 = some f) (now : Replaced c base r f n) (program : c.shared = false)
    (ok : c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) (r.addend+4) = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-f.back,f.code.length) ∧ t.joined = false ∧ t.descriptor = none := by
  refine ⟨_,by rw [access_initial code,changed,form]; simp only [Option.bind_some,now.value,Bool.false_eq_true,ite_false]; rfl,?_,rfl,rfl,rfl⟩
  simp [program,ok]

/-- `Case.access` for `R_X86_64_TLSLD`. The three forms leave another address in the register, from which later offsets count. -/
theorem access_module (code : r.code = 20) : c.access base file d r next from_ =
    if kept c base d r 3 then (c.leads (base+r.offset)).bind fun site =>
      some {change := (r.offset,4), ok := c.self site && c.view.word c.bytes (site+8) == some (.fixed 0), start := some c.block.1} else
      (guard (!c.shared) : Option Unit).bind fun _ => [(ldForm (before d r 3) (after d r),c.block.2),(subForm 0 (before d r 3) (after d r),c.block.2),
          (subForm (c.block.2-c.block.1) (before d r 3) (after d r),c.block.1)].findSome? fun (form,from_) =>
        form.bind fun (f,callee) => (value c base r f).bind fun _ => (guard (called c file r next callee) : Option Unit).bind fun _ =>
          some {change := (r.offset-f.back,f.code.length), start := some from_, joined := true} := by
  unfold Case.access
  simp only [code]
  rfl

/-- **Local dynamic becomes local exec**: the code finds the thread pointer, from which later offsets count. -/
theorem module_local {f : Form} {callee : Callee} {n : Int} (code : r.code = 20) (changed : kept c base d r 3 = false) (program : c.shared = false)
    (form : ldForm (before d r 3) (after d r) = some (f,callee)) (calls : Calls c file r next callee) (now : Replaced c base r f n) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-f.back,f.code.length) ∧ t.joined = true ∧ t.descriptor = none ∧ t.start = some c.block.2 := by
  refine ⟨_,by rw [access_module code,changed,form,program]; simp only [guard,Bool.not_false,Option.bind_some,now.value,calls.called,ite_true,Bool.false_eq_true,ite_false,List.findSome?_cons]; rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- **The call of a descriptor** stays, or becomes a `nop` if the program did without the descriptor. -/
theorem descriptor_call (code : r.code = 35) (kept : c.has (base+r.offset) [0xff,0x10] = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,0) ∧ t.joined = false ∧ t.descriptor = some true := by
  refine ⟨{change := (r.offset,0), descriptor := some true},?_,rfl,rfl,rfl,rfl⟩
  unfold Case.access
  simp only [code,kept,ite_true]
  rfl

theorem descriptor_nop (code : r.code = 35) (changed : c.has (base+r.offset) [0xff,0x10] = false) (was : input d r.offset 2 = [0xff,0x10]) (now : c.has (base+r.offset) [0x66,0x90] = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,2) ∧ t.joined = false ∧ t.descriptor = some false := by
  refine ⟨{change := (r.offset,2), descriptor := some false},?_,rfl,rfl,rfl,rfl⟩
  unfold input at was
  unfold Case.access
  simp [code,changed,was,now,guard]

/-- The number of bytes before the field and the form, for the address of a descriptor. -/
def addressForm (d : Contribution) (r : Reloc) : Nat × Option Form := if r.code == 34 then (3,descForm (before d r 3)) else (4,apxForm 0x8d (before d r 4))

/-- The instruction loads from the GOT what it had the address of. -/
def loads (c : Case) (base : Nat) (d : Contribution) (r : Reloc) (n : Nat) : Bool :=
  n ≤ r.offset && c.has (base+r.offset-n) ((before d r n).set (n-2) 0x8b) && c.file.still (base+r.offset) 4

/-- `Case.access` for `R_X86_64_GOTPC32_TLSDESC` where the descriptor is gone. -/
theorem access_descriptor (code : r.code = 34 ∨ r.code = 45) (changed : kept c base d r (addressForm d r).1 = false) (named : c.label (c.link.key file r.symbol) ≠ Case.moduleBase) :
    c.access base file d r next from_ =
      if loads c base d r (addressForm d r).1 then (c.leads (base+r.offset)).bind fun site =>
        some {change := (r.offset-(addressForm d r).1,(addressForm d r).1+4), descriptor := some false, ok := c.initial site (c.link.key file r.symbol) (r.addend+4)} else
      (addressForm d r).2.bind fun f => (value c base r f).bind fun n => (guard (!c.shared) : Option Unit).bind fun _ =>
        some {change := (r.offset-f.back,f.code.length), descriptor := some false, ok := c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) (r.addend+4)} := by
  have only : (c.label (c.link.key file r.symbol) == Case.moduleBase) = false := by simpa using named
  unfold addressForm at changed ⊢
  unfold Case.access
  rcases code with code | code <;> simp only [code] at changed ⊢ <;> simp only [Nat.reduceBEq,Bool.false_eq_true,ite_true,ite_false] at changed ⊢
  · change (if kept c base d r 3 = true then _ else if loads c base d r 3 = true then _ else _) = _
    rw [changed]
    simp only [Bool.false_eq_true,ite_false,only]
    rfl
  · change (if kept c base d r 4 = true then _ else if loads c base d r 4 = true then _ else _) = _
    rw [changed]
    simp only [Bool.false_eq_true,ite_false,only]
    rfl

/-- **The address of a descriptor becomes the distance**, as a number. -/
theorem descriptor_local {f : Form} {n : Int} (code : r.code = 34 ∨ r.code = 45) (changed : kept c base d r (addressForm d r).1 = false)
    (load : loads c base d r (addressForm d r).1 = false) (form : (addressForm d r).2 = some f) (now : Replaced c base r f n) (program : c.shared = false)
    (named : c.label (c.link.key file r.symbol) ≠ Case.moduleBase) (ok : c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+n) (r.addend+4) = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-f.back,f.code.length) ∧ t.joined = false ∧ t.descriptor = some false := by
  refine ⟨_,by rw [access_descriptor code changed named,load,form]; simp only [Option.bind_some,now.value,program,guard,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]; rfl,?_,rfl,rfl,rfl⟩
  exact ok

/-- **The address of a descriptor becomes a load of the distance** from the GOT. -/
theorem descriptor_initial (code : r.code = 34 ∨ r.code = 45) (changed : kept c base d r (addressForm d r).1 = false) (load : loads c base d r (addressForm d r).1 = true)
    (named : c.label (c.link.key file r.symbol) ≠ Case.moduleBase) (to : c.leads (base+r.offset) = some S) (ok : c.initial S (c.link.key file r.symbol) (r.addend+4) = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-(addressForm d r).1,(addressForm d r).1+4) ∧ t.joined = false ∧ t.descriptor = some false := by
  refine ⟨_,by rw [access_descriptor code changed named,load,to]; simp only [Option.bind_some,ite_true]; rfl,?_,rfl,rfl,rfl⟩
  exact ok

#print axioms module_local
#print axioms descriptor_call
#print axioms descriptor_nop
#print axioms descriptor_local
#print axioms descriptor_initial
#print axioms general_local
#print axioms general_initial
#print axioms initial_local
end ThreadRelax
