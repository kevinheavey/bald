import LinkReferenceCfaRows

/-! Finite evaluation witnesses for the x86-64 expression machine.
Address rules perform one final memory read. Value rules do not. -/
namespace LinkReference.Frames.Cfa
namespace Dwarf

inductive Trace (code : Code) (s : Snapshot) (v : Nat) : Nat → Nat → List Nat → Prop
  | done {stack : List Nat} (small : stack.length ≤ 64) (result : stack.head? = some v) :
      Trace code s v 0 code.size stack
  | more {n pc stack op next after} (small : stack.length ≤ 64)
      (fetch : code[pc]? = some op) (ok : step s pc stack op = some (next,after))
      (tail : Trace code s v n next after) : Trace code s v (n+1) pc stack

variable {code : Code} {s : Snapshot} {v fuel pc n : Nat} {stack : List Nat}

/-- The decoder and evaluator agree about the number of words
consumed and produced, and about every possible branch target. -/
theorem stepEffect {op : Instr} {next after}
    (ok : step s pc stack op = some (next,after)) :
    next ∈ successors pc op ∧ (effect op).1 ≤ stack.length ∧
      after.length = stack.length-(effect op).1+(effect op).2 := by
  cases op with
  | pick i =>
    simp [step,Option.bind_eq_some_iff] at ok
    obtain ⟨x,mem,rfl,rfl⟩ := ok
    have := (List.getElem?_eq_some_iff.mp mem).choose
    simp [effect,successors]
    omega
  | breg _ _ | frame =>
    simp [step,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl,rfl⟩ := ok
    simp [effect,successors]
  | push _ | nop =>
    simp [step] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [effect,successors]
  | jump c _ =>
    cases c
    · simp [step] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [effect,successors]
    · cases stack <;> simp [step] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [effect,successors]
      grind
  | drop | unary _ =>
    cases stack <;> simp [step] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [effect,successors]
  | deref n =>
    cases stack <;> simp [step,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,rfl,rfl⟩ := ok
    simp [effect,successors]
  | binary _ =>
    match stack with
    | a::b::xs =>
      simp [step,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,rfl,rfl⟩ := ok
      simp [effect,successors]
    | [] | [_] => simp [step] at ok
  | swap =>
    match stack with
    | a::b::xs =>
      simp [step] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [effect,successors]
    | [] | [_] => simp [step] at ok
  | rot =>
    match stack with
    | a::b::c::xs =>
      simp [step] at ok
      obtain ⟨rfl,rfl⟩ := ok
      simp [effect,successors]
    | [] | [_] | [_,_] => simp [step] at ok

theorem trace (ok : run code s fuel pc stack = some v) :
    ∃ n < fuel, Trace code s v n pc stack := by
  induction fuel generalizing pc stack with
  | zero => contradiction
  | succ k ih =>
    rw [run] at ok
    obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
    have small : stack.length ≤ 64 := by
      unfold guard at guarded
      split at guarded <;> simp_all only [reduceCtorEq]
    split at ok
    · rename_i h
      rw [beq_iff_eq.mp h]
      exact ⟨0,by omega,.done small (by simpa using ok)⟩
    · obtain ⟨op,fetched,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨next,after⟩,done,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n,lt,path⟩ := ih ok
      exact ⟨n+1,by omega,.more small fetched done path⟩

theorem Trace.run (path : Trace code s v n pc stack) (enough : n < fuel) :
    Dwarf.run code s fuel pc stack = some v := by
  induction path generalizing fuel with
  | done small result =>
    cases fuel with
    | zero => omega
    | succ k => simp [Dwarf.run,guard,small,result]
  | @more n pos xs op next after small fetch ok _ ih =>
    have ne : pos ≠ code.size := by
      intro eq
      simp [eq] at fetch
    cases fuel with
    | zero => omega
    | succ k =>
      have tail := ih (fuel := k) (by omega)
      simp [Dwarf.run,guard,small,ne,fetch,ok,tail]

theorem evaluation :
    eval code s = some v ↔ ∃ n ≤ 64*code.size, Trace code s v n 0 s.initial := by
  constructor
  · intro ok
    obtain ⟨n,lt,path⟩ := trace ok
    exact ⟨n,by omega,path⟩
  · rintro ⟨n,le,path⟩
    exact path.run (by omega)

private theorem guardedTrue {p : Prop} [Decidable p] {v} (ok : guard p = some v) : p := by
  unfold guard at ok
  split at ok <;> simp_all only [reduceCtorEq]

theorem bounded {withCfa bs} (ok : decode withCfa bs = some code) :
    heights code (2*code.size+1) [(0,if withCfa then 1 else 0)] [] = true := by
  unfold decode at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simpa using guardedTrue guarded

end Dwarf

variable {regs mem : Words} {r : Row} {code : Dwarf.Code} {sp ip : Nat}

theorem frame_expression (frame : r.frame = some code) :
    r.cfa regs mem = some sp ↔
      ∃ n ≤ 64*code.size, Dwarf.Trace code ⟨regs,mem,none⟩ sp n 0 [] := by
  simpa [Row.cfa,frame,Dwarf.Snapshot.initial] using
    (Dwarf.evaluation (code := code) (s := ⟨regs,mem,none⟩) (v := sp))

theorem address_expression (cfa : r.cfa regs mem = some sp) (saved : r.rule 16 = .expression code) :
    r.caller regs mem = some (sp,ip) ↔ ∃ p, mem p = some ip ∧
      ∃ n ≤ 64*code.size, Dwarf.Trace code ⟨regs,mem,some sp⟩ p n 0 [sp] := by
  simp [Row.caller,cfa,saved,recover,Option.bind_eq_some_iff,Dwarf.evaluation,
    Dwarf.Snapshot.initial,and_comm]

theorem value_expression (cfa : r.cfa regs mem = some sp)
    (saved : r.rule 16 = .valueExpression code) :
    r.caller regs mem = some (sp,ip) ↔
      ∃ n ≤ 64*code.size, Dwarf.Trace code ⟨regs,mem,some sp⟩ ip n 0 [sp] := by
  simp [Row.caller,cfa,saved,recover,Option.bind_eq_some_iff,Dwarf.evaluation,Dwarf.Snapshot.initial]

end LinkReference.Frames.Cfa
