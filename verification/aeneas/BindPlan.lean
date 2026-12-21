import Element

/-! Pure contract for element expressions. Both encodings of a type
index skip symbol lookup. Function and global references contribute
one symbol each in input order. Stop at the first bad reference. -/
open Aeneas Aeneas.Std Result element
namespace Wasm.Bind

abbrev Symbol := Std.U8 × Std.U32
abbrev Symbols := alloc.vec.Vec Symbol
abbrev Find := Symbol → Option Std.U32
abbrev Outcome := core.result.Result Unit Str
abbrev Plan := Except Str (List Reference × List Symbol)

def missing := toStr "passive element reference has no linking symbol"
def invalid := toStr "invalid element type index"

def code : Operand → Std.U8
  | .Function => 0#u8
  | .Global => 2#u8
  | .TypeIndex | .SignedHeapType => 6#u8

theorem operand (k : Operand) : k.code = ok (code k) := by cases k <;> rfl

def typeRef (r : Reference) : Prop := code r.kind = 6#u8

instance (r : Reference) : Decidable (typeRef r) := by unfold typeRef; infer_instance

def key (r : Reference) : Symbol := (code r.kind,r.index)

def valid (f : Find) (n : Nat) (r : Reference) :=
  if typeRef r then r.index.val < n else (f (key r)).isSome = true

def prepend (r : Reference) (more : List Symbol) : Plan → Plan
  | .error e => .error e
  | .ok (rs,syms) => .ok (r :: rs,more ++ syms)

def plan (f : Find) (n : Nat) : List Reference → Plan
  | [] => .ok ([],[])
  | r :: rs =>
    if typeRef r then
      if r.index.val < n then prepend r [] (plan f n rs) else .error invalid
    else
      match f (key r) with
      | none => .error missing
      | some j => prepend { r with index := j } [(code r.kind,j)] (plan f n rs)

theorem good (f : Find) (n : Nat) (rs : List Reference) :
    (∃ v, plan f n rs = .ok v) ↔ ∀ x ∈ rs, valid f n x := by
  have cons (x : Reference) (syms : List Symbol) (p : Plan) :
      (∃ v, prepend x syms p = .ok v) ↔ ∃ v, p = .ok v := by
    cases p <;> simp [prepend]
  induction rs with
  | nil => simp [plan]
  | cons x xs ih =>
    rw [List.forall_mem_cons,plan]
    by_cases h : typeRef x
    · by_cases inside : x.index.val < n <;> simp [valid,h,inside,cons,show
        (∃ v, plan f n xs = .ok v) ↔ ∀ z ∈ xs, valid f n z from ih]
    · cases eq : f (key x) <;> simp [valid,h,eq,cons,ih]

/-- Successful binding preserves literal spans, encoding choices and
all type references. The new indices on the other references agree
one-for-one with the symbol vector. -/
inductive Writes : List Reference → List Symbol → List Reference → Prop
  | nil : Writes [] [] []
  | keep {x xs ss ys} : typeRef x → Writes xs ss ys → Writes (x :: xs) ss (x :: ys)
  | replace {x xs ss ys j} : ¬typeRef x → Writes xs ss ys →
      Writes (x :: xs) ((code x.kind,j) :: ss) ({x with index := j} :: ys)

theorem Writes.bound {xs ss ys} (h : Writes xs ss ys) :
    ss.length ≤ xs.length ∧ ys.length = xs.length := by
  induction h <;> simp_all; omega

theorem Writes.append {xs ss ys tail extra out} (h : Writes xs ss ys) (more : Writes tail extra out) :
    Writes (xs ++ tail) (ss ++ extra) (ys ++ out) := by
  induction h with
  | nil => exact more
  | keep ht _ ih => exact .keep ht ih
  | replace ht _ ih => exact .replace ht ih

theorem ordered (f : Find) (n : Nat) (xs : List Reference) {ys ss}
    (done : plan f n xs = .ok (ys,ss)) : Writes xs ss ys := by
  induction xs generalizing ss ys with
  | nil =>
    simp only [plan,Except.ok.injEq,Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    exact .nil
  | cons x xs ih =>
    rw [plan] at done
    split at done
    next h =>
      split at done
      · cases hp : plan f n xs with
        | error => simp [hp,prepend] at done
        | ok pair =>
          obtain ⟨rs,syms⟩ := pair
          simp [hp,prepend] at done
          obtain ⟨rfl,rfl⟩ := done
          exact .keep h (ih hp)
      · cases done
    next h =>
      split at done
      · cases done
      · cases hp : plan f n xs with
        | error => simp [hp,prepend] at done
        | ok pair =>
          obtain ⟨rs,syms⟩ := pair
          simp [hp,prepend] at done
          obtain ⟨rfl,rfl⟩ := done
          exact .replace h (ih hp)

#print axioms operand
#print axioms good
#print axioms Writes.bound
#print axioms Writes.append
#print axioms ordered
end Wasm.Bind
