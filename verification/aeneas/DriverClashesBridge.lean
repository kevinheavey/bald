import ResolveShardState

/-! Both catalogs emit ResolveWalk with different Foreign and Calls classes.
This is the common argument and result interface for the two compilations.
Keep all global fields, parameterizing only the opaque ShortBytes. For the
borrowed files retain exactly the reads in the GNU suppression predicate. -/
open Aeneas Aeneas.Std Result
namespace DriverClashesBridge
open bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

structure Rows where
  first : Nat
  flags : List Nat
  symbols : List (Nat × Nat)

structure View where
  lld : Bool
  many : Bool
  files : List Rows

def View.just (v : View) (f j : Nat) : Bool :=
  v.files[f]?.any fun r =>
    r.first ≤ j && r.flags[j - r.first]?.any fun bits => bits &&& 32 != 0

def View.absolute (v : View) (f j : Nat) : Option Nat := do
  let r ← v.files[f]?
  let x ← r.symbols[j]?
  guard (x.1 = 0xfff1)
  return x.2

inductive Source where
  | section (file sym : Std.U32)
  | common (size align : Std.U64)
  | linkerDefined
  | absolute (a b : Std.U64) (c : Std.U8) (d : Bool)
  | weakUndef
  | deferredUndef
  | dynamic (a : Std.U32) (b : Std.U8) (c : Std.U64) (d : Bool)
  | discardedCommon (size : Std.U64)

inductive Lost where
  | none | strong | unique | weak

structure Row (N : Type) where
  «name» : N
  strong : Std.U32
  source : Source
  rank : Std.U8
  undefType : Std.U8
  visibility : Std.U8
  tls : Std.U8
  lost : Lost
  aliasVersion : Bool
  variantCC : Bool
  unique : Std.U8

def View.skip (v : View) (s : Source) (f j : Nat) : Bool :=
  v.just f j ||
    match s with
    | .section a b =>
      v.just a.val b.val || (v.absolute f j).any fun x => v.absolute a.val b.val == some x
    | _ => false

/-- The result vector has the shard translation's actual error type.
The final Boolean is Collision.previous_unique. -/
structure Reporter (v : View) (N R : Type) where
  report : R → Row N → Std.Usize → Std.Usize → Bool → Result R
  vector : R → alloc.vec.Vec ResolveError
  effect : v.lld = false → ∀ r g f j unique out, report r g f j unique = ok out →
    if v.skip g.source f.val j.val then vector out = vector r
    else ∃ e : ResolveError, e.kind = .Duplicate ∧ alloc.vec.Vec.push (vector r) e = ok (vector out)

/-- A successful call cannot silently drop an ordinary collision or add an
error on a suppressed one, even with a nonempty initial vector. -/
theorem Reporter.unchanged_iff {v : View} {N R : Type} (p : Reporter v N R)
    {c out : R} {g : Row N} {f j : Std.Usize} {unique : Bool}
    (gnu : v.lld = false) (ran : p.report c g f j unique = ok out) :
    p.vector out = p.vector c ↔ v.skip g.source f.val j.val = true := by
  have step := p.effect gnu _ _ _ _ _ _ ran
  split at step
  · next h => exact iff_of_true step h
  · next h =>
    refine iff_of_false ?_ h
    intro same
    obtain ⟨e,_,pushed⟩ := step
    rw [same] at pushed
    unfold alloc.vec.Vec.push at pushed
    dsimp only at pushed
    split at pushed
    · simp only [ok.injEq] at pushed
      have len := congrArg (fun w => w.val.length) pushed
      simp at len
    · simp at pushed

#print axioms Reporter.unchanged_iff
end DriverClashesBridge
