import LinkWindowControl
import LinkPatchProgram

/-! Semantics of the extracted rule. Each taken copy must have two
valid, equally sized slices. The abstract iterator yields the captured
relative windows in order. A call to copy_gap copies the requested
source slice into the requested output slice. -/
namespace LinkPatch.Extracted
open Relr.Store Control_bald_output_patch_windows

def val (len atByte : Nat) (w : Window) : Bound → Nat
  | .zero => 0
  | .cursor => atByte
  | .first => w.start
  | .stop => w.stop
  | .size => len

def Copy.taken (c : Copy) (get : Bound → Nat) :=
  decide (get c.test.1 < get c.test.2)

def Copy.emit (c : Copy) (base : Nat) (input : List Nat) (get : Bound → Nat) :
    Option (List Write) := do
  if c.taken get then
    let a := get c.dst.lo
    let b := get c.dst.hi
    let x := get c.src.lo
    let y := get c.src.hi
    guard (a ≤ b ∧ b ≤ input.length ∧ x ≤ y ∧ y ≤ input.length ∧ b-a = y-x)
    return [⟨base+a,(input.drop x).take (y-x)⟩]
  return []

def loop (r : Rule) (base : Nat) (input : List Nat) :
    Nat → List Window → Option (List Write)
  | pos, [] => r.tail.emit base input (val input.length pos ⟨0,0⟩)
  | pos, w :: ws => do
    let get := val input.length pos w
    let head ← r.window.emit base input get
    let next := get (if r.window.taken get then r.copied else r.skipped)
    return head ++ (← loop r base input next ws)

def project (c : LinkPatch.Copy) : Option (List Write) := do
  let r ← decode fn_copy data_fn_copy
  loop r c.base c.input (val c.input.length 0 ⟨0,0⟩ r.initial) c.windows

private theorem emit (base : Nat) (input : List Nat) (pos endAt : Nat)
    (bound : endAt ≤ input.length) (get : Bound → Nat) (x y : Bound)
    (start : get x = pos) (stop : get y = endAt) :
    Copy.emit ⟨(x,y),⟨x,y⟩,⟨x,y⟩⟩ base input get = some (gap base input pos endAt) := by
  by_cases lt : pos < endAt
  · simp [Copy.emit,Copy.taken,start,stop,lt,Nat.le_of_lt lt,bound,guard,gap]
  · simp [Copy.emit,Copy.taken,start,stop,lt,gap]

theorem iteration (base : Nat) (input : List Nat) {pos : Nat} {ws : List Window}
    (ok : valid input.length pos ws) :
    loop normal base input pos ws = some (copies base input pos ws) := by
  induction ws generalizing pos with
  | nil =>
    exact emit base input pos input.length (Nat.le_refl _) (val input.length pos ⟨0,0⟩)
      .cursor .size rfl rfl
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [loop,copies]
    have h : normal.window.emit base input (val input.length pos w) =
        some (gap base input pos w.start) :=
      emit _ _ _ _ (Nat.le_trans ok.1.2.1 ok.1.2.2) _ .cursor .first rfl rfl
    simp only [h,Bind.bind,Option.bind,show normal.skipped = normal.copied from rfl,ite_self,
      show val input.length pos w normal.copied = w.stop from rfl,ih ok.2]
    rfl

theorem projected (c : LinkPatch.Copy) (ok : valid c.input.length 0 c.windows) :
    project c = some c.writes := by
  unfold project
  rw [decoded]
  exact iteration _ _ ok

theorem byte (c : LinkPatch.Copy) (ok : valid c.input.length 0 c.windows)
    (f : File) (i : Nat) (inside : i < c.input.length) :
    ∃ ws, project c = some ws ∧
      queue f ws (c.base+i) =
        if protectedAt c.windows i then f (c.base+i) else c.input[i] := by
  refine ⟨_,projected c ok,?_⟩
  simpa only [LinkPatch.Copy.writes,Nat.not_lt_zero,false_or] using
    LinkPatch.byte f c.base c.input ok i inside

end LinkPatch.Extracted
