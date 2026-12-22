import LinkHistoryLookupElf
import LinkDeltaWorkspace

/-! A later consumer can select any order of the current publications
and independent base addresses. No trace or reference to that consumer
is needed when accepting the library. -/
namespace LinkHistoryLookup
open LinkDelta.Dynamic
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry entries)
open Relr.Dynamic.Mixed (Image)

structure Position where
  path : Nat
  reference : Nat
  native : Nat

def Available (l r : Files) (dst : Nat) :=
  ∃ a b, l dst = some a ∧ r dst = some b ∧ Nonempty (Pair a b)

inductive Placed (fs : Files) (base : Position → Nat) : List Position → List Image → Prop where
  | nil : Placed fs base [] []
  | cons {k : Position} {b : ByteArray} {ks os} (lib : Library b) :
      fs k.path = some b → Placed fs base ks os →
      Placed fs base (k :: ks) (lib.place (base k) :: os)

theorem Library.unique {b : ByteArray} (x y : Library b) : x = y := by
  have eq := Except.ok.inj (x.parsed.symm.trans y.parsed)
  cases x
  cases y
  cases eq
  rfl

theorem Placed.unique {fs : Files} {base : Position → Nat} {ks xs ys}
    (left : Placed fs base ks xs) (right : Placed fs base ks ys) : xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons lib first _ ih =>
    cases right with
    | cons other second rest =>
      cases Option.some.inj (first.symm.trans second)
      rw [lib.unique other,ih rest]

structure Context (l r : Files) (ks : List Position) where
  left : List Image
  right : List Image
  first : Placed l Position.reference ks left
  second : Placed r Position.native ks right
  owners : left.map (·.dir.soname) = right.map (·.dir.soname)
  compatible : Compatible (entries left) (entries right)

variable {l r : Files} {ks : List Position}

theorem scope (available : ∀ k ∈ ks, Available l r k.path) : Nonempty (Context l r ks) := by
  induction ks with
  | nil => exact ⟨[],[],.nil,.nil,rfl,Compatible.refl _⟩
  | cons k ks ih =>
    obtain ⟨a,b,first,second,⟨p⟩⟩ := available k List.mem_cons_self
    obtain ⟨rest⟩ := ih (fun j mem => available j (List.mem_cons_of_mem _ mem))
    let x := p.left.place k.reference
    let y := p.right.place k.native
    refine ⟨x :: rest.left,y :: rest.right,
      .cons p.left first rest.first,.cons p.right second rest.second,?_,?_⟩
    · have same : x.dir.soname = y.dir.soname := p.soname
      rw [List.map_cons,List.map_cons,same,rest.owners]
    · exact p.scope k.reference k.native (xs := []) (ys := []) (.refl _) rest.compatible

def Context.leftRows (ctx : Context l r ks) (pre post : List Entry) :=
  pre ++ entries ctx.left ++ post

def Context.rightRows (ctx : Context l r ks) (pre post : List Entry) :=
  pre ++ entries ctx.right ++ post

/-- The strong result is independent of uniqueness. The search sees the
same competing rows even when two definitions are indistinguishable. -/
theorem Context.search (ctx : Context l r ks) (pre post : List Entry)
    (dw : Bool) {s t : Symbol} (ref : erase s = erase t) :
    let a := ctx.leftRows pre post
    let b := ctx.rightRows pre post
    (Relr.Dynamic.search dw (a.map Entry.sym) s).map erase =
      (Relr.Dynamic.search dw (b.map Entry.sym) t).map erase :=
  (ctx.compatible.context pre post).order.search dw ref

/-- Full typed selection includes the loader's ambiguous-row error.
Check that dropping addresses does not create a new equality between
two otherwise identical symbols within either complete scope. -/
theorem Context.choose (ctx : Context l r ks) (pre post : List Entry)
    (dw : Bool) {s t : Symbol} (ref : erase s = erase t)
    (left : Separated (ctx.leftRows pre post)) (right : Separated (ctx.rightRows pre post)) :
    decision dw (ctx.leftRows pre post) s = decision dw (ctx.rightRows pre post) t :=
  (ctx.compatible.context pre post).choose left right dw ref

end LinkHistoryLookup
