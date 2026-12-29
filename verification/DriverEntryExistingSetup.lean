/-! Linux x86-64, link_full, one foreground worker, DriverFreshExits.argv.
Source projection of start_layout_prepopulate and LayoutPrepopulate::start_impl.
DriverEntryExistingSource checks the Rust sites. This is by inspection, not
a MIR equivalence proof. Assume normal non-Result calls, drops and cleanup.

The disk supplies the initial regular-file length. Optional advice can move
out to the working name even if it returns no handle. Nothing here asserts
that out still exists after setup or that a reused mapping is zero-filled. -/
namespace LinkReference.Equivalence.DriverEntryExisting

def threshold : Nat := 32 <<< 20

structure Request where
  span : Nat × Nat
  workers : Nat
  deriving DecidableEq, Repr

/-- Two inputs never defer. The 16-worker SMT adjustment requires 16
foreground workers. Strip-all selects start_stripped, with allow_tmpfs
false and compares true. On this host the capped length fits usize. -/
def request (size : Nat) : Option Request :=
  let n := ["a.o","b.o"].length
  if (n ≥ 64 ∧ size ≥ 512 <<< 20) ∨ (n < 256 ∧ size ≥ threshold) then
    let len := min size (8 <<< 30)
    some ⟨(len,len), if len < 512 <<< 20 then 4 else 16⟩
  else none

theorem skipped (size : Nat) : request size = none ↔ size < threshold := by
  simp [request]

theorem scheduled {size : Nat} (large : threshold ≤ size) :
    request size = some ⟨(min size (8 <<< 30),min size (8 <<< 30)),
      if size < 512 <<< 20 then 4 else 16⟩ := by
  simp [request,large]
  split <;> split <;> first | rfl | omega

inductive File where
  | reserved | fresh | reused
  deriving DecidableEq

/-- Observations at the IO boundary, indexed by the actual request.
guard records WorkingFileGuard::new, stat records file.metadata.
mapping is the optional map/worker payload after the fallible operations.
On x86-64 converting the reused u64 length cannot fail. -/
structure Effects (ε H : Type) where
  embedded : Bool
  sparse : Bool
  working : Bool
  reserved : Bool
  reservationHeld : Bool
  reusable : Bool
  opened : Bool
  mayOverwrite : Bool
  renamed : Bool
  created : Bool
  guard : File → Except ε Unit
  stat : File → Except ε Unit
  mapping : File → Option H

variable {ε H : Type} (x : Effects ε H)

def prepare (file : File) : Except ε (Option H) :=
  (x.stat file).map fun _ => x.mapping file

def fresh : Except ε (Option H) :=
  (x.guard .fresh).bind fun _ => if x.created then prepare x .fresh else .ok none

def start : Except ε (Option H) :=
  if x.embedded || x.sparse || !x.working then .ok none
  else if x.reserved then
    if x.reservationHeld then .ok none else prepare x .reserved
  else if x.reusable then
    if !x.opened then .ok none
    else if !x.mayOverwrite then fresh x
    else (x.guard .reused).bind fun _ =>
      if x.renamed then prepare x .reused else fresh x
  else fresh x

/-- Only the reached guards and handle stats must succeed. In particular
a failed open, rename, create or map does not by itself stop expansion. -/
def freshIO : Prop :=
  x.guard .fresh = .ok () ∧ (x.created = true → x.stat .fresh = .ok ())

def readyIO : Prop :=
  if x.embedded || x.sparse || !x.working then True
  else if x.reserved then x.reservationHeld = false → x.stat .reserved = .ok ()
  else if x.reusable then
    if !x.opened then True
    else if !x.mayOverwrite then freshIO x
    else x.guard .reused = .ok () ∧
      (if x.renamed then x.stat .reused = .ok () else freshIO x)
  else freshIO x

private theorem bind_ok {α : Type} (a : Except ε Unit) (k : Unit → Except ε α) :
    (∃ v, a.bind k = .ok v) ↔ a = .ok () ∧ ∃ v, k () = .ok v := by
  cases a <;> simp [Except.bind]

private theorem prepared (file : File) :
    (∃ h, prepare x file = .ok h) ↔ x.stat file = .ok () := by
  unfold prepare
  cases x.stat file <;> simp [Except.map]

private theorem created :
    (∃ h, fresh x = .ok h) ↔ freshIO x := by
  rw [fresh,bind_ok,freshIO]
  cases x.created <;> simp [prepared]

theorem started : (∃ h, start x = .ok h) ↔ readyIO x := by
  unfold start readyIO
  cases x.embedded || x.sparse || !x.working
  · cases x.reserved
    · cases x.reusable
      · simp [created]
      · cases x.opened <;> cases x.mayOverwrite <;> cases x.renamed <;>
          simp [bind_ok,created,prepared]
    · cases x.reservationHeld <;> simp [prepared]
  · simp

/-- The fallthrough after Ok(None) is also the missing and small-file
path. Neither .o contributes archive bytes, 2 < 200 skips giant pricing,
and GC is off. Thus no second attempt, independently of the estimate. -/
def setup (io : Request → Effects ε H) (metadata : Option Nat) : Except ε (Option H) :=
  match metadata.bind request with
  | none => .ok none
  | some q => start (io q)

theorem small (io : Request → Effects ε H) {size : Nat} (lt : size < threshold) :
    setup io (some size) = .ok none := by
  simp [setup,(skipped size).mpr lt]

#print axioms skipped
#print axioms scheduled
#print axioms started
#print axioms small
end LinkReference.Equivalence.DriverEntryExisting
