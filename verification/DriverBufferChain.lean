import DriverProductionObserveCalls
import DriverWriterShortcutMir

/-! Normal-return projection of bald-output write_inner through the late
write_elf_headers. One worker (so hash_id is false), no shrink, no image
edits and the four absent fields of write_sections. No post-header Android
patch with absent dynamic info. See DriverBufferChainCheck for the external
compiler check. No assumption about allocation contents or publication.

Callbacks close over the fixed request, Par and layout. The mutable slice
is returned even on error. Assume ordinary exclusive borrows, byte-neutral
record/cache and page advice, identity error conversions at the writer
question marks, and no panic. The worker status includes I/O conversion. -/
namespace LinkReference.Equivalence.DriverProductionObserve.BufferChain
open WriterShortcut

variable {E : Type}
abbrev Status (E : Type) := Except E Unit
abbrev Edit (E : Type) := ByteArray → Status E × ByteArray

structure Job (E : Type) where
  cut : Nat
  copy : Edit E
  auxiliary : Edit E
  tail : Edit E
  headers : Edit E
  worker : Option (Status E)

def front (n : Nat) (b : ByteArray) := b.extract 0 n
def back (n : Nat) (b : ByteArray) := b.extract n b.size

/-- Result projections in write_parallel. Digest partials are dead here.
The tail job has run even if the first result is Err. -/
structure Joined (E : Type) where
  content : Status E
  dynamic : Status E
  tables : Status E
  bytes : ByteArray

/-- The operands of Try::branch, resolved through moves from the
two join results. DriverBufferChainCheck follows the continue edges
and checks the residual on each break edge. -/
inductive Slot where
  | content | dynamic | tables
  deriving BEq, Repr

inductive ScopeSlot where
  | finish | written
  deriving BEq, Repr

def parallelChecks : List Slot := [.content,.dynamic,.tables]
def scopeChecks : List ScopeSlot := [.finish,.written]

def checkAll {α : Type} (read : α → Status E) : List α → Except E Unit
  | [] => .ok ()
  | slot :: rest => (read slot).bind fun _ => checkAll read rest

def written (j : Joined E) : Except E Unit :=
  checkAll (fun
    | .content => j.content
    | .dynamic => j.dynamic
    | .tables => j.tables) parallelChecks

/-- On the direct arm RelAddends::default has an empty stores vector.
apply_noting iterates that vector even if the copy failed. -/
def left (aux : Edit E) (p : Pair E (List (ByteArray → ByteArray))) :
    Status E × Status E × ByteArray :=
  let (dyn,b) := match p.1.2 with
    | .error e => (Except.error e,p.2)
    | .ok stores => (Except.ok (),stores.foldl (fun b (store : ByteArray → ByteArray) => store b) p.2)
  match p.1.1, dyn with
  | .ok (), .ok () => let a := aux b; (a.1,dyn,a.2)
  | c, _ => (c,dyn,b)

variable (w : Job E)

def sections (b : ByteArray) :=
  execute (⟨none,none,none,none⟩ : Fields Unit Unit Unit) true
    (⟨id,fun _ => w.copy,fun _ => []⟩ :
      CallsAt Unit ByteArray E (List (ByteArray → ByteArray))) () b

def join (z : ByteArray) : Option (Joined E) := do
  let (_, .returned pair) ← sections w (front w.cut z) | none
  let (c,d,i) := left w.auxiliary pair
  let (t,s) := w.tail (back w.cut z)
  return ⟨c,d,t,i ++ s⟩

def observe (a : Status E × ByteArray) := a.1.map fun _ => a.2

/-- The scope returns (map.finish(), written). The map question mark
precedes written?, even though finish was called after write_parallel. -/
def resume (j : Joined E) : Except E ByteArray := do
  let () ← checkAll (fun
    | .finish => w.worker.getD (.ok ())
    | .written => written j) scopeChecks
  observe (w.headers j.bytes)

def run : Except E ByteArray → Option (Except E ByteArray)
  | .error e => some (.error e)
  | .ok z => (join w z).map (resume w)

/-- Independent whole-buffer views at the two split borrows. -/
def content (z : ByteArray) : Except E ByteArray := do
  let i ← observe (w.copy (front w.cut z))
  let b ← observe (w.auxiliary i)
  return b ++ back w.cut z

def tables (i : ByteArray) : Except E ByteArray :=
  (observe (w.tail (back w.cut i))).map fun s => front w.cut i ++ s

def headers (t : ByteArray) := observe (w.headers t)

def prefixJob (z : ByteArray) :=
  let a := w.copy (front w.cut z)
  match a.1 with
  | .error e => (Except.error e,a.2)
  | .ok () => w.auxiliary a.2

theorem joined (z : ByteArray) :
    join w z = some ⟨(prefixJob w z).1,.ok (),(w.tail (back w.cut z)).1,
      (prefixJob w z).2 ++ (w.tail (back w.cut z)).2⟩ := by
  unfold join sections
  rw [write_sections _ _ _ _ _ rfl rfl rfl rfl]
  simp only [Option.bind_eq_bind,Option.bind,prefixJob,left,List.foldl_nil,id_eq]
  cases (w.copy (front w.cut z)).1 <;> rfl

theorem finishError (z : ByteArray) (e : E) (bad : w.worker = some (.error e)) :
    run w (.ok z) = some (.error e) := by
  rw [run,joined,Option.map_some,resume,bad]; rfl

/-- The length fact is needed only on successful prefix return. -/
theorem ordered (fresh : Except E ByteArray)
    (finished : ∀ z, fresh = .ok z → w.worker.getD (.ok ()) = .ok ())
    (size : ∀ z, fresh = .ok z → (prefixJob w z).1 = .ok () →
      (prefixJob w z).2.size = w.cut) :
    run w fresh = some (do
      let z ← fresh
      let i ← content w z
      let t ← tables w i
      headers w t) := by
  cases fresh with
  | error => rfl
  | ok z =>
    have ok {α β : Type} (a : α) (f : α → Except E β) : (Except.ok a >>= f) = f a := rfl
    have proj : content w z = (observe (prefixJob w z)).map (· ++ back w.cut z) := by
      simp only [prefixJob,content,observe]
      cases (w.copy (front w.cut z)).1 with
      | error => rfl
      | ok =>
        simp only [Except.map,ok]
        cases (w.auxiliary (w.copy (front w.cut z)).2).1 <;> rfl
    rw [run,joined,Option.map_some,resume,finished z rfl,written]
    simp only [scopeChecks,parallelChecks,checkAll,ok,proj,observe]
    cases h : (prefixJob w z).1 with
    | error e => rfl
    | ok u =>
      cases u
      have len := size z rfl h
      have eq : tables w ((prefixJob w z).2 ++ back w.cut z) =
          (observe (w.tail (back w.cut z))).map ((prefixJob w z).2 ++ ·) := by
        unfold tables back front
        rw [ByteArray.extract_append_eq_left len.symm,
          ByteArray.extract_append_eq_right len.symm ByteArray.size_append]
      unfold observe at eq
      change _ = some ((tables w ((prefixJob w z).2 ++ back w.cut z)).bind (headers w))
      rw [eq]
      cases (w.tail (back w.cut z)).1 <;> rfl

/-- Only slice bounds and byte counts, independent of the values
written. None for worker is the no-background-population case. -/
structure Borrows (fresh : Except E ByteArray) : Prop where
  split : ∀ z, fresh = .ok z → w.cut ≤ z.size
  copy : ∀ z, fresh = .ok z → ∀ i, w.copy (front w.cut z) = (.ok (),i) →
    i.size = (front w.cut z).size
  auxiliary : ∀ z, fresh = .ok z → ∀ i, w.copy (front w.cut z) = (.ok (),i) →
    (w.auxiliary i).1 = .ok () → (w.auxiliary i).2.size = i.size
  finish : ∀ z, fresh = .ok z → w.worker.getD (.ok ()) = .ok ()

theorem prefixSize {fresh : Except E ByteArray} (b : Borrows w fresh)
    (z : ByteArray) (hz : fresh = .ok z) (ok : (prefixJob w z).1 = .ok ()) :
    (prefixJob w z).2.size = w.cut := by
  unfold prefixJob at ok ⊢
  generalize h : w.copy (front w.cut z) = pair at ok ⊢
  rcases pair with ⟨_ | _,i⟩
  · cases ok
  · exact (b.auxiliary z hz i h ok).trans ((b.copy z hz i h).trans
      (by simp [front,ByteArray.size_extract,Nat.min_eq_left (b.split z hz)]))

theorem covered (fresh : Except E ByteArray) : (run w fresh).isSome = true := by
  cases fresh with
  | error => rfl
  | ok z => rw [run,joined]; rfl

variable {T : LinkRoutes.Types} {G P R D L : Type}
  (r : Sites T E G P R D L) (job : L → Job E)

/-- Install the caller and its three local observations together. -/
def project : Sites T E G P R D L :=
  {r with
    buffer := fun l => (run (job l) (r.fresh l)).get (covered _ _)
    content := fun l => content (job l)
    tables := fun l => tables (job l)
    headers := fun l => headers (job l)}

/-- The buffer field of Output for this projection. In particular, no
equation for r.buffer or for its continuation after sections is needed. -/
theorem buffer (l : L) (b : Borrows (job l) (r.fresh l)) :
    let s := project r job
    s.buffer l = (do
      let z ← s.fresh l
      let i ← s.content l z
      let t ← s.tables l i
      s.headers l t) := by
  apply Option.some.inj
  exact (Option.some_get (covered (job l) (r.fresh l))).trans
    (ordered _ _ b.finish (prefixSize _ b))

#print axioms joined
#print axioms finishError
#print axioms ordered
#print axioms buffer
end LinkReference.Equivalence.DriverProductionObserve.BufferChain
