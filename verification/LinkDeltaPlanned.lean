import LinkDeltaSystem
import LinkFinishStage

/-! A project links several shared objects and programs to different paths, and each link can use
the results of earlier ones. Updates in place give the same files and the same errors as links from
nothing, after any sequence of edits, some of which can fail. -/
namespace LinkDelta.Planned
open SystemLink (Image)

abbrev Files := Nat → Option ByteArray

def install (files : Files) (dst : Nat) (file : ByteArray) : Files :=
  fun key => if key = dst then some file else files key

def publish (files : Files) (dst : Nat) : Except String ByteArray → Files
  | .ok file => install files dst file
  | .error _ => files

/-- A planned output, and what is added to it, such as a symbol table. -/
structure Link where
  image : Image
  stage : LinkFinish.Stage

/-- Stands for random bytes in a build ID. -/
private def fixedBytes : ByteArray := ⟨Array.replicate 16 0⟩

/-- The finished file `b` comes from the planned file `own`. Both load the same (`LinkFinish.Extends`). -/
def Link.Finishes (l : Link) (own b : ByteArray) : Prop := ∃ o, l.stage.run fixedBytes own = .ok o ∧ o.file = b

/-- Link without the previous output. -/
def Link.fresh (l : Link) : Except String ByteArray := do
  let own ← l.image.emit
  let o ← l.stage.run fixedBytes own
  return o.file

/-- Change the previous output into the new one. -/
def Link.repair : Repair Unit Link := fun s l => do
  let b ← l.fresh
  finish s (some (patch s.input b.size (whole b))) () "invalid update" fun _ => .ok ()

theorem Link.exact_repair : Equivalent Link.repair Link.fresh := by
  intro s l
  unfold Link.repair
  cases l.fresh with
  | error => rfl
  | ok b => exact finish_exact s (some (patch s.input b.size (whole b))) _ _ _ (some b) (patch_whole s.input b)

/-- One link of a project. It plans its output anew from the current files. -/
structure Edit where
  dst : Nat
  prepare : Files → Except String Link

def old (files : Files) (e : Edit) : State Unit := ⟨files e.dst,()⟩

/-- Change the previous output into the new one. -/
def update (files : Files) (e : Edit) : Answer (old files e) := (e.prepare files).bind (Link.repair (old files e))

/-- Link without the previous output. -/
def rebuild (files : Files) (e : Edit) : Except String ByteArray := (e.prepare files).bind Link.fresh

abbrev Output := Files → Edit → Except String ByteArray

def incremental : Output := fun files e => result (update files e)

def execute (write : Output) : Files → List Edit → List (Except String ByteArray) × Files
  | files, [] => ([],files)
  | files, e :: es =>
    let a := write files e
    let tail := execute write (publish files e.dst a) es
    (a :: tail.1,tail.2)

theorem updated (files : Files) (e : Edit) (s : State Unit) :
    result ((e.prepare files).bind (Link.repair s)) = rebuild files e := by
  unfold rebuild
  cases e.prepare files with
  | error => rfl
  | ok x => exact Link.exact_repair s x

theorem writers : incremental = rebuild := by
  funext files e
  exact updated files e (old files e)

/-- A dependency can change its layout, name or versions between edits, or become another output.
The same commands read the same files either way. -/
theorem project (files : Files) (es : List Edit) :
    execute incremental files es = execute rebuild files es := by rw [writers]

theorem project_append (write : Output) (files : Files) (xs ys : List Edit) :
    execute write files (xs ++ ys) =
      let pre := execute write files xs
      let post := execute write pre.2 ys
      (pre.1 ++ post.1,post.2) := by
  induction xs generalizing files with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,execute,ih]

/-- What a successful link publishes. The stores change the previous output into the finished form of a file that passes the
audit of its plan. There are none exactly if the previous output, cut or filled to the new size, has every byte already. -/
theorem installed (files : Files) (e : Edit) {b : ByteArray} (ok : rebuild files e = .ok b) :
    ∃ u : Update (old files e), update files e = .ok u ∧ u.file = b ∧
      u.patch.run ((files e.dst).getD ByteArray.empty) = some b ∧
      ∃ l own, e.prepare files = .ok l ∧ l.image.write = .ok own ∧ (∃ c, l.image.audit own = .ok c) ∧ l.Finishes own b ∧
        (u.patch.writes = [] ↔ b = resize (old files e).input b.size) := by
  unfold rebuild at ok
  cases prepared : e.prepare files with
  | error => rw [prepared] at ok; contradiction
  | ok l =>
    rw [prepared] at ok
    change l.fresh = .ok b at ok
    have made := ok
    unfold Link.fresh Image.emit at ok
    obtain ⟨own,ok,rest⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨w,wrote,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨c,checked,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    obtain ⟨o,ran,rest⟩ := CoreLink.bind_ok.mp rest
    cases rest
    obtain ⟨u,repaired,same,run⟩ := success Link.exact_repair (old files e) made
    have h : update files e = .ok u := by unfold update; rw [prepared]; exact repaired
    refine ⟨u,h,same,run,l,own,rfl,wrote,⟨c,checked⟩,⟨o,ran,rfl⟩,?_⟩
    unfold Link.repair at repaired
    rw [made] at repaired
    have plan := (finish_cache (show finish (old files e) (some (patch (old files e).input o.file.size (whole o.file))) () "invalid update"
      (fun _ => .ok ()) = .ok u from repaired)).2
    rw [← Option.some.inj plan,patch_whole_null]
    exact eq_comm

theorem failure (files : Files) (e : Edit) {msg}
    (bad : rebuild files e = .error msg) :
    update files e = .error msg ∧ publish files e.dst (incremental files e) = files := by
  have same : result (update files e) = .error msg := by rw [← bad,← writers]; rfl
  refine ⟨?_,by rw [writers,bad]; rfl⟩
  cases h : update files e with
  | error => rw [h] at same; exact congrArg _ (Except.error.inj same)
  | ok => rw [h] at same; contradiction

def readLibraryAt (files : Files) (path : Nat) : Except String ByteArray :=
  match files path with
  | some b => .ok b
  | none => .error "missing library"

private def absent : Files := fun _ => none
private def edit : Edit := ⟨1,fun fs => do let _ ← readLibraryAt fs 2; throw "unreached"⟩

#guard match update absent edit with
  | .error "missing library" => true
  | _ => false
#guard ((execute incremental absent [edit,edit]).2 1).isNone
#guard ((execute incremental (install absent 1 "old".toUTF8) [edit,edit]).2 1).map ByteArray.data == some "old".toUTF8.data

end LinkDelta.Planned
