import LinkDeltaDynamic

/-! A project can link several shared objects and executables into
different paths. Input selection may depend on every earlier output.
Compare the ordered results *and* the complete visible set of files
at each edit, even after a failed provider update. -/
namespace LinkDelta.Dynamic

abbrev Files := Nat → Option ByteArray

def install (files : Files) (dst : Nat) (file : ByteArray) : Files :=
  fun key => if key = dst then some file else files key

def publish (files : Files) (dst : Nat) : Except String ByteArray → Files
  | .ok file => install files dst file
  | .error _ => files

structure Edit where
  dst : Nat
  prepare : Files → Except String Target

def old (files : Files) (e : Edit) : State Unit := ⟨files e.dst,()⟩

def update (files : Files) (e : Edit) := repair e.prepare (old files e) files
def rebuild (files : Files) (e : Edit) := fresh e.prepare files

abbrev Output := Files → Edit → Except String ByteArray

def incremental : Output := fun files e => result (update files e)

def execute (write : Output) : Files → List Edit → List (Except String ByteArray) × Files
  | files, [] => ([],files)
  | files, e :: es =>
    let a := write files e
    let tail := execute write (publish files e.dst a) es
    (a :: tail.1,tail.2)

theorem writers : incremental = rebuild := by
  funext files e
  exact exact_repair e.prepare (old files e) files

/-- No requirement that a dependency keeps a stable layout, SONAME,
version, or even a stable output path. The same future commands see
the same providers on both runs. -/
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

theorem installed (files : Files) (e : Edit) {b : ByteArray}
    (ok : rebuild files e = .ok b) :
    ∃ u : Update (old files e), update files e = .ok u ∧ u.file = b ∧
      u.patch.run ((files e.dst).getD ByteArray.empty) = some b ∧
      ∃ t, e.prepare files = .ok t ∧ t.layout.build = some b ∧
        (∃ c, t.check b = .ok c) ∧
        (u.patch.writes = [] ↔ b = resize (old files e).input t.layout.size) := by
  obtain ⟨u,h,rfl,wrote⟩ := success (exact_repair e.prepare) (old files e) ok
  refine ⟨u,h,rfl,wrote,?_⟩
  unfold repair at h
  cases prepared : e.prepare files with
  | error => rw [prepared] at h; contradiction
  | ok t =>
    rw [prepared] at h
    have made : repairTarget (old files e) t = .ok u := h
    obtain ⟨_,built,cert⟩ := certified made
    exact ⟨t,rfl,built,cert,no_stores made⟩

theorem failure (files : Files) (e : Edit) {msg}
    (bad : rebuild files e = .error msg) :
    update files e = .error msg ∧ publish files e.dst (incremental files e) = files := by
  rw [writers,bad]
  exact ⟨(refusal (exact_repair e.prepare) (old files e) bad).1,rfl⟩

end LinkDelta.Dynamic
