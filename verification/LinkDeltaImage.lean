import LinkComdat
import LinkDeltaCells
import LinkReferenceRuntimeImage

/-! Plan the entire static ELF update at the new reference placement.
Use the lifted COMDAT scan and cached binder to construct the fields,
and the lifted relocation writer for nonliteral encodings. Neither
the old layout nor a freshly serialized file enters the planner. -/
namespace LinkDelta
open LinkPlan LinkLayout LinkReference Relr Relr.Store

theorem batch_append (b : ByteArray) (xs ys : List Write) :
    ByteStore.batch b (xs ++ ys) =
      (ByteStore.batch b xs).bind (fun t => ByteStore.batch t ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append,ByteStore.batch,Option.bind_assoc,ih]

private theorem field_writes {n : Nat} {fs : List Field} (ok : Allowed n fs) :
    fs.filterMap (LinkRepair.encode n) = fs.map Field.write := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h := ok.1 f (by simp)
    have tail : Allowed n fs :=
      ⟨fun g m => ok.1 g (List.mem_cons_of_mem _ m),(List.pairwise_cons.mp ok.2).2⟩
    simp [LinkRepair.encode_eq,h,ih tail]

def writesFor (d : Directory) (fs : List Field) :=
  d.cells.map Cell.write ++ fs.map Field.write

theorem safe {d : Directory} {fs : List Field}
    (sep : d.Protected fs) (dir : Cell.Fits 0 d.size d.cells) (ok : Allowed d.size fs) :
    (writesFor d fs).Pairwise Apart ∧ Fits d.size (writesFor d fs) := by
  obtain ⟨a,b⟩ := fields dir
  constructor
  · rw [writesFor,List.pairwise_append]
    refine ⟨a,?_,?_⟩
    · rw [List.pairwise_map]
      apply ok.2.imp
      intro f g h
      unfold Apart stop
      rw [Field.length,Field.length]
      exact h
    · intro x m y u
      obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨f,k,rfl⟩ := List.mem_map.mp u
      obtain ⟨lo,hi⟩ := sep.2.2 f k
      unfold Apart stop
      rw [Cell.length,Field.length]
      rcases List.mem_append.mp h with head | tail
      · exact .inl (Nat.le_trans (sep.1 c head) lo)
      · exact .inr (Nat.le_trans hi (sep.2.1 c tail))
  intro w m
  rcases List.mem_append.mp m with left | right
  · exact b w left
  obtain ⟨f,k,rfl⟩ := List.mem_map.mp right
  have fits := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (ok.1 f k)).1).1
  refine ⟨by rw [stop,Field.length]; exact fits,?_⟩
  simpa only [Field.write,FileHistory.word,serialize,List.append_nil] using
    validBytes f.width false [f.kind.form.bits f.expression]

def prepare (old : ByteArray) (c : Cache) (s : Source) (l : Layout) (d : Directory) :
    Option Patch := do
  let r := LinkComdat.cachedMir s.input c
  let fs := plan s l r
  guard (d.Protected fs)
  guard (Cell.ready d.size 0 d.cells)
  guard (LinkComdat.accepted s.input && covers s l r)
  guard (Allowed d.size fs)
  let ws := d.cells.map Cell.write ++ fs.filterMap (LinkRepair.encode d.size)
  return patch old d.size ws

def full (s : Source) (l : Layout) (d : Directory) : Option ByteArray := do
  guard (d.Protected (plan s l (LinkResolve.lookup s.input)))
  let base ← Cell.pack d.size d.cells
  emit s l base

/-- All branches agree, including resolution, directory admission,
field bounds, signed overflow and intersecting placements. -/
theorem prepare_exact (old : ByteArray) (c : Cache) (s : Source) (l : Layout) (d : Directory) :
    ((prepare old c s l d).bind fun p => p.run old) = full s l d := by
  have resolve : LinkComdat.cachedMir s.input c = oracle s.input := by
    rw [LinkComdat.cached_eq,LinkBindingRepair.cached_eq,cached_exact,lookup_oracle]
  simp only [prepare,resolve,LinkComdat.accepted_eq,
    LinkBinding.accepted_eq LinkBindingRepair.policy rfl,full,LinkReference.emit,LinkResolve.winners,lookup_oracle,covered]
  generalize plan s l (oracle s.input) = fs
  by_cases sep : d.Protected fs
  · by_cases ready : Cell.ready d.size 0 d.cells
    · have dir := (Cell.ready_iff ..).mp ready
      obtain ⟨base,packed⟩ := (Cell.pack_iff ..).mpr dir
      have size := (Cell.pack_correct packed).1
      rw [packed]
      by_cases legal : LinkResolve.valid s.input && covers s l (oracle s.input)
      · by_cases ok : Allowed d.size fs
        · obtain ⟨apart,fits⟩ := safe sep dir ok
          have result := patch_exact old apart fits
          rw [writesFor,batch_append] at result
          simp [Cell.pack,guard,ready] at packed
          rw [packed,Option.bind_some] at result
          simpa [guard,sep,ready,legal,size,ok,field_writes ok,-Bool.and_eq_true] using result
        · simp [guard,failure,sep,ready,legal,size,ok,-Bool.and_eq_true]
      · simp [guard,failure,sep,ready,legal,-Bool.and_eq_true]
    · simp [guard,failure,sep,Cell.pack,ready]
  · simp [guard,failure,sep]

theorem prepare_plan {old : ByteArray} {c : Cache} {s : Source} {l : Layout}
    {d : Directory} {p : Patch} (ok : prepare old c s l d = some p) :
    let ws := writesFor d (plan s l (oracle s.input))
    ws.Pairwise Apart ∧ Fits d.size ws ∧ p = patch old d.size ws := by
  have resolve : LinkComdat.cachedMir s.input c = oracle s.input := by
    rw [LinkComdat.cached_eq,LinkBindingRepair.cached_eq,cached_exact,lookup_oracle]
  simp only [prepare,resolve,guard,Option.bind_eq_bind,Option.pure_def] at ok
  split at ok <;> try contradiction
  rename_i sep
  rw [Option.bind_some] at ok
  split at ok <;> try contradiction
  rename_i ready
  rw [Option.bind_some] at ok
  split at ok <;> try contradiction
  rw [Option.bind_some] at ok
  split at ok <;> try contradiction
  rename_i allowed
  rw [Option.bind_some,field_writes allowed] at ok
  have h := safe sep ((Cell.ready_iff ..).mp ready) allowed
  exact ⟨h.1,h.2,(Option.some.inj ok).symm⟩

theorem unchanged {old : ByteArray} {c : Cache} {s : Source} {l : Layout}
    {d : Directory} {p : Patch} (ok : prepare old c s l d = some p)
    (same : p.run old = some old) : p.writes = [] := by
  obtain ⟨apart,fits,rfl⟩ := prepare_plan ok
  have size := (ByteStore.batchExact _ _ _ same).1
  simp only [patch,size_resize] at size
  rw [patch_null old apart fits,← patch_exact old apart fits,same,resize,ite_eq_left size.symm]

end LinkDelta
