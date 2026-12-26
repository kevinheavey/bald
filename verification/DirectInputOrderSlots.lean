import Std

/-! The indexed part of bald-input's expand_inputs_mode on regular objects.
largest_first fills one Once per index, then drains the vector from the front.
The serial and indexed parallel maps have the same drain order. A direct
object places one unit, with no script deferral, DSO or lazy-member removal.
The Rust reader and Rayon are not translated here. A worker reports its
actual unit, and only a local path contract is needed for each index. -/
namespace DirectInputOrder

variable {α : Type} {paths : List String}

abbrev Index (paths : List String) := Fin paths.length

/-- An absent slot or failed worker cannot silently shorten the output. -/
def fill (worker : Index paths → Option α) (schedule : List (Index paths))
    (initial : Index paths → Option α) : Index paths → Option α :=
  schedule.foldl (fun slots i j => if j = i then worker i else slots j) initial

def expandInputs (worker : Index paths → Option α) (schedule : List (Index paths)) : Option (List α) :=
  (List.finRange paths.length).mapM (fill worker schedule fun _ => none)

theorem filled (worker : Index paths → Option α) (schedule : List (Index paths))
    (initial : Index paths → Option α) (i : Index paths) :
    fill worker schedule initial i = if i ∈ schedule then worker i else initial i := by
  induction schedule generalizing initial with
  | nil => simp [fill]
  | cons j js ih =>
    unfold fill at *
    rw [List.foldl_cons,ih]
    by_cases h : i ∈ js <;> simp [h]
    split <;> simp_all

private theorem drain {ι : Type} (name : α → String) (worker : ι → Option α) (path : ι → String)
    (localPath : ∀ i, ∃ u, worker i = some u ∧ name u = path i) (order : List ι) :
    ∃ units, order.mapM worker = some units ∧ units.map name = order.map path := by
  induction order with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨u,ok,same⟩ := localPath i
    obtain ⟨us,more,names⟩ := ih
    exact ⟨u::us,by simp [List.mapM_cons,ok,more],by simp [same,names]⟩

/-- No order, uniqueness of names or injectivity of the worker is required.
Even repeated scheduling gives the same result for a stable worker. -/
theorem expansion (name : α → String) (worker : Index paths → Option α)
    (schedule : List (Index paths)) (all : ∀ i, i ∈ schedule)
    (localPath : ∀ i, ∃ u, worker i = some u ∧ name u = paths.get i) :
    ∃ units, expandInputs worker schedule = some units ∧ units.map name = paths := by
  have full : fill worker schedule (fun _ => none) = worker := by
    funext i
    rw [filled,ite_eq_left (all i)]
  unfold expandInputs
  rw [full]
  have order : (List.finRange paths.length).map paths.get = paths := by
    apply List.ext_getElem <;> simp
  simpa only [order] using drain name worker paths.get localPath (List.finRange paths.length)

#print axioms expansion
end DirectInputOrder
