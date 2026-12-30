import WasmCount
import WasmSteps

/-! The setting of the replay (`WasmReplay.Setting`) for any link, from what Bald has after its last round and from the command. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun
open WasmChosen (Spelled)
open WasmNamed (Spells)
open WasmReplay (Setting isDefinition seenOf Counted Places Numbers world Event)
open WasmWinner (Object)
open bald_wasm_load_order.bald_wasm_load_order_types (Input Order)
namespace WasmSetting
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The first member that defines a name, by the names that each defines. -/
def provider (rows : List (Slice Std.Usize)) (id : Nat) : Option Nat :=
  (List.range rows.length).find? fun m => (((rows[m]?).map fun s => s.val.map (·.val)).getD []).contains id

open Classical in
/-- The name with a number, letter by letter. -/
noncomputable def word (n : bald_wasm_names.names.Names) (i : Nat) : String :=
  if h : ∃ z, Spells n i z then CoreLink.ofLetters (h.choose.val.map (·.val)) else ""

theorem word_right {n : bald_wasm_names.names.Names} {i z} (h : Spells n i z) : Spelled z (word n i) := by
  have there : ∃ z, Spells n i z := ⟨z,h⟩
  unfold word Spelled
  rw [dite_eq_left_of_eq_true (eq_true there),there.choose_spec.one h]

/-- The file of each of Bald's objects: first those that the command names, and then a member for each other object. -/
def loaded (i : Input) (objects members : List WasmLink.ObjectFile) (f : Nat) : WasmLink.ObjectFile :=
  if f < i.eager.val then objects.getD f default else
    (((List.range i.members.val.length).find? fun m => (i.members.val[m]?).join.map (·.val) == some f).bind (members[·]?)).getD default

/-- What Bald's numbers stand for. `places` has the number of each member in the Lean linker, which are below `q`. -/
noncomputable def setting (i : Input) (n : bald_wasm_names.names.Names) (objects members : List WasmLink.ObjectFile) (places : List Nat) (q : Nat) : Setting where
  w := world i (provider i.definitions.val)
  names := i.names.val
  spell := word n
  file := loaded i objects members
  member m := members.getD m default
  place m := places.getD m (q+m)

/-- **What `reorder` tells the replay of the last round.** -/
structure Given (i : Input) (st : state.State) (rows : List (Slice Std.Usize)) : Prop where
  active : i.active.val = st.active.val
  members : i.members.val = st.members.val
  names : i.names.val = st.known.names.values.val.length
  definitions : i.definitions.val = rows
  positions : i.positions.val.length = rows.length
  symbols : ∀ f, (WasmReplay.rows i f).map WasmReplay.sym = (WasmReorder.symsOf st.symbols f).map WasmChosen.replayed
  /-- No bitcode or stub library uses names. -/
  complete : i.complete = true

section
variable {i : Input} {st : state.State} {rows : List (Slice Std.Usize)} {objects members : List WasmLink.ObjectFile} {places : List Nat} {q : Nat}
  {has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop} {first : Nat → WasmLink.ObjectFile}
  {lazy : List bald_wasm_archive.archive.Lazy} {os0 : List Object} {file : Nat → WasmLink.ObjectFile}

theorem holds_iff {ms : List (Option Std.Usize)} {m f : Nat} : (ms[m]?).join.map (·.val) = some f ↔ WasmActive.Holds ms f m := by
  unfold WasmActive.Holds
  cases e : ms[m]? with
  | none => simp
  | some x => cases x <;> simp

/-- A member's object has its file. -/
theorem loaded_member (kept : WasmSteps.Kept has first (fun m => members.getD m default) i.eager.val lazy rows st os0 file os0.length os0.length) (given : Given i st rows) {m f : Nat}
    (h : WasmActive.Holds st.members.val f m) : loaded i objects members f = members.getD m default := by
  have late := (kept.admitted.member m f h).1
  unfold loaded
  rw [ite_eq_right (Nat.not_lt.mpr late),given.members]
  have lt : m < st.members.val.length := by obtain ⟨_,h,_⟩ := h; exact (List.getElem?_eq_some_iff.mp h).1
  cases e : (List.range st.members.val.length).find? fun m => (st.members.val[m]?).join.map (·.val) == some f with
  | none =>
    have := List.find?_eq_none.mp e m (List.mem_range.mpr lt)
    exact absurd (beq_iff_eq.mpr (holds_iff.mpr h)) this
  | some m' =>
    have h' : ((st.members.val[m']?).join.map (·.val) == some f) = true := List.find?_some (p := fun m => (st.members.val[m]?).join.map (fun x : Std.Usize => x.val) == some f) e
    have h' := holds_iff.mp (beq_iff_eq.mp h')
    cases kept.admitted.single m m' f h h'
    simp [List.getD_eq_getElem?_getD]

/-- Each object has the file of an input. -/
theorem loaded_mem (kept : WasmSteps.Kept has first (fun m => members.getD m default) i.eager.val lazy rows st os0 file os0.length os0.length) (given : Given i st rows)
    (objects_ : objects.length = i.eager.val) (members_ : members.length = st.members.val.length) {f : Nat} (lt : f < i.active.val.length) : loaded i objects members f ∈ objects ++ members := by
  by_cases e : f < i.eager.val
  · unfold loaded
    rw [ite_eq_left e,List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_append_left _ (List.getElem_mem _)
  · obtain ⟨m,h⟩ := kept.admitted.covers f (Nat.le_of_not_lt e) (by rw [← kept.admitted.size,← given.active]; exact lt)
    rw [loaded_member kept given h]
    obtain ⟨_,h,_⟩ := h
    rw [List.getD_eq_getElem _ _ (by rw [members_]; exact (List.getElem?_eq_some_iff.mp h).1)]
    exact List.mem_append_right _ (List.getElem_mem _)

/-- The replay is about the objects, members and names of the last round. -/
theorem handed (kept : WasmSteps.Kept has first (fun m => members.getD m default) i.eager.val lazy rows st os0 file os0.length os0.length) (given : Given i st rows) :
    WasmRounds.Handed (setting i st.known.names objects members places q) st.known.names st.symbols st.objects.val st.members.val rows where
  objects_ := by show i.active.val.length = _; rw [given.active]; exact kept.admitted.size
  names_ := given.names
  rows_ := given.symbols
  member_ m := by show ((i.members.val[m]?).join.map (·.val)) = _; rw [given.members]
  definitions_ m := by show (((i.definitions.val[m]?).map fun s => s.val.map (·.val)).getD []) = _; rw [given.definitions]
  positions_ := by show (i.positions.val.map (·.val)).length = _; rw [List.length_map]; exact given.positions
  provider_ id := by show provider i.definitions.val id = _; rw [given.definitions]; unfold provider setting world; rw [given.definitions]
  spell_ _ _ h := word_right h
  file_ m f h := by
    have h : (i.members.val[m]?).join.map (·.val) = some f := h
    rw [given.members] at h
    exact loaded_member kept given (holds_iff.mp h)

theorem apart (h : Places places 0 q) (m m' : Nat) (e : places.getD m (q+m) = places.getD m' (q+m')) : m = m' := by
  have below : ∀ {m}, m < places.length → places.getD m (q+m) < q := fun lt => by rw [List.getD_eq_getElem _ _ lt]; exact h.upto _ (List.getElem_mem lt)
  have above : ∀ {m}, places.length ≤ m → places.getD m (q+m) = q+m := fun le => List.getD_eq_default _ _ le
  rcases Nat.lt_or_ge m places.length with a | a <;> rcases Nat.lt_or_ge m' places.length with b | b
  · rw [List.getD_eq_getElem _ _ a,List.getD_eq_getElem _ _ b] at e
    rcases Nat.lt_trichotomy m m' with c | c | c
    · have := List.pairwise_iff_getElem.mp h.up m m' a b c; omega
    · exact c
    · have := List.pairwise_iff_getElem.mp h.up m' m b a c; omega
  · have := below a; rw [above b] at e; omega
  · have := below b; rw [above a] at e; omega
  · rw [above a,above b] at e; omega

/-- **The setting is one for the proofs about the order,** and its events are the inputs of the command. -/
theorem setting_good {placed : List (WasmLink.ObjectFile × Nat)} {inputs : List WasmLink.Input} (counted : Counted inputs 0 objects placed)
    (kept : WasmSteps.Kept has (fun f => objects.getD f default) (fun m => (placed.map (·.1)).getD m default) i.eager.val lazy rows st os0 file os0.length os0.length)
    (scanned : ∀ (m : Nat) l, lazy[m]? = some l → List.Forall₂ Spelled (WasmOffers.namesOf l) (((seenOf ((placed.map (·.1)).getD m default)).filter isDefinition).map (·.name)))
    (given : Given i st rows) (libraries : i.libraries.val = [])
    (eager_ : i.eager.val = objects.length) (positions_ : i.positions.val.map (·.val) = placed.map (·.2)) (members_ : lazy.length = placed.length)
    (once : ∀ f ∈ objects ++ placed.map (·.1), ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < i.active.val.length → f < i.active.val.length → e ≠ f → WasmReplay.Agree (loaded i objects (placed.map (·.1)) e) (loaded i objects (placed.map (·.1)) f)) :
    ∃ (places : List Nat) (q : Nat) (es : List Event), let g := setting i st.known.names objects (placed.map (·.1)) places q
      g.Good ∧ g.Lists inputs 0 0 0 es ∧ g.w.Placed es 0 0 0 ∧ ∀ f < g.w.eager, g.file f = objects.getD f default := by
  obtain ⟨places,q,p,_,len,lists⟩ := counted.lists 0
  let g := setting i st.known.names objects (placed.map (·.1)) places q
  have handed_ : WasmRounds.Handed g st.known.names st.symbols st.objects.val st.members.val rows := handed kept given
  have first_ : ∀ f < g.w.eager, g.file f = objects.getD f default := by
    intro f lt
    show loaded i objects _ f = _
    unfold loaded
    rw [ite_eq_left (show f < i.eager.val from lt)]
  have good : g.Good := WasmSteps.Kept.replays (g := g) kept handed_ first_ scanned
    (fun f lt => once _ (loaded_mem kept given eager_.symm (by rw [List.length_map,kept.room,members_]) lt)) agree (apart p)
  obtain ⟨es,lists,placed_⟩ := lists g 0 (fun f x h => by
      rw [Nat.zero_add]
      have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [first_ f (by show f < i.eager.val; omega),List.getD_eq_getElem?_getD,h]; rfl)
    ⟨by rw [len,List.length_map],fun j f x hf hx => by
      rw [Nat.zero_add]
      exact ⟨by show (placed.map (·.1)).getD j default = f; rw [List.getD_eq_getElem?_getD,hf]; rfl,by show places.getD j _ = x; rw [List.getD_eq_getElem?_getD,hx]; rfl⟩⟩
    (by show i.eager.val = _; omega) (by show i.libraries.val.map _ = []; rw [libraries]; rfl) (by show (i.positions.val.map (·.val)).length = _; rw [positions_,List.length_map,Nat.zero_add])
    (fun j x h => by show (i.positions.val.map (·.val))[0+j]? = _; rw [positions_,Nat.zero_add,List.getElem?_map,h]; rfl)
  exact ⟨places,q,es,good,lists,placed_,first_⟩

#print axioms setting_good
end
end WasmSetting
