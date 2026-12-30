import WasmNumbers

/-! A file with a function in the table and with two data segments, of which one has strings, below a stack. The numbers that layout gives them are as
`WasmNumbers.numbers` asks. -/
open WasmLink.Meaning
open WasmLink (SymbolKind Space)
open WasmPlace (Rules Placing)
namespace WasmNumbers.Example

def words : ByteArray := ⟨#[1, 0, 2]⟩
/-- `a` and `b`. -/
def letters : ByteArray := ⟨#[97, 0, 98, 0]⟩

def file : WasmLink.ObjectFile := { (default : WasmLink.ObjectFile) with
  segments := #[⟨".data.x", 2, 0⟩, ⟨".rodata.str", 0, 1⟩]
  data := #[#[], #[]]
  module := { (default : WasmLink.Module) with data := #[⟨.active 0 default, words⟩, ⟨.active 0 default, letters⟩] } }

def link : Link := { options := { (default : Options) with entry := none }, files := #[file], listed := [0], direct := [0], groups := {}, chosen := {} }

def selected : Selected := ⟨id, fun _ => none, id, fun _ => none⟩

/-- The function is number 0 and table entry 1. The stack is below 65536. The strings follow the other data. -/
def assigned : Assigned where
  item kind r := if kind = .func ∧ r = (0, 0) then some 0 else none
  data r := if r = (0, 0) then some 65536 else if r = (0, 1) then some 65539 else none
  string o s p := if o = 0 ∧ s = 1 ∧ p = 0 then some 65539 else if o = 0 ∧ s = 1 ∧ p = 2 then some 65541 else none
  made _ := none
  outside _ _ _ := none
  slot t := if t = .func 0 0 then some 1 else none
  command _ := none
  value _ := none
  live := [0]
  table := 0
  tableBase := 1
  threadBase := 0
  threadSize := 0
  threadAlign := 0
  stackTop := some 65536

open Classical in
noncomputable def kept : Kept := ⟨fun t => (assigned.number selected link t).isSome = true, [0]⟩

def rules : Rules Row where
  align r := if r = (0, 0) then 2 else 0
  size r := if r = (0, 0) then 3 else 4
  pool? _ := none
  length _ := 0

def memory : Memory where
  rules := rules
  low := 65536
  last := 65543
  high := 65543
  ks := [(0, 0), (0, 1)]
  xs := [65536, 65539]
  base _ := none
  rows := [(.own (0, 0), 65536, 3), (.own (0, 1), 65539, 4)]

def image : Image where
  place := (((({} : Std.HashMap Thing Nat).insert (.func 0 0) 0).insert (.slot (.func 0 0)) 1).insert (.data 0 0 0) 65536).insert (.data 0 1 0) 65539 |>.insert (.data 0 1 2) 65541
  live := [0]
  tableBase := 1
  stackTop := some 65536

theorem stack_size : link.options.stackSize = 65536 := rfl

theorem no_file {f : Nat} {o : WasmLink.ObjectFile} (h : link.files[f]? = some o) : f = 0 ∧ o = file := by
  match f, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | f+1, h => simp [link] at h

theorem no_symbol (r : Nat × Nat) : link.symbol? r = none := by
  cases h : link.symbol? r with
  | none => rfl
  | some s =>
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := no_file ho
    cases h

theorem segment (f s : Nat) {y} (h : link.segment? f s = some y) :
    f = 0 ∧ (s = 0 ∧ y = (⟨".data.x", 2, 0⟩, words, []) ∨ s = 1 ∧ y = (⟨".rodata.str", 0, 1⟩, letters, [])) := by
  have whole := h
  unfold Link.segment? at h
  obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := no_file ho
  refine ⟨rfl, ?_⟩
  match s with
  | 0 => exact .inl ⟨rfl, (Option.some.inj whole).symm⟩
  | 1 => exact .inr ⟨rfl, (Option.some.inj whole).symm⟩
  | s+2 =>
    exfalso
    split at h
    · obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.mp h
      simp [file] at h
    · cases h

theorem fits : selected.Fits link where
  apart f g _ _ h := h
  defined f i o s h k := by
    obtain ⟨_, rfl⟩ := no_file h
    cases k
  undefined f i s h := by rw [no_symbol] at h; cases h
  own f i s h := by rw [no_symbol] at h; cases h
  chosen f i s _ h := by rw [no_symbol] at h; cases h
  rest f i s h := by rw [no_symbol] at h; cases h
  agreed := by decide +kernel
  made _ _ _ := rfl

theorem placing : Placing rules 65536 (fun _ => none) memory.ks memory.xs 65543 (fun _ => none) memory.rows :=
  .own rfl (by simp [WasmPlace.Least, rules]) (.own rfl (by simp [WasmPlace.Least, rules]) .nil)

theorem at_ (t : Thing) : image.at t = if .data 0 1 2 = t then some 65541 else if .data 0 1 0 = t then some 65539 else if .data 0 0 0 = t then some 65536
    else if .slot (.func 0 0) = t then some 1 else if .func 0 0 = t then some 0 else none := by
  simp [Image.at, image, Std.HashMap.getElem?_insert]

theorem own_item (kind : SymbolKind) (f i : Nat) : Assigned.number.item assigned selected link kind f i = if kind = .func ∧ f = 0 ∧ i = 0 then some 0 else none := by
  unfold Assigned.number.item
  cases h : link.files[f]? with
  | none =>
    have : f ≠ 0 := by rintro rfl; cases h
    simp [this]
  | some o =>
    obtain ⟨rfl, rfl⟩ := no_file h
    cases kind <;> simp [WasmLink.ObjectFile.own, file, assigned, selected, importsOf]; rfl

theorem number (t : Thing) : assigned.number selected link t = image.at t := by
  rw [at_]
  cases t with
  | data f s p =>
    cases h : link.segment? f s with
    | none =>
      have no : ¬ (f = 0 ∧ (s = 0 ∨ s = 1)) := by rintro ⟨rfl, rfl | rfl⟩ <;> cases h
      simp only [Assigned.number, h, Thing.data.injEq, Option.bind_eq_bind, Option.bind_none]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    | some y =>
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := segment f s h
      · by_cases a : p = 0
        · subst a; simp [Assigned.number, h, assigned, selected, Segment.strings]
        · simp [Assigned.number, h, assigned, selected, Segment.strings, a, Ne.symm a]
      · by_cases a : p = 0
        · subst a; simp [Assigned.number, h, assigned, selected, Segment.strings]
        · by_cases b : p = 2
          · subst b; simp [Assigned.number, h, assigned, selected, Segment.strings]
          · simp [Assigned.number, h, assigned, selected, Segment.strings, a, b, Ne.symm a, Ne.symm b]
  | slot t => simp [Assigned.number, assigned, eq_comm]
  | func f i => simp only [Assigned.number, own_item]; simp [eq_comm]
  | global f i | table f i | tag f i => simp only [Assigned.number, own_item]; simp
  | _ => simp [Assigned.number, assigned]

theorem given : Given assigned selected link kept memory where
  kept _ := Iff.rfl
  live := rfl
  items kind _ r q n hr hq := by
    simp only [assigned] at hr hq
    split at hr <;> split at hq <;> simp_all
  slots t u n ht hu := by
    simp only [assigned] at ht hu
    split at ht <;> split at hu <;> simp_all
  placing := placing
  once := by decide
  above := Nat.le_refl _
  flag := nofun
  segment f s info bytes fixups h _ := by
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := segment f s h <;> cases e <;> exact ⟨rfl, rfl, nofun⟩
  data r n h := by
    simp only [assigned] at h
    split at h
    next e => subst e; exact ⟨0, rfl, h⟩
    split at h
    next e => subst e; exact ⟨1, rfl, h⟩
    cases h
  string f s p n info bytes fixups h strings at_ := by
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := segment f s h <;> cases e
    · cases strings
    simp only [assigned, selected, id] at at_
    split at at_
    next e => obtain ⟨-, -, rfl⟩ := e; cases at_; exact ⟨1, 65539, rfl, rfl, by decide, rfl⟩
    split at at_
    next e => obtain ⟨-, -, rfl⟩ := e; cases at_; exact ⟨1, 65539, rfl, rfl, by decide, rfl⟩
    cases at_
  stack top h := by cases h; exact ⟨Nat.le_refl _, .inl (Nat.le_refl _)⟩
  table _ _ _ _ := rfl
  low _ := ⟨fun _ => by decide, fun t n h => by
    simp only [assigned] at h
    split at h <;> cases h; decide⟩

theorem stands : assigned.Fits selected link image where
  number t := (number t).symm
  live := rfl
  table := rfl
  tableBase := rfl
  threadBase := rfl
  threadSize := rfl
  threadAlign := rfl
  stackTop := rfl
  means := nofun
  there _ _ _ _ _ _ h := by cases h
  fixed := nofun
  null := nofun

theorem no_name (n : String) : image.at (.made n) = none := by rw [at_]; simp

/-- **All that the stage asks holds for this layout.** -/
theorem stage : Numbers link kept image := by
  refine numbers given stands fits ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · intro n h; rw [no_name] at h; cases h

/-- A module with two pages of memory. -/
def pages : WasmLink.Module := { memories := #[⟨2, none, false, false, none⟩] }

/-- **Its memory has room for all data.** -/
theorem room : Roomy link image pages :=
  roomy given stands fits (by decide +kernel) (by decide +kernel) fun moves => absurd moves (by decide +kernel)

/-! ## Only what stays -/

/-- What a walk has marked: the function and both segments. -/
def walked : Walked where
  symbol _ := False
  code r := r = (0, 0)
  data r := r = (0, 0) ∨ r = (0, 1)
  global _ := False
  tag _ := False

noncomputable def stays : Kept := (walked.marks selected link [0]).kept link fun _ => False

theorem quiet (u : Thing) : ¬ (walked.marks selected link [0]).Asks link u := by
  intro ask
  cases ask with
  | @field t f fixups _ _ _ _ _ fields mem _ _ =>
    have none_ : fixups = [] := by
      cases t with
      | func f' i =>
        obtain ⟨o, file_, h⟩ := Option.bind_eq_some_iff.mp fields
        obtain ⟨_, rfl⟩ := no_file file_
        have code : file.code = #[] := rfl
        simp [defined?, file_, code] at h
      | data f' s p =>
        obtain ⟨y, seg, h⟩ := Option.bind_eq_some_iff.mp fields
        cases h
        obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := segment _ _ seg <;> rfl
      | _ => cases fields
    rw [none_] at mem; cases mem
  | @exported n _ _ _ _ required named =>
    -- Memory is the only name that the module must have.
    rw [show link.required = ["memory"] by decide +kernel] at required
    cases List.mem_singleton.mp required
    have none_ : ∀ kind, link.makes kind "memory" = false := by intro kind; cases kind <;> decide +kernel
    have files_ : link.files = #[file] := rfl
    have exports : file.module.exports = #[] := rfl
    have chosen : link.chosen = {} := rfl
    simp [Link.exported, files_, exports, chosen, none_] at named

/-- **The second string isn't asked for, so it has no number. All that stays has one.** -/
theorem asked (t : Thing) : stays.things t ↔ ((assigned.only selected link stays).number selected link t).isSome = true := by
  have asks : ∀ {u}, ¬ (walked.marks selected link [0]).Asks link u := quiet _
  have wants : ∀ {u}, ¬ (walked.marks selected link [0]).Wants link u := by rintro u (h | h | h) <;> exact asks h
  have func : ∀ r, (assigned.item .func r).isSome = true ↔ r = (0, 0) := by intro r; simp [assigned]
  refine Assigned.Covers.kept (made := fun _ => False) (globals := []) (tags := []) (globalBase := 0) (tagBase := 0)
    { data := fun f s _ => ?_, there := fun f s h => ?_, string := fun f s p info bytes fixups seg strings h => ?_, made := fun n h => ?_,
      outside := fun m n t h => (wants h.2).elim, slot := fun t h => (asks h.2).elim, command := fun t h => (asks h.2).elim }
    { func, global := ⟨nofun, fun _ _ => rfl⟩, globals := fun r => ⟨nofun, nofun⟩, tag := ⟨nofun, fun _ _ => rfl⟩, tags := fun r => ⟨nofun, nofun⟩
      table := fun r => ⟨nofun, fun ⟨_, h, _⟩ => h.elim⟩, tables := nofun, live := rfl } (fun _ _ _ _ h => h) t
  · simp only [assigned, selected, walked, id]
    split <;> simp_all
  · rcases h with h | h <;> cases h <;> rfl
  · obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := segment f s seg <;> cases e
    · cases strings
    · obtain rfl := h.2.resolve_right wants; rfl
  · rcases h.2 with h | h
    · exact h.elim
    · exact (wants h).elim

/-- Leaving out numbers keeps what the others owe. -/
theorem rest : Placed (assigned.only selected link kept) selected link kept memory := given.toPlaced.only

#print axioms stage
#print axioms rest
#print axioms room
#print axioms asked
end WasmNumbers.Example
