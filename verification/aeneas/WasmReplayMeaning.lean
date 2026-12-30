import WasmReplay
import WasmLinkMeaningResolve

/-! The order that Bald's replay finds is the order in which the Lean linker reads files. `WasmReplay` says what the replay does.
Here each of its steps is matched with steps of `Loading.walk`.

The replay knows only which names are in COMDAT groups, not which groups there are. That is enough as long as files agree about the
groups that they share, as `Agree` asks. Compilers give each group a fixed content. If hand-written files disagree, Bald's replay is
told which groups there are, and nothing here says that its order is right then: `Native` leaves such links out. -/
open CoreLink WasmLink WasmLink.Meaning
open bald_wasm_load_order (load_order.Member load_order.Parse)
namespace WasmReplay
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- Whether other files see a symbol. -/
def isGlobal (s : Symbol) : Bool := !(decide (Symbol.isLocal s = true ∨ s.kind = .section_))

def isDefinition (s : Symbol) : Bool := s.definition != .undefined

/-- The symbols of a file that the replay is told about. -/
def seenOf (o : ObjectFile) : List Symbol := o.symbols.toList.filter isGlobal

/-- The COMDAT groups that hold a symbol's definition. -/
def groupsOf (o : ObjectFile) (s : Symbol) : List String :=
  match Definition.part? s.kind s.definition with
  | some p => (o.comdats.filter (·.parts.contains p)).map (·.name)
  | none => []

/-- The replay's row for a symbol. -/
structure Shows (spell : Nat → String) (o : ObjectFile) (x : Sym) (s : Symbol) : Prop where
  spells : spell x.id = s.name
  definition : x.definition = isDefinition s
  weak : x.weak = Symbol.weak s
  grouped : x.grouped = true ↔ ∃ g, g ∈ groupsOf o s

/-- Two files agree about the COMDAT groups that they share: a group has the same names in both, as strong, and a name that both
hold in groups is in a common one. -/
structure Agree (a b : ObjectFile) : Prop where
  held : ∀ s ∈ seenOf a, ∀ g ∈ groupsOf a s, (∃ c ∈ b.comdats, c.name = g) →
    ∃ t ∈ seenOf b, t.name = s.name ∧ g ∈ groupsOf b t ∧ Symbol.weak t = Symbol.weak s
  common : ∀ s ∈ seenOf a, ∀ t ∈ seenOf b, s.name = t.name → (∃ g, g ∈ groupsOf a s) → (∃ g, g ∈ groupsOf b t) →
    ∃ g, g ∈ groupsOf a s ∧ g ∈ groupsOf b t

/-- What the replay is given is about these files. -/
structure Setting where
  w : World
  /-- Names have the numbers below `names`. -/
  names : Nat
  spell : Nat → String
  /-- The file of each object and of each archive member. -/
  file : Nat → ObjectFile
  member : Nat → ObjectFile
  /-- A member's number in the Lean linker, which also counts members that define nothing. Bald drops some of those. -/
  place : Nat → Nat

structure Setting.Good (g : Setting) : Prop where
  distinct : ∀ a b, a < g.names → b < g.names → g.spell a = g.spell b → a = b
  rows : ∀ f, f < g.w.objects → List.Forall₂ (Shows g.spell (g.file f)) (g.w.rows f) (seenOf (g.file f))
  ids : ∀ f, f < g.w.objects → ∀ x ∈ g.w.rows f, x.id < g.names
  /-- No file defines a name twice. -/
  once : ∀ f, f < g.w.objects → ((seenOf (g.file f)).filter isDefinition).Pairwise (·.name ≠ ·.name)
  agree : ∀ e f, e < g.w.objects → f < g.w.objects → e ≠ f → Agree (g.file e) (g.file f)
  eager : g.w.eager ≤ g.w.objects
  /-- Members become objects after those that the command names. -/
  member : ∀ m f, g.w.member m = some f → g.file f = g.member m ∧ g.w.eager ≤ f ∧ f < g.w.objects
  apart : ∀ m m', g.place m = g.place m' → m = m'
  single : ∀ m m' f, g.w.member m = some f → g.w.member m' = some f → m = m'
  /-- The names that a member defines. -/
  definitions : ∀ m, m < g.w.positions.length → (g.w.definitions m).map g.spell = ((seenOf (g.member m)).filter isDefinition).map (·.name)
  defined : ∀ m, ∀ id ∈ g.w.definitions m, id < g.names ∧ m < g.w.positions.length
  /-- The first member that defines a name. -/
  provider : ∀ id m, g.w.provider id = some m ↔ id ∈ g.w.definitions m ∧ ∀ m' < m, id ∉ g.w.definitions m'

/-! ## The Lean linker's walk -/

/-- The walk goes on from here to the result `r`. -/
def Runs (s : Loading) (pool : Pool Task) (work : List Task) (r : Loading × Pool Task) : Prop := Loading.walk.run s pool work = .ok r

theorem Runs.step {s pool e work r} (h : Runs s pool (e::work) r) :
    ∃ t asked, Loading.step s e = .ok (t,asked) ∧ Runs t (pool.take asked).1 ((pool.take asked).2 ++ work) r := by
  unfold Runs Walk.run at h
  rw [Walk.go] at h
  simp only [Loading.walk] at h
  split at h
  · cases h
  · rename_i t asked eq
    exact ⟨t,asked,eq,h⟩

theorem Runs.done {s pool r} (h : Runs s pool [] r) : r = (s,pool) := by
  unfold Runs Walk.run at h
  rw [Walk.go] at h
  cases h; rfl

/-- The rest of reading a file, from a symbol on. -/
def reads (o : ObjectFile) (i : Nat) : List Task := (List.range' i (o.symbols.size-i)).map .symbol ++ [.finish]

theorem read_eq (o : ObjectFile) (direct : Bool) : Meaning.read o direct = .start o direct :: reads o 0 := by
  simp [Meaning.read,reads,List.range_eq_range']

theorem reads_symbol {o : ObjectFile} {i : Nat} (h : i < o.symbols.size) : reads o i = .symbol i :: reads o (i+1) := by
  have : o.symbols.size - i = (o.symbols.size - (i+1)) + 1 := by omega
  simp [reads,this,List.range'_succ]

theorem reads_end {o : ObjectFile} {i : Nat} (h : o.symbols.size ≤ i) : reads o i = [.finish] := by
  simp [reads,show o.symbols.size - i = 0 by omega]

/-- The file that is being read, and its symbols. -/
theorem symbol_at {s : Loading} {j : Nat} {outer : List Nat} {o : ObjectFile} {i : Nat} (top : s.reading = j::outer) (file : s.files[j]? = some o)
    (within : i < o.symbols.size) (hidden : isGlobal o.symbols[i] = false) : s.symbol i = .ok (s,[]) := by
  unfold Loading.symbol
  have : Symbol.isLocal o.symbols[i] = true ∨ o.symbols[i].kind = .section_ := by
    simpa only [isGlobal,Bool.not_eq_false',decide_eq_true_iff] using hidden
  simp only [top,Link.symbol?,file,Option.bind_some,Array.getElem?_eq_getElem within,this,ite_true]
  rfl

/-- Symbols that only their file sees do nothing. Then comes one that others see, or the end of the file. -/
theorem skip {s : Loading} {pool : Pool Task} {j : Nat} {outer : List Nat} {o : ObjectFile} {rest r} (top : s.reading = j::outer)
    (file : s.files[j]? = some o) : ∀ (k i : Nat), o.symbols.size - i = k → Runs s pool (reads o i ++ rest) r →
      ((o.symbols.toList.drop i).filter isGlobal = [] ∧ Runs s pool (.finish::rest) r) ∨
      ∃ i' x, i ≤ i' ∧ o.symbols[i']? = some x ∧ isGlobal x = true ∧
        (o.symbols.toList.drop i).filter isGlobal = x :: (o.symbols.toList.drop (i'+1)).filter isGlobal ∧
        Runs s pool (.symbol i' :: reads o (i'+1) ++ rest) r := by
  intro k
  induction k with
  | zero =>
    intro i size run
    have : o.symbols.size ≤ i := by omega
    rw [reads_end this] at run
    exact .inl ⟨by rw [List.drop_eq_nil_of_le (by simpa using this)]; rfl,run⟩
  | succ k ih =>
    intro i size run
    have within : i < o.symbols.size := by omega
    have here : o.symbols.toList.drop i = o.symbols[i] :: o.symbols.toList.drop (i+1) := by
      rw [← Array.getElem_toList within]
      exact (List.getElem_cons_drop (by simpa using within)).symm
    rw [reads_symbol within] at run
    by_cases seen : isGlobal o.symbols[i] = true
    · exact .inr ⟨i,o.symbols[i],le_refl _,Array.getElem?_eq_getElem within,seen,by rw [here,List.filter_cons_of_pos seen],run⟩
    · obtain ⟨t,asked,one,run⟩ := Runs.step run
      have one : s.symbol i = .ok (t,asked) := one
      rw [symbol_at top file within (by simpa using seen)] at one
      cases one
      rw [here,List.filter_cons_of_neg seen]
      rcases ih (i+1) (by omega) run with h | ⟨i',x,le,h⟩
      · exact .inl h
      · exact .inr ⟨i',x,by omega,h⟩

/-! ## What the two have in common at each point -/

/-- What the Lean linker knows of a name. -/
def Setting.known (g : Setting) (s : Loading) (id : Nat) : Known := s.names.getD (g.spell id) {}

/-- A name without a number, which no file mentions. The replay isn't told about it. -/
def Setting.Strange (g : Setting) (z : String) : Prop := ∀ id, id < g.names → g.spell id ≠ z

/-- A name of a library or an option, with its number if it has one. -/
def Setting.Named (g : Setting) : Option Nat → String → Prop
  | some id,z => id < g.names ∧ g.spell id = z
  | none,z => g.Strange z

/-- The two say the same about a name. `late` is for the time after the inputs, when nothing depends on whether a name that nothing
defines is needed. -/
def Matches (late : Bool) (k : Known) : Seen → Prop
  | .absent => k.row = none ∧ k.supplied = none ∧ (late = false → k.needed = false)
  | .undefined => k.row = none ∧ k.supplied = none ∧ k.needed = true
  | .provided => k.row = none ∧ k.supplied.isSome = true
  | .defined .. => k.row.isSome = true

def View.offered (v : View) (m : Nat) : Prop := v.members[m]? = some .Lazy ∨ v.members[m]? = some .Extracted

/-- A file that is being read still has a grouped definition of a name to come. -/
def World.left (w : World) (e : Nat × Nat) (id : Nat) : Prop := ∃ y ∈ (w.rows e.1).drop e.2, y.grouped = true ∧ y.id = id

/-- As `left`, for a copy of this definition. -/
def World.leaves (w : World) (e : Nat × Nat) (x : Sym) : Prop := ∃ y ∈ (w.rows e.1).drop e.2, y.grouped = true ∧ y.id = x.id ∧ y.weak = x.weak

/-- The parse of one file began before that of another. -/
def View.Before (v : View) (e f : Nat) : Prop := ∃ a b : Nat, v.parsed[a]? = some e ∧ v.parsed[b]? = some f ∧ a < b

/-- A definition counts for the replay, because the name has one now. -/
def View.settled (v : View) (x : Sym) : Prop :=
  (∃ f k, v.state[x.id]? = some (.defined f k)) ∨ x.weak = true ∧ v.state[x.id]? = some .provided

/-- Some file that has begun defines a name strongly, even if it has to drop its copy. -/
def Setting.Strong (g : Setting) (parsed : List Nat) (id : Nat) : Prop :=
  ∃ c ∈ parsed, ∃ x ∈ g.w.rows c, x.id = id ∧ x.definition = true ∧ x.weak = false

/-- A file ended before another did. -/
def Ended (listed : List Nat) (f e : Nat) : Prop := ∃ before after, listed = before ++ f :: after ∧ e ∉ before

/-- The definition of `id` in row `k` of file `e`, the `b`th that began, has been read, and no COMDAT group takes it away. -/
structure Setting.Read (g : Setting) (parsed : List Nat) (stack : List (Nat × Nat)) (groups : Std.HashMap String Nat) (id b e k : Nat) : Prop where
  file : parsed[b]? = some e
  row : ∃ x, (g.w.rows e)[k]? = some x ∧ x.id = id ∧ x.definition = true
  passed : ∀ k', (e,k') ∈ stack → k < k'
  kept : ∀ sy, (seenOf (g.file e))[k]? = some sy → ∀ z ∈ groupsOf (g.file e) sy, groups[z]? = some b

/-- What the replay's note about a name says about the files. -/
structure Setting.Holds (g : Setting) (parsed listed : List Nat) (stack first : List (Nat × Nat)) (groups : Std.HashMap String Nat) (row : Option Row)
    (id : Nat) (x : Seen) : Prop where
  /-- As long as a name has weak definitions only, both linkers use the same one. -/
  weakly : ∀ f, x = .defined f true → ∃ a i sy, row = some (a,i) ∧ parsed[a]? = some f ∧ (g.file f).symbols[i]? = some sy ∧ Symbol.weak sy = true
  strongly : ∀ f, x = .defined f false → g.Strong parsed id
  /-- `first` has the file whose weak definition is in use. -/
  noted : ∀ f, (id,f) ∈ first → x = .defined f true ∨ g.Strong parsed id
  /-- And it has it, unless that file ended before all others that define the name. -/
  earlier : ∀ f, x = .defined f true → ∀ b e k, e ≠ f → g.Read parsed stack groups id b e k → (id,f) ∈ first ∨ Ended listed f e

/-- `turn` members have offered their names, and the last of them has still to offer `left`. -/
structure Sim (g : Setting) (late : Bool) (turn : Nat) (left : List Nat) (v : View) (s : Loading) (pool : Pool Task) : Prop where
  size : v.state.length = g.names
  names : ∀ id x, v.state[id]? = some x → Matches late (g.known s id) x
  strange : ∀ z, g.Strange z → (s.names.getD z {}).member = none
  files : s.files.toList = v.parsed.map g.file
  listed : s.listed.toList.map (v.parsed[·]?) = v.listed.map some
  reading : s.reading.map (v.parsed[·]?) = v.stack.reverse.map fun e => some e.1
  groups : ∀ z, s.groups[z]? = v.parsed.findIdx? fun f => (g.file f).comdats.any (·.name == z)
  members : v.members.length = g.w.positions.length
  pool : ∀ m, m < g.w.positions.length → pool.work? (g.place m) = if v.members[m]? = some .Extracted then none else some (Meaning.read (g.member m) false)
  progress : v.progress.length = g.w.objects
  fresh : ∀ f, f < g.w.objects → (v.progress[f]? = some .Unplaced ↔ f ∉ v.parsed)
  within : ∀ f ∈ v.parsed, f < g.w.objects
  once : v.parsed.Nodup
  stack : (v.stack.map (·.1)).Sublist v.parsed
  loaded : ∀ f ∈ v.parsed, g.w.eager ≤ f → ∃ m, g.w.member m = some f ∧ v.members[m]? = some .Extracted
  turns : ∀ m, m < g.w.positions.length → (v.offered m ↔ m < turn)
  /-- The Lean linker loads a name from the first member that offered it. -/
  supplier : ∀ id n, id < g.names → (g.known s id).member = some n → ∃ m, n = g.place m ∧ g.w.provider id = some m ∧ v.offered m
  offers : ∀ id m, g.w.provider id = some m → v.offered m → (m+1 = turn → id ∉ left) → (g.known s id).found = false → (g.known s id).member = some (g.place m)
  /-- A reference loads its member at once, or when it has its turn. -/
  pending : ∀ id m, v.state[id]? = some .undefined → g.w.provider id = some m → ¬v.offered m → v.members[m]? = some .Pending
  loads : ∀ id m, v.state[id]? = some .undefined → (g.known s id).member = some (g.place m) → v.members[m]? = some .Extracted
  /-- A member that the Lean linker wouldn't ask again for a name has been loaded. -/
  stopped : ∀ m, s.stopped = some (g.place m) → v.members[m]? = some .Extracted
  lates : ∀ id m, id < g.names → (g.known s id).late = true → (g.known s id).member = some (g.place m) → v.members[m]? = some .Extracted
  /-- A definition that has been read counts, or gave way to a copy that is still to come in a file begun before. -/
  settled : ∀ f ∈ v.parsed, ∀ i x, (g.w.rows f)[i]? = some x → x.definition = true → (∀ k, (f,k) ∈ v.stack → i < k) →
    v.settled x ∨ ∃ e ∈ v.stack, g.w.leaves e x ∧ v.Before e.1 f
  claimed : ∀ id c, v.claimed id = some c → ∃ a : Nat, v.parsed[a]? = some c ∧ (∃ y ∈ g.w.rows c, y.grouped = true ∧ y.id = id) ∧
    ∀ e ∈ v.stack, g.w.left e id → ∃ b : Nat, v.parsed[b]? = some e.1 ∧ a ≤ b
  few : v.claims ≤ v.stack.length
  covers : ∀ i e, v.stack[i]? = some e → i < v.claims → ∀ id, g.w.left e id → (v.claimed id).isSome = true
  holds : ∀ id x, v.state[id]? = some x → g.Holds v.parsed v.listed v.stack v.first s.groups (g.known s id).row id x
  /-- A definition that has been read counts, unless a COMDAT group takes it away. -/
  counted : ∀ id b e k, g.Read v.parsed v.stack s.groups id b e k → ∀ x, (g.w.rows e)[k]? = some x → v.settled x
  ended : ∀ f ∈ v.parsed, v.progress[f]? = some .Open ∨ f ∈ v.listed
  reads : ∀ e ∈ v.stack, e.1 ∉ v.listed
  /-- Each file that was begun either ended or is still being read. -/
  sorted : (v.listed ++ v.stack.map (·.1)).Perm v.parsed
  notes : ∀ p ∈ v.first, p.2 ∈ v.parsed

/-- The work that is left of the files that are being read, innermost first. -/
inductive Work (g : Setting) (rest : List Task) : List (Nat × Nat) → List Task → Prop
  | none : Work g rest [] rest
  | file {f k i : Nat} {outer : List (Nat × Nat)} {work : List Task}
      (rows : List.Forall₂ (Shows g.spell (g.file f)) ((g.w.rows f).drop k) (((g.file f).symbols.toList.drop i).filter isGlobal))
      (more : Work g rest outer work) : Work g rest ((f,k)::outer) (reads (g.file f) i ++ work)

/-- What holds between any two steps, after `begun` objects of the command have begun. -/
structure Calm (g : Setting) (turn : Nat) (left : List Nat) (begun : Nat) (v : View) : Prop where
  /-- Nothing is read while a member offers its names, unless it was loaded itself. -/
  quiet : ∀ m, m+1 = turn → left ≠ [] → v.members[m]? ≠ some .Lazy
  arrived : ∀ m, v.members[m]? = some .Extracted → ∃ f, g.w.member m = some f ∧ f ∈ v.parsed
  early : ∀ f ∈ v.parsed, f < g.w.eager → f < begun

/-- The two are at the same point, and `r` is where the Lean linker ends. -/
def At (g : Setting) (late : Bool) (turn : Nat) (left : List Nat) (begun : Nat) (rest : List Task) (r : Loading × Pool Task) (v : View) : Prop :=
  ∃ s pool work, Sim g late turn left v s pool ∧ Work g rest v.stack.reverse work ∧ Runs s pool work r ∧ Calm g turn left begun v

theorem Matches.found {late k x} (h : Matches late k x) : k.found = x.done := by
  cases x <;> simp only [Matches] at h <;> simp [Known.found,Seen.done,h]

/-- The two learn the same about one name. -/
theorem Sim.learn {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {id : Nat} {x : Seen} {k : Known}
    {wanted : Std.HashMap String Row} (lt : id < g.names) (same : Matches late k x) (member : k.member = (g.known s id).member)
    (keeps : (g.known s id).found = true → k.found = true)
    (pending : x = .undefined → ∀ m, g.w.provider id = some m → ¬v.offered m → v.members[m]? = some .Pending)
    (loads : x = .undefined → ∀ m, k.member = some (g.place m) → v.members[m]? = some .Extracted)
    (settled : ∀ y : Sym, y.id = id → v.settled y → View.settled ({v with state := v.state.set id x} : View) y)
    (holds : g.Holds v.parsed v.listed v.stack v.first s.groups k.row id x) (latest : k.late = (g.known s id).late := by rfl) :
    Sim g late turn left ({v with state := v.state.set id x} : View) {s with names := s.names.insert (g.spell id) k, wanted := wanted} pool := by
  have other : ∀ i, i < g.names → i ≠ id → g.known {s with names := s.names.insert (g.spell id) k, wanted := wanted} i = g.known s i := by
    intro i li ne
    simp only [Setting.known,Std.HashMap.getD_insert]
    rw [ite_eq_right]
    simp only [beq_iff_eq]
    exact fun e => ne (good.distinct _ _ li lt e.symm)
  have here : g.known {s with names := s.names.insert (g.spell id) k, wanted := wanted} id = k := by simp [Setting.known]
  have length := h.size
  have at_ : ∀ i, (v.state.set id x)[i]? = if i = id then some x else v.state[i]? := by
    intro i
    rw [List.getElem?_set]
    by_cases e : id = i
    · subst e; simp [length,lt]
    · simp [e,Ne.symm e]
  have below : ∀ i y, (v.state.set id x)[i]? = some y → i < g.names := by
    intro i y e
    have := (List.getElem?_eq_some_iff.mp e).1
    simpa [length] using this
  have still : ∀ y, v.settled y → View.settled ({v with state := v.state.set id x} : View) y := by
    intro y a
    by_cases eq : y.id = id
    · exact settled y eq a
    · unfold View.settled at a ⊢
      simp only [at_ y.id,ite_eq_right eq]
      exact a
  constructor
  case size => simpa using length
  case names =>
    intro i y e
    have li := below i y e
    rw [at_ i] at e
    split at e
    · rename_i eq; subst eq; cases e; rw [here]; exact same
    · rename_i ne; rw [other i li ne]; exact h.names i y e
  case strange =>
    intro z e
    simp only [Std.HashMap.getD_insert]
    rw [ite_eq_right (by simpa using e id lt)]
    exact h.strange z e
  case supplier =>
    intro i m li e
    by_cases eq : i = id
    · subst eq; rw [here,member] at e; exact h.supplier i m li e
    · rw [other i li eq] at e; exact h.supplier i m li e
  case offers =>
    intro i m e o l f
    have li := (good.defined m i ((good.provider i m).mp e).1).1
    by_cases eq : i = id
    · subst eq
      rw [here] at f ⊢
      rw [member]
      exact h.offers i m e o l (by by_contra c; have := keeps (by simpa using c); rw [f] at this; cases this)
    · rw [other i li eq] at f ⊢; exact h.offers i m e o l f
  case pending =>
    intro i m e p o
    simp only [at_ i] at e
    split at e
    · rename_i eq; subst eq; cases e; exact pending rfl m p o
    · exact h.pending i m e p o
  case loads =>
    intro i m e p
    have li := below i _ e
    simp only [at_ i] at e
    split at e
    · rename_i eq; subst eq; cases e; rw [here] at p; exact loads rfl m p
    · rename_i ne; rw [other i li ne] at p; exact h.loads i m e p
  case lates =>
    intro i m li e p
    by_cases eq : i = id
    · subst eq; rw [here] at e p; exact h.lates i m li (latest ▸ e) (member ▸ p)
    · rw [other i li eq] at e p; exact h.lates i m li e p
  case settled =>
    intro f m i y e d o
    rcases h.settled f m i y e d o with a | a
    · exact .inl (still y a)
    · exact .inr a
  case holds =>
    intro i y e
    have li := below i y e
    rw [at_ i] at e
    split at e
    · rename_i eq; subst eq; cases e; rw [here]; exact holds
    · rename_i ne; rw [other i li ne]; exact h.holds i y e
  case counted => intro i b e n read y at_; exact still y (h.counted i b e n read y at_)
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool | exact h.progress |
    exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem taken {p : Pool Task} {m : Nat} {t : List Task} (h : p.work? m = some t) : p.take [m] = (p.setIfInBounds m none,t) := by
  simp [Pool.take,h]

theorem kept_ {p : Pool Task} {m : Nat} (h : p.work? m = none) : p.take [m] = (p,[]) := by simp [Pool.take,h]

/-- A member leaves the pool. -/
theorem Sim.load {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {m : Nat} (lazy : v.members[m]? = some .Lazy) :
    Sim g late turn left ({v with members := v.members.set m .Extracted} : View) s (pool.setIfInBounds (g.place m) none) := by
  have lt := (List.getElem?_eq_some_iff.mp lazy).1
  have at_ : ∀ i, (v.members.set m .Extracted)[i]? = if i = m then some .Extracted else v.members[i]? := by
    intro i
    rw [List.getElem?_set]
    by_cases e : m = i
    · subst e; simp [lt]
    · simp [e,Ne.symm e]
  have offered : ∀ i, View.offered ({v with members := v.members.set m .Extracted} : View) i ↔ v.offered i := by
    intro i
    simp only [View.offered,at_ i]
    by_cases e : i = m
    · subst e; simp [lazy]
    · simp [e]
  constructor
  case members => simpa using h.members
  case pool =>
    intro i li
    rw [Pool.work?_taken]
    simp only [at_ i]
    by_cases e : i = m
    · subst e; simp
    · simp only [e,ite_false]; rw [ite_eq_right fun c => e (good.apart _ _ c)]; exact h.pool i li
  case loaded =>
    intro f mem le
    obtain ⟨i,a,b⟩ := h.loaded f mem le
    refine ⟨i,a,?_⟩
    simp only [at_ i]
    split
    · rfl
    · exact b
  case turns => intro i li; rw [offered i]; exact h.turns i li
  case supplier => intro i n li e; obtain ⟨m',a,b,c⟩ := h.supplier i n li e; exact ⟨m',a,b,(offered m').mpr c⟩
  case offers => intro i m' e o; exact h.offers i m' e ((offered m').mp o)
  case pending =>
    intro i m' e p o
    have o := fun c => o ((offered m').mpr c)
    have := h.pending i m' e p o
    simp only [at_ m']
    split
    · rename_i eq; subst eq; rw [lazy] at this; cases this
    · exact this
  case loads =>
    intro i m' e p
    simp only [at_ m']
    split
    · rfl
    · exact h.loads i m' e p
  case stopped =>
    intro m' e
    simp only [at_ m']
    split
    · rfl
    · exact h.stopped m' e
  case lates =>
    intro i m' li e p
    simp only [at_ m']
    split
    · rfl
    · exact h.lates i m' li e p
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.progress |
    exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem findIdx?_snoc {α : Type _} {p : α → Bool} {l : List α} {x : α} :
    (l ++ [x]).findIdx? p = (l.findIdx? p).or (if p x then some l.length else none) := by
  rw [List.findIdx?_append]
  cases e : p x <;> simp [List.findIdx?_cons,e]

theorem group_insert {cs : List Comdat} {m : Std.HashMap String Nat} {f : Nat} {z : String} :
    (cs.foldl (fun g c => g.insertIfNew c.name f) m)[z]? = (m[z]?).or (if cs.any (·.name == z) then some f else none) := by
  induction cs generalizing m with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih,Std.HashMap.getElem?_insertIfNew]
    by_cases e : c.name = z
    · subst e
      by_cases i : c.name ∈ m
      · simp [i]
      · simp [i]
    · have : (c.name == z) = false := by simpa using e
      simp [this]

theorem Setting.Read.begun {g : Setting} {parsed : List Nat} {stack : List (Nat × Nat)} {groups : Std.HashMap String Nat} {cs : List Comdat} {f n : Nat}
    {id b e k : Nat} (h : g.Read (parsed ++ [f]) (stack ++ [(f,0)]) (cs.foldl (fun g c => g.insertIfNew c.name n) groups) id b e k)
    (size : n = parsed.length) : g.Read parsed stack groups id b e k := by
  obtain ⟨file,row,passed,kept⟩ := h
  have within : b < parsed.length := by
    by_contra c
    rw [List.getElem?_append_right (by omega)] at file
    obtain ⟨_,rfl⟩ : b - parsed.length = 0 ∧ f = e := by
      cases i : b - parsed.length <;> rw [i] at file <;> simp at file
      exact ⟨rfl,file⟩
    exact absurd (passed 0 (by simp)) (by omega)
  refine ⟨by rwa [List.getElem?_append_left within] at file,row,fun k' m => passed k' (List.mem_append_left _ m),fun sy at_ z m => ?_⟩
  have := kept sy at_ z m
  rw [group_insert] at this
  cases old : groups[z]? with
  | some a => rw [old] at this; simpa using this
  | none =>
    rw [old,Option.none_or] at this
    split at this
    · simp only [Option.some.injEq] at this; omega
    · cases this

theorem Setting.Strong.more {g : Setting} {parsed : List Nat} {f id : Nat} (h : g.Strong parsed id) : g.Strong (parsed ++ [f]) id := by
  obtain ⟨c,m,x⟩ := h; exact ⟨c,List.mem_append_left _ m,x⟩

theorem Ended.more {listed : List Nat} {f e e' : Nat} (h : Ended listed f e) : Ended (listed ++ [e']) f e := by
  obtain ⟨before,after,rfl,no⟩ := h; exact ⟨before,after ++ [e'],by simp,no⟩

theorem Setting.Holds.begun {g : Setting} {parsed listed : List Nat} {stack first : List (Nat × Nat)} {groups : Std.HashMap String Nat} {row}
    {cs : List Comdat} {f n id : Nat} {x : Seen} (h : g.Holds parsed listed stack first groups row id x) (size : n = parsed.length) (_new : f ∉ parsed) :
    g.Holds (parsed ++ [f]) listed (stack ++ [(f,0)]) first (cs.foldl (fun g c => g.insertIfNew c.name n) groups) row id x where
  weakly f' e := by
    obtain ⟨a,i,sy,r,p,q⟩ := h.weakly f' e
    exact ⟨a,i,sy,r,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp p).1]; exact p,q⟩
  strongly f' e := (h.strongly f' e).more
  noted f' m := (h.noted f' m).imp (fun x => x) Setting.Strong.more
  earlier f' e b e' k ne read := h.earlier f' e b e' k ne (read.begun size)

theorem Setting.Holds.finish {g : Setting} {parsed listed : List Nat} {stack stack' first : List (Nat × Nat)} {groups : Std.HashMap String Nat} {row}
    {f id : Nat} {x : Seen} (h : g.Holds parsed listed stack first groups row id x)
    (still : ∀ {id b e n}, g.Read parsed stack' groups id b e n → g.Read parsed stack groups id b e n) :
    g.Holds parsed (listed ++ [f]) stack' first groups row id x where
  weakly := h.weakly
  strongly := h.strongly
  noted := h.noted
  earlier f' e b e' k ne read := (h.earlier f' e b e' k ne (still read)).imp (fun x => x) Ended.more

/-- A name that nothing defines yet has no notes to keep. -/
theorem Setting.Holds.other {g : Setting} {parsed listed : List Nat} {stack first : List (Nat × Nat)} {groups : Std.HashMap String Nat} {row row'}
    {id : Nat} {x x' : Seen} (h : g.Holds parsed listed stack first groups row id x) (undone : x.done = false) (undone' : ∀ f w, x' ≠ .defined f w) :
    g.Holds parsed listed stack first groups row' id x' where
  weakly f e := absurd e (undone' f true)
  strongly f e := absurd e (undone' f false)
  noted f m := (h.noted f m).elim (fun e => by rw [e] at undone; cases undone) .inr
  earlier f e := absurd e (undone' f true)

/-- Files that have ended have begun. -/
theorem Sim.finished {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {f : Nat} (m : f ∈ v.listed) : f ∈ v.parsed := by
  have : some f ∈ s.listed.toList.map (v.parsed[·]?) := h.listed ▸ List.mem_map_of_mem m
  obtain ⟨j,_,e⟩ := List.mem_map.mp this
  exact List.mem_of_getElem? e

/-- A file begins. -/
theorem Sim.start {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {f : Nat} {direct : Bool} (lt : f < g.w.objects)
    (new : f ∉ v.parsed) (loaded : g.w.eager ≤ f → ∃ m, g.w.member m = some f ∧ v.members[m]? = some .Extracted) :
    Sim g late turn left (v.begun f) (s.start (g.file f) direct) pool := by
  have unplaced := (h.fresh f lt).mpr new
  have begun_ : v.begun f = {v with progress := v.progress.set f .Open, parsed := v.parsed ++ [f], stack := v.stack ++ [(f,0)]} := by
    rw [View.begun,ite_eq_left unplaced]
  have size : s.files.size = v.parsed.length := by simpa using congrArg List.length h.files
  have old : ∀ {a : Nat} {e : Nat}, v.parsed[a]? = some e → (v.parsed ++ [f])[a]? = some e := by
    intro a e at_
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
  have before : ∀ {e c}, v.Before e c → View.Before (v.begun f) e c := by
    rintro e c ⟨a,b,ha,hb,ab⟩
    rw [begun_]
    exact ⟨a,b,old ha,old hb,ab⟩
  rw [begun_] at before ⊢
  constructor
  case files => simp [Loading.start,h.files]
  case listed =>
    have := h.listed
    simp only [Loading.start]
    rw [← this]
    refine List.map_congr_left fun j m => ?_
    have : v.parsed[j]? ∈ v.listed.map some := this ▸ List.mem_map_of_mem m
    obtain ⟨e,_,he⟩ := List.mem_map.mp this
    rw [← he]; exact old he.symm
  case reading =>
    have := h.reading
    simp only [Loading.start,List.map_cons,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,size]
    rw [← this]
    congr 1
    · simp
    · refine List.map_congr_left fun j m => ?_
      have : v.parsed[j]? ∈ v.stack.reverse.map fun e => some e.1 := this ▸ List.mem_map_of_mem m
      obtain ⟨e,_,he⟩ := List.mem_map.mp this
      rw [← he]; exact old he.symm
  case groups =>
    intro z
    simp only [Loading.start]
    rw [group_insert,h.groups z,findIdx?_snoc,size]
  case progress => simpa using h.progress
  case fresh =>
    intro e le
    have := h.progress
    simp only [List.getElem?_set,List.mem_append,List.mem_singleton,not_or]
    by_cases c : f = e
    · subst c; simp [this,lt]
    · simp only [c,ite_false,Ne.symm c,not_false_eq_true,and_true]; exact h.fresh e le
  case within =>
    intro e m
    rcases List.mem_append.mp m with m | m
    · exact h.within e m
    · rw [List.mem_singleton.mp m]; exact lt
  case once => exact List.nodup_append.mpr ⟨h.once,by simp,by rintro a ha b hb rfl; rw [List.mem_singleton.mp hb] at ha; exact new ha⟩
  case stack => simpa using h.stack.append (List.Sublist.refl [f])
  case loaded =>
    intro e m le
    rcases List.mem_append.mp m with m | m
    · exact h.loaded e m le
    · rw [List.mem_singleton.mp m] at le ⊢; exact loaded le
  case settled =>
    intro e m i x at_ d o
    rcases List.mem_append.mp m with m | m
    · rcases h.settled e m i x at_ d (fun k mem => o k (List.mem_append_left _ mem)) with a | ⟨c,mem,l,b⟩
      · exact .inl a
      · exact .inr ⟨c,List.mem_append_left _ mem,l,before b⟩
    · rw [List.mem_singleton.mp m] at o
      exact absurd (o 0 (List.mem_append_right _ (List.mem_singleton.mpr rfl))) (by omega)
  case claimed =>
    intro id c e
    obtain ⟨a,ha,y,left_⟩ := h.claimed id c e
    refine ⟨a,old ha,y,fun e m l => ?_⟩
    rcases List.mem_append.mp m with m | m
    · obtain ⟨b,hb,ab⟩ := left_ e m l
      exact ⟨b,old hb,ab⟩
    · rw [List.mem_singleton.mp m]
      exact ⟨v.parsed.length,by simp,Nat.le_of_lt (List.getElem?_eq_some_iff.mp ha).1⟩
  case covers =>
    intro i e at_ c id l
    have := h.few
    simp only at c at_
    rw [List.getElem?_append_left (by omega)] at at_
    exact h.covers i e at_ c id l
  case few => have := h.few; simp only [List.length_append,List.length_singleton]; omega
  case holds => intro id x e; exact (h.holds id x e).begun size new
  case counted => intro id b e k read; exact h.counted id b e k (read.begun size)
  case ended =>
    intro e m
    have := h.progress
    simp only [List.getElem?_set]
    by_cases c : f = e
    · subst c; simp [this,lt]
    · simp only [c,ite_false]
      rcases List.mem_append.mp m with m | m
      · exact h.ended e m
      · exact absurd (List.mem_singleton.mp m).symm c
  case reads =>
    intro e m
    rcases List.mem_append.mp m with m | m
    · exact h.reads e m
    · rw [List.mem_singleton.mp m]; exact fun c => new (h.finished c)
  case sorted => simpa [← List.append_assoc] using h.sorted.append_right [f]
  case notes => exact fun p m => List.mem_append_left _ (h.notes p m)
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.members | exact h.pool | exact h.turns | exact h.supplier | exact h.offers |
    exact h.pending | exact h.loads

theorem Sim.apart {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) : (v.stack.map (·.1)).Nodup :=
  h.stack.nodup h.once

/-- The innermost file, and its place among those that were begun. -/
theorem Sim.top {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {outer : List (Nat × Nat)} {f k : Nat}
    (is : v.stack = outer ++ [(f,k)]) : ∃ (j : Nat) (js : List Nat), s.reading = j::js ∧ v.parsed[j]? = some f ∧ s.files[j]? = some (g.file f) ∧
      js.map (v.parsed[·]?) = outer.reverse.map (fun e => some e.1) ∧ f < g.w.objects ∧
      (∀ e ∈ outer, v.Before e.1 f) ∧ (∀ k', (f,k') ∈ v.stack → k' = k) := by
  have reading := h.reading
  rw [is] at reading
  cases r : s.reading with
  | nil => rw [r] at reading; simp at reading
  | cons j js =>
    rw [r] at reading
    simp only [List.map_cons,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.cons.injEq] at reading
    have file : s.files[j]? = some (g.file f) := by
      rw [← Array.getElem?_toList,h.files,List.getElem?_map,reading.1]; rfl
    have apart := h.apart
    refine ⟨j,js,rfl,reading.1,file,reading.2,h.within f (List.mem_of_getElem? reading.1),?_,?_⟩
    · intro e m
      have sub := h.stack
      rw [is,List.map_append] at sub
      obtain ⟨l1,l2,eq,s1,s2⟩ := List.append_sublist_iff.mp sub
      obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp (s1.subset (List.mem_map_of_mem (f := (·.1)) m))
      obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp (s2.subset (List.mem_singleton.mpr rfl))
      have la := (List.getElem?_eq_some_iff.mp ha).1
      refine ⟨a,l1.length+b,?_,?_,by omega⟩
      · rw [eq,List.getElem?_append_left la]; exact ha
      · rw [eq,List.getElem?_append_right (by omega)]; simpa using hb
    · intro k' m
      rw [is,List.map_append,List.nodup_append] at apart
      rw [is] at m
      rcases List.mem_append.mp m with m | m
      · exact absurd rfl (apart.2.2 f (List.mem_map_of_mem (f := (·.1)) m) f (by simp))
      · simpa using m

/-- The innermost file ends. -/
theorem Sim.finish {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {outer : List (Nat × Nat)} {f k j : Nat} {js : List Nat}
    (is : v.stack = outer ++ [(f,k)]) (nothing : (g.w.rows f).drop k = []) (reading : s.reading = j::js) :
    Sim g late turn left (v.ended f) {s with listed := s.listed.push j, reading := js} pool := by
  obtain ⟨j',js',r,at_,_,rest,lt,_,sole⟩ := h.top is
  rw [reading] at r; cases r
  have none_ : ∀ {x}, ¬g.w.leaves (f,k) x := by rintro x ⟨y,m,_⟩; simp [nothing] at m
  have none' : ∀ {x}, ¬g.w.left (f,k) x := by rintro x ⟨y,m,_⟩; simp [nothing] at m
  have ended_ : v.ended f = {v with stack := outer, claims := min v.claims outer.length, listed := v.listed ++ [f], progress := v.progress.set f .Listed} := by
    simp [View.ended,is]
  rw [ended_]
  have old : ∀ e ∈ outer, e ∈ v.stack := fun e m => is ▸ List.mem_append_left _ m
  have still : ∀ {id b e n}, g.Read v.parsed outer s.groups id b e n → g.Read v.parsed v.stack s.groups id b e n := by
    rintro id b e n ⟨file,⟨x,row,xi,xd⟩,passed,kept⟩
    refine ⟨file,⟨x,row,xi,xd⟩,fun k' mem => ?_,kept⟩
    rw [is] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact passed k' mem
    · cases List.mem_singleton.mp mem
      have := (List.getElem?_eq_some_iff.mp row).1
      have := List.drop_eq_nil_iff.mp nothing
      omega
  constructor
  case listed => simp [h.listed,at_]
  case reading => simpa using rest
  case progress => simpa using h.progress
  case fresh =>
    intro e le
    have := h.progress
    simp only [List.getElem?_set]
    by_cases c : f = e
    · subst c; simp [this,lt,List.mem_of_getElem? at_]
    · simp only [c,ite_false]; exact h.fresh e le
  case stack => exact ((is ▸ List.sublist_append_left _ _ : outer.Sublist v.stack).map _).trans h.stack
  case settled =>
    intro e m i x row d o
    rcases h.settled e m i x row d (by
      intro k' mem
      rw [is] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact o k' mem
      · cases List.mem_singleton.mp mem
        have := (List.getElem?_eq_some_iff.mp row).1
        have := List.drop_eq_nil_iff.mp nothing
        omega) with a | ⟨c,mem,l,b⟩
    · exact .inl a
    · refine .inr ⟨c,?_,l,b⟩
      rw [is] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact mem
      · cases List.mem_singleton.mp mem; exact absurd l none_
  case claimed =>
    intro id c e
    obtain ⟨a,ha,y,left_⟩ := h.claimed id c e
    exact ⟨a,ha,y,fun e m => left_ e (old e m)⟩
  case few => simp only; omega
  case holds => intro id x e; exact (h.holds id x e).finish still
  case counted => intro id b e n read; exact h.counted id b e n (still read)
  case ended =>
    intro e m
    simp only [List.getElem?_set]
    by_cases c : f = e
    · subst c; exact .inr (by simp)
    · simp only [c,ite_false]; exact (h.ended e m).imp id (List.mem_append_left _)
  case reads =>
    intro e m c
    rcases List.mem_append.mp c with c | c
    · exact h.reads e (old e m) c
    · have apart := h.apart
      rw [is,List.map_append,List.nodup_append] at apart
      exact absurd (List.mem_singleton.mp c) (apart.2.2 e.1 (List.mem_map_of_mem m) f (by simp))
  case sorted =>
    have := h.sorted
    rw [is,List.map_append] at this
    refine List.Perm.trans ?_ this
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  case notes => exact h.notes
  case covers =>
    intro i e at' c id l
    simp only at c at'
    exact h.covers i e (by rw [is,List.getElem?_append_left (by omega)]; exact at') (by omega) id l
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.groups | exact h.members | exact h.pool | exact h.within | exact h.once |
    exact h.loaded | exact h.turns | exact h.supplier | exact h.offers | exact h.pending | exact h.loads

/-- The innermost file goes on by a symbol, whose definition counts or gave way to another. -/
theorem Sim.advance {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {outer : List (Nat × Nat)} {f k : Nat} {x : Sym}
    (is : v.stack = outer ++ [(f,k)]) (row : (g.w.rows f)[k]? = some x)
    (counts : x.definition = true → v.settled x ∨ ∃ e ∈ outer, g.w.leaves e x ∧ v.Before e.1 f)
    (grouped : ∀ y ∈ g.w.rows f, y.grouped = true → y.definition = true)
    (fresh : ∀ b, x.definition = true → v.parsed[b]? = some f →
      (∀ sy, (seenOf (g.file f))[k]? = some sy → ∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some b) →
      v.settled x ∧ ∀ f', v.state[x.id]? = some (.defined f' true) → f ≠ f' → (x.id,f') ∈ v.first ∨ Ended v.listed f' f) :
    Sim g late turn left ({v with stack := outer ++ [(f,k+1)]} : View) s pool := by
  obtain ⟨j,js,r,at_,_,rest,lt,before,sole⟩ := h.top is
  have drop_ : (g.w.rows f).drop k = x :: (g.w.rows f).drop (k+1) := by
    obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp row
    rw [← e]; exact (List.getElem_cons_drop l).symm
  have fewer : ∀ {id}, g.w.left (f,k+1) id → g.w.left (f,k) id := by
    rintro id ⟨y,m,l⟩; exact ⟨y,by simp only [drop_]; exact List.mem_cons_of_mem _ m,l⟩
  -- Only this row has been read since.
  have still : ∀ {id b e n}, g.Read v.parsed (outer ++ [(f,k+1)]) s.groups id b e n → e = f ∧ n = k ∨ g.Read v.parsed v.stack s.groups id b e n := by
    rintro id b e n ⟨file,has,passed,kept⟩
    by_cases this_ : e = f ∧ n = k
    · exact .inl this_
    · refine .inr ⟨file,has,fun k' mem => ?_,kept⟩
      by_cases ef : e = f
      · subst ef
        have := sole k' mem
        have := passed (k+1) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have : n ≠ k := fun c => this_ ⟨rfl,c⟩
        omega
      · rw [is] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact passed k' (List.mem_append_left _ mem)
        · simp only [List.mem_singleton,Prod.mk.injEq] at mem; exact absurd mem.1 ef
  constructor
  case reading => rw [h.reading,is]; simp
  case stack => have := h.stack; rw [is] at this; simpa using this
  case settled =>
    intro e m i y row' d o
    -- A copy that was still to come can be this one.
    have settle : ∀ {y : Sym} {e}, (∃ c ∈ v.stack, g.w.leaves c y ∧ v.Before c.1 e) →
        v.settled y ∨ ∃ c ∈ outer ++ [(f,k+1)], g.w.leaves c y ∧ v.Before c.1 e := by
      rintro y e ⟨c,mem,⟨z,mz,gz,iz,wz⟩,b⟩
      rw [is] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inr ⟨c,List.mem_append_left _ mem,⟨z,mz,gz,iz,wz⟩,b⟩
      · cases List.mem_singleton.mp mem
        simp only [drop_] at mz
        rcases List.mem_cons.mp mz with rfl | mz
        · have dz := grouped z (List.mem_of_getElem? row) gz
          rcases counts dz with a | ⟨c,mc,⟨u,mu,gu,iu,wu⟩,b'⟩
          · refine .inl ?_
            unfold View.settled at a ⊢
            rw [← iz,← wz]; exact a
          · refine .inr ⟨c,List.mem_append_left _ mc,⟨u,mu,gu,iu.trans iz,wu.trans wz⟩,?_⟩
            obtain ⟨a1,a2,h1,h2,l1⟩ := b'
            obtain ⟨b1,b2,h3,h4,l2⟩ := b
            have : a2 = b1 := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h2).1 h.once).mp (h2.trans h3.symm)
            exact ⟨a1,b2,h1,h4,by omega⟩
        · exact .inr ⟨(f,k+1),List.mem_append_right _ (List.mem_singleton.mpr rfl),⟨z,mz,gz,iz,wz⟩,b⟩
    by_cases this_ : e = f ∧ i = k
    · obtain ⟨rfl,rfl⟩ := this_
      rw [row] at row'; cases row'
      rcases counts d with a | ⟨c,mc,l,b⟩
      · exact .inl a
      · exact .inr ⟨c,List.mem_append_left _ mc,l,b⟩
    · rcases h.settled e m i y row' d (by
        intro k' mem
        by_cases ef : e = f
        · subst ef
          have := sole k' mem
          have := o (k+1) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          have : i ≠ k := fun c => this_ ⟨rfl,c⟩
          omega
        · rw [is] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact o k' (List.mem_append_left _ mem)
          · simp only [List.mem_singleton,Prod.mk.injEq] at mem; exact absurd mem.1 ef) with a | a
      · exact .inl a
      · exact settle a
  case claimed =>
    intro id c e
    obtain ⟨a,ha,y,left_⟩ := h.claimed id c e
    refine ⟨a,ha,y,fun e m l => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact left_ e (is ▸ List.mem_append_left _ m) l
    · cases List.mem_singleton.mp m
      exact left_ (f,k) (is ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)) (fewer l)
  case few => have := h.few; rw [is] at this; simpa using this
  case holds =>
    intro id y e
    have old := h.holds id y e
    refine ⟨old.weakly,old.strongly,old.noted,fun f' yf b e' n ne read => ?_⟩
    rcases still read with ⟨rfl,rfl⟩ | read
    · obtain ⟨x',row',rfl,d⟩ := read.row
      rw [row] at row'; cases row'
      exact (fresh b d read.file read.kept).2 f' (by rw [← yf]; exact e) ne
    · exact old.earlier f' yf b e' n ne read
  case counted =>
    intro id b e n read y row'
    rcases still read with ⟨rfl,rfl⟩ | read
    · obtain ⟨x',row'',_,d⟩ := read.row
      rw [row] at row' row''; cases row'; cases row''
      exact (fresh b d read.file read.kept).1
    · exact h.counted id b e n read y row'
  case reads =>
    intro e m
    rcases List.mem_append.mp m with m | m
    · exact h.reads e (is ▸ List.mem_append_left _ m)
    · cases List.mem_singleton.mp m; exact h.reads (f,k) (is ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
  case sorted => have := h.sorted; rw [is] at this; simpa using this
  case notes => exact h.notes
  case covers =>
    intro i e at' c id l
    simp only at at' c
    by_cases li : i < outer.length
    · rw [List.getElem?_append_left li] at at'
      exact h.covers i e (by rw [is,List.getElem?_append_left li]; exact at') c id l
    · rw [List.getElem?_append_right (by omega)] at at'
      have z : i - outer.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp at').1; simpa using this
      rw [z] at at'; cases at'
      exact h.covers i (f,k) (by rw [is,List.getElem?_append_right (by omega),z]; rfl) c id (fewer l)
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.listed | exact h.groups | exact h.members | exact h.pool | exact h.progress |
    exact h.fresh | exact h.within | exact h.once | exact h.loaded | exact h.turns | exact h.supplier | exact h.offers | exact h.pending | exact h.loads | exact h.ended

/-! ## COMDAT groups -/

open Classical in
theorem claims_file {f : Nat} {l : List Sym} {c : Nat → Option Nat} {id : Nat} :
    l.foldl (claim f) c id = (c id).or (if ∃ y ∈ l, y.grouped = true ∧ y.id = id then some f else none) := by
  induction l generalizing c with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons,ih]
    have one : claim f c s id = (c id).or (if s.grouped = true ∧ s.id = id then some f else none) := by
      unfold claim
      by_cases e : s.id = id
      · subst e
        cases h : c s.id <;> cases s.grouped <;> simp [h]
      · split <;> simp [e,Ne.symm e]
    rw [one]
    cases c id with
    | some _ => simp
    | none =>
      by_cases a : s.grouped = true ∧ s.id = id <;> by_cases b : ∃ y ∈ l, y.grouped = true ∧ y.id = id <;> simp [a,b]

open Classical in
theorem claims_files {w : World} {es : List (Nat × Nat)} {c : Nat → Option Nat} {id : Nat} :
    es.foldl (fun c e => ((w.rows e.1).drop e.2).foldl (claim e.1) c) c id =
      (c id).or ((es.find? fun e => decide (w.left e id)).map (·.1)) := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih,claims_file,List.find?_cons]
    by_cases a : w.left e id
    · have a' := a
      unfold World.left at a'
      cases c id <;> simp [a,a']
    · have a' := a
      unfold World.left at a'
      cases c id <;> simp [a,a']

/-- Open files are in the order in which they began. -/
theorem Sim.order {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {i j : Nat} {e e' : Nat × Nat}
    (a : v.stack[i]? = some e) (b : v.stack[j]? = some e') (ij : i < j) : v.Before e.1 e'.1 := by
  have pairs : v.parsed.Pairwise v.Before := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    exact ⟨i,j,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,ij⟩
  have := List.pairwise_iff_getElem.mp (List.Pairwise.sublist h.stack pairs) i j
    (by simpa using (List.getElem?_eq_some_iff.mp a).1) (by simpa using (List.getElem?_eq_some_iff.mp b).1) ij
  simp only [List.getElem_map] at this
  rwa [(List.getElem?_eq_some_iff.mp a).2,(List.getElem?_eq_some_iff.mp b).2] at this

theorem Sim.scan {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) : Sim g late turn left (v.scanned g.w) s pool := by
  classical
  have at_ : ∀ {p : Nat} {e}, ((v.stack.take (v.stack.length-1)).drop (min v.claims (v.stack.length-1)))[p]? = some e →
      v.stack[min v.claims (v.stack.length-1)+p]? = some e ∧ min v.claims (v.stack.length-1)+p < v.stack.length-1 := by
    intro p e a
    rw [List.getElem?_drop,List.getElem?_take] at a
    split at a
    · exact ⟨a,‹_›⟩
    · cases a
  constructor
  case claimed =>
    intro id c e
    simp only [View.scanned,claims_files] at e
    cases old : v.claimed id with
    | some d => rw [old] at e; simp only [Option.some_or,Option.some.injEq] at e; subst e; exact h.claimed id d old
    | none =>
      rw [old] at e
      simp only [Option.none_or,Option.map_eq_some_iff] at e
      obtain ⟨⟨d,k⟩,found,rfl⟩ := e
      obtain ⟨left_,p,hp,got,first⟩ := List.find?_eq_some_iff_getElem.mp found
      have here := at_ (List.getElem?_eq_some_iff.mpr ⟨hp,got⟩)
      have left' : g.w.left (d,k) id := by simpa using left_
      have mem : d ∈ v.parsed := h.stack.subset (List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? here.1))
      obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp mem
      refine ⟨a,ha,?_,?_⟩
      · obtain ⟨y,m,l⟩ := left'
        exact ⟨y,List.mem_of_mem_drop m,l⟩
      · intro e m l
        change e ∈ v.stack at m
        obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp m
        rcases Nat.lt_trichotomy (min v.claims (v.stack.length-1)+p) q with lt | eq | gt
        · obtain ⟨a',b,h1,h2,l1⟩ := h.order here.1 hq lt
          have : a = a' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ha).1 h.once).mp (ha.trans h1.symm)
          exact ⟨b,h2,by omega⟩
        · rw [← eq,here.1] at hq; cases hq; exact ⟨a,ha,Nat.le_refl _⟩
        · exfalso
          by_cases c : q < v.claims
          · have := h.covers q e hq c id l; rw [old] at this; cases this
          · have within : q - min v.claims (v.stack.length-1) < p := by omega
            have := first _ within
            rw [List.getElem_drop,List.getElem_take] at this
            have eq : v.stack[min v.claims (v.stack.length-1) + (q - min v.claims (v.stack.length-1))]? = some e := by
              rw [show min v.claims (v.stack.length-1) + (q - min v.claims (v.stack.length-1)) = q by omega]; exact hq
            rw [(List.getElem?_eq_some_iff.mp eq).2] at this
            simp [l] at this
  case few => have := h.few; simp only [View.scanned]; omega
  case covers =>
    intro i e a c id l
    simp only [View.scanned] at a c ⊢
    rw [claims_files]
    by_cases old : i < v.claims
    · have := h.covers i e a old id l
      cases b : v.claimed id with
      | some d => simp
      | none => rw [b] at this; cases this
    · have : e ∈ (v.stack.take (v.stack.length-1)).drop (min v.claims (v.stack.length-1)) := by
        refine List.mem_iff_getElem?.mpr ⟨i - min v.claims (v.stack.length-1),?_⟩
        rw [List.getElem?_drop,List.getElem?_take,ite_eq_left (by omega),
          show min v.claims (v.stack.length-1) + (i - min v.claims (v.stack.length-1)) = i by omega]
        exact a
      have : ((v.stack.take (v.stack.length-1)).drop (min v.claims (v.stack.length-1))).find? (fun e => decide (g.w.left e id)) ≠ none := by
        intro none_
        have := List.find?_eq_none.mp none_ e this
        simp [l] at this
      cases f : ((v.stack.take (v.stack.length-1)).drop (min v.claims (v.stack.length-1))).find? (fun e => decide (g.w.left e id)) with
      | none => exact absurd f this
      | some d => cases v.claimed id <;> simp
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool |
    exact h.progress | exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns | exact h.supplier |
    exact h.offers | exact h.pending | exact h.loads | exact h.settled | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

/-- The rows of a file and its symbols. -/
theorem Setting.Good.row {g : Setting} (good : g.Good) {f : Nat} (lt : f < g.w.objects) :
    (∀ x ∈ g.w.rows f, ∃ s ∈ seenOf (g.file f), Shows g.spell (g.file f) x s) ∧
    (∀ s ∈ seenOf (g.file f), ∃ x ∈ g.w.rows f, Shows g.spell (g.file f) x s) := by
  have := good.rows f lt
  generalize g.w.rows f = l at this
  generalize seenOf (g.file f) = r at this
  induction this with
  | nil => simp
  | cons one _ ih =>
    constructor
    · intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,List.mem_cons_self ..,one⟩
      · obtain ⟨s,m,h⟩ := ih.1 x m; exact ⟨s,List.mem_cons_of_mem _ m,h⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,List.mem_cons_self ..,one⟩
      · obtain ⟨s,m,h⟩ := ih.2 x m; exact ⟨s,List.mem_cons_of_mem _ m,h⟩

theorem groups_defined {o : ObjectFile} {s : Symbol} {z : String} (h : z ∈ groupsOf o s) : isDefinition s = true := by
  unfold groupsOf at h
  cases d : s.definition <;> simp_all [Definition.part?,isDefinition]

theorem Shows.definition_of_grouped {spell o x s} (h : Shows spell o x s) (g : x.grouped = true) : x.definition = true := by
  obtain ⟨z,m⟩ := h.grouped.mp g
  rw [h.definition]; exact groups_defined m

theorem groups_there {o : ObjectFile} {s : Symbol} {z : String} (h : z ∈ groupsOf o s) : ∃ c ∈ o.comdats, c.name = z := by
  unfold groupsOf at h
  split at h
  · obtain ⟨c,m,e⟩ := List.mem_map.mp h
    exact ⟨c,List.mem_of_mem_filter m,e⟩
  · cases h

/-- If an earlier file has the group of a definition, then the name has that file's definition or will get it. -/
theorem Sim.earlier {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {outer : List (Nat × Nat)}
    {f k a b e : Nat} {x : Sym} {sy : Symbol} {z : String} (is : v.stack = outer ++ [(f,k)]) (x_ : Shows g.spell (g.file f) x sy)
    (sy_ : sy ∈ seenOf (g.file f)) (z_ : z ∈ groupsOf (g.file f) sy) (has : ∃ c ∈ (g.file e).comdats, c.name = z)
    (ha : v.parsed[a]? = some e) (hb : v.parsed[b]? = some f) (ab : a < b) (lt : x.id < g.names) :
    v.settled x ∨ ∃ c ∈ outer, g.w.leaves c x ∧ v.Before c.1 f := by
  have le := h.within e (List.mem_of_getElem? ha)
  have lf := h.within f (List.mem_of_getElem? hb)
  have ef : e ≠ f := by
    rintro rfl
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ha).1 h.once).mp (ha.trans hb.symm)
    omega
  obtain ⟨t,tm,tn,tz,tw⟩ := (good.agree f e lf le ef.symm).held sy sy_ z z_ has
  obtain ⟨y,ym,yt⟩ := (good.row le).2 t tm
  have grouped : y.grouped = true := yt.grouped.mpr ⟨z,tz⟩
  have id_ : y.id = x.id := good.distinct _ _ (good.ids e le y ym) lt (by rw [yt.spells,x_.spells,tn])
  have weak_ : y.weak = x.weak := by rw [yt.weak,x_.weak,tw]
  have same : v.settled y → v.settled x := by unfold View.settled; rw [id_,weak_]; exact id
  have front : ∀ c ∈ v.stack, v.Before c.1 f → c ∈ outer := by
    intro c m ⟨p,q,hp,hq,pq⟩
    rw [is] at m
    rcases List.mem_append.mp m with m | m
    · exact m
    · cases List.mem_singleton.mp m
      have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hp).1 h.once).mp (hp.trans hq.symm)
      omega
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ym
  by_cases read : ∀ k', (e,k') ∈ v.stack → i < k'
  · rcases h.settled e (List.mem_of_getElem? ha) i y hi (yt.definition_of_grouped grouped) read with c | ⟨c,m,⟨u,mu,gu,iu,wu⟩,p,q,hp,hq,pq⟩
    · exact .inl (same c)
    · have : q = a := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1 h.once).mp (hq.trans ha.symm)
      have before : v.Before c.1 f := ⟨p,b,hp,hb,by omega⟩
      exact .inr ⟨c,front c m before,⟨u,mu,gu,iu.trans id_,wu.trans weak_⟩,before⟩
  · have ⟨k',rest⟩ := Classical.not_forall.mp read
    have ⟨m,later⟩ := Classical.not_imp.mp rest
    have before : v.Before e f := ⟨a,b,ha,hb,ab⟩
    refine .inr ⟨(e,k'),front _ m before,⟨y,?_,grouped,id_,weak_⟩,before⟩
    refine List.mem_iff_getElem?.mpr ⟨i-k',?_⟩
    rw [List.getElem?_drop,show k' + (i-k') = i by omega]; exact hi

/-- A file defines a symbol that isn't in a group of an earlier file. -/
theorem Sim.defines {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {l : Link} {f b i : Nat} {sy : Symbol}
    (files : l.files = s.files) (groups : l.groups = s.groups) (hb : v.parsed[b]? = some f) (at_ : (g.file f).symbols[i]? = some sy) :
    l.symbol? (b,i) = some sy ∧ (l.defines (b,i) = true ↔ isDefinition sy = true ∧ ∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some b) := by
  have file : l.files[b]? = some (g.file f) := by rw [files,← Array.getElem?_toList,h.files,List.getElem?_map,hb]; rfl
  have sym_ : l.symbol? (b,i) = some sy := by simp [Link.symbol?,file,at_]
  refine ⟨sym_,?_⟩
  unfold Link.defines
  simp only [sym_,Bool.and_eq_true,isDefinition]
  refine and_congr Iff.rfl ?_
  unfold groupsOf
  cases p : Definition.part? sy.kind sy.definition with
  | none => simp
  | some q =>
    simp only [Option.all_some,Link.keeps,file,groups,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.mem_map,List.mem_filter]
    constructor
    · rintro all z ⟨c,⟨m,has⟩,rfl⟩
      rcases all c m with a | a
      · rw [a] at has; cases has
      · exact a
    · intro all c m
      cases has : c.parts.contains q with
      | false => exact .inl rfl
      | true => exact .inr (all c.name ⟨c,⟨m,has⟩,rfl⟩)

/-- The first file with a group. -/
theorem Sim.group {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {f b : Nat} {z : String}
    (hb : v.parsed[b]? = some f) (has : ∃ c ∈ (g.file f).comdats, c.name = z) :
    ∃ a e, a ≤ b ∧ s.groups[z]? = some a ∧ v.parsed[a]? = some e ∧ (∃ c ∈ (g.file e).comdats, c.name = z) ∧
      ∀ a' e', v.parsed[a']? = some e' → (∃ c ∈ (g.file e').comdats, c.name = z) → a ≤ a' := by
  rw [h.groups z]
  have holds : ∀ e, ((g.file e).comdats.any (·.name == z)) = true ↔ ∃ c ∈ (g.file e).comdats, c.name = z := by intro e; simp
  cases found : v.parsed.findIdx? fun f => (g.file f).comdats.any (·.name == z) with
  | none =>
    have := List.findIdx?_eq_none_iff.mp found f (List.mem_of_getElem? hb)
    rw [(holds f).mpr has] at this; cases this
  | some a =>
    obtain ⟨la,ta,first⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have least : ∀ a' e', v.parsed[a']? = some e' → (∃ c ∈ (g.file e').comdats, c.name = z) → a ≤ a' := by
      intro a' e' ha' has'
      by_contra c
      have := first a' (by omega)
      rw [(List.getElem?_eq_some_iff.mp ha').2] at this
      exact this ((holds e').mpr has')
    exact ⟨a,_,least b f hb has,rfl,List.getElem?_eq_getElem la,(holds _).mp ta,least⟩

/-- A copy of a definition that the replay sees claimed by another file gives way in the Lean linker too. -/
theorem Sim.dropped {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {outer : List (Nat × Nat)}
    {f k b c : Nat} {x : Sym} {sy : Symbol} (is : v.stack = outer ++ [(f,k)]) (hb : v.parsed[b]? = some f) (row : (g.w.rows f)[k]? = some x)
    (x_ : Shows g.spell (g.file f) x sy) (sy_ : sy ∈ seenOf (g.file f)) (grouped : x.grouped = true)
    (other : (v.scanned g.w).claimed x.id = some c) (ne : c ≠ f) :
    (∃ z ∈ groupsOf (g.file f) sy, s.groups[z]? ≠ some b) ∧ (v.settled x ∨ ∃ e ∈ outer, g.w.leaves e x ∧ v.Before e.1 f) := by
  have lf := h.within f (List.mem_of_getElem? hb)
  have here : g.w.left (f,k) x.id := ⟨x,List.mem_iff_getElem?.mpr ⟨0,by simpa using row⟩,grouped,rfl⟩
  obtain ⟨a,ha,⟨y,ym,yg,yi⟩,after⟩ := h.scan.claimed x.id c other
  obtain ⟨b',hb',ab⟩ := after (f,k) (by rw [show (v.scanned g.w).stack = v.stack from rfl,is]; simp) here
  have ha : v.parsed[a]? = some c := ha
  have hb' : v.parsed[b']? = some f := hb'
  have : b' = b := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hb').1 h.once).mp (hb'.trans hb.symm)
  subst this
  have ab : a < b' := by
    rcases Nat.lt_or_eq_of_le ab with l | e
    · exact l
    · subst e; rw [ha] at hb; cases hb; exact absurd rfl ne
  have lc := h.within c (List.mem_of_getElem? ha)
  obtain ⟨t,tm,yt⟩ := (good.row lc).1 y ym
  have lt := good.ids f lf x (List.mem_of_getElem? row)
  obtain ⟨z,z1,z2⟩ := (good.agree f c lf lc ne.symm).common sy sy_ t tm (by rw [← x_.spells,← yt.spells,yi]) (x_.grouped.mp grouped) (yt.grouped.mp yg)
  have has := groups_there z2
  obtain ⟨a0,_,_,first,_,_,least⟩ := h.group hb (groups_there z1)
  have := least a c ha has
  exact ⟨⟨z,z1,by rw [first]; simp; omega⟩,h.earlier good is x_ sy_ z1 has ha hb ab lt⟩

/-- A copy counts if no other file claims it. -/
theorem Sim.stays {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {outer : List (Nat × Nat)}
    {f k b : Nat} {x : Sym} {sy : Symbol} (is : v.stack = outer ++ [(f,k)]) (hb : v.parsed[b]? = some f) (row : (g.w.rows f)[k]? = some x)
    (x_ : Shows g.spell (g.file f) x sy) (sy_ : sy ∈ seenOf (g.file f)) (unsettled : ¬v.settled x) (alone : ∀ e ∈ outer, ¬g.w.left e x.id) :
    ∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some b := by
  intro z m
  have lf := h.within f (List.mem_of_getElem? hb)
  have lt := good.ids f lf x (List.mem_of_getElem? row)
  obtain ⟨a,e,ab,first,ha,has,_⟩ := h.group hb (groups_there m)
  rcases Nat.lt_or_eq_of_le ab with l | rfl
  · rcases h.earlier good is x_ sy_ m has ha hb l lt with c | ⟨c,mc,⟨y,my,gy,iy,_⟩,_⟩
    · exact absurd c unsettled
    · exact absurd ⟨y,my,gy,iy⟩ (alone c mc)
  · exact first

theorem Sim.alone {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {outer : List (Nat × Nat)}
    {f k : Nat} {id : Nat} (is : v.stack = outer ++ [(f,k)]) (none_ : ((v.scanned g.w).claimed id).any (· ≠ f) = false) :
    ∀ e ∈ outer, ¬g.w.left e id := by
  intro e m l
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
  have li := (List.getElem?_eq_some_iff.mp hi).1
  have at_ : v.stack[i]? = some e := by rw [is,List.getElem?_append_left li]; exact hi
  have last : v.stack[outer.length]? = some (f,k) := by rw [is]; simp
  have some_ := h.scan.covers i e at_ (by simp only [View.scanned,is,List.length_append,List.length_singleton]; omega) id l
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp some_
  rw [hc] at none_
  have : c = f := by simpa using none_
  subst this
  obtain ⟨a,ha,_,after⟩ := h.scan.claimed id c hc
  obtain ⟨b,hb,ab⟩ := after e (List.mem_of_getElem? at_) l
  obtain ⟨p,q,hp,hq,pq⟩ := h.order at_ last li
  have ha : v.parsed[a]? = some c := ha
  have hb : v.parsed[b]? = some e.1 := hb
  have e1 := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ha).1 h.once).mp (ha.trans hq.symm)
  have e2 := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hb).1 h.once).mp (hb.trans hp.symm)
  omega

/-! ## Loading a member -/

theorem View.begun_lists (v : View) (f : Nat) : (v.begun f).unselected = v.unselected ∧ (v.begun f).state = v.state := by
  unfold View.begun; split <;> exact ⟨rfl,rfl⟩

/-- The file of a member that has just left the pool begins. -/
theorem Sim.enter {g : Setting} {late turn left begun v s pool rest work r} (h : Sim g late turn left v s pool) (good : g.Good) {m : Nat} {u : View}
    (gone : v.members[m]? = some .Extracted) (new : ∀ f, g.w.member m = some f → f ∉ v.parsed) (chosen : g.w.member m = none → u.unselected ≠ [])
    (none_ : u.unselected = []) (is : ∀ f, g.w.member m = some f → u = v.begun f) (w_ : Work g rest v.stack.reverse work)
    (run : Runs s pool (Meaning.read (g.member m) false ++ work) r) (quiet : ∀ m, m+1 = turn → left ≠ [] → v.members[m]? ≠ some .Lazy)
    (arrived : ∀ m', m' ≠ m → v.members[m']? = some .Extracted → ∃ f, g.w.member m' = some f ∧ f ∈ v.parsed)
    (early : ∀ f ∈ v.parsed, f < g.w.eager → f < begun) :
    At g late turn left begun rest r u := by
  cases o : g.w.member m with
  | none => exact absurd none_ (chosen o)
  | some f =>
    obtain ⟨file,above_,lf⟩ := good.member m f o
    rw [← file,read_eq] at run
    obtain ⟨t,asked,one,run⟩ := Runs.step run
    cases one
    have new := new f o
    have begun := h.start (direct := false) lf new fun _ => ⟨m,o,gone⟩
    have unplaced : v.progress[f]? = some .Unplaced := (h.fresh f lf).mpr new
    rw [is f o]
    refine ⟨_,_,_,begun,?_,by simpa [Pool.take] using run,?_⟩
    · rw [View.begun,ite_eq_left unplaced]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
      exact .file (by simpa [seenOf] using good.rows f lf) w_
    · rw [View.begun,ite_eq_left unplaced]
      refine ⟨quiet,fun m' e => ?_,fun e m' => ?_⟩
      · by_cases c : m' = m
        · subst c; exact ⟨f,o,List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
        · obtain ⟨f',a,b⟩ := arrived m' c e; exact ⟨f',a,List.mem_append_left _ b⟩
      · rcases List.mem_append.mp m' with m' | m'
        · exact early e m'
        · rw [List.mem_singleton.mp m']; intro c; omega

theorem Sim.new {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {m f : Nat}
    (o : g.w.member m = some f) (not_ : ¬v.members[m]? = some .Extracted) : f ∉ v.parsed := by
  intro mem
  obtain ⟨m',a,b⟩ := h.loaded f mem (good.member m f o).2.1
  rw [good.single m m' f o a] at not_
  exact not_ b

/-- Something refers to a member that has not had its turn. -/
theorem Sim.wait {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {m : Nat} (early : ¬v.offered m)
    (lt : m < v.members.length) : Sim g late turn left ({v with members := v.members.set m .Pending} : View) s pool := by
  have at_ : ∀ i, (v.members.set m .Pending)[i]? = if i = m then some .Pending else v.members[i]? := by
    intro i
    rw [List.getElem?_set]
    by_cases e : m = i
    · subst e; simp [lt]
    · simp [e,Ne.symm e]
  have ⟨e1,e2⟩ := not_or.mp early
  have offered : ∀ i, View.offered ({v with members := v.members.set m .Pending} : View) i ↔ v.offered i := by
    intro i
    simp only [View.offered,at_ i]
    by_cases e : i = m
    · subst e; simp [e1,e2]
    · simp [e]
  have loaded : ∀ i : Nat, v.members[i]? = some load_order.Member.Extracted → (v.members.set m .Pending)[i]? = some load_order.Member.Extracted := by
    intro i e
    rw [at_ i,ite_eq_right (by rintro rfl; exact e2 e)]; exact e
  constructor
  case members => simpa using h.members
  case pool =>
    intro i li
    rw [h.pool i li]
    simp only [at_ i]
    by_cases e : i = m
    · subst e; simp [e2]
    · simp only [e,ite_false]
  case loaded => intro f mem le; obtain ⟨i,a,b⟩ := h.loaded f mem le; exact ⟨i,a,loaded i b⟩
  case turns => intro i li; rw [offered i]; exact h.turns i li
  case supplier => intro i n li e; obtain ⟨m',a,b,c⟩ := h.supplier i n li e; exact ⟨m',a,b,(offered m').mpr c⟩
  case offers => intro i m' e o; exact h.offers i m' e ((offered m').mp o)
  case pending =>
    intro i m' e p o
    simp only [at_ m']
    split
    · rfl
    · exact h.pending i m' e p fun c => o ((offered m').mpr c)
  case loads => intro i m' e p; exact loaded m' (h.loads i m' e p)
  case stopped => intro m' e; exact loaded m' (h.stopped m' e)
  case lates => intro i m' li e p; exact loaded m' (h.lates i m' li e p)
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.progress |
    exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem settled_set {v : View} {id : Nat} {y : Sym} (yi : y.id = id) (undone : (v.state[id]?).any Seen.done = false) : ¬v.settled y := by
  rintro (⟨f,k,e⟩ | ⟨_,e⟩) <;> rw [yi] at e <;> rw [e] at undone <;> cases undone

/-- A strong reference to a name. -/
theorem Sim.refer {g : Setting} {late turn left begun v s pool rest work r} (h : Sim g late turn left v s pool) (good : g.Good) {id : Nat}
    {wanted : Std.HashMap String Row} (lt : id < g.names) (chosen : (v.referred g.w id).unselected = []) (w_ : Work g rest v.stack.reverse work)
    (run : ∀ t asked, ({s with wanted := wanted} : Loading).need (g.spell id) = (t,asked) → Runs t (pool.take asked).1 ((pool.take asked).2 ++ work) r)
    (calm : Calm g turn left begun v) :
    At g late turn left begun rest r (v.referred g.w id) := by
  have run := run _ _ rfl
  change Runs {s with names := s.names.insert (g.spell id) {g.known s id with needed := true}, wanted := wanted}
    (pool.take (if (g.known s id).found then [] else (g.known s id).member.toList)).1
    ((pool.take (if (g.known s id).found then [] else (g.known s id).member.toList)).2 ++ work) r at run
  obtain ⟨x,at_⟩ : ∃ x, v.state[id]? = some x := ⟨_,List.getElem?_eq_getElem (h.size.symm ▸ lt)⟩
  have same := h.names id x at_
  have found := same.found
  unfold View.referred at chosen ⊢
  by_cases done_ : x.done = true
  · -- The name has a definition.
    rw [ite_eq_left (by rw [at_]; exact done_)] at chosen ⊢
    rw [found,ite_eq_left done_] at run
    have := h.learn good (x := x) (k := {g.known s id with needed := true}) (wanted := wanted) lt
      (by cases x <;> simp only [Matches,Seen.done] at same done_ ⊢ <;> first | exact same | cases done_) rfl (fun e => e)
      (by rintro rfl; cases done_) (by rintro rfl; cases done_)
      (fun y _ e => by rw [set_same at_]; exact e) (h.holds id x at_)
    rw [set_same at_] at this
    exact ⟨_,_,_,this,w_,run,⟨calm.quiet,calm.arrived,calm.early⟩⟩
  · have undone : (v.state[id]?).any Seen.done = false := by rw [at_]; simpa using done_
    rw [ite_eq_right (by rw [undone]; simp)] at chosen ⊢
    rw [found,ite_eq_right done_] at run
    have matches_ : Matches late {g.known s id with needed := true} .undefined := by
      cases x <;> simp only [Matches,Seen.done] at same done_ ⊢ <;> first | exact ⟨same.1,same.2.1,trivial⟩ | exact absurd trivial done_
    simp only at chosen ⊢
    cases p : g.w.provider id with
    | none =>
      have lone : (g.known s id).member = none := by
        cases mem : (g.known s id).member with
        | none => rfl
        | some n => obtain ⟨m,_,e,_⟩ := h.supplier id n lt mem; rw [e] at p; cases p
      rw [lone] at run
      exact ⟨_,_,_,h.learn good lt matches_ rfl (fun e => e) (by intro _ m e; rw [p] at e; cases e)
        (by intro _ m e; simp only [lone] at e; cases e) (fun y yi e => absurd e (settled_set yi undone)) ((h.holds id x at_).other (by simpa using done_) (by simp)),w_,run,⟨calm.quiet,calm.arrived,calm.early⟩⟩
    | some m =>
      rw [p] at chosen
      have lm : m < g.w.positions.length := (good.defined m id ((good.provider id m).mp p).1).2
      have sole : ∀ n, (g.known s id).member = some n → n = g.place m ∧ v.offered m := by
        intro n e; obtain ⟨m',a,b,c⟩ := h.supplier id n lt e; rw [p] at b; cases b; exact ⟨a,c⟩
      have only_ : ∀ m', (g.known s id).member = some (g.place m') → m' = m := fun m' e => good.apart _ _ (sole _ e).1
      simp only at chosen ⊢
      cases st : v.members[m]? with
      | none => rw [List.getElem?_eq_none_iff,h.members] at st; omega
      | some y =>
        rw [st] at chosen
        cases y with
        | Lazy =>
          simp only at chosen ⊢
          have mem : (g.known s id).member = some (g.place m) := by
            refine h.offers id m p (.inl st) (fun e c => calm.quiet m e (List.ne_nil_of_mem c) st) ?_
            rw [found]; simpa using done_
          have there : pool.work? (g.place m) = some (Meaning.read (g.member m) false) := by rw [h.pool m lm,ite_eq_right (by rw [st]; simp)]
          rw [mem] at run
          simp only [Option.toList_some,taken there] at run
          have lt' := (List.getElem?_eq_some_iff.mp st).1
          have gone : (v.members.set m .Extracted)[m]? = some .Extracted := by simp [lt']
          have sim := (h.load good st).learn (wanted := wanted) good lt matches_ rfl (fun e => e)
            (by intro _ m' e o; rw [p] at e; cases e; exact absurd (.inr gone) o)
            (by intro _ m' e; rw [only_ m' e]; exact gone) (fun y yi e => absurd e (settled_set yi undone)) ((h.holds id x at_).other (by simpa using done_) (by simp))
          have not_ : ¬v.members[m]? = some .Extracted := by rw [st]; simp
          unfold View.extracted at chosen ⊢
          simp only at chosen ⊢
          rw [ite_eq_right not_] at chosen ⊢
          refine sim.enter good gone (fun f o => h.new good o not_) ?_ chosen ?_ w_ run ?_ ?_ calm.early
          · intro o; rw [o]; simp
          · intro f o; rw [o]
          · intro m' e l
            simp only [List.getElem?_set]
            split
            · first | (split <;> simp) | simp
            · exact calm.quiet m' e l
          · intro m' c e
            simp only [List.getElem?_set,Ne.symm c,ite_false] at e
            exact calm.arrived m' e
        | Extracted =>
          have gone : pool.work? (g.place m) = none := by rw [h.pool m lm,ite_eq_left st]
          have run : Runs {s with names := s.names.insert (g.spell id) {g.known s id with needed := true}, wanted := wanted} pool work r := by
            cases mem : (g.known s id).member with
            | none => rw [mem] at run; exact run
            | some n => rw [mem] at run; cases (sole n mem).1; simpa only [Option.toList_some,kept_ gone,List.nil_append] using run
          exact ⟨_,_,_,h.learn good lt matches_ rfl (fun e => e) (by intro _ m' e o; rw [p] at e; cases e; exact absurd (.inr st) o)
            (by intro _ m' e; rw [only_ m' e]; exact st) (fun y yi e => absurd e (settled_set yi undone)) ((h.holds id x at_).other (by simpa using done_) (by simp)),w_,run,⟨calm.quiet,calm.arrived,calm.early⟩⟩
        | _ =>
          have early : ¬v.offered m := by unfold View.offered; rw [st]; simp
          have lone : (g.known s id).member = none := by
            cases mem : (g.known s id).member with
            | none => rfl
            | some n => exact absurd (sole n mem).2 early
          rw [lone] at run
          have lt' := (List.getElem?_eq_some_iff.mp st).1
          exact ⟨_,_,_,(h.wait early lt').learn (wanted := wanted) good lt matches_ rfl (fun e => e)
            (by intro _ m' e _; rw [p] at e; cases e; simp [lt']) (by intro _ m' e; simp only [lone] at e; cases e)
            (fun y yi e => absurd e (settled_set yi undone)) ((h.holds id x at_).other (by simpa using done_) (by simp)),w_,run,by
              refine ⟨fun m' e l => ?_,fun m' e => ?_,calm.early⟩
              · simp only [List.getElem?_set]
                split
                · first | (split <;> simp) | simp
                · exact calm.quiet m' e l
              · simp only [List.getElem?_set] at e
                split at e
                · first | (split at e <;> cases e) | cases e
                · exact calm.arrived m' e⟩

/-! ## One symbol -/

/-- What the Lean linker does with a symbol that other files see. -/
theorem symbol_exact {s t : Loading} {j i : Nat} {js asked : List Nat} {sy : Symbol} {l : Link} (run : s.symbol i = .ok (t,asked))
    (top : s.reading = j::js) (l_ : l = {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}})
    (at_ : l.symbol? (j,i) = some sy) (seen : isGlobal sy = true) :
    let known := s.names.getD sy.name {}
    (l.defines (j,i) = true → asked = [] ∧
      ((t = {s with names := s.names.insert sy.name {known with row := some (j,i), supplied := none}} ∧
        (known.row = none → known.supplied.isSome = true → Symbol.weak sy = false) ∧ (known.row.isSome = true → Symbol.weak sy = false)) ∨
       (t = s ∧ (known.row = none → known.supplied.isSome = true ∧ Symbol.weak sy = true)))) ∧
    (l.defines (j,i) = false → Symbol.weak sy = true → t = s ∧ asked = []) ∧
    (l.defines (j,i) = false → Symbol.weak sy = false → ({s with wanted := s.wanted.insertIfNew sy.name (j,i)} : Loading).need sy.name = (t,asked)) := by
  subst l_
  have out : ¬(Symbol.isLocal sy = true ∨ sy.kind = .section_) := by simpa only [isGlobal,Bool.not_eq_true',decide_eq_false_iff_not] using seen
  unfold Loading.symbol at run
  simp only [top,at_] at run
  rw [ite_eq_right out] at run
  simp only
  by_cases d : Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i) = true
  · refine ⟨fun _ => ?_,fun e => absurd d (by rw [e]; simp),fun e => absurd d (by rw [e]; simp)⟩
    rw [ite_eq_left d] at run
    cases row : (s.names.getD sy.name {}).row with
    | none =>
      simp only [row] at run
      cases sup : (s.names.getD sy.name {}).supplied with
      | none => simp only [sup] at run; cases run; exact ⟨rfl,.inl ⟨by simp [top],by simp_all⟩⟩
      | some old =>
        simp only [sup,CoreLink.require] at run
        split at run
        · cases w : Symbol.weak sy with
          | true => simp only [w] at run; cases run; exact ⟨rfl,.inr ⟨by simp [top],by simp_all⟩⟩
          | false => simp only [w] at run; cases run; exact ⟨rfl,.inl ⟨by simp [top],by simp_all⟩⟩
        · cases run
    | some r =>
      simp only [row] at run
      split at run
      · rename_i old _
        split at run
        · cases run
        · split at run
          · cases run; exact ⟨rfl,.inr ⟨by simp [top],by simp_all⟩⟩
          · split at run
            · cases run; exact ⟨rfl,.inl ⟨by simp [top],by simp_all⟩⟩
            · split at run
              · cases run; exact ⟨rfl,.inr ⟨by simp [top],by simp_all⟩⟩
              · cases run
      · cases run
  · rw [ite_eq_right d] at run
    refine ⟨fun e => absurd e d,fun _ w => ?_,fun _ w => ?_⟩
    · rw [ite_eq_left w] at run; cases run; exact ⟨rfl,rfl⟩
    · rw [ite_eq_right (by rw [w]; simp)] at run; cases run; simp [Loading.need,top]

/-- Another file can take a name over that has a definition. -/
theorem Sim.relabel {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) {id a b c d} {first : List (Nat × Nat)}
    (at_ : v.state[id]? = some (.defined a b)) (more : ∀ p ∈ first, p ∈ v.first ∨ p.1 = id) (all : ∀ p ∈ v.first, p ∈ first)
    (there : ∀ p ∈ first, p.2 ∈ v.parsed) (holds : g.Holds v.parsed v.listed v.stack first s.groups (g.known s id).row id (.defined c d)) :
    Sim g late turn left ({v with state := v.state.set id (.defined c d), first := first} : View) s pool := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have get : ∀ i, (v.state.set id (.defined c d))[i]? = if i = id then some (.defined c d) else v.state[i]? := by
    intro i
    rw [List.getElem?_set]
    by_cases e : id = i
    · subst e; simp [lt]
    · simp [e,Ne.symm e]
  have still : ∀ y, v.settled y → View.settled ({v with state := v.state.set id (.defined c d), first := first} : View) y := by
    intro y a
    unfold View.settled at a ⊢
    simp only [get y.id]
    by_cases eq : y.id = id
    · rw [ite_eq_left eq]; exact .inl ⟨_,_,rfl⟩
    · rw [ite_eq_right eq]; exact a
  constructor
  case holds =>
    intro i y e
    rw [get i] at e
    split at e
    · rename_i eq; subst eq; cases e; exact holds
    · rename_i ne
      have old := h.holds i y e
      exact ⟨old.weakly,old.strongly,fun f m => old.noted f ((more _ m).resolve_right ne),
        fun f' yf b e' k no read => (old.earlier f' yf b e' k no read).imp (all _) (fun x => x)⟩
  case notes => exact there
  case counted => intro i b e n read y at_; exact still y (h.counted i b e n read y at_)
  case size => simpa using h.size
  case names =>
    intro i y e
    rw [get i] at e
    split at e
    · rename_i eq; subst eq; cases e; exact show Matches _ _ (.defined a b) from h.names i _ at_
    · exact h.names i y e
  case pending =>
    intro i m e
    simp only [get i] at e
    split at e
    · cases e
    · exact h.pending i m e
  case loads =>
    intro i m e
    simp only [get i] at e
    split at e
    · cases e
    · exact h.loads i m e
  case settled =>
    intro f m i y e d' o
    rcases h.settled f m i y e d' o with a | a
    · exact .inl (still y a)
    · exact .inr a
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool | exact h.progress |
    exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns | exact h.supplier | exact h.offers |
    exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem set_twice {α : Type _} {l : List α} {i : Nat} {x : α} : (l.set i x).set i x = l.set i x := List.set_set ..

/-- The innermost parse goes on by a symbol that other files see, or ends. -/
theorem At.next {g : Setting} {late turn left begun rest r} {v : View} (h : At g late turn left begun rest r v) (good : g.Good) {f k : Nat}
    (top : v.stack.getLast? = some (f,k)) (chosen : (v.next g.w f k).unselected = []) : At g late turn left begun rest r (v.next g.w f k) := by
  obtain ⟨s,pool,work,sim,w_,run,calm⟩ := h
  obtain ⟨outer,is⟩ : ∃ outer, v.stack = outer ++ [(f,k)] := ⟨_,(List.dropLast_append_getLast? _ top).symm⟩
  obtain ⟨j,js,reading,hj,file,_,lf,_,_⟩ := sim.top is
  have w' : Work g rest ((f,k)::outer.reverse) work := by simpa [is] using w_
  cases w' with
  | @file _ _ i _ work rows more =>
  rcases skip reading file _ i rfl run with ⟨nothing,run⟩ | ⟨i',sy,_,at_,seen,cons_,run⟩
  · -- The end of the file.
    rw [nothing] at rows
    have none_ : (g.w.rows f).drop k = [] := by cases h : (g.w.rows f).drop k with
      | nil => rfl
      | cons => rw [h] at rows; cases rows
    have no : (g.w.rows f)[k]? = none := List.getElem?_eq_none_iff.mpr (List.drop_eq_nil_iff.mp none_)
    obtain ⟨t,asked,one,run⟩ := Runs.step run
    simp only [Loading.step,reading] at one
    cases one
    unfold View.next
    rw [no]
    exact ⟨_,_,_,sim.finish is none_ reading,by simpa [View.ended,is] using more,by simpa [Pool.take] using run,⟨calm.quiet,calm.arrived,calm.early⟩⟩
  · have same_row : (g.w.rows f)[k]?.isSome = true → (seenOf (g.file f))[k]? = some sy := by
      intro has
      have lk := (List.getElem?_eq_some_iff.mp (Option.some_get has).symm).1
      have len := (good.rows f lf).length_eq
      have lens := rows.length_eq
      have tail_ : ((g.file f).symbols.toList.drop i).filter isGlobal <:+ seenOf (g.file f) := (List.drop_suffix i _).filter _
      have eq := List.suffix_iff_eq_drop.mp tail_
      rw [← lens,List.length_drop,← len,show (g.w.rows f).length - ((g.w.rows f).length - k) = k by omega,cons_] at eq
      have := List.getElem?_drop (xs := seenOf (g.file f)) (i := k) (j := 0)
      rw [← eq] at this; simpa using this.symm
    rw [cons_] at rows
    obtain ⟨x,tl,x_,tail_,drop_⟩ : ∃ x tl, Shows g.spell (g.file f) x sy ∧
        List.Forall₂ (Shows g.spell (g.file f)) tl (((g.file f).symbols.toList.drop (i'+1)).filter isGlobal) ∧ (g.w.rows f).drop k = x::tl := by
      cases e : (g.w.rows f).drop k with
      | nil => rw [e] at rows; cases rows
      | cons x tl => rw [e] at rows; cases rows with | cons a b => exact ⟨x,tl,a,b,rfl⟩
    have row : (g.w.rows f)[k]? = some x := by have := List.getElem?_drop (xs := g.w.rows f) (i := k) (j := 0); rw [drop_] at this; simpa using this.symm
    have after : (g.w.rows f).drop (k+1) = tl := by rw [← List.drop_drop,drop_]; rfl
    have sy_ : sy ∈ seenOf (g.file f) := List.mem_filter.mpr ⟨List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact at_),seen⟩
    have lt := good.ids f lf x (List.mem_of_getElem? row)
    have grouped : ∀ y ∈ g.w.rows f, y.grouped = true → y.definition = true := by
      intro y m gy; obtain ⟨t,_,yt⟩ := (good.row lf).1 y m; exact yt.definition_of_grouped gy
    obtain ⟨t,asked,one,run⟩ := Runs.step run
    have one : s.symbol i' = .ok (t,asked) := one
    obtain ⟨sym_,defines⟩ := sim.defines (l := {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}}) rfl rfl hj at_
    obtain ⟨keeps,passes,asks⟩ := symbol_exact one reading rfl sym_ seen
    have go : Runs t (pool.take asked).1 ((pool.take asked).2 ++ (reads (g.file f) (i'+1) ++ work)) r := run
    -- What is left to read, once the parse has moved on.
    have moved : ∀ {u : View}, u.stack = outer ++ [(f,k+1)] → Work g rest u.stack.reverse (reads (g.file f) (i'+1) ++ work) := by
      intro u e; rw [e]; simpa using Work.file (by rw [after]; exact tail_) more
    unfold View.next at chosen ⊢
    rw [row] at chosen ⊢
    have front : v.stack.dropLast ++ [(f,k+1)] = outer ++ [(f,k+1)] := by simp [is]
    simp only [front] at chosen ⊢
    rw [← x_.spells] at keeps asks
    rw [← x_.weak] at keeps passes asks
    -- A symbol that needs nothing more.
    have close : ∀ {u : View} {t : Loading}, Sim g late turn left u t pool → u.stack = v.stack → (u.members = v.members ∧ u.parsed = v.parsed) →
        (x.definition = true → u.settled x ∨ ∃ e ∈ outer, g.w.leaves e x ∧ u.Before e.1 f) →
        (∀ b, x.definition = true → u.parsed[b]? = some f →
          (∀ sy, (seenOf (g.file f))[k]? = some sy → ∀ z ∈ groupsOf (g.file f) sy, t.groups[z]? = some b) →
          u.settled x ∧ ∀ f', u.state[x.id]? = some (.defined f' true) → f ≠ f' → (x.id,f') ∈ u.first ∨ Ended u.listed f' f) → Runs t pool (reads (g.file f) (i'+1) ++ work) r →
        At g late turn left begun rest r {u with stack := outer ++ [(f,k+1)]} := by
      intro u t su e1 e2 counts fresh run
      exact ⟨_,_,_,su.advance (e1.trans is) row counts grouped fresh,moved rfl,run,⟨by rw [show ({u with stack := outer ++ [(f,k+1)]} : View).members = v.members from e2.1]; exact calm.quiet,
        by rw [show ({u with stack := outer ++ [(f,k+1)]} : View).members = v.members from e2.1,show ({u with stack := outer ++ [(f,k+1)]} : View).parsed = v.parsed from e2.2]; exact calm.arrived,
        by rw [show ({u with stack := outer ++ [(f,k+1)]} : View).parsed = v.parsed from e2.2]; exact calm.early⟩⟩
    -- A symbol that refers to its name.
    have ask : ∀ {u : View}, Sim g late turn left u s pool → u.stack = v.stack → (u.members = v.members ∧ u.parsed = v.parsed) →
        (x.definition = true → u.settled x ∨ ∃ e ∈ outer, g.w.leaves e x ∧ u.Before e.1 f) →
        (∀ b, x.definition = true → u.parsed[b]? = some f →
          (∀ sy, (seenOf (g.file f))[k]? = some sy → ∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some b) →
          u.settled x ∧ ∀ f', u.state[x.id]? = some (.defined f' true) → f ≠ f' → (x.id,f') ∈ u.first ∨ Ended u.listed f' f) → 
        Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i') = false → x.weak = false →
        (View.referred g.w {u with stack := outer ++ [(f,k+1)]} x.id).unselected = [] →
        At g late turn left begun rest r (View.referred g.w {u with stack := outer ++ [(f,k+1)]} x.id) := by
      intro u su e1 e2 counts fresh no strong chosen
      refine (su.advance (e1.trans is) row counts grouped fresh).refer good lt chosen (moved rfl) (wanted := s.wanted.insertIfNew (g.spell x.id) (j,i')) ?_
        ⟨by rw [show ({u with stack := outer ++ [(f,k+1)]} : View).members = v.members from e2.1]; exact calm.quiet,
        by rw [show ({u with stack := outer ++ [(f,k+1)]} : View).members = v.members from e2.1,show ({u with stack := outer ++ [(f,k+1)]} : View).parsed = v.parsed from e2.2]; exact calm.arrived,
        by rw [show ({u with stack := outer ++ [(f,k+1)]} : View).parsed = v.parsed from e2.2]; exact calm.early⟩
      intro t' asked' e
      have := asks no strong
      rw [e] at this; cases this; exact go
    by_cases defs : x.definition = true
    · rw [ite_eq_left defs] at chosen ⊢
      have isdef : isDefinition sy = true := by rw [← x_.definition]; exact defs
      obtain ⟨y,at_id⟩ : ∃ y, v.state[x.id]? = some y := ⟨_,List.getElem?_eq_getElem (sim.size.symm ▸ lt)⟩
      have same := sim.names x.id y at_id
      have same_row := same_row (by rw [row]; rfl)
      -- A copy that gives way has not been taken by anyone.
      have gone : ∀ {P : Prop}, Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i') = false →
          ∀ b, x.definition = true → v.parsed[b]? = some f →
          (∀ sy, (seenOf (g.file f))[k]? = some sy → ∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some b) → P := by
        intro P no b _ hb all
        have : b = j := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hb).1 sim.once).mp (hb.trans hj.symm)
        subst this
        rw [defines.mpr ⟨isdef,all sy same_row⟩] at no
        cases no
      -- The Lean linker takes the definition too.
      have takes : ¬v.settled x → ∀ {u : View}, Sim g late turn left u s pool → u.stack = v.stack → (u.members = v.members ∧ u.parsed = v.parsed) → u.state = v.state →
          (g.known s x.id).row = none → ((g.known s x.id).supplied.isSome = true → x.weak = false) →
          (∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some j) →
          At g late turn left begun rest r {u with state := v.state.set x.id (.defined f x.weak), stack := outer ++ [(f,k+1)]} := by
        intro unsettled u su e1 e2 e3 none_ strong all
        obtain ⟨rfl,⟨rfl,_⟩ | ⟨_,no⟩⟩ := keeps (defines.mpr ⟨isdef,all⟩)
        · have holds : g.Holds u.parsed u.listed u.stack u.first s.groups (some (j,i')) x.id (.defined f x.weak) := by
            refine ⟨fun f' e => ?_,fun f' e => ?_,fun f' m => ?_,fun f' e b e' k' ne read => ?_⟩
            · simp only [Seen.defined.injEq] at e
              obtain ⟨rfl,w⟩ := e
              exact ⟨j,i',sy,rfl,by rw [e2.2]; exact hj,at_,by rw [← x_.weak]; exact w⟩
            · simp only [Seen.defined.injEq] at e
              exact ⟨f,by rw [e2.2]; exact List.mem_of_getElem? hj,x,List.mem_of_getElem? row,rfl,defs,e.2⟩
            · exact ((su.holds x.id y (by rw [e3]; exact at_id)).noted f' m).elim
                (fun c => absurd (.inl ⟨f',true,by rw [at_id,c]⟩) unsettled) .inr
            · simp only [Seen.defined.injEq] at e
              obtain ⟨rfl,w⟩ := e
              obtain ⟨x',row',id',d'⟩ := read.row
              exfalso
              rcases su.counted _ _ _ _ read x' row' with ⟨a,b,c⟩ | ⟨_,c⟩
              · rw [e3,id'] at c; exact unsettled (.inl ⟨a,b,c⟩)
              · rw [e3,id'] at c; exact unsettled (.inr ⟨w,c⟩)
          have := su.learn (id := x.id) (x := .defined f x.weak) (k := {g.known s x.id with row := some (j,i'), supplied := none}) (wanted := s.wanted)
            good lt (by simp [Matches]) rfl (by intro _; simp [Known.found]) (by intro e; cases e) (by intro e; cases e)
            (by intro y yi _; refine .inl ⟨f,x.weak,?_⟩; simp only [yi]; rw [List.getElem?_set]; simp [e3,sim.size,lt]) holds
          have now : (u.state.set x.id (.defined f x.weak))[x.id]? = some (.defined f x.weak) := by simp [e3,sim.size,lt]
          have := close this e1 e2 (fun _ => .inl (.inl ⟨f,x.weak,now⟩))
            (fun _ _ _ _ => ⟨.inl ⟨f,x.weak,now⟩,fun f' e ne => by simp only [now,Option.some.injEq,Seen.defined.injEq] at e; exact absurd e.1 ne⟩) go
          simpa only [e3] using this
        · have := no none_
          rw [strong this.1] at this; cases this.2
      have firsts : ¬v.settled x → (g.known s x.id).row = none → ((g.known s x.id).supplied.isSome = true → x.weak = false) →
          (View.defined g.w {v with stack := outer ++ [(f,k+1)]} f x).unselected = [] →
          At g late turn left begun rest r (View.defined g.w {v with stack := outer ++ [(f,k+1)]} f x) := by
        intro unsettled none_ strong chosen
        unfold View.defined at chosen ⊢
        by_cases c : x.grouped = true ∧ 1 < ({v with stack := outer ++ [(f,k+1)]} : View).stack.length
        · rw [ite_eq_left c] at chosen ⊢
          have sc : View.scanned g.w {v with stack := outer ++ [(f,k+1)]} = {v.scanned g.w with stack := outer ++ [(f,k+1)]} := by
            simp [View.scanned,is]
          simp only [sc] at chosen ⊢
          cases b : ((v.scanned g.w).claimed x.id).any (· ≠ f) with
          | true =>
            rw [b] at chosen
            simp only [ite_true] at chosen ⊢
            obtain ⟨c',hc,ne⟩ := (show ∃ c', (v.scanned g.w).claimed x.id = some c' ∧ c' ≠ f by
              cases e : (v.scanned g.w).claimed x.id with
              | none => rw [e] at b; cases b
              | some c' => rw [e] at b; exact ⟨c',rfl,by simpa using b⟩)
            obtain ⟨⟨z,mz,off⟩,counts⟩ := sim.dropped good is hj row x_ sy_ c.1 hc ne
            have no : Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i') = false := by
              rw [Bool.eq_false_iff]; intro d; exact off ((defines.mp d).2 z mz)
            cases w : x.weak with
            | true =>
              simp only [w,ite_true] at chosen ⊢
              obtain ⟨rfl,rfl⟩ := passes no w
              exact close sim.scan rfl ⟨rfl,rfl⟩ (fun _ => counts) (gone no) go
            | false =>
              simp only [w,Bool.false_eq_true,ite_false] at chosen ⊢
              exact ask sim.scan rfl ⟨rfl,rfl⟩ (fun _ => counts) (gone no) no w chosen
          | false =>
            simp only [Bool.false_eq_true,ite_false]
            exact takes unsettled sim.scan rfl ⟨rfl,rfl⟩ rfl none_ strong (sim.stays good is hj row x_ sy_ unsettled (sim.alone is b))
        · rw [ite_eq_right c]
          refine takes unsettled (u := v) sim rfl ⟨rfl,rfl⟩ rfl none_ strong ?_
          by_cases gr : x.grouped = true
          · have : outer = [] := by
              refine List.length_eq_zero_iff.mp (by_contra fun h => c ⟨gr,?_⟩)
              simp only [List.length_append,List.length_singleton]
              omega
            exact sim.stays good is hj row x_ sy_ unsettled (by rw [this]; simp)
          · intro z m; exact absurd (x_.grouped.mpr ⟨z,m⟩) gr
      rw [at_id] at chosen ⊢
      cases y with
      | absent => exact firsts (settled_set rfl (by rw [at_id]; rfl)) same.1 (by rw [same.2.1]; simp) chosen
      | undefined => exact firsts (settled_set rfl (by rw [at_id]; rfl)) same.1 (by rw [same.2.1]; simp) chosen
      | provided =>
        simp only at chosen ⊢
        cases w : x.weak with
        | true =>
          simp only [w,ite_true] at chosen ⊢
          have : t = s ∧ asked = [] := by
            cases d : Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i') with
            | false => exact passes d w
            | true =>
              obtain ⟨e,⟨_,no⟩ | ⟨e',_⟩⟩ := keeps d
              · have := no.1 same.1 same.2; rw [w] at this; cases this
              · exact ⟨e',e⟩
          obtain ⟨rfl,rfl⟩ := this
          exact close sim rfl ⟨rfl,rfl⟩ (fun _ => .inl (.inr ⟨w,at_id⟩)) (fun _ _ _ _ => ⟨.inr ⟨w,at_id⟩,fun f' e => by rw [at_id] at e; cases e⟩) go
        | false =>
          simp only [w,Bool.false_eq_true,ite_false] at chosen ⊢
          refine firsts ?_ same.1 (fun _ => w) chosen
          rintro (⟨_,_,e⟩ | ⟨e,_⟩)
          · rw [at_id] at e; cases e
          · rw [w] at e; cases e
      | defined old oldweak =>
        simp only at chosen ⊢
        have known_ : (g.known s x.id).row.isSome = true := same
        obtain ⟨a,b,seen_,is_,which⟩ : ∃ a b, v.state.set x.id (.defined a b) = (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).state ∧
            (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak) =
              {v with state := v.state.set x.id (.defined a b), stack := outer ++ [(f,k+1)],
                      first := (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first} ∧
            (x.weak = false ∧ b = false ∨ (oldweak = true → x.weak = true) ∧ a = old ∧ b = oldweak) := by
          unfold View.redefined
          by_cases c : oldweak = true ∧ x.weak = false
          · exact ⟨f,false,by simp [c],by simp [c],.inl ⟨c.2,rfl⟩⟩
          · exact ⟨old,oldweak,by simp only [ite_eq_right c]; exact set_same at_id,by simp only [ite_eq_right c,set_same at_id],
              .inr ⟨fun o => by cases w : x.weak with | true => rfl | false => exact absurd ⟨o,w⟩ c,rfl,rfl⟩⟩
        have first_ : (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first =
            if v.progress[old]? = some .Open then v.first ++ [(x.id,old)] else v.first := rfl
        have more_ : ∀ p ∈ (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first, p ∈ v.first ∨ p = (x.id,old) := by
          intro p m
          rw [first_] at m
          split at m
          · simpa using m
          · exact .inl m
        have all_ : ∀ p ∈ v.first, p ∈ (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first := by
          intro p m
          rw [first_]
          split
          · exact List.mem_append_left _ m
          · exact m
        have there_ : ∀ p ∈ (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first, p.2 ∈ v.parsed := by
          intro p m
          rw [first_] at m
          split at m
          · rename_i open_
            rcases List.mem_append.mp m with m | m
            · exact sim.notes p m
            · rw [List.mem_singleton.mp m]
              have lt := (List.getElem?_eq_some_iff.mp open_).1
              rw [sim.progress] at lt
              exact Classical.not_not.mp fun c => by have := (sim.fresh old lt).mpr c; rw [open_] at this; cases this
          · exact sim.notes p m
        have before := sim.holds x.id _ at_id
        have here : x.weak = false → g.Strong v.parsed x.id := fun w => ⟨f,List.mem_of_getElem? hj,x,List.mem_of_getElem? row,rfl,defs,w⟩
        have holds : ∀ row', (b = true → row' = (g.known s x.id).row) → g.Holds v.parsed v.listed v.stack
            (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first s.groups row' x.id (.defined a b) := by
          intro row' same'
          refine ⟨fun f' e => ?_,fun f' e => ?_,fun f' m => ?_,fun f' e b' e' k' ne read => ?_⟩
          · simp only [Seen.defined.injEq] at e
            obtain ⟨rfl,eb⟩ := e
            rcases which with ⟨_,no⟩ | ⟨_,rfl,eo⟩
            · rw [no] at eb; cases eb
            · rw [same' eb]; exact before.weakly a (by rw [← eo,eb])
          · simp only [Seen.defined.injEq] at e
            rcases which with ⟨w,_⟩ | ⟨_,rfl,eo⟩
            · exact here w
            · exact before.strongly a (by rw [← eo,e.2])
          · have old_ : Seen.defined old oldweak = .defined f' true ∨ g.Strong v.parsed x.id := by
              rcases more_ _ m with m | m
              · exact before.noted f' m
              · cases m
                cases o : oldweak with
                | true => exact .inl rfl
                | false => exact .inr (before.strongly old (by rw [o]))
            rcases old_ with o | o
            · simp only [Seen.defined.injEq] at o
              rcases which with ⟨w,_⟩ | ⟨_,e1,e2⟩
              · exact .inr (here w)
              · exact .inl (by rw [e1,e2,o.1,o.2])
            · exact .inr o
          · simp only [Seen.defined.injEq] at e
            obtain ⟨rfl,eb⟩ := e
            rcases which with ⟨_,no⟩ | ⟨_,rfl,eo⟩
            · rw [no] at eb; cases eb
            · exact (before.earlier a (by rw [← eo,eb]) b' e' k' ne read).imp (all_ _) (fun x => x)
        rw [is_] at chosen ⊢
        have su := sim.relabel (c := a) (d := b) (first := (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first) at_id
          (fun p m => (more_ p m).imp (fun x => x) (fun e => by rw [e])) all_ there_ (holds _ fun _ => rfl)
        have now : (v.state.set x.id (.defined a b))[x.id]? = some (.defined a b) := by simp [sim.size,lt]
        have settled : x.definition = true → View.settled ({v with state := v.state.set x.id (.defined a b), first := (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first} : View) x ∨
            ∃ e ∈ outer, g.w.leaves e x ∧ View.Before ({v with state := v.state.set x.id (.defined a b), first := (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first} : View) e.1 f :=
          fun _ => .inl (.inl ⟨a,b,now⟩)
        have fresh : ∀ b_, x.definition = true → v.parsed[b_]? = some f →
            (∀ sy, (seenOf (g.file f))[k]? = some sy → ∀ z ∈ groupsOf (g.file f) sy, s.groups[z]? = some b_) →
            View.settled ({v with state := v.state.set x.id (.defined a b), first := (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first} : View) x ∧
            ∀ f', (v.state.set x.id (.defined a b))[x.id]? = some (.defined f' true) → f ≠ f' →
              (x.id,f') ∈ (View.redefined {v with stack := outer ++ [(f,k+1)]} f x old oldweak).first ∨ Ended v.listed f' f := by
          intro _ _ _ _
          refine ⟨.inl ⟨a,b,now⟩,fun f' e _ => ?_⟩
          rw [now] at e
          simp only [Option.some.injEq,Seen.defined.injEq] at e
          obtain ⟨rfl,eb⟩ := e
          rcases which with ⟨_,no⟩ | ⟨_,rfl,eo⟩
          · rw [no] at eb; cases eb
          · obtain ⟨_,_,_,_,p,_⟩ := before.weakly a (by rw [← eo,eb])
            rw [first_]
            by_cases o : v.progress[a]? = some .Open
            · rw [ite_eq_left o]; exact .inl (by simp)
            · have m := (sim.ended a (List.mem_of_getElem? p)).resolve_left o
              obtain ⟨l1,l2,e⟩ := List.append_of_mem m
              have no := sim.reads (f,k) (by rw [is]; simp)
              exact .inr ⟨l1,l2,e,fun c => no (e ▸ List.mem_append_left _ c)⟩
        cases d : Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i') with
        | true =>
          obtain ⟨rfl,⟨rfl,_,strong_⟩ | ⟨rfl,_⟩⟩ := keeps d
          · have now_strong : b = false := by
              have w := strong_ known_
              rcases which with ⟨_,e⟩ | ⟨e1,_,e2⟩
              · exact e
              · rw [e2]; cases o : oldweak with
                | false => rfl
                | true => rw [e1 o] at w; cases w
            have := su.learn (id := x.id) (x := .defined a b) (k := {g.known s x.id with row := some (j,i'), supplied := none}) (wanted := s.wanted)
              good lt (by simp [Matches]) rfl (by intro _; simp [Known.found]) (by intro e; cases e) (by intro e; cases e)
              (by intro y yi _; exact .inl ⟨a,b,by simp only [yi]; rw [set_same now]; exact now⟩)
              (holds _ fun e => by rw [now_strong] at e; cases e)
            simp only [set_same now] at this
            exact close this rfl ⟨rfl,rfl⟩ settled fresh go
          · exact close su rfl ⟨rfl,rfl⟩ settled fresh go
        | false =>
          cases w : x.weak with
          | true =>
            obtain ⟨rfl,rfl⟩ := passes d w
            exact close su rfl ⟨rfl,rfl⟩ settled fresh go
          | false =>
            have quiet_ : ∀ {u : View}, u.state[x.id]? = some (.defined a b) → View.referred g.w u x.id = u := by
              intro u e; unfold View.referred; rw [ite_eq_left (by rw [e]; rfl)]
            have := ask su rfl ⟨rfl,rfl⟩ settled fresh d w
            rw [quiet_ now] at this
            exact this chosen
    · rw [ite_eq_right defs] at chosen ⊢
      have no : Link.defines {options := {}, files := s.files, listed := [], direct := [], groups := s.groups, chosen := {}} (j,i') = false := by
        rw [Bool.eq_false_iff]; intro d; exact defs (x_.definition.trans (defines.mp d).1)
      cases w : x.weak with
      | true =>
        simp only [w,ite_true] at chosen ⊢
        obtain ⟨rfl,rfl⟩ := passes no w
        exact close sim rfl ⟨rfl,rfl⟩ (fun e => absurd e defs) (fun _ e => absurd e defs) go
      | false =>
        simp only [w,Bool.false_eq_true,ite_false] at chosen ⊢
        exact ask sim rfl ⟨rfl,rfl⟩ (fun e => absurd e defs) (fun _ e => absurd e defs) no w chosen

/-! ## Whole parses -/

/-- `unselected` only grows, and what was begun stays so. -/
structure Grows (v v' : View) : Prop where
  chosen : v'.unselected = [] → v.unselected = []
  begun : ∀ f : Nat, v.progress[f]? ≠ some .Unplaced → v'.progress[f]? ≠ some .Unplaced

theorem Grows.same {v v' : View} (a : v'.unselected = v.unselected := by rfl) (b : v'.progress = v.progress := by rfl) : Grows v v' :=
  ⟨fun e => a ▸ e,fun _ m => b ▸ m⟩

theorem Grows.then {a b c : View} (h : Grows a b) (k : Grows b c) : Grows a c := ⟨fun e => h.chosen (k.chosen e),fun f m => k.begun f (h.begun f m)⟩

theorem set_begun {l : List load_order.Parse} {f k : Nat} {x : load_order.Parse} (ne : x ≠ .Unplaced) (h : l[f]? ≠ some .Unplaced) :
    (l.set k x)[f]? ≠ some .Unplaced := by
  rw [List.getElem?_set]
  split
  · split
    · simpa using ne
    · simp
  · exact h

theorem begun_grows (v : View) (f : Nat) : Grows v (v.begun f) := by
  refine ⟨fun e => by rw [(View.begun_lists _ _).1] at e; exact e,fun e m => ?_⟩
  unfold View.begun
  split
  · exact set_begun (by simp) m
  · exact m

theorem begun_begins (v : View) (f : Nat) : (v.begun f).progress[f]? ≠ some .Unplaced := by
  unfold View.begun
  split
  · simp only [List.getElem?_set,ite_true]
    split <;> simp
  · assumption

theorem extracted_grows (w : World) (v : View) (m id : Nat) : Grows v (v.extracted w m id) := by
  unfold View.extracted
  split
  · exact .same
  · simp only
    split
    · exact .then .same (begun_grows _ _)
    · exact ⟨by simp,fun _ m => m⟩

theorem referred_grows (w : World) (v : View) (id : Nat) : Grows v (v.referred w id) := by
  unfold View.referred
  split
  · exact .same
  · simp only
    split
    · exact .same
    · split
      · exact .then .same (extracted_grows w {v with state := v.state.set id .undefined} _ _)
      all_goals exact .same

theorem defined_grows (w : World) (v : View) (f : Nat) (x : Sym) : Grows v (v.defined w f x) := by
  unfold View.defined
  split
  · simp only
    split
    · split
      · exact .same
      · exact .then .same (referred_grows w (v.scanned w) x.id)
    · exact .same
  · exact .same

theorem ended_grows (v : View) (f : Nat) : Grows v (v.ended f) := by
  refine ⟨fun e => e,fun e m => ?_⟩
  exact set_begun (by simp) m

theorem next_grows (w : World) (v : View) (f k : Nat) : Grows v (v.next w f k) := by
  unfold View.next
  split
  · exact ended_grows v f
  · simp only
    split
    · split
      · exact .same
      · split
        · exact .same
        · exact .then .same (defined_grows w _ f _)
      · exact .then .same (defined_grows w _ f _)
    · split
      · exact .same
      · exact .then .same (referred_grows w _ _)

theorem Drains.grows {w : World} {v v' : View} (h : Drains w v v') : Grows v v' := by
  induction h with
  | done => exact .same
  | next _ _ ih => exact (next_grows w _ _ _).then ih

theorem At.drain {g : Setting} {late turn left begun rest r} {v v' : View} (h : At g late turn left begun rest r v) (good : g.Good)
    (run : Drains g.w v v') (chosen : v'.unselected = []) : At g late turn left begun rest r v' ∧ v'.stack = [] := by
  induction run with
  | done empty => exact ⟨h,empty⟩
  | next top rest ih => exact ih (h.next good top (rest.grows.chosen chosen)) chosen

/-- Between two inputs nothing is being read. -/
def Idle (g : Setting) (late : Bool) (turn : Nat) (left : List Nat) (begun : Nat) (rest : List Task) (r : Loading × Pool Task) (v : View) : Prop :=
  v.stack = [] ∧ ∃ s pool, Sim g late turn left v s pool ∧ Runs s pool rest r ∧ Calm g turn left begun v

theorem At.idle {g : Setting} {late turn left begun rest r} {v : View} (h : At g late turn left begun rest r v ∧ v.stack = []) :
    Idle g late turn left begun rest r v := by
  obtain ⟨⟨s,pool,work,sim,w_,run,calm⟩,empty⟩ := h
  rw [empty] at w_
  cases w_
  exact ⟨empty,s,pool,sim,run,calm⟩

/-! ## Libraries -/

/-- What the Lean linker learns about a name that no file mentions doesn't matter. -/
theorem Sim.stray {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {z : String} {k : Known} (strange : g.Strange z)
    (none_ : k.member = none) : Sim g late turn left v {s with names := s.names.insert z k} pool := by
  have same : ∀ id, id < g.names → g.known {s with names := s.names.insert z k} id = g.known s id := by
    intro id lt
    simp only [Setting.known,Std.HashMap.getD_insert]
    exact ite_eq_right (by simpa using (strange id lt).symm)
  have below : ∀ i y, v.state[i]? = some y → i < g.names := fun i y e => h.size ▸ (List.getElem?_eq_some_iff.mp e).1
  constructor
  case names => intro id x e; rw [same id (below id x e)]; exact h.names id x e
  case holds => intro id x e; rw [same id (below id x e)]; exact h.holds id x e
  case strange =>
    intro z' e
    simp only [Std.HashMap.getD_insert]
    split
    · exact none_
    · exact h.strange z' e
  case supplier => intro id m lt e; rw [same id lt] at e; exact h.supplier id m lt e
  case offers =>
    intro id m p o l f
    have lt := (good.defined m id ((good.provider id m).mp p).1).1
    rw [same id lt] at f ⊢; exact h.offers id m p o l f
  case loads => intro id m e p; rw [same id (below id _ e)] at p; exact h.loads id m e p
  case lates => intro id m lt e p; rw [same id lt] at e p; exact h.lates id m lt e p
  all_goals first | exact h.stopped | exact h.lates | exact h.size | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool |
    exact h.progress | exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns | exact h.pending |
    exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem supply_sim {g : Setting} {late turn left begun rest r} (good : g.Good) {items : List (Option Nat × String × Supplied)} : ∀ {v : View},
    (∀ i ∈ items, g.Named i.1 i.2.1) → Idle g late turn left begun ((items.map fun i => .supply i.2.1 i.2.2) ++ rest) r v →
    Idle g late turn left begun rest r {v with state := (items.filterMap (·.1)).foldl provide v.state} := by
  induction items with
  | nil => intro v _ h; exact h
  | cons j items ih =>
    rintro v ids ⟨empty,s,pool,sim,run,calm⟩
    obtain ⟨t,asked,one,run⟩ := Runs.step run
    obtain ⟨number,z,what⟩ := j
    have named := ids _ (List.mem_cons_self ..)
    have ids' := fun j m => ids j (List.mem_cons_of_mem _ m)
    simp only [Loading.step,Loading.supply] at one
    cases number with
    | none =>
      have none_ := sim.strange z named
      rw [List.filterMap_cons_none rfl]
      split at one
      · cases one; exact ih ids' ⟨empty,s,pool,sim,run,calm⟩
      · cases one; exact ih ids' ⟨empty,_,pool,sim.stray (k := {s.names.getD z {} with supplied := some what}) good named none_,run,calm⟩
    | some id =>
    obtain ⟨lt,rfl⟩ := named
    rw [show List.filterMap (·.1) ((some id,g.spell id,what)::items) = id::items.filterMap (·.1) from rfl]
    let i : Nat × Supplied := (id,what)
    change (Except.ok (if (s.names.getD (g.spell i.1) {}).found then s else _,[]) : Result _) = _ at one
    obtain ⟨y,at_⟩ : ∃ y, v.state[i.1]? = some y := ⟨_,List.getElem?_eq_getElem (sim.size.symm ▸ lt)⟩
    have same := sim.names i.1 y at_
    have found := same.found
    unfold Setting.known at found same
    refine ih (v := {v with state := provide v.state i.1}) ids' ?_
    by_cases done_ : y.done = true
    · rw [found,ite_eq_left done_] at one
      cases one
      have : provide v.state i.1 = v.state := by
        unfold provide; rw [at_]
        cases y with
        | defined => rfl
        | provided => exact set_same at_
        | _ => cases done_
      rw [this]
      exact ⟨empty,s,pool,sim,run,calm⟩
    · rw [found,ite_eq_right done_] at one
      cases one
      have : provide v.state i.1 = v.state.set i.1 .provided := by
        unfold provide; rw [at_]; cases y <;> first | rfl | exact absurd rfl done_
      rw [this]
      have row : (s.names.getD (g.spell i.1) {}).row = none := by cases y <;> first | exact same.1 | exact absurd rfl done_
      exact ⟨empty,_,_,sim.learn (x := .provided) (k := {s.names.getD (g.spell i.1) {} with supplied := some i.2}) (wanted := s.wanted) good lt
        ⟨row,rfl⟩ rfl (by simp [Known.found]) (by intro e; cases e) (by intro e; cases e)
        (fun y yi e => absurd e (settled_set yi (by rw [at_]; simpa using done_)))
        ((sim.holds i.1 y at_).other (by simpa using done_) (by simp)),run,⟨calm.quiet,calm.arrived,calm.early⟩⟩

/-! ## Archive members -/

/-- Between two inputs, the names that a loaded member defines have a definition. -/
theorem Sim.loaded_defines {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good)
    (arrived : ∀ m, v.members[m]? = some .Extracted → ∃ f, g.w.member m = some f ∧ f ∈ v.parsed) (empty : v.stack = []) {m id : Nat} (gone : v.members[m]? = some .Extracted)
    (defines : id ∈ g.w.definitions m) : (v.state[id]?).any Seen.done = true := by
  obtain ⟨f,o,mem⟩ := arrived m gone
  obtain ⟨file,_,lf⟩ := good.member m f o
  have ⟨lt,lm⟩ := good.defined m id defines
  have : g.spell id ∈ ((seenOf (g.member m)).filter isDefinition).map (·.name) := by
    rw [← good.definitions m lm]; exact List.mem_map_of_mem defines
  obtain ⟨sy,ms,name_⟩ := List.mem_map.mp this
  obtain ⟨ms,d⟩ := List.mem_filter.mp ms
  rw [← file] at ms
  obtain ⟨x,mx,x_⟩ := (good.row lf).2 sy ms
  have id_ : x.id = id := good.distinct _ _ (good.ids f lf x mx) lt (by rw [x_.spells,name_])
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mx
  rcases h.settled f mem i x hi (by rw [x_.definition]; exact d) (by rw [empty]; simp) with a | ⟨e,me,_⟩
  · rcases a with ⟨a,b,e⟩ | ⟨_,e⟩ <;> rw [← id_,e] <;> rfl
  · rw [empty] at me; cases me

/-- A name that has been offered already, or needs nothing more. -/
theorem Sim.pass {g : Setting} {late turn id left v s pool} (h : Sim g late turn (id::left) v s pool)
    (known : ∀ m, m+1 = turn → g.w.provider id = some m → (g.known s id).found = false → (g.known s id).member = some (g.place m)) :
    Sim g late turn left v s pool := by
  constructor
  case offers =>
    intro i m p o l f
    by_cases c : i = id ∧ m+1 = turn
    · obtain ⟨rfl,c⟩ := c; exact known m c p f
    · refine h.offers i m p o (fun e => ?_) f
      rw [List.mem_cons,not_or]
      exact ⟨fun e' => c ⟨e',e⟩,l e⟩
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool |
    exact h.progress | exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns | exact h.supplier |
    exact h.pending | exact h.loads | exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

/-- A member is the first to offer a name. -/
theorem Sim.offer {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) (good : g.Good) {id m : Nat} (lt : id < g.names)
    (first : g.w.provider id = some m) (offered : v.offered m) (loads : v.state[id]? = some .undefined → v.members[m]? = some .Extracted)
    {l : Bool} {stopped : Option Nat} (lates : l = true → v.members[m]? = some .Extracted)
    (stops : ∀ m', stopped = some (g.place m') → v.members[m']? = some .Extracted) :
    Sim g late turn left v {s with names := s.names.insert (g.spell id) {g.known s id with member := some (g.place m), late := l}, stopped} pool := by
  have other : ∀ i, i < g.names → i ≠ id → g.known {s with names := s.names.insert (g.spell id) {g.known s id with member := some (g.place m), late := l}, stopped} i = g.known s i := by
    intro i li ne
    simp only [Setting.known,Std.HashMap.getD_insert]
    rw [ite_eq_right]
    simp only [beq_iff_eq]
    exact fun e => ne (good.distinct _ _ li lt e.symm)
  have here : g.known {s with names := s.names.insert (g.spell id) {g.known s id with member := some (g.place m), late := l}, stopped} id = {g.known s id with member := some (g.place m), late := l} := by
    simp [Setting.known]
  have below : ∀ i y, v.state[i]? = some y → i < g.names := fun i y e => h.size ▸ (List.getElem?_eq_some_iff.mp e).1
  constructor
  case names =>
    intro i y e
    by_cases c : i = id
    · subst c; rw [here]; have := h.names i y e; cases y <;> exact this
    · rw [other i (below i y e) c]; exact h.names i y e
  case holds =>
    intro i y e
    by_cases c : i = id
    · subst c; rw [here]; exact h.holds i y e
    · rw [other i (below i y e) c]; exact h.holds i y e
  case strange =>
    intro z e
    simp only [Std.HashMap.getD_insert]
    rw [ite_eq_right (by simpa using e id lt)]
    exact h.strange z e
  case supplier =>
    intro i m' li e
    by_cases c : i = id
    · subst c; rw [here] at e; cases e; exact ⟨m,rfl,first,offered⟩
    · rw [other i li c] at e; exact h.supplier i m' li e
  case offers =>
    intro i m' p o l f
    have li := (good.defined m' i ((good.provider i m').mp p).1).1
    by_cases c : i = id
    · subst c; rw [here]; rw [p] at first; cases first; rfl
    · rw [other i li c] at f ⊢; exact h.offers i m' p o l f
  case loads =>
    intro i m' e p
    by_cases c : i = id
    · subst c; rw [here] at p; cases good.apart _ _ (Option.some.inj p); exact loads e
    · rw [other i (below i _ e) c] at p; exact h.loads i m' e p
  case stopped => exact stops
  case lates =>
    intro i m' li e p
    by_cases c : i = id
    · subst c; rw [here] at e p; cases good.apart _ _ (Option.some.inj p); exact lates e
    · rw [other i li c] at e p; exact h.lates i m' li e p
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool |
    exact h.progress | exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns |
    exact h.pending | exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

/-- A member begins to offer its names. -/
theorem Sim.lazy {g : Setting} {late turn v s pool} (h : Sim g late turn [] v s pool) (good : g.Good) (lt : turn < g.w.positions.length) :
    Sim g late (turn+1) (g.w.definitions turn) ({v with members := v.members.set turn .Lazy} : View) s pool := by
  have lt' : turn < v.members.length := h.members ▸ lt
  have at_ : ∀ i, (v.members.set turn .Lazy)[i]? = if i = turn then some .Lazy else v.members[i]? := by
    intro i
    rw [List.getElem?_set]
    by_cases e : turn = i
    · subst e; simp [lt']
    · simp [e,Ne.symm e]
  have early : ¬v.offered turn := fun o => by have := (h.turns turn lt).mp o; omega
  have ⟨e1,e2⟩ := not_or.mp early
  have offered : ∀ i, View.offered ({v with members := v.members.set turn .Lazy} : View) i ↔ i = turn ∨ v.offered i := by
    intro i
    simp only [View.offered,at_ i]
    by_cases e : i = turn
    · subst e; simp
    · simp [e]
  have loaded : ∀ i : Nat, v.members[i]? = some load_order.Member.Extracted → (v.members.set turn .Lazy)[i]? = some load_order.Member.Extracted := by
    intro i e
    rw [at_ i,ite_eq_right (by rintro rfl; exact e2 e)]; exact e
  constructor
  case members => simpa using h.members
  case pool =>
    intro i li
    rw [h.pool i li]
    simp only [at_ i]
    by_cases e : i = turn
    · subst e; simp [e2]
    · simp only [e,ite_false]
  case loaded => intro f mem le; obtain ⟨i,a,b⟩ := h.loaded f mem le; exact ⟨i,a,loaded i b⟩
  case turns => intro i li; rw [offered i,h.turns i li]; omega
  case supplier => intro i n li e; obtain ⟨m',a,b,c⟩ := h.supplier i n li e; exact ⟨m',a,b,(offered m').mpr (.inr c)⟩
  case offers =>
    intro i m' p o l f
    by_cases c : m' = turn
    · subst c; exact absurd ((good.provider i m').mp p).1 (l rfl)
    · exact h.offers i m' p (((offered m').mp o).resolve_left c) (by simp) f
  case pending =>
    intro i m' e p o
    have o := not_or.mp (fun c => o ((offered m').mpr c))
    simp only [at_ m',ite_eq_right o.1]
    exact h.pending i m' e p o.2
  case loads => intro i m' e p; exact loaded m' (h.loads i m' e p)
  case stopped => intro m' e; exact loaded m' (h.stopped m' e)
  case lates => intro i m' li e p; exact loaded m' (h.lates i m' li e p)
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.names | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.progress |
    exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem OffersName.grows {w : World} {m : Nat} {pending : Bool} {v v' : View} {id : Nat} (h : OffersName w m pending v id v') : Grows v v' := by
  unfold OffersName at h
  split at h
  · exact (extracted_grows w v m id).then h.grows
  · rw [h]; exact Grows.same

theorem each_grows {T : Type} {step : View → T → View → Prop} (one : ∀ {v x v'}, step v x v' → Grows v v') {v v' : View} {l : List T} (h : Each step v l v') :
    Grows v v' := by
  induction h with
  | nil => exact Grows.same
  | cons a _ ih => exact (one a).then ih

theorem first_provider (w : World) (good : ∀ id m, w.provider id = some m ↔ id ∈ w.definitions m ∧ ∀ m' < m, id ∉ w.definitions m') {id m : Nat}
    (h : id ∈ w.definitions m) : ∃ m', m' ≤ m ∧ w.provider id = some m' := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases c : ∃ m' < m, id ∈ w.definitions m'
    · obtain ⟨m',l,h'⟩ := c
      obtain ⟨a,b,p⟩ := ih m' l h'
      exact ⟨a,by omega,p⟩
    · exact ⟨m,le_refl _,(good id m).mpr ⟨h,fun m' l h' => c ⟨m',l,h'⟩⟩⟩

/-- A member offers its names one after another. -/
theorem offers_sim {g : Setting} {m begun rest r} (good : g.Good) {pending : Bool} {ids : List Nat} : ∀ {v v' : View},
    (∀ id ∈ ids, id ∈ g.w.definitions m) →
    -- No name is waiting for this member, unless `pending` says so.
    (pending = false → v.members[m]? = some .Lazy → ∀ id, g.w.provider id = some m → v.state[id]? ≠ some .undefined) →
    (Sim' : v.stack = [] ∧ ∃ s pool, Sim g false (m+1) ids v s pool ∧ Runs s pool ((ids.map fun id => .offer (g.spell id) (g.place m)) ++ rest) r ∧
      (∀ m, v.members[m]? = some .Extracted → ∃ f, g.w.member m = some f ∧ f ∈ v.parsed) ∧ ∀ f ∈ v.parsed, f < g.w.eager → f < begun) →
    Each (OffersName g.w m pending) v ids v' → v'.unselected = [] → Idle g false (m+1) [] begun rest r v' := by
  induction ids with
  | nil =>
    rintro v v' _ _ ⟨empty,s,pool,sim,run,arrived,early⟩ each chosen
    cases each
    exact ⟨empty,s,pool,sim,run,⟨fun _ _ c => absurd rfl c,arrived,early⟩⟩
  | cons id ids ih =>
    rintro v v' member waits ⟨empty,s,pool,sim,run,arrived,early⟩ each chosen
    cases each with
    | cons offers more =>
    have chosen1 := (each_grows OffersName.grows more).chosen chosen
    have defines := member id (List.mem_cons_self ..)
    have ⟨lt,lm⟩ := good.defined m id defines
    have members' := fun i m' => member i (List.mem_cons_of_mem _ m')
    obtain ⟨t,asked,one,run⟩ := Runs.step run
    simp only [Loading.step,Loading.offer] at one
    obtain ⟨y,at_⟩ : ∃ y, v.state[id]? = some y := ⟨_,List.getElem?_eq_getElem (sim.size.symm ▸ lt)⟩
    have same := sim.names id y at_
    have found := same.found
    -- A name that is needed has no definition only if no member offered it before.
    have provider : (g.known s id).found = false → (g.known s id).member = none → g.w.provider id = some m := by
      intro f none_
      obtain ⟨m0,le,p⟩ := first_provider g.w good.provider defines
      rcases Nat.lt_or_eq_of_le le with l | rfl
      · have := sim.offers id m0 p ((sim.turns m0 (by omega)).mpr (by omega)) (by intro e; omega) f
        rw [none_] at this; cases this
      · exact p
    have fresh : y = .undefined → v.members[m]? = some .Lazy → (g.known s id).member = none := by
      rintro rfl lazy
      cases mem : (g.known s id).member with
      | none => rfl
      | some n =>
        obtain ⟨m0,rfl,b,_⟩ := sim.supplier id n lt mem
        have gone := sim.loads id m0 at_ mem
        have := sim.loaded_defines good arrived empty gone ((good.provider id m0).mp b).1
        rw [at_] at this; cases this
    -- A member that would not be asked again defines the name, and has been read.
    have again : (g.known s id).found = false → (g.known s id).member.isSome = true → (g.known s id).late = false := by
      intro f is
      by_contra c
      obtain ⟨n,mem⟩ := Option.isSome_iff_exists.mp is
      obtain ⟨m0,rfl,b,_⟩ := sim.supplier id n lt mem
      have := sim.loaded_defines good arrived empty (sim.lates id m0 lt (by simpa using c) mem) ((good.provider id m0).mp b).1
      rw [at_,Option.any_some,← found,f] at this; cases this
    unfold Setting.known at *
    unfold OffersName at offers
    split at offers
    · rename_i go
      obtain ⟨p,lazy,un⟩ := go
      rw [at_] at un; cases un
      have none_ := fresh rfl lazy
      have prov := provider (by rw [found]; rfl) none_
      rw [found,none_,ite_eq_right (by simp [Seen.done])] at one
      have ask : (if (s.names.getD (g.spell id) {}).needed = true then [g.place m] else []) = [g.place m] := ite_eq_left same.2.2
      rw [ask] at one
      cases one
      have there : pool.work? (g.place m) = some (Meaning.read (g.member m) false) := by rw [sim.pool m lm,ite_eq_right (by rw [lazy]; simp)]
      rw [taken there] at run
      have lt' := (List.getElem?_eq_some_iff.mp lazy).1
      have gone : (v.members.set m .Extracted)[m]? = some .Extracted := by simp [lt']
      have loaded := (sim.load good lazy).offer good lt prov (.inr gone) (fun _ => gone)
        (l := (s.names.getD (g.spell id) {}).needed || s.stopped == some (g.place m))
        (stopped := if (s.names.getD (g.spell id) {}).needed = true then some (g.place m) else s.stopped) (fun _ => gone)
        (by intro m' e; rw [ite_eq_left same.2.2] at e; cases good.apart _ _ (Option.some.inj e); exact gone)
      have loaded := loaded.pass (by intro m' e p f; rw [prov] at p; cases p; simp [Setting.known])
      have not_ : ¬v.members[m]? = some .Extracted := by rw [lazy]; simp
      have chosen2 := offers.grows.chosen chosen1
      have entered : At g false (m+1) ids begun ((ids.map fun id => .offer (g.spell id) (g.place m)) ++ rest) r (v.extracted g.w m id) := by
        unfold View.extracted at chosen2 ⊢
        rw [ite_eq_right not_] at chosen2 ⊢
        simp only at chosen2 ⊢
        refine loaded.enter (begun := begun) good gone (fun f o => sim.new good o not_) ?_ chosen2 ?_ (by rw [empty]; exact .none) run ?_ ?_ early
        · intro o; rw [o]; simp
        · intro f o; rw [o]
        · intro m' e _; cases e; rw [gone]; simp
        · intro m' c e
          simp only [List.getElem?_set,Ne.symm c,ite_false] at e
          exact arrived m' e
      obtain ⟨⟨s',pool',work',sim',w',run',calm'⟩,empty'⟩ := entered.drain good offers chosen1
      rw [empty'] at w'
      cases w'
      exact ih members' (by rw [p]; intro c; cases c) ⟨empty',s',pool',sim',run',calm'.arrived,calm'.early⟩ more chosen
    · rename_i stop
      rw [offers] at more chosen1
      by_cases c : (s.names.getD (g.spell id) {}).found = true ∨ (s.names.getD (g.spell id) {}).member.isSome = true ∧ (s.names.getD (g.spell id) {}).late = false
      · rw [ite_eq_left c] at one
        cases one
        refine ih members' waits ⟨empty,s,pool,sim.pass ?_,run,arrived,early⟩ more chosen
        intro m' e p f
        rcases c with c | c
        · unfold Setting.known at f; rw [f] at c; cases c
        · obtain ⟨m0,h0⟩ := Option.isSome_iff_exists.mp c.1
          obtain ⟨m1,rfl,b,_⟩ := sim.supplier id m0 lt h0
          rw [p] at b; cases b; exact h0
      · rw [ite_eq_right c] at one
        obtain ⟨c1,c2⟩ := not_or.mp c
        have f_ : (s.names.getD (g.spell id) {}).found = false := by simpa using c1
        have none_ : (s.names.getD (g.spell id) {}).member = none := by
          by_contra d
          have is := Option.isSome_iff_ne_none.mpr d
          exact c2 ⟨is,again f_ is⟩
        have prov := provider f_ none_
        have off : v.offered m := (sim.turns m lm).mpr (by omega)
        -- A name that is needed was waiting for this member, which has been loaded by now.
        have gone : y = .undefined → v.members[m]? = some .Extracted := by
          rintro rfl
          rcases off with lazy | e
          · cases q : pending with
            | true => exact absurd ⟨q,lazy,at_⟩ stop
            | false => exact absurd at_ (waits q lazy id prov)
          · exact e
        have next := sim.offer good lt prov off (by intro e; rw [at_] at e; cases e; exact gone rfl)
          (l := (s.names.getD (g.spell id) {}).needed || s.stopped == some (g.place m))
          (stopped := if (s.names.getD (g.spell id) {}).needed = true then some (g.place m) else s.stopped)
          (by
            intro e
            rcases Bool.or_eq_true_iff.mp e with e | e
            · refine gone ?_
              cases y with
              | undefined => rfl
              | absent => rw [same.2.2 rfl] at e; cases e
              | provided => rw [found] at f_; cases f_
              | defined => rw [found] at f_; cases f_
            · exact sim.stopped m (by simpa using e))
          (by
            intro m' e
            split at e
            · rename_i need_
              cases good.apart _ _ (Option.some.inj e)
              refine gone ?_
              cases y with
              | undefined => rfl
              | absent => rw [same.2.2 rfl] at need_; cases need_
              | provided => rw [found] at f_; cases f_
              | defined => rw [found] at f_; cases f_
            · exact sim.stopped m' e)
        have next := next.pass (by intro m' e p f; rw [prov] at p; cases p; simp [Setting.known])
        cases one
        refine ih members' waits ⟨empty,_,_,next,?_,arrived,early⟩ more chosen
        cases y with
        | undefined =>
          have none' : pool.work? (g.place m) = none := by rw [sim.pool m lm,ite_eq_left (gone rfl)]
          have ask : (if (s.names.getD (g.spell id) {}).needed = true then [g.place m] else []) = [g.place m] := ite_eq_left same.2.2
          rw [ask,kept_ none'] at run
          exact run
        | absent =>
          have ask : (if (s.names.getD (g.spell id) {}).needed = true then [g.place m] else []) = [] := ite_eq_right (by rw [same.2.2 rfl]; simp)
          rw [ask] at run; exact run
        | provided => rw [found] at f_; cases f_
        | defined => rw [found] at f_; cases f_

theorem Idle.offer {g : Setting} {m begun rest r} {v v' : View} (h : Idle g false m [] begun (((g.w.definitions m).map fun id => .offer (g.spell id) (g.place m)) ++ rest) r v)
    (good : g.Good) (lt : m < g.w.positions.length) (run : Offers g.w m v v') (chosen : v'.unselected = []) : Idle g false (m+1) [] begun rest r v' := by
  obtain ⟨empty,s,pool,sim,run',calm⟩ := h
  have early : ¬v.offered m := fun o => by have := (sim.turns m lt).mp o; omega
  have lt' : m < v.members.length := sim.members ▸ lt
  refine offers_sim (v := {v with members := v.members.set m .Lazy}) good (fun _ h => h) ?_ ⟨empty,s,pool,sim.lazy good lt,run',?_,calm.early⟩ run chosen
  · intro p _ id prov un
    have := sim.pending id m un prov early
    simp [this] at p
  · intro m' e
    simp only [List.getElem?_set] at e
    split at e
    · simp [lt'] at e
    · exact calm.arrived m' e

/-! ## The inputs in their order -/

/-- An object of the command has its turn. -/
theorem Idle.object {g : Setting} {turn o rest r} {v v' : View} (h : Idle g false turn [] o (Meaning.read (g.file o) true ++ rest) r v) (good : g.Good)
    (lt : o < g.w.eager) (run : Drains g.w (v.begun o) v') (chosen : v'.unselected = []) : Idle g false turn [] (o+1) rest r v' := by
  obtain ⟨empty,s,pool,sim,run',calm⟩ := h
  have lo : o < g.w.objects := Nat.lt_of_lt_of_le lt good.eager
  have new : o ∉ v.parsed := fun m => by have := calm.early o m lt; omega
  rw [read_eq] at run'
  obtain ⟨t,asked,one,run'⟩ := Runs.step run'
  cases one
  have begun := sim.start (direct := true) lo new (fun e => by omega)
  have unplaced := (sim.fresh o lo).mpr new
  have at_ : At g false turn [] (o+1) rest r (v.begun o) := by
    refine ⟨_,_,_,begun,?_,by simpa [Pool.take] using run',?_⟩
    · rw [View.begun,ite_eq_left unplaced]
      simp only [empty,List.nil_append,List.reverse_cons,List.reverse_nil]
      exact .file (by simpa [seenOf] using good.rows o lo) .none
    · rw [View.begun,ite_eq_left unplaced]
      refine ⟨calm.quiet,fun m e => ?_,fun f m l => ?_⟩
      · obtain ⟨f,a,b⟩ := calm.arrived m e; exact ⟨f,a,List.mem_append_left _ b⟩
      · rcases List.mem_append.mp m with m | m
        · have := calm.early f m l; omega
        · rw [List.mem_singleton.mp m]; omega
  exact At.idle (at_.drain good run chosen)

/-- One input, or one file of an archive. A library supplies names, and gives the numbers of those that have one. -/
inductive Event where
  | object
  | member
  | library (items : List (Option Nat × String × Supplied))

/-- The counts that the replay gets say that these inputs come in this order, after `o` objects, `m` members and `l` libraries. -/
def World.Placed (w : World) : List Event → Nat → Nat → Nat → Prop
  | [],o,m,l => o = w.eager ∧ m = w.positions.length ∧ l = w.libraries.length
  | .object::es,o,m,l => o < w.eager ∧ w.Placed es (o+1) m l
  | .member::es,o,m,l => w.positions[m]? = some o ∧ w.Placed es o (m+1) l
  | .library items::es,o,m,l => w.libraries[l]? = some ((o,m),items.filterMap (·.1)) ∧ w.Placed es o m (l+1)

/-- The Lean linker's work for them. -/
def Setting.tasks (g : Setting) : List Event → Nat → Nat → List Task
  | [],_,_ => []
  | .object::es,o,m => Meaning.read (g.file o) true ++ g.tasks es (o+1) m
  | .member::es,o,m => (g.w.definitions m).map (fun id => .offer (g.spell id) (g.place m)) ++ g.tasks es o (m+1)
  | .library items::es,o,m => items.map (fun i => .supply i.2.1 i.2.2) ++ g.tasks es o m

theorem Placed.library {w : World} : ∀ {es o m l o' m' names}, w.Placed es o m l → w.libraries[l]? = some ((o',m'),names) → o ≤ o' ∧ m ≤ m' := by
  intro es
  induction es with
  | nil => intro o m l o' m' names h e; rw [h.2.2] at e; simp at e
  | cons x es ih =>
    intro o m l o' m' names h e
    cases x with
    | object => have := ih h.2 e; omega
    | member => have := ih h.2 e; omega
    | library items => rw [h.1] at e; cases e; exact ⟨le_refl _,le_refl _⟩

theorem Placed.member {w : World} : ∀ {es o m l o'}, w.Placed es o m l → w.positions[m]? = some o' → o ≤ o' := by
  intro es
  induction es with
  | nil => intro o m l o' h e; rw [h.2.1] at e; simp at e
  | cons x es ih =>
    intro o m l o' h e
    cases x with
    | object => have := ih h.2 e; omega
    | member => rw [h.1] at e; cases e; exact le_refl _
    | library items => exact ih h.2 e

theorem Offers.grows {w : World} {m : Nat} {v v' : View} (h : Offers w m v v') : Grows v v' := by
  unfold Offers at h
  have grows := each_grows OffersName.grows h
  exact Grows.then .same (grows.then .same)

theorem Precedes.grows {w : World} {o v t v' t'} (h : Precedes w o v t v' t') : Grows v v' := by
  induction h with
  | library _ _ ih => exact .then .same ih
  | member _ _ offers _ ih => exact offers.grows.then ih
  | stop => exact Grows.same

theorem Follows.grows {w : World} {o v t v'} (h : Follows w o v t v') : Grows v v' := by
  induction h with
  | object _ before parse _ ih =>
    exact before.grows.then ((begun_grows _ _).then (parse.grows.then ih))
  | last before => exact before.grows

/-- All objects that the command names are read. -/
theorem Follows.eager {w : World} {o v t v'} (h : Follows w o v t v') : ∀ k : Nat, o ≤ k → k < w.eager → v'.progress[k]? ≠ some .Unplaced := by
  induction h with
  | @object o _ _ _ _ _ _ _ _ parse rest ih =>
    intro k le lt
    rcases Nat.lt_or_eq_of_le le with l | rfl
    · exact ih k l lt
    · exact rest.grows.begun _ (parse.grows.begun _ (begun_begins _ _))
  | last => intro k le lt; omega

/-- What is left of the inputs once something had its turn. -/
theorem Follows.split {w : World} {o v t v'} (h : Follows w o v t v') : ∃ u t', Precedes w o v t u t' ∧
    ∀ {v0 t0}, Precedes w o v0 t0 u t' → Follows w o v0 t0 v' := by
  cases h with
  | object more before parse rest => exact ⟨_,_,before,fun b => .object more b parse rest⟩
  | last before => exact ⟨_,_,before,fun b => .last b⟩

def Setting.AllNamed (g : Setting) (es : List Event) : Prop := ∀ items, .library items ∈ es → ∀ i ∈ items, g.Named i.1 i.2.1

theorem inputs_sim {g : Setting} {rest r} (good : g.Good) {es : List Event} : ∀ {o m l : Nat} {v v' : View},
    g.AllNamed es → g.w.Placed es o m l → Follows g.w o v ⟨m,l⟩ v' → Idle g false m [] o (g.tasks es o m ++ rest) r v → v'.unselected = [] →
    Idle g false g.w.positions.length [] g.w.eager rest r v' := by
  induction es with
  | nil =>
    rintro o m l v v' _ ⟨rfl,rfl,rfl⟩ follows idle chosen
    have none_ : g.w.library? g.w.eager ⟨g.w.positions.length,g.w.libraries.length⟩ = none := by simp [World.library?]
    have stop : ∀ {u t}, Precedes g.w g.w.eager v ⟨g.w.positions.length,g.w.libraries.length⟩ u t → u = v := by
      intro u t h
      cases h with
      | library e _ => rw [none_] at e; cases e
      | member _ y _ _ => obtain ⟨n,e,_⟩ := y; simp at e
      | stop => rfl
    cases follows with
    | object more => omega
    | last before => rw [stop before]; exact idle
  | cons x es ih =>
    rintro o m l v v' named placed follows idle chosen
    have named' : g.AllNamed es := fun items m => named items (List.mem_cons_of_mem _ m)
    cases x with
    | object =>
      obtain ⟨lt,placed⟩ := placed
      have none_ : g.w.library? o ⟨m,l⟩ = none := by
        unfold World.library?
        cases e : g.w.libraries[l]? with
        | none => rfl
        | some x =>
          obtain ⟨⟨a,b⟩,names⟩ := x
          have := Placed.library placed e
          exact ite_eq_right (by omega)
      have due : ¬g.w.due o ⟨m,l⟩ := by
        rintro ⟨n,e,le⟩
        have := Placed.member placed e
        omega
      have stop : ∀ {u t}, Precedes g.w o v ⟨m,l⟩ u t → u = v ∧ t = ⟨m,l⟩ := by
        intro u t h
        cases h with
        | library e _ => rw [none_] at e; cases e
        | member _ y _ _ => exact absurd y due
        | stop => exact ⟨rfl,rfl⟩
      cases follows with
      | object _ before parse more =>
        obtain ⟨rfl,rfl⟩ := stop before
        simp only [Setting.tasks,List.append_assoc] at idle
        exact ih named' placed more (idle.object good lt parse (more.grows.chosen chosen)) chosen
      | last => omega
    | member =>
      obtain ⟨here,placed⟩ := placed
      have none_ : g.w.library? o ⟨m,l⟩ = none := by
        unfold World.library?
        cases e : g.w.libraries[l]? with
        | none => rfl
        | some x =>
          obtain ⟨⟨a,b⟩,names⟩ := x
          have := Placed.library placed e
          exact ite_eq_right (by simp only; omega)
      obtain ⟨u,t',before,join⟩ := follows.split
      cases before with
      | library e _ => rw [none_] at e; cases e
      | stop _ no => exact absurd ⟨o,here,le_refl _⟩ no
      | member _ _ offers more =>
        have follows := join more
        simp only [Setting.tasks,List.append_assoc] at idle
        exact ih named' placed follows (idle.offer good (List.getElem?_eq_some_iff.mp here).1 offers (follows.grows.chosen chosen)) chosen
    | library items =>
      obtain ⟨here,placed⟩ := placed
      have some_ : g.w.library? o ⟨m,l⟩ = some (items.filterMap (·.1)) := by
        unfold World.library?; rw [here]; exact ite_eq_left ⟨le_refl _,le_refl _⟩
      obtain ⟨u,t',before,join⟩ := follows.split
      cases before with
      | member no => rw [some_] at no; cases no
      | stop no => rw [some_] at no; cases no
      | library e more =>
        rw [some_] at e; cases e
        have follows := join more
        simp only [Setting.tasks,List.append_assoc] at idle
        exact ih named' placed follows (supply_sim good (named items (List.mem_cons_self ..)) idle) chosen

/-! ## The names that options refer to -/

/-- After the inputs, the replay need not know which names without a definition are needed. -/
theorem Sim.after {g : Setting} {late turn left v s pool} (h : Sim g late turn left v s pool) : Sim g true turn left v s pool := by
  constructor
  case names =>
    intro id x e
    have := h.names id x e
    cases x with
    | absent => exact ⟨this.1,this.2.1,by simp⟩
    | _ => exact this
  all_goals first | exact h.stopped | exact h.lates | exact h.strange | exact h.size | exact h.files | exact h.listed | exact h.reading | exact h.groups | exact h.members | exact h.pool |
    exact h.progress | exact h.fresh | exact h.within | exact h.once | exact h.stack | exact h.loaded | exact h.turns | exact h.supplier |
    exact h.offers | exact h.pending | exact h.loads | exact h.settled | exact h.claimed | exact h.few | exact h.covers | exact h.holds | exact h.counted | exact h.ended | exact h.reads | exact h.sorted | exact h.notes

theorem Rooted.grows {w : World} {v v' : View} {id : Nat} (h : Rooted w v id v') : Grows v v' := by
  unfold Rooted at h
  split at h
  · rw [h]; exact Grows.same
  · split at h
    · exact (extracted_grows w v _ _).then h.grows
    · rw [h]; exact Grows.same

theorem Idle.root {g : Setting} {id begun rest r} {v v' : View} (h : Idle g true g.w.positions.length [] begun (.need (g.spell id) :: rest) r v)
    (good : g.Good) (lt : id < g.names) (run : Rooted g.w v id v') (chosen : v'.unselected = []) :
    Idle g true g.w.positions.length [] begun rest r v' := by
  obtain ⟨empty,s,pool,sim,run',calm⟩ := h
  obtain ⟨t,asked,one,go⟩ := Runs.step run'
  cases one
  change Runs {s with names := s.names.insert (g.spell id) {g.known s id with needed := true}}
    (pool.take (if (g.known s id).found then [] else (g.known s id).member.toList)).1
    ((pool.take (if (g.known s id).found then [] else (g.known s id).member.toList)).2 ++ rest) r at go
  obtain ⟨x,at_⟩ : ∃ x, v.state[id]? = some x := ⟨_,List.getElem?_eq_getElem (sim.size.symm ▸ lt)⟩
  have same := sim.names id x at_
  have found := same.found
  have matches_ : Matches true {g.known s id with needed := true} x := by
    cases x with
    | absent => exact ⟨same.1,same.2.1,by simp⟩
    | undefined => exact ⟨same.1,same.2.1,rfl⟩
    | provided => exact same
    | defined => exact same
  have learnt : ∀ {u : View} {q}, Sim g true g.w.positions.length [] u s q → u.state = v.state →
      Sim g true g.w.positions.length [] u {s with names := s.names.insert (g.spell id) {g.known s id with needed := true}} q := by
    intro u q su e
    have at' : u.state[id]? = some x := by rw [e]; exact at_
    have := su.learn (x := x) (k := {g.known s id with needed := true}) (wanted := s.wanted) good lt matches_ rfl (fun e => e)
      (by rintro rfl m p o; exact su.pending id m at' p o) (by rintro rfl m e; exact su.loads id m at' e)
      (fun y _ e => by rw [set_same at']; exact e) (su.holds id x at')
    rwa [set_same at'] at this
  unfold Rooted at run
  by_cases done_ : x.done = true
  · rw [ite_eq_left (by rw [at_]; exact done_)] at run
    rw [found,ite_eq_left done_] at go
    exact run ▸ ⟨empty,_,_,learnt sim rfl,go,calm⟩
  · rw [ite_eq_right (by rw [at_]; exact done_)] at run
    rw [found,ite_eq_right done_] at go
    cases p : g.w.provider id with
    | none =>
      rw [p] at run
      have lone : (g.known s id).member = none := by
        cases mem : (g.known s id).member with
        | none => rfl
        | some n => obtain ⟨m,_,e,_⟩ := sim.supplier id n lt mem; rw [e] at p; cases p
      rw [lone] at go
      exact run ▸ ⟨empty,_,_,learnt sim rfl,go,calm⟩
    | some m =>
      rw [p] at run
      simp only at run
      have lm : m < g.w.positions.length := (good.defined m id ((good.provider id m).mp p).1).2
      have off := (sim.turns m lm).mpr lm
      have mem := sim.offers id m p off (by simp) (by rw [found]; simpa using done_)
      rw [mem] at go
      have chosen' := run.grows.chosen chosen
      rcases off with lazy | gone
      · have there : pool.work? (g.place m) = some (Meaning.read (g.member m) false) := by rw [sim.pool m lm,ite_eq_right (by rw [lazy]; simp)]
        simp only [Option.toList_some,taken there] at go
        have lt' := (List.getElem?_eq_some_iff.mp lazy).1
        have gone : (v.members.set m .Extracted)[m]? = some .Extracted := by simp [lt']
        have not_ : ¬v.members[m]? = some .Extracted := by rw [lazy]; simp
        have entered : At g true g.w.positions.length [] begun rest r (v.extracted g.w m id) := by
          unfold View.extracted at chosen' ⊢
          rw [ite_eq_right not_] at chosen' ⊢
          simp only at chosen' ⊢
          refine (learnt (sim.load good lazy) rfl).enter (begun := begun) good gone (fun f o => sim.new good o not_) ?_ chosen' ?_ (by rw [empty]; exact .none)
            go (fun _ _ c => absurd rfl c) ?_ calm.early
          · intro o; rw [o]; simp
          · intro f o; rw [o]
          · intro m' c e
            simp only [List.getElem?_set,Ne.symm c,ite_false] at e
            exact calm.arrived m' e
        exact At.idle (entered.drain good run chosen)
      · have none' : pool.work? (g.place m) = none := by rw [sim.pool m lm,ite_eq_left gone]
        simp only [Option.toList_some,kept_ none'] at go
        have : v.extracted g.w m id = v := by unfold View.extracted; exact ite_eq_left gone
        rw [this] at run
        cases run with
        | done => exact ⟨empty,_,_,learnt sim rfl,go,calm⟩
        | next top => rw [empty] at top; cases top

theorem roots_sim {g : Setting} {begun rest r} (good : g.Good) {needs : List (Option Nat × String)} : ∀ {v v' : View},
    (∀ i ∈ needs, g.Named i.1 i.2) → Each (Rooted g.w) v (needs.filterMap (·.1)) v' →
    Idle g true g.w.positions.length [] begun (needs.map (fun i => .need i.2) ++ rest) r v → v'.unselected = [] →
    Idle g true g.w.positions.length [] begun rest r v' := by
  induction needs with
  | nil => intro v v' _ h idle _; cases h; exact idle
  | cons i needs ih =>
    intro v v' all h idle chosen
    obtain ⟨number,z⟩ := i
    have named := all _ (List.mem_cons_self ..)
    have all' := fun j m => all j (List.mem_cons_of_mem _ m)
    cases number with
    | none =>
      rw [List.filterMap_cons_none rfl] at h
      obtain ⟨empty,s,pool,sim,run,calm⟩ := idle
      obtain ⟨t,asked,one,run⟩ := Runs.step run
      have none_ := sim.strange z named
      cases one
      have ask : (if (s.names.getD z {}).found then [] else (s.names.getD z {}).member.toList) = [] := by rw [none_]; simp
      change Runs _ (pool.take (if (s.names.getD z {}).found then [] else (s.names.getD z {}).member.toList)).1
        ((pool.take (if (s.names.getD z {}).found then [] else (s.names.getD z {}).member.toList)).2 ++ _) r at run
      rw [ask] at run
      exact ih all' h ⟨empty,_,_,sim.stray (k := {s.names.getD z {} with needed := true}) good named none_,run,calm⟩ chosen
    | some id =>
      obtain ⟨lt,rfl⟩ := named
      rw [show List.filterMap (·.1) ((some id,g.spell id)::needs) = id::needs.filterMap (·.1) from rfl] at h
      cases h with
      | cons one more => exact ih all' more (Idle.root idle good lt one ((each_grows Rooted.grows more).chosen chosen)) chosen

/-! ## The whole order -/

/-- These files are archive members. The first has the number `p` in the Lean linker, and `n` of them are Bald's members from `m` on. The
others define nothing. -/
inductive Setting.Shelf (g : Setting) : List ObjectFile → Nat → Nat → Nat → Prop
  | nil {p m : Nat} : g.Shelf [] p m 0
  | kept {files : List ObjectFile} {p m n : Nat} (place : g.place m = p) (more : g.Shelf files (p+1) (m+1) n) :
      g.Shelf (g.member m::files) p m (n+1)
  | dropped {f : ObjectFile} {files : List ObjectFile} {p m n : Nat} (nothing : (seenOf f).filter isDefinition = []) (more : g.Shelf files (p+1) m n) :
      g.Shelf (f::files) p m n

/-- These events are the inputs, from an object and a member on. The member has the number `p` in the Lean linker. -/
inductive Setting.Lists (g : Setting) : List Input → Nat → Nat → Nat → List Event → Prop
  | nil {o m p : Nat} : g.Lists [] o m p []
  | object {f : ObjectFile} {inputs : List Input} {o m p : Nat} {es : List Event} (file : g.file o = f) (more : g.Lists inputs (o+1) m p es) :
      g.Lists (.object f::inputs) o m p (.object::es)
  | whole {path : String} {files : Array ObjectFile} {inputs : List Input} {o m p : Nat} {es : List Event}
      (each : ∀ i f, files[i]? = some f → g.file (o+i) = f) (more : g.Lists inputs (o+files.size) m p es) :
      g.Lists (.archive path files true::inputs) o m p (List.replicate files.size .object ++ es)
  | archive {path : String} {files : Array ObjectFile} {inputs : List Input} {o m p n : Nat} {es : List Event}
      (shelf : g.Shelf files.toList p m n) (more : g.Lists inputs o (m+n) (p+files.size) es) :
      g.Lists (.archive path files false::inputs) o m p (List.replicate n .member ++ es)
  | library {input : Input} {inputs : List Input} {o m p : Nat} {es : List Event} {items : List (Option Nat × String × Supplied)}
      (named : ∀ i ∈ items, g.Named i.1 i.2.1) (work : ∀ pool, shelve pool input = .ok (pool,items.map fun i => .supply i.2.1 i.2.2))
      (more : g.Lists inputs o m p es) : g.Lists (input::inputs) o m p (.library items::es)

/-- The Lean linker's work for all inputs, as `resolveIn` collects it. -/
def shelveAll (start : Pool Task × List (List Task)) (inputs : List Input) : Result (Pool Task × List (List Task)) :=
  inputs.foldlM (init := start) fun (pool, work) x => do
    let (pool, new) ← shelve pool x
    return (pool, new :: work)

theorem tasks_objects {g : Setting} {es : List Event} : ∀ {l : List ObjectFile} {o m : Nat}, (∀ i f, l[i]? = some f → g.file (o+i) = f) →
    g.tasks (List.replicate l.length .object ++ es) o m = l.flatMap (Meaning.read · true) ++ g.tasks es (o+l.length) m := by
  intro l
  induction l with
  | nil => intro o m _; rfl
  | cons f l ih =>
    intro o m each
    have here := each 0 f rfl
    simp only [Nat.add_zero] at here
    simp only [List.length_cons,List.replicate_succ,List.cons_append,Setting.tasks,here,List.flatMap_cons,List.append_assoc]
    rw [ih (fun i f' e => by have := each (i+1) f' e; rwa [show o+(i+1) = o+1+i by omega] at this),show o+1+l.length = o+(l.length+1) by omega]

/-- What a member offers, as `shelve` finds it. -/
def offersOf (f : ObjectFile) (n : Nat) : List Task := (f.symbols.toList.filter fun sym =>
  !Symbol.isLocal sym && sym.definition != .undefined && sym.kind != .section_).map fun sym => .offer sym.name n

theorem offersOf_eq (f : ObjectFile) (n : Nat) : offersOf f n = (((seenOf f).filter isDefinition).map (·.name)).map fun z => .offer z n := by
  rw [offersOf,seenOf,List.filter_filter,List.map_map]
  congr 1
  refine List.filter_congr fun s _ => ?_
  simp only [isGlobal,isDefinition]
  cases Symbol.isLocal s <;> cases s.kind <;> cases s.definition <;> rfl

theorem tasks_members {g : Setting} (good : g.Good) {es : List Event} {o : Nat} {files p m n} (h : g.Shelf files p m n) :
    m+n ≤ g.w.positions.length → g.tasks (List.replicate n .member ++ es) o m =
      (files.mapIdx fun k f => offersOf f (p+k)).flatten ++ g.tasks es o (m+n) := by
  have shift : ∀ (l : List ObjectFile) (p : Nat), (l.mapIdx fun k f => offersOf f (p+(k+1))) = l.mapIdx fun k f => offersOf f (p+1+k) := by
    intro l p
    refine List.mapIdx_eq_mapIdx_iff.mpr fun i h => ?_
    rw [show p+(i+1) = p+1+i by omega]
  induction h with
  | nil => intro _; rfl
  | @kept files p m n place _ ih =>
    intro le
    have here : (g.w.definitions m).map (fun id => Task.offer (g.spell id) (g.place m)) = offersOf (g.member m) p := by
      rw [offersOf_eq,← good.definitions m (by omega),List.map_map,place]; rfl
    simp only [List.replicate_succ,List.cons_append,Setting.tasks,here,List.mapIdx_cons,Nat.add_zero,List.flatten_cons,List.append_assoc,shift]
    rw [ih (by omega),show m+1+n = m+(n+1) by omega]
  | @dropped f files p m n nothing _ ih =>
    intro le
    simp only [List.mapIdx_cons,Nat.add_zero,List.flatten_cons,shift]
    rw [offersOf_eq,nothing]
    exact ih le

theorem shelf_places {g : Setting} {files p m n} (h : g.Shelf files p m n) : ∀ i, m ≤ i → i < m+n → ∃ k, g.place i = p+k ∧ files[k]? = some (g.member i) := by
  induction h with
  | nil => intro i a b; omega
  | @kept files p m n place _ ih =>
    intro i a b
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · exact ⟨0,by rw [place]; rfl,rfl⟩
    · obtain ⟨k,e,f⟩ := ih i a (by omega); exact ⟨k+1,by omega,f⟩
  | @dropped f files p m n _ _ ih =>
    intro i a b
    obtain ⟨k,e,f⟩ := ih i a b; exact ⟨k+1,by omega,f⟩

theorem shelve_exact {g : Setting} (good : g.Good) {inputs o m p es} (lists : g.Lists inputs o m p es) : ∀ {pool : Pool Task} {work pool' work' l},
    g.w.Placed es o m l → pool.size = p → (∀ i, i < m → pool[g.place i]? = some (some (Meaning.read (g.member i) false))) →
    shelveAll (pool,work) inputs = .ok (pool',work') →
    work'.reverse.flatten = work.reverse.flatten ++ g.tasks es o m ∧
      ∀ i, i < g.w.positions.length → pool'[g.place i]? = some (some (Meaning.read (g.member i) false)) := by
  have objects : ∀ {n es o m l}, g.w.Placed (List.replicate n .object ++ es) o m l → g.w.Placed es (o+n) m l := by
    intro n
    induction n with
    | zero => intro es o m l h; exact h
    | succ n ih => intro es o m l h; rw [List.replicate_succ] at h; have := ih h.2; rwa [show o+1+n = o+(n+1) by omega] at this
  have members : ∀ {n es o m l}, g.w.Placed (List.replicate n .member ++ es) o m l → g.w.Placed es o (m+n) l ∧ (0 < n → m+n ≤ g.w.positions.length) := by
    intro n
    induction n with
    | zero => intro es o m l h; exact ⟨h,by simp⟩
    | succ n ih =>
      intro es o m l h
      rw [List.replicate_succ] at h
      have ⟨a,b⟩ := ih h.2
      have := (List.getElem?_eq_some_iff.mp h.1).1
      refine ⟨by rwa [show m+1+n = m+(n+1) by omega] at a,fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | p
      · omega
      · have := b p; omega
  have within : ∀ {es o m l}, g.w.Placed es o m l → m ≤ g.w.positions.length := by
    intro es
    induction es with
    | nil => intro o m l h; exact le_of_eq h.2.1
    | cons x es ih =>
      intro o m l h
      cases x with
      | object => exact ih h.2
      | member => have := ih h.2; omega
      | library => exact ih h.2
  induction lists with
  | nil =>
    intro pool work pool' work' l placed size there run
    cases run
    exact ⟨by simp [Setting.tasks],fun i lt => there i (by rw [placed.2.1]; exact lt)⟩
  | object file _ ih =>
    intro pool work pool' work' l placed size there run
    have := ih (work := _::work) placed.2 size there run
    refine ⟨this.1.trans ?_,this.2⟩
    simp [Setting.tasks,file]
  | @whole path files inputs o m p es each _ ih =>
    intro pool work pool' work' l placed size there run
    have placed := objects placed
    have := ih (work := _::work) placed size there run
    refine ⟨this.1.trans ?_,this.2⟩
    have t := tasks_objects (g := g) (es := es) (l := files.toList) (o := o) (m := m) (fun i f e => each i f (by rwa [Array.getElem?_toList] at e))
    simp only [Array.length_toList] at t
    rw [t]
    simp
  | @archive path files inputs o m p n es shelf _ ih =>
    intro pool work pool' work' l placed size there run
    have ⟨placed,_⟩ := members placed
    have := ih (pool := pool ++ files.map fun o => some (Meaning.read o false)) (work := _::work) placed (by simp [size]) (by
      intro i lt
      by_cases c : i < m
      · have old := there i c
        rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp old).1]; exact old
      · obtain ⟨k,e,f⟩ := shelf_places shelf i (by omega) lt
        rw [Array.getElem?_append_right (by omega),size,Array.getElem?_map,show g.place i - p = k by omega,← Array.getElem?_toList,f]; rfl) run
    refine ⟨this.1.trans ?_,this.2⟩
    rw [tasks_members good shelf (within placed),← size]
    simp [offersOf]
  | @library input inputs o m p es items _ work_ _ ih =>
    intro pool work pool' work' l placed size there run
    unfold shelveAll at run
    rw [List.foldlM_cons] at run
    simp only [work_] at run
    have := ih (work := _::work) placed.2 size there run
    refine ⟨this.1.trans ?_,this.2⟩
    simp [Setting.tasks]

theorem lists_named {g : Setting} {inputs o m p es} (h : g.Lists inputs o m p es) : g.AllNamed es := by
  induction h with
  | nil => intro _ m; cases m
  | object _ _ ih => intro items m; exact ih items (by simpa using m)
  | whole _ _ ih => intro items m; exact ih items (by simpa [List.mem_replicate] using m)
  | archive _ _ ih => intro items m; exact ih items (by simpa [List.mem_replicate] using m)
  | library named _ _ ih =>
    intro items m
    rcases List.mem_cons.mp m with e | m
    · cases e; exact named
    · exact ih items m

/-- The replay's order is the Lean linker's: the files that were read, and the order in which reading them ended. -/
theorem same_order {g : Setting} (good : g.Good) {inputs es} (lists : g.Lists inputs 0 0 0 es) (placed : g.w.Placed es 0 0 0) {v v' : View}
    {needs : List (Option Nat × String)} (named : ∀ i ∈ needs, g.Named i.1 i.2) (numbers : g.w.roots = needs.filterMap (·.1))
    (follows : Follows g.w 0 (g.w.start g.names) ⟨0,0⟩ v) (rooted : Each (Rooted g.w) v g.w.roots v') (chosen : v'.unselected = [])
    {multiple : Bool} {pool pool' : Pool Task} {work : List (List Task)} {s : Loading} (shelved : shelveAll (#[],[]) inputs = .ok (pool,work))
    (run : Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map fun i => .need i.2) = .ok (s,pool')) :
    Sim g true g.w.positions.length [] v' s pool' ∧ v'.stack = [] := by
  obtain ⟨work_,there⟩ := shelve_exact good lists placed rfl (by intro i lt; omega) shelved
  have work_ : work.reverse.flatten = g.tasks es 0 0 := by simpa using work_
  rw [work_] at run
  have known : ∀ id, g.known {multiple := multiple} id = {} := by intro id; simp [Setting.known]
  have start : Sim g false 0 [] (g.w.start g.names) {multiple := multiple} pool := by
    constructor
    case size => simp [World.start]
    case names =>
      intro id x e
      have := (List.getElem?_replicate.symm.trans e)
      split at this <;> cases this
      rw [known]; exact ⟨rfl,rfl,fun _ => rfl⟩
    case pool =>
      intro m lt
      have : (g.w.start g.names).members[m]? = some .Waiting := by simp [World.start,lt]
      rw [this,Pool.work?,there m lt]; simp
    case fresh => intro f lt; simp [World.start,lt]
    case turns =>
      intro m lt
      have : (g.w.start g.names).members[m]? = some .Waiting := by simp [World.start,lt]
      simp [View.offered,this]
    case supplier => intro id m _ e; rw [known] at e; cases e
    case offers =>
      intro id m p o _ _
      have lt := (good.defined m id ((good.provider id m).mp p).1).2
      have : (g.w.start g.names).members[m]? = some .Waiting := by simp [World.start,lt]
      simp [View.offered,this] at o
    case pending => intro id m e; simp [World.start,List.getElem?_replicate] at e
    case loads => intro id m e; simp [World.start,List.getElem?_replicate] at e
    case lates => intro id m _ e; rw [known] at e; cases e
    case groups => intro z; simp [World.start]
    case holds =>
      intro id x e
      have := (List.getElem?_replicate.symm.trans e)
      split at this <;> cases this
      exact ⟨by simp,by simp,by simp [World.start],by simp⟩
    case counted => intro id b e k read; have := read.file; simp [World.start] at this
    all_goals simp [World.start]
  have idle : Idle g false 0 [] 0 (g.tasks es 0 0 ++ (needs.map (fun i => .need i.2) ++ [])) (s,pool') (g.w.start g.names) := by
    refine ⟨rfl,_,_,start,by simpa [Runs] using run,⟨fun _ _ c => absurd rfl c,fun m e => ?_,fun f m => by simp [World.start] at m⟩⟩
    simp [World.start,List.getElem?_replicate] at e
  have mid := inputs_sim good (lists_named lists) placed follows idle ((each_grows Rooted.grows rooted).chosen chosen)
  obtain ⟨empty,s1,p1,sim,run1,calm⟩ := mid
  obtain ⟨empty2,s2,p2,sim2,run2,_⟩ := roots_sim good named (numbers ▸ rooted) ⟨empty,s1,p1,sim.after,run1,calm⟩ chosen
  cases run2.done
  exact ⟨sim2,empty2⟩

section
variable {σ : Type} [bald_wasm_load_order.Foreign σ] [bald_wasm_load_order.Calls σ]

/-- Bald reads files in the Lean linker's order. `i` describes the inputs to Bald's replay (`g.Good`, `g.Lists` and `Placed` say that it
does), `o` is what the replay returns, and the Lean linker's walk over the same inputs ends in `s`. Then `o.parse` begins with the files
that the Lean linker read, in the order in which it began them, and `o.list` with the same files in the order in which it ended them. After
them come the objects that neither linker reads.

The replay has to end with nothing in `unselected`. Otherwise Bald loads those members and calls it again. -/
theorem order_right {i : bald_wasm_load_order.bald_wasm_load_order_types.Input} {o : bald_wasm_load_order.bald_wasm_load_order_types.Order} {p}
    (ran : bald_wasm_load_order.load_order.order i = Aeneas.Std.Result.ok o) (native : Native i) (provides : Provides i p)
    (fresh : NewIsEmpty σ) (selected : o.unselected.val = [])
    {g : Setting} (world_ : g.w = world i p) (names : g.names = i.names.val) (good : g.Good) {inputs es} (lists : g.Lists inputs 0 0 0 es)
    (placed : g.w.Placed es 0 0 0)
    {needs : List (Option Nat × String)} (named : ∀ i ∈ needs, g.Named i.1 i.2) (numbers : g.w.roots = needs.filterMap (·.1))
    {multiple : Bool} {pool pool' : Pool Task} {work : List (List Task)} {s : Loading}
    (shelved : shelveAll (#[],[]) inputs = .ok (pool,work))
    (run : Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map fun i => .need i.2) = .ok (s,pool')) :
    ∃ begun ended others : List Nat,
      o.parse.val.map (·.val) = begun ++ others ∧ o.list.val.map (·.val) = ended ++ others ∧
      s.files.toList = begun.map g.file ∧ s.listed.toList.map (begun[·]?) = ended.map some ∧
      others = (List.range g.w.objects).filter (· ∉ begun) := by
  obtain ⟨v,v',follows,rooted,parse,list,_,none_,_⟩ := order_exact ran native provides fresh
  rw [← world_,← names] at follows
  rw [← world_] at rooted parse list
  have chosen : v'.unselected = [] := by rw [← none_,selected]; rfl
  obtain ⟨⟨files,listed,left_⟩,_⟩ : (s.files.toList = v'.parsed.map g.file ∧ s.listed.toList.map (v'.parsed[·]?) = v'.listed.map some ∧
      ∀ f, f < g.w.objects → (v'.progress[f]? = some .Unplaced ↔ f ∉ v'.parsed)) ∧ True :=
    let ⟨sim,_⟩ := same_order good lists placed named numbers follows rooted chosen shelved run
    ⟨⟨sim.files,sim.listed,sim.fresh⟩,trivial⟩
  refine ⟨v'.parsed,v'.listed,_,parse,list,files,listed,?_⟩
  refine List.filter_congr fun f m => ?_
  simpa using left_ f (by simpa using m)
/-- **Each object is there once,** in the order in which wasm-ld begins the files and in the one in which it ends them. -/
theorem order_layout {i : bald_wasm_load_order.bald_wasm_load_order_types.Input} {o : bald_wasm_load_order.bald_wasm_load_order_types.Order} {p}
    (ran : bald_wasm_load_order.load_order.order i = Aeneas.Std.Result.ok o) (native : Native i) (provides : Provides i p)
    (fresh : NewIsEmpty σ) (selected : o.unselected.val = [])
    {g : Setting} (world_ : g.w = world i p) (names : g.names = i.names.val) (good : g.Good) {inputs es} (lists : g.Lists inputs 0 0 0 es)
    (placed : g.w.Placed es 0 0 0)
    {needs : List (Option Nat × String)} (named : ∀ i ∈ needs, g.Named i.1 i.2) (numbers : g.w.roots = needs.filterMap (·.1))
    {multiple : Bool} {pool pool' : Pool Task} {work : List (List Task)} {s : Loading}
    (shelved : shelveAll (#[],[]) inputs = .ok (pool,work))
    (run : Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map fun i => .need i.2) = .ok (s,pool')) :
    (o.parse.val.map (·.val)).Perm (List.range i.active.val.length) ∧ (o.list.val.map (·.val)).Perm (List.range i.active.val.length) := by
  obtain ⟨v,v',follows,rooted,parse,list,_,none_,_⟩ := order_exact ran native provides fresh
  rw [← world_,← names] at follows
  rw [← world_] at rooted parse list
  obtain ⟨sim,empty⟩ := same_order good lists placed named numbers follows rooted (by rw [← none_,selected]; rfl) shelved run
  have n_ : g.w.objects = i.active.val.length := by rw [world_]; rfl
  have both : v'.listed.Perm v'.parsed := by simpa [empty] using sim.sorted
  have rest_ : v'.rest g.w = (List.range g.w.objects).filter (· ∉ v'.parsed) := by
    refine List.filter_congr fun f m => ?_
    simpa using sim.fresh f (by simpa using m)
  have all : (v'.parsed ++ v'.rest g.w).Perm (List.range g.w.objects) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun f => ?_
    · rw [List.nodup_append]
      refine ⟨sim.once,by rw [rest_]; exact List.nodup_range.filter _,fun a ha b hb e => ?_⟩
      rw [rest_] at hb
      subst e
      simpa [ha] using (List.mem_filter.mp hb).2
    · rw [rest_,List.mem_append,List.mem_filter,List.mem_range]
      constructor
      · rintro (h | h)
        · exact sim.within f h
        · exact h.1
      · intro lt
        by_cases c : f ∈ v'.parsed
        · exact .inl c
        · exact .inr ⟨lt,by simpa using c⟩
  rw [parse,list,← n_]
  exact ⟨all,(both.append_right _).trans all⟩
end

#print axioms order_layout
#print axioms order_right
#print axioms same_order
#print axioms inputs_sim
#print axioms roots_sim
#print axioms Idle.offer
#print axioms At.drain
#print axioms supply_sim
#print axioms At.next
#print axioms Sim.refer
#print axioms Sim.dropped
#print axioms Sim.stays
#print axioms Sim.alone
#print axioms Sim.enter
#print axioms Sim.earlier
#print axioms Sim.defines
#print axioms Sim.group
#print axioms Sim.scan
#print axioms Sim.finish
#print axioms Sim.advance
#print axioms Sim.load
#print axioms Sim.start
#print axioms Sim.learn
#print axioms skip
end WasmReplay
