import WasmLinkFinish
import WasmLinkValidFields

/-! What it means that a linker is correct for WebAssembly: `Equivalent`, about whole links from the
command line and the files on the disk to the finished module. See clanker-docs/wasm-link-claim.md.

What a right module is does not mention how any linker makes one. `Right` says it, in terms of
the files that a command selects. The Lean linker as a program only matters for which links have to succeed.
It meets the claim (`reference_equivalent`). -/
namespace WasmLink.Meaning
open CoreLink

/-! ## A right module -/

/-- An object file as a linker takes it. Globals that hold addresses are as wide as addresses, though Clang 18 declares those of
the GOT with 32 bits for wasm64 too. Code may refer to every function, as it's the linker that has to declare them. -/
def linked (m : Module) : Module :=
  let imports := m.imports.map fun i => match i.item with
    | .global g => if i.module.startsWith "GOT." then {i with item := .global {g with type := pointerType m}} else i
    | _ => i
  let functions := (Meaning.importsOf m Meaning.isFunc).size+m.functions.size
  {m with imports, elements := m.elements.push ⟨.declared, Tables.functionType, (Array.range functions).map Tables.functionRef⟩}

/-- Each index of something that a linker renumbers has a relocation in each function, which names what stands there. Without one, a
linker cannot know that a number is an index. -/
def _root_.WasmLink.ObjectFile.Related (o : ObjectFile) : Prop :=
  ∀ x ∈ o.module.functions.toList.zip o.code.toList, related o x.1.body x.2.toList = true

/-- The object files are as compilers make them: modules that an engine accepts, whose indices have relocations. -/
def Link.Healthy (l : Link) : Prop := ∀ o ∈ l.files, (∃ c, Valid (linked o.module) c) ∧ o.Related

/-- What every linker owes for a finished module. It is `Sound`, except that other linkers merge equal strings in debug
information and do not check the code that they are given. -/
structure Right (s : Settings) (l : Link) (b : ByteArray) : Prop where
  /-- An engine accepts the file. -/
  valid : l.Healthy → ∃ m, Tables.decode b = .ok m ∧ ∃ c, counted b = .ok c ∧ Valid m c
  /-- It does what the inputs say, and can start. The host finds the custom sections of the inputs. -/
  preserves : ∃ m im p, Tables.decode b = .ok m ∧ Preserves l m im ∧ Starts s l m im ∧ Located b m (l.joins s.strip) p ∧
    ∀ j ∈ l.joins s.strip, j.name.startsWith ".debug_" = false →
      ∃ c ∈ m.customs, c.name = j.name ∧ ∀ x ∈ j.parts, Joined p l im m j.name c.data x

theorem Sound.right {s l b} (h : Sound s l b) : Right s l b := by
  obtain ⟨m, im, p, hd, hp, hs, hl, hj⟩ := h.preserves
  exact ⟨fun _ => h.valid, m, im, p, hd, hp, hs, hl, fun j mem _ => hj j mem⟩

def Link.healthy (l : Link) : Bool :=
  l.files.all fun o => (validate (linked o.module) true).toBool || (validate (linked o.module) false).toBool

theorem Link.Healthy.checked {l : Link} (h : l.Healthy) : l.healthy = true := by
  simp only [healthy, Array.all_eq_true_iff_forall_mem]
  intro o mem
  obtain ⟨⟨c, valid⟩, _⟩ := h o mem
  have := validate_exact.mpr valid
  cases c <;> simp [this, Except.toBool]

/-- Check the file of any linker, given numbers that may explain it. -/
def audit (s : Settings) (l : Link) (im : Image) (b : ByteArray) : Result Unit := do
  let _ ← (if l.healthy then label "not valid" (checkFile b) else .ok ())
  let (m, sections) ← readLayout b
  check l m im
  checkStarts s l m im
  let p ← locate m sections (l.joins s.strip)
  checkAll (fun j => if j.name.startsWith ".debug_" then return else checkJoin p l im m j) (l.joins s.strip).toList

theorem audit_right {s l im b} (h : audit s l im b = .ok ()) : Right s l b := by
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨⟨m, sections⟩, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, h4, h⟩ := bind_ok.mp h
  obtain ⟨p, h5, h⟩ := bind_ok.mp h
  refine ⟨fun healthy => checkFile_exact.mp (label_ok (by simpa [healthy.checked] using h1)), m, im, p, (readLayout_ok h2).1, check_sound h3, checkStarts_sound h4,
    locate_sound h2 h5, fun j hj hn => ?_⟩
  have h := checkAll_sound h j (Array.mem_toList_iff.mpr hj)
  simp only [hn, Bool.false_eq_true, ite_false] at h
  obtain ⟨c, hc, h⟩ := bind_ok.mp (label_ok h)
  have hc := must_ok hc
  exact ⟨c, Array.mem_of_find?_eq_some hc, by simpa using Array.find?_some hc,
    fun x hx => checkPart_sound (checkAll_sound h x (Array.mem_toList_iff.mpr hx))⟩

/-! ## The claim -/

/-- The arguments after the program's name, and the files that a link can see. The result is the module that
the command writes, if it succeeds. -/
abbrev Linker := Files → List String → Option ByteArray

/-- What a command asks for: its options, and the inputs that it names, as read from the disk. -/
structure Job where
  settings : Settings
  inputs : List Input

/-- Read what the arguments name. -/
def Job.of [Disk m] (args : List String) : m Job := do
  let s ← Disk.lift (Settings.parse args)
  if s.inputs.isEmpty then Disk.fail "no input files" else
  let s ← s.takeStubs
  let inputs ← s.inputs.mapM s.load
  return ⟨s, inputs⟩

/-- The job of a command, with response files put in place. -/
def Job.read [Disk m] (args : List String) : m Job := do Job.of (← Command.expand .llvm 16 args)

/-- The module that the Lean linker makes. -/
def Job.link (j : Job) : Result ByteArray := (·.1) <$> Meaning.link j.settings j.inputs

/-- The Lean linker as a function of the files. -/
def reference : Linker := fun files args =>
  ((Job.read args : Snapshot Job).run files >>= Job.link).toOption

/-! ### Links that the claim leaves out -/

/-- The type with which a file defines or calls a function, or uses a tag. A file that only takes a function's address need
not know the type, and has none here. -/
def Link.signature (l : Link) (r : Row) : Option FuncType := do
  let s ← l.symbol? r
  match s.kind with
  | .func => if s.definition != .undefined || l.calls r.1 r.2 then l.declared r.1 r.2 else none
  | .tag => l.tagDeclared r.1 r.2
  | _ => none

/-- Where a file wants an undefined name to be imported from. -/
def Link.imports (l : Link) (r : Row) : Option (String × String) := do
  let o ← l.files[r.1]?
  let s ← o.symbols[r.2]?
  guard (s.definition = .undefined)
  let i ← o.module.imports[← s.import_]?
  return (i.module, if Symbol.explicit s then i.name else s.name)

/-- The names that a symbol speaks for. Under `--wrap`, a definition does for its own name and for the one that references to it go to,
since wasm-ld compares types before it wraps names. -/
def Link.speaks (l : Link) (s : Symbol) : List String :=
  let name := l.options.means s.name
  if Symbol.isLocal s then [] else if s.definition = .undefined then [name] else if name = s.name then [name] else [s.name, name]

/-- A name for which `f` gives two different values, over all symbols that speak for it. -/
def Link.split [DecidableEq α] (l : Link) (f : Row → Option α) : Option String :=
  let pairs := l.rows.flatMap fun r => match l.symbol? r, f r with
    | some s, some x => (l.speaks s).map (·, x)
    | _, _ => []
  (pairs.foldl (init := (({} : Std.HashMap String α), (none : Option String))) fun (known, found) (name, x) =>
    match known[name]? with
    | some y => (known, if x = y then found else found <|> some name)
    | none => (known.insert name x, found)).2

/-- A hidden name that nothing defines, though a loader is to supply other names. At a fixed address, only functions are left out. -/
def Link.hides (l : Link) : Option String :=
  if !l.options.movable && !l.options.dynamic then none else
  (l.rows.filterMap l.symbol?).findSome? fun s =>
    let name := l.options.means s.name
    if (l.options.movable = true ∨ s.kind = .func) ∧ s.definition = .undefined ∧ Symbol.hidden s = true ∧ !l.chosen.contains name ∧ !l.makes s.kind name ∧
        !(s.kind = .global ∧ loaderGlobals.contains name) then some name else none

/-- The instruction names a data or element segment by its number. No relocation type is for these. -/
def _root_.WasmLink.Op.numbersSegment : WasmLink.Op → Bool
  | .memoryInit .. | .dataDrop _ | .tableInit .. | .elemDrop _ => true
  | _ => false

/-- Whether such an instruction is in code from position `p` on. `n` bounds the steps. -/
def numbersFrom (b : ByteArray) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, p => match readToken b p with
    | .error _ => false
    | .ok (.op x, q) => WasmLink.Op.numbersSegment x || q < b.size && numbersFrom b n q
    | .ok (_, q) => q < b.size && numbersFrom b n q

/-- Whether a function body names a segment by its number. -/
def numbersSegment (b : ByteArray) : Bool := match readLocals b with
  | .error _ => false
  | .ok (_, p) => numbersFrom b (b.size+1) p

/-- A file with a function that names a segment by its number. -/
def Link.numbered (l : Link) : Option String :=
  (l.files.find? fun o => o.module.functions.any (numbersSegment ·.body)).map (·.path)

/-- The fields of a file's code and data. -/
def _root_.WasmLink.ObjectFile.fields (o : ObjectFile) : List Fixup := (o.code.toList ++ o.data.toList).flatMap (·.toList)

/-- Whether a file takes some data for thread-local. For a variable that it defines, that is up to the segment, as LLVM leaves the mark off
some of the names. -/
def Link.perThread (l : Link) (r : Row) : Option Bool := do
  let s ← l.symbol? r
  guard (s.kind = .data)
  match s.definition with
  | .data segment _ _ => some (l.threadLocal (.data r.1 segment 0))
  | .undefined => some (Symbol.threadLocal s)
  | _ => none

/-- A name that files disagree on. A file that only reads the address of another's variable from a global need not know what it is. -/
def Link.disputed (l : Link) : Option String := do
  let _ ← l.split l.perThread
  l.split fun r => do
    let thread ← l.perThread r
    let o ← l.files[r.1]?
    let s ← o.symbols[r.2]?
    guard (thread || s.definition != .undefined ||
      o.fields.any fun fx => fx.target = .symbol r.2 && fx.kind != 7 && fx.kind != 13)
    return thread

/-- A symbol that is marked as thread-local, but is a function or in a segment that isn't. -/
def Link.mismarked (l : Link) : Option String :=
  l.rows.findSome? fun r => do
    let s ← l.symbol? r
    guard (Symbol.threadLocal s = true ∧ (s.kind = .func ∨ l.perThread r = some false))
    return s.name

/-- A pointer that counts from its own place to what isn't at a fixed distance: to what a loader supplies, or in shared memory to a
thread-local. Modules that a loader places are not left out. -/
def Link.stretched (l : Link) : Option String :=
  if l.options.movable then none else
  (List.range l.files.size).findSome? fun f => do
    let o ← l.files[f]?
    o.fields.findSome? fun fx => do
      let (_, .fromHere) ← field? fx.kind | none
      let .symbol i := fx.target | none
      let .ok (.thing t _) := l.referent f i | none
      guard (t.isLoaderAddress = true ∨ l.options.shared = true ∧ l.threadLocal t = true)
      return (← l.symbol? (f, i)).name

/-- Why the claim is not about a link, if it is not. Files that disagree on what a name is have no single right
module. As wasm-ld does, Bald goes by the first type, and the Lean linker by the definition's. Segments get new numbers,
and `Contents` can't say yet that a changed number names the same segment. -/
def Link.beyond (l : Link) : Option String :=
  (l.split l.signature).map (s!"files use {·} with different types") <|>
  (l.split l.imports).map (s!"files import {·} from different places") <|>
  l.hides.map (s!"nothing defines the hidden {·}") <|>
  l.numbered.map (s!"code in {·} names a segment by its number") <|>
  l.disputed.map (s!"files disagree on whether {·} is thread-local") <|>
  l.mismarked.map (s!"{·} is marked as thread-local, but isn't") <|>
  l.stretched.map (s!"a relative pointer to {·}, which has no fixed place")

/-- In a link that the claim is about, no function names a segment by its number. -/
theorem Link.no_numbers {l : Link} (h : l.beyond = none) {o : ObjectFile} (ho : o ∈ l.files) {g : Function} (hg : g ∈ o.module.functions) :
    numbersSegment g.body = false := by
  have none_ : l.numbered = none := by
    unfold beyond at h
    cases e : l.numbered with
    | none => rfl
    | some => simp [e] at h
  simp only [numbered, Option.map_eq_none_iff, Array.find?_eq_none] at none_
  cases found : numbersSegment g.body with
  | false => rfl
  | true =>
    obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp hg
    exact absurd (Array.any_eq_true.mpr ⟨i, lt, found⟩) (none_ o ho)

/-- What a job can select. `--export` can load archive members, and the command does not say for which name first.
wasm-ld and Bald go by a hash of the names. That matters only if members define the same weak name or have constructors. -/
def Job.Selects (j : Job) (l : Link) : Prop :=
  ∃ asked : List String, (∀ name, name ∈ asked ↔ name ∈ j.settings.options.asked) ∧ resolveIn asked j.settings.options j.inputs = .ok l

/-- The same job, but later definitions of a name do not count as errors. -/
def Job.lax (j : Job) : Job := {j with settings.options.multiple := true}

/-- A command that the claim is about, and its job. -/
structure Asks (files : Files) (args : List String) (j : Job) : Prop where
  read : (Job.read args : Snapshot Job).run files = .ok j
  final : j.settings.relocatable = false
  within : ∀ l, j.lax.Selects l → l.beyond = none

/-- Two strong definitions of one name in the files that are linked. -/
def Link.Twice (l : Link) : Prop :=
  ∃ name r q s t, r ≠ q ∧ l.offers name r = true ∧ l.offers name q = true ∧
    l.symbol? r = some s ∧ l.symbol? q = some t ∧ Symbol.weak s = false ∧ Symbol.weak t = false

/-- Whatever a job selects, its files contradict each other or the options. -/
def Job.Clashes (j : Job) : Prop :=
  ∀ l, j.lax.Selects l → l.Twice ∨ l.wrongWidth.isSome = true

/-- `bald` is correct on the links that meet `on`, apart from those that `excused` lets it refuse. -/
structure EquivalentIf (on : Files → List String → Prop) (excused : Job → Prop) (bald : Linker) : Prop where
  /-- It links what the Lean linker links. -/
  accepts : ∀ files args j, on files args → Asks files args j →
    (reference files args).isSome → (bald files args).isSome ∨ excused j
  /-- It refuses inputs that contradict each other. -/
  refuses : ∀ files args j, on files args → Asks files args j → j.Clashes → bald files args = none
  /-- Every module that it writes is right, whether or not the Lean linker takes the command. -/
  right : ∀ files args j b, on files args → Asks files args j → bald files args = some b →
    ∃ l, j.Selects l ∧ Right j.settings l b

/-! ## Two strong definitions -/

/-- The same state, but later definitions do not count as errors. -/
def Loading.lax (s : Loading) : Loading := {s with multiple := true}

theorem Loading.symbol_lax {s t : Loading} {i is} (h : s.symbol i = .ok (t, is)) : s.lax.symbol i = .ok (t.lax, is) := by
  unfold symbol at h ⊢
  simp only [lax] at h ⊢
  split at h
  · rename_i f rest reading
    split at h
    · rename_i sym found
      split at h
      · cases h; simp_all [pure, Except.pure]
      · rename_i outer
        simp only [outer, ite_false]
        split at h
        · rename_i defines
          simp only [defines, ite_true]
          cases hr : (s.names.getD sym.name {}).row with
          | none =>
            simp only [hr] at h ⊢
            cases hs : (s.names.getD sym.name {}).supplied with
            | none => simp only [hs] at h ⊢; cases h; rfl
            | some old =>
              simp only [hs] at h ⊢
              obtain ⟨_, hk, h⟩ := bind_ok.mp h
              refine bind_ok.mpr ⟨_, hk, ?_⟩
              cases hw : Symbol.weak sym <;> simp only [hw] at h ⊢ <;> cases h <;> rfl
          | some r =>
            simp only [hr] at h ⊢
            split at h
            · rename_i old ho
              split at h
              · cases h
              · rename_i kind
                simp only [kind, ite_false]
                cases hw : Symbol.weak sym <;> cases hv : Symbol.weak old <;> cases hm : s.multiple <;>
                  simp only [hw, hv, hm] at h ⊢ <;> cases h <;> simp_all <;> rfl
            · cases h
        · rename_i defines
          simp only [defines, Bool.false_eq_true, ite_false]
          split at h
          · rename_i hw; simp only [hw, ite_true]; cases h; rfl
          · rename_i hw; simp only [hw, Bool.false_eq_true, ite_false]; cases h; rfl
    · cases h
  · cases h

theorem Loading.step_lax {s t : Loading} {e is} (h : s.step e = .ok (t, is)) : s.lax.step e = .ok (t.lax, is) := by
  cases e with
  | start => cases h; rfl
  | symbol => exact Loading.symbol_lax h
  | finish =>
    cases hr : s.reading with
    | nil => simp only [step, hr] at h; cases h
    | cons f o =>
      simp only [step, hr] at h
      cases h
      simp only [step, lax, hr]
  | offer name member =>
    simp only [step, offer] at h ⊢
    change Except.ok (if (s.names.getD name {}).found ∨ (s.names.getD name {}).member.isSome ∧ (s.names.getD name {}).late = false then _ else _) = _
    split at h <;> rename_i known <;> cases h
    · rw [ite_eq_left known]
    · rw [ite_eq_right known]; rfl
  | supply name what =>
    simp only [step, supply, lax] at h ⊢
    split at h <;> cases h <;> simp_all
  | need => cases h; rfl
  | wrap w =>
    simp only [step, lax, need] at h ⊢
    split at h <;> cases h <;> simp_all <;> rfl

theorem Loading.go_lax {s t : Loading} {pool rest : Pool Task} {front back : List Task}
    (h : Loading.walk.go s pool front back = .ok (t, rest)) : Loading.walk.go s.lax pool front back = .ok (t.lax, rest) := by
  fun_induction Walk.go Loading.walk s pool front back with
  | case1 => cases h; unfold Walk.go; rfl
  | case2 s pool e es ih => rw [Walk.go]; exact ih h
  | case3 => cases h
  | case4 s pool back e front u asked ok r deep ih =>
    have ok : s.lax.step e = .ok (u.lax, asked) := Loading.step_lax ok
    rw [Walk.go]
    simp only [show Loading.walk.step s.lax e = .ok (u.lax, asked) from ok, deep, ite_true]
    exact ih h
  | case5 _ _ _ _ _ _ _ _ _ shallow => exact absurd rfl shallow

theorem Loading.run_lax {s t : Loading} {pool rest : Pool Task} {work : List Task}
    (h : Loading.walk.run s pool work = .ok (t, rest)) : Loading.walk.run s.lax pool work = .ok (t.lax, rest) := go_lax h

theorem loadStubs_lax {stubs fuel done names} {s t : Loading} {pool : Pool Task}
    (h : loadStubs stubs fuel done s pool = .ok (names, t)) : loadStubs stubs fuel done s.lax pool = .ok (names, t.lax) := by
  induction fuel generalizing done names s t pool with
  | zero => cases h; rfl
  | succ fuel ih =>
    unfold loadStubs at h ⊢
    obtain ⟨used, found, h⟩ := bind_ok.mp h
    refine bind_ok.mpr ⟨used, found, ?_⟩
    dsimp only at h ⊢
    split at h
    · rename_i none_
      simp only [none_, ite_true]
      cases h; rfl
    · rename_i some_
      simp only [some_]
      obtain ⟨⟨u, rest⟩, ran, h⟩ := bind_ok.mp h
      obtain ⟨⟨more, v⟩, again, h⟩ := bind_ok.mp h
      cases h
      exact bind_ok.mpr ⟨_, Loading.run_lax ran, bind_ok.mpr ⟨_, ih again, rfl⟩⟩

theorem resolve_lax {asked} {o : Options} {inputs l} (h : resolveIn asked o inputs = .ok l) :
    resolveIn asked {o with multiple := true} inputs = .ok {l with options.multiple := true} := by
  obtain ⟨⟨pool, work⟩, shelved, h⟩ := bind_ok.mp h
  obtain ⟨⟨s, pool⟩, ran, h⟩ := bind_ok.mp h
  obtain ⟨⟨t, pool⟩, after, h⟩ := bind_ok.mp h
  obtain ⟨⟨names, u⟩, stubbed, h⟩ := bind_ok.mp h
  cases h
  exact bind_ok.mpr ⟨_, shelved, bind_ok.mpr ⟨_, Loading.run_lax ran, bind_ok.mpr ⟨_, Loading.run_lax after,
    bind_ok.mpr ⟨_, loadStubs_lax stubbed, rfl⟩⟩⟩⟩

theorem Link.Chosen.once {l : Link} (h : Chosen l) : ¬ l.Twice := by
  rintro ⟨name, r, q, s, t, ne, hr, hq, hs, ht, sr, st⟩
  rcases h.best name r s hr hs with ⟨c, d, hc, _, _, one⟩ | ⟨weak, _⟩
  · rcases h.best name q t hq ht with ⟨c', d', hc', _, _, two⟩ | ⟨weak, _⟩
    · cases hc.symm.trans hc'
      exact ne ((one sr).symm.trans (two st))
    · rw [st] at weak; cases weak
  · rw [sr] at weak; cases weak

/-! ## The Lean linker meets the claim -/

private theorem reference_linked {files : Files} {args : List String} {j : Job} {b : ByteArray}
    (read : (Job.read args : Snapshot Job).run files = .ok j) (ok : reference files args = some b) :
    ∃ warnings, Meaning.link j.settings j.inputs = .ok (b, warnings) := by
  simp only [reference, read, bind, Except.bind] at ok
  cases made : Meaning.link j.settings j.inputs with
  | error e => simp [Job.link, made, Functor.map, Except.map, Except.toOption] at ok
  | ok x =>
    simp only [Job.link, made, Functor.map, Except.map, Except.toOption, Option.some.injEq] at ok
    exact ⟨x.2, by rw [← ok]⟩

/-- The Lean linker is correct on every link, and needs no excuse. -/
theorem reference_equivalent : EquivalentIf (fun _ _ => True) (fun _ => False) reference where
  accepts _ _ _ _ _ ok := .inl ok
  refuses files args j _ asks clash := by
    cases ok : reference files args with
    | none => rfl
    | some b =>
      exfalso
      obtain ⟨_, made⟩ := reference_linked asks.read ok
      obtain ⟨l, selected, sound⟩ := link_sound made
      rcases clash _ ⟨_, fun _ => .rfl, resolve_lax selected⟩ with twice | wrong
      · obtain ⟨_, _, _, _, kept, _⟩ := sound.preserves
        exact Link.Chosen.once kept.chosen twice
      · obtain ⟨_, _, made⟩ := bind_ok.mp made
        obtain ⟨_, again, made⟩ := bind_ok.mp made
        cases Except.ok.inj (selected.symm.trans again)
        obtain ⟨_, refused, _⟩ := bind_ok.mp made
        obtain ⟨_, wrong⟩ := Option.isSome_iff_exists.mp (show l.wrongWidth.isSome = true from wrong)
        simp only [Settings.refuse, wrong] at refused
        cases refused
  right files args j b _ asks ok := by
    obtain ⟨_, made⟩ := reference_linked asks.read ok
    obtain ⟨l, selected, sound⟩ := link_sound made
    exact ⟨l, ⟨_, fun _ => .rfl, selected⟩, sound.right⟩

end WasmLink.Meaning
