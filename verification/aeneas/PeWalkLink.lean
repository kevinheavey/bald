import PeLinkLookup
import SplitDollar
import PeLinkFallback

/-! A link of two objects, as the claim has it. The first has the entry point `s`, which calls `f`, a list of the C runtime that names `s`, data that
nothing refers to, and the weak name `w`, which stands for `f`. The second has the function `f` in a group of its own. An exception row and a member of that list go with it by their
definitions, and unwind data does so by its name. All that is in it stays, but not the data. For this link the assumptions of the stage `Keeps`
hold. -/
open CoreLink PeLink PeLink.Link PeLink.Meaning
open Std (HashMap)
namespace PeWalkLink
set_option linter.unusedSimpArgs false

/-! ## The files -/

def code : Section := ⟨".text", 0x60000020, none, 8, ⟨.replicate 8 0⟩, #[⟨4, 4, 1, 0⟩], none⟩
def list : Section := ⟨".CRT$XCU", 0x40000040, none, 8, ⟨.replicate 8 0⟩, #[⟨0, 1, 0, 0⟩], none⟩
def spare : Section := ⟨".data", 0xc0001040, none, 8, ⟨.replicate 8 0⟩, #[], some ⟨.any, some 2, 8, 0⟩⟩
def function : Section := ⟨".text$f", 0x60001020, none, 8, ⟨.replicate 8 0⟩, #[], some ⟨.any, some 0, 8, 0⟩⟩
def row : Section := ⟨".pdata", 0x40001040, none, 12, ⟨.replicate 12 0⟩, #[⟨0, 3, 0, 0⟩, ⟨4, 3, 0, 8⟩, ⟨8, 3, 0, 0⟩], some ⟨.associative 0, none, 12, 0⟩⟩
def unwind : Section := ⟨".xdata$f", 0x40001040, none, 4, ⟨.replicate 4 0⟩, #[], some ⟨.any, none, 4, 0⟩⟩
def member : Section := ⟨".CRT$XCU", 0x40001040, none, 8, ⟨.replicate 8 0⟩, #[⟨0, 1, 0, 0⟩], some ⟨.associative 0, none, 8, 0⟩⟩

def s : Symbol := ⟨"s", .inside 0, 0, 2, true, none⟩
def f : Symbol := ⟨"f", .undefined, 0, 2, true, none⟩
def g : Symbol := ⟨"g", .inside 2, 0, 2, false, none⟩
def w : Symbol := ⟨"w", .undefined, 0, 105, false, some ⟨1, 3⟩⟩
def f' : Symbol := ⟨"f", .inside 0, 0, 2, true, none⟩

def first : ObjectFile := ⟨"a.obj", some .x64, #[code, list, spare], #[s, f, g, w], [], 0, #[]⟩
def second : ObjectFile := ⟨"b.obj", some .x64, #[function, row, unwind, member], #[f'], [], 0, #[]⟩
/-- The linker defines nothing here. -/
def own : ObjectFile := ⟨"linker", some .x64, #[], #[], [], 0, #[]⟩

/-! ## The link -/

def table : Table Claim where
  globals := #[⟨"s", some ⟨1, 0, .regular⟩, false, true⟩, ⟨"f", some ⟨2, 0, .comdat .any ⟨.replicate 8 0⟩ 8 8 0⟩, false, true⟩,
    ⟨"g", some ⟨1, 2, .comdat .any ⟨.replicate 8 0⟩ 8 8 0⟩, false, false⟩,
    ⟨"w", some ⟨1, 3, .fallback (some "f") false 3⟩, false, false⟩]
  index := ((({} : HashMap String Nat).insert "s" 0 |>.insert "f" 1).insert "g" 2).insert "w" 3

/-- As `lld-link /entry:s a.obj b.obj` has it. -/
def link : Meaning.Link where
  options := { job := { Style.microsoft.job with machine := some .x64 } }
  entry := some "s"
  resolved := { table, files := #[.object own, .object first, .object second], roots := ["s"], own := true }

/-- What stays, by object and number. -/
def stay (o n : Nat) : Bool := o == 0 && n < 2 || o == 1 && n < 4

/-- What stays and has a place. The linker sorts the exception rows of all files. -/
def kept : Thing → Bool
  | .part 1 n => n < 2
  | .part 2 n => n < 4 && n != 1
  | _ => false

def selected : Selected where
  object f := match f with
    | 1 => some 0
    | 2 => some 1
    | _ => none
  file o := match o with
    | 0 => some first
    | 1 => some second
    | _ => none
  names n := if n = "w" then some (.symbol 1 0) else if n = "g" then some (.symbol 0 2) else if n = "f" then some (.symbol 1 0) else if n = "s" then some (.symbol 0 0) else none

def marked : Marked where
  part := stay
  common _ _ := false
  slot _ := false
  jump _ := false
  cell _ := false
  made _ := false
  own _ := false

/-! ## What the names lead to -/

/-- Whether a name begins so. -/
theorem starts {a b : String} : a.startsWith b = decide (b.toList <+: a.toList) := by
  cases h : a.startsWith b with
  | true => exact (decide_eq_true (String.startsWith_string_iff.mp h)).symm
  | false => exact (decide_eq_false (String.startsWith_string_eq_false_iff.mp h)).symm

theorem own_ (n : String) : ownName link.options.job n = String.ofList ((n.toList.splitOnP (· == '$')).headD n.toList) := by
  show (n.splitOn "$").headD n = _
  rw [SplitDollar.split_dollar]
  cases n.toList.splitOnP (· == '$') with
  | nil => simp
  | cons => rfl

theorem found (n : String) : link.resolved.table.find? n =
    if n = "w" then table.globals[3]? else if n = "g" then table.globals[2]? else if n = "f" then table.globals[1]? else if n = "s" then table.globals[0]? else none := by
  show table.find? n = _
  unfold Table.find?
  rw [show table.index[n]? = if n = "w" then some 3 else if n = "g" then some 2 else if n = "f" then some 1 else if n = "s" then some 0 else none by
    simp only [table, Std.HashMap.getElem?_insert, beq_iff_eq, eq_comm (b := n)]
    simp]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- A name in a file leads to the definition that counts. -/
theorem follows {r : Resolved} {fuel f k : Nat} {o : ObjectFile} {y : Symbol} {g d} (file : r.files[f]? = some (.object o))
    (symbol : o.symbols[k]? = some y) (shared : y.isGlobal = true) (name : r.table.find? y.name = some g) (chosen : g.chosen = some d) :
    ((d.file, d.symbol) ≠ (f, k) → r.follow (fuel+1) (f, k) = r.follow fuel (d.file, d.symbol)) ∧
      ((d.file, d.symbol) = (f, k) → y.weak = none → r.follow (fuel+1) (f, k) = some (f, k)) := by
  have open_ : r.follow (fuel+1) (f, k) = if (d.file, d.symbol) != (f, k) then r.follow fuel (d.file, d.symbol) else match y.weak with
      | some w => r.follow fuel (f, w.fallback)
      | none => some (f, k) := by
    conv => lhs; unfold Resolved.follow
    simp only [file, symbol, shared, name, chosen, Option.bind_some, Option.bind_eq_bind, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  refine ⟨fun ne => ?_, fun e plain => ?_⟩
  · rw [open_, ite_eq_left (by simpa using ne)]
  · rw [open_, ite_eq_right (by simp [e]), plain]
theorem defined_s : link.resolved.definition 1 0 = some (1, 0) := (follows (fuel := 9) (o := first) rfl rfl rfl (found _) rfl).2 rfl rfl
theorem defined_f : link.resolved.definition 2 0 = some (2, 0) := (follows (fuel := 9) (o := second) rfl rfl rfl (found _) rfl).2 rfl rfl
theorem defined_g : link.resolved.definition 1 2 = some (1, 2) := (follows (fuel := 9) (o := first) rfl rfl rfl (found _) rfl).2 rfl rfl
theorem defined_call : link.resolved.definition 1 1 = some (2, 0) :=
  ((follows (fuel := 9) (o := first) rfl rfl rfl (found _) rfl).1 (by decide)).trans ((follows (fuel := 8) (o := second) rfl rfl rfl (found _) rfl).2 rfl rfl)

/-- The weak name leads on to its fallback. -/
theorem weakly : Weakly link.resolved "w" "f" 1 3 first w f ⟨1, 3⟩ where
  chosen := ⟨⟨1, 3, .fallback (some "f") false 3⟩, by rw [found]; rfl, rfl, rfl⟩
  file := rfl
  symbol := rfl
  shared := rfl
  name := rfl
  weak := rfl
  fallback := rfl
  shared' := rfl
  name' := rfl
theorem defined_w : link.resolved.definition 1 3 = some (2, 0) := by
  have once : link.resolved.follow 10 (1, 3) = link.resolved.follow 9 (1, 1) := by
    conv => lhs; unfold Resolved.follow
    simp only [show link.resolved.files[1]? = some (.object first) from rfl, show first.symbols[3]? = some w from rfl, show w.isGlobal = true from rfl, found,
      Option.bind_some, Option.bind_eq_bind, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  exact once.trans (((follows (fuel := 8) (o := first) rfl rfl rfl (found _) rfl).1 (by decide)).trans ((follows (fuel := 7) (o := second) rfl rfl rfl (found _) rfl).2 rfl rfl))

/-! ## Sections one by one -/

inductive Part : Nat → Nat → ObjectFile → Section → Prop
  | code : Part 1 0 first code
  | list : Part 1 1 first list
  | spare : Part 1 2 first spare
  | function : Part 2 0 second function
  | row : Part 2 1 second row
  | unwind : Part 2 2 second unwind
  | member : Part 2 3 second member

theorem files {f : Nat} {o : ObjectFile} (h : link.object? f = some o) : f = 0 ∧ o = own ∨ f = 1 ∧ o = first ∨ f = 2 ∧ o = second := by
  match f with
  | 0 => cases h; simp
  | 1 => cases h; simp
  | 2 => cases h; simp
  | _+3 => cases h

theorem part {f n : Nat} {o : ObjectFile} {s : Section} (h : link.object? f = some o) (h' : o.sections[n]? = some s) : Part f n o s := by
  rcases files h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [own] at h'
  · match n with
    | 0 => cases h'; exact .code
    | 1 => cases h'; exact .list
    | 2 => cases h'; exact .spare
    | _+3 => simp [first] at h'
  · match n with
    | 0 => cases h'; exact .function
    | 1 => cases h'; exact .row
    | 2 => cases h'; exact .unwind
    | 3 => cases h'; exact .member
    | _+4 => simp [second] at h'

theorem part' {f n : Nat} {s : Section} (h : link.section? f n = some s) : ∃ o, link.object? f = some o ∧ Part f n o s := by
  obtain ⟨o, ho, hs⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨o, ho, part ho hs⟩

theorem rows_ {f n o s} (h : Part f n o s) (is : isRows link.options.job s.name = true) : n = 1 ∧ f = 2 ∧ o = second ∧ s = row := by
  cases h <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | (simp only [isRows, own_] at is; exact absurd is (by decide))

theorem listed_ {f n o s} (h : Part f n o s) (is : Meaning.listed link.options.job s.name = true) : f = 1 ∧ n = 1 ∧ o = first ∧ s = list ∨ f = 2 ∧ n = 3 ∧ o = second ∧ s = member := by
  cases h <;> first | exact .inl ⟨rfl, rfl, rfl, rfl⟩ | exact .inr ⟨rfl, rfl, rfl, rfl⟩ | (simp only [Meaning.listed, own_, starts] at is; exact absurd is (by decide))

theorem remade_ {f n o s} (h : Part f n o s) : link.remade s = decide (f = 2 ∧ n = 1) := by
  cases h <;> (simp only [Link.remade, isRows, own_, starts]; decide)

theorem slot_ {f n : Nat} : link.slotOf f n = none := by
  cases h : link.object? f with
  | none =>
    have far : link.resolved.files[f]? = none := by
      match f with
      | 0 | 1 | 2 => cases h
      | _+3 => rfl
    simp only [Link.slotOf, far]
  | some o =>
    have is : link.resolved.files[f]? = some (.object o) := by
      rcases files h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    cases hs : o.sections[n]? with
    | none => simp [Link.slotOf, is, hs]
    | some s =>
      have no : ¬ ".idata$5".toList <+: s.name.toList := by cases part h hs <;> decide
      simp [Link.slotOf, is, hs, show ¬ ['.', 'i', 'd', 'a', 't', 'a', '$', '5'] <+: s.name.toList from no]

theorem chosen_ {f n o s} (h : Part f n o s) : link.resolved.discarded f o n = false := by
  cases h <;> first | rfl | (simp only [Resolved.discarded, found]; rfl)

/-- No name here has a definition that counts only without another. -/
theorem firm (n : String) : ((link.resolved.table.find? n).bind (·.chosen)).any (·.claim matches .fallback _ true _) = false := by
  rw [found]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> rfl
theorem met (f k : Nat) : link.resolved.unmet f k = false := by
  have none_ (o : ObjectFile) : (o.symbols[k]?).any (fun y => y.needs && ((link.resolved.table.find? y.name).bind (·.chosen)).any (·.claim matches .fallback _ true _)) = false := by
    cases o.symbols[k]? with
    | none => rfl
    | some y => exact (congrArg (y.needs && ·) (firm y.name)).trans (Bool.and_false _)
  unfold Resolved.unmet
  split
  · exact (congrArg (_ && ·) (none_ _)).trans (Bool.and_false _)
  · exact Bool.and_false _

theorem meaning_ {f n o s} {k : Nat} {y : Symbol} (h : Part f n o s) (file : link.resolved.files[f]? = some (.object o)) (at_ : o.symbols[k]? = some y) (inside : y.location = .inside n) :
    link.meaning f k = .ok (.place (.part f n) y.value) := by
  have some_ : f ≠ 0 := by cases h <;> decide
  simp [Link.meaning, file, at_, inside, must, some_, chosen_ h, slot_, require, bind, Except.bind, pure, Except.pure]
theorem refers {f k : Nat} {d} {t} (to_ : link.resolved.definition f k = some d) (is : link.meaning d.1 d.2 = .ok t) : link.referent f k = .ok t := by
  simp [Link.referent, met, to_, is]
theorem means_s : link.referent 1 0 = .ok (.place (.part 1 0) 0) := refers defined_s (meaning_ (y := s) .code rfl rfl rfl)
theorem means_call : link.referent 1 1 = .ok (.place (.part 2 0) 0) := refers defined_call (meaning_ (y := f') .function rfl rfl rfl)
theorem means_f : link.referent 2 0 = .ok (.place (.part 2 0) 0) := refers defined_f (meaning_ (y := f') .function rfl rfl rfl)
theorem means_g : link.referent 1 2 = .ok (.place (.part 1 2) 0) := refers defined_g (meaning_ (y := g) .spare rfl rfl rfl)
theorem means_w : link.referent 1 3 = .ok (.place (.part 2 0) 0) := refers defined_w (meaning_ (y := f') .function rfl rfl rfl)
theorem entry_ : link.named "s" = .ok (.place (.part 1 0) 0) := by
  have : link.resolved.named "s" = some (1, 0) := by unfold Resolved.named; rw [found]; exact defined_s
  unfold Link.named
  rw [this]
  exact meaning_ (y := s) .code rfl rfl rfl
theorem asked_ : link.asked = [] := rfl
theorem wanted_ : link.wanted = ["s", "_tls_used", "_load_config_used"] := by
  have : link.unconfigured = false := by unfold Link.unconfigured; rw [found]; rfl
  unfold Link.wanted Link.directories
  rw [this, asked_]
  rfl
/-- Nothing defines the other names that are asked for. -/
theorem unnamed {n : String} (mem : n ∈ link.wanted) (other : n ≠ "s") {r} (h : link.named n = .ok r) : False := by
  have : link.resolved.named n = none := by
    unfold Resolved.named
    rw [wanted_] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact absurd rfl other
    all_goals rw [found]; rfl
  unfold Link.named at h
  rw [this] at h
  cases h

theorem leaders_f (n : String) : second.leaders[n]? = if n = "f" then some 0 else none := by
  have : second.leaders = HashMap.ofList [("f", 0), ("f", 0)] := by
    unfold ObjectFile.leaders
    simp only [starts, SplitDollar.split_dollar]
    refine congrArg HashMap.ofList ?_
    decide
  rw [this, HashMap.ofList_eq_insertMany_empty, HashMap.insertMany_cons, HashMap.insertMany_cons, HashMap.insertMany_nil,
    HashMap.getElem?_insert, HashMap.getElem?_insert, HashMap.getElem?_empty]
  by_cases h : n = "f"
  · subst h; rfl
  · have no : ("f" == n) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp only [no, h, Bool.false_eq_true, ite_false]

/-! ## What `PeLinkBald` and `PeLinkKept` ask of the link -/

theorem symbols_ {f k : Nat} {o : ObjectFile} {y : Symbol} (h : link.object? f = some o) (h' : o.symbols[k]? = some y) :
    f = 1 ∧ k = 0 ∧ o = first ∧ y = s ∨ f = 1 ∧ k = 1 ∧ o = first ∧ y = PeWalkLink.f ∨ f = 1 ∧ k = 2 ∧ o = first ∧ y = g ∨ f = 2 ∧ k = 0 ∧ o = second ∧ y = f' ∨ f = 1 ∧ k = 3 ∧ o = first ∧ y = w := by
  rcases files h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [own] at h'
  · match k with
    | 0 => cases h'; exact .inl ⟨rfl, rfl, rfl, rfl⟩
    | 1 => cases h'; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
    | 2 => cases h'; exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
    | 3 => cases h'; exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)))
    | _+4 => simp [first] at h'
  · match k with
    | 0 => cases h'; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)))
    | _+1 => simp [second] at h'

theorem object_ {f o : Nat} (h : selected.object f = some o) : f = 1 ∧ o = 0 ∨ f = 2 ∧ o = 1 := by
  match f with
  | 0 => cases h
  | 1 => cases h; simp
  | 2 => cases h; simp
  | _+3 => cases h

theorem file_ {o : Nat} {b : ObjectFile} (h : selected.file o = some b) : o = 0 ∧ b = first ∧ link.object? 1 = some b ∨ o = 1 ∧ b = second ∧ link.object? 2 = some b := by
  match o with
  | 0 => cases h; exact .inl ⟨rfl, rfl, rfl⟩
  | 1 => cases h; exact .inr ⟨rfl, rfl, rfl⟩
  | _+2 => cases h

/-- A section that Bald has, by its place in the claim. -/
theorem at_ {o n : Nat} {b : ObjectFile} {s : Section} (h : selected.file o = some b) (h' : b.sections[n]? = some s) : Part (o+1) n b s := by
  rcases file_ h with ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;> exact part h h'

theorem no_cell {f : Nat} {name : String} (h : link.object? f = some (localImport link.options.machine name)) : False := by
  rcases files h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> exact absurd (congrArg (·.sections.size) e) (by show ¬ (1 = _); decide)

theorem no_import {f : Nat} {i : ImportFile} (h : link.resolved.files[f]? = some (.import i)) : False := by
  match f with
  | 0 | 1 | 2 => cases h
  | _+3 => cases h

theorem same {f o : Nat} {b : ObjectFile} (h : link.object? f = some b) (_ : selected.object f = some o) : Same b b where
  sections _ _ := rfl
  symbols k y hy := by
    refine ⟨y, hy, rfl, rfl, .inl ⟨rfl, rfl, fun n inside => ?_⟩⟩
    rcases symbols_ h hy with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> cases inside <;> decide

theorem fits : selected.Fits link where
  apart f g o h h' := by
    rcases object_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases object_ h' with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> first | rfl | cases e
  own := rfl
  same f o h := by
    rcases object_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨first, first, rfl, rfl, same (f := 1) rfl h⟩
    · exact ⟨second, second, rfl, rfl, same (f := 2) rfl h⟩
  names f o p k y r h hp hy _ means := by
    rcases symbols_ hp hy with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · cases means_s.symm.trans means
      exact ⟨.symbol 0 0, rfl, 1, first, s, rfl, rfl, rfl, by simp [s, slot_]⟩
    · cases means_call.symm.trans means
      exact ⟨.symbol 1 0, rfl, 2, second, f', rfl, rfl, rfl, by simp [f', slot_]⟩
    · cases means_g.symm.trans means
      exact ⟨.symbol 0 2, rfl, 1, first, g, rfl, rfl, rfl, by simp [g, slot_]⟩
    · cases means_f.symm.trans means
      exact ⟨.symbol 1 0, rfl, 2, second, f', rfl, rfl, rfl, by simp [f', slot_]⟩
    · cases means_w.symm.trans means
      exact ⟨.symbol 1 0, rfl, 2, second, f', rfl, rfl, rfl, by simp [f', slot_]⟩
  wanted n mem r means := by
    by_cases is : n = "s"
    · subst is
      cases entry_.symm.trans means
      exact ⟨.symbol 0 0, rfl, 1, first, s, rfl, rfl, rfl, by simp [s, slot_]⟩
    · exact (unnamed mem is means).elim
  cells f name h := (no_cell h).elim

theorem marks : marked.Fits selected link kept where
  part f o b n s h hb hs whole _ := by
    rcases object_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases at_ hb hs <;> rfl
    · have := remade_ (at_ hb hs)
      cases at_ hb hs <;> first | rfl | (rw [this] at whole; cases whole)
  slotted f o b n _ _ _ h := by rw [slot_] at h; cases h
  common f o b p k y z n h hb _ _ hz common _ := by
    obtain ⟨f', there⟩ : ∃ f', link.object? f' = some b := by rcases file_ hb with ⟨_, _, hb⟩ | ⟨_, _, hb⟩ <;> exact ⟨_, hb⟩
    rcases symbols_ there hz with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases common
  slot f i h := (no_import h).elim
  jump f i h := (no_import h).elim
  cell f name h := (no_cell h).elim
  made _ := rfl
  own _ := rfl
  parts f n h := by
    refine ⟨slot_, ?_⟩
    match f, n with
    | 1, 0 => exact ⟨_, rfl, remade_ .code⟩
    | 1, 1 => exact ⟨_, rfl, remade_ .list⟩
    | 2, 0 => exact ⟨_, rfl, remade_ .function⟩
    | 2, 2 => exact ⟨_, rfl, remade_ .unwind⟩
    | 2, 3 => exact ⟨_, rfl, remade_ .member⟩
    | 0, _ | 2, 1 | _+3, _ => cases h
    | 1, n+2 => simp only [kept, decide_eq_true_eq] at h; omega
    | 2, n+4 => simp [kept] at h; omega
  slots f n h := by cases h
  jumps f h := by cases h
  names name h := by cases h

/-- What the relocations of a section lead to. -/
theorem fields {f n o s} (h : Part f n o s) : ∀ q ∈ s.fixups.toList, (∃ r, link.rule? q = .ok r) ∧ (∃ y, o.symbols[q.target]? = some y) ∧
    ∃ g, link.referent f q.target = .ok (.place (.part g 0) 0) ∧ kept (.part g 0) = true ∧ (g = 1 ∨ g = 2) := by
  intro q mem
  cases h with
  | spare | function | unwind => cases mem
  | code => cases List.mem_singleton.mp mem; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, 2, means_call, rfl, .inr rfl⟩
  | list => cases List.mem_singleton.mp mem; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, 1, means_s, rfl, .inl rfl⟩
  | member => cases List.mem_singleton.mp mem; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, 2, means_f, rfl, .inr rfl⟩
  | row =>
    have mem : q ∈ [⟨0, 3, 0, 0⟩, ⟨4, 3, 0, 8⟩, ⟨8, 3, 0, 0⟩] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, 2, means_f, rfl, .inr rfl⟩

theorem known : link.Known selected where
  file f n s h := by obtain ⟨o, _, h⟩ := part' h; cases h <;> exact .inl rfl
  own n s h := by obtain ⟨o, _, h⟩ := part' h; cases h
  tentative f o b n s h hb hs far := by
    obtain ⟨p, hp, h'⟩ := part' hs
    rcases object_ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb <;> cases h' <;> exact absurd far (by decide)
  symbols f n s h q mem := by
    obtain ⟨o, ho, h⟩ := part' h
    obtain ⟨_, ⟨y, hy⟩, _⟩ := fields h q mem
    rw [ho, Option.bind_some, hy]
    rfl
  rows f n s h _ := by obtain ⟨o, _, h⟩ := part' h; cases h <;> rfl
  listed f n s h is := by
    obtain ⟨o, _, h⟩ := part' h
    refine ⟨slot_, ?_⟩
    have whole := remade_ h
    rcases listed_ h is with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨whole, .inr ⟨0, first, rfl, rfl, by decide⟩⟩
    · exact ⟨whole, .inr ⟨1, second, rfl, rfl, by decide⟩⟩

theorem apart : link.Apart where
  fields f n s h q mem _ r g k s' to_ is hs := by
    obtain ⟨o, _, h⟩ := part' h
    obtain ⟨_, _, g', to', _, _⟩ := fields h q mem
    cases to'.symm.trans to_
    cases is
    obtain ⟨_, _, h⟩ := part' hs
    rw [remade_ h]
    simp
  names n mem g k offset s' to_ hs := by
    by_cases is : n = "s"
    · subst is
      cases entry_.symm.trans to_
      obtain ⟨_, _, h⟩ := part' hs
      rw [remade_ h]
      simp
    · exact (unnamed mem is to_).elim

theorem means : link.Means kept where
  fields f n s _ h q mem := by
    obtain ⟨o, _, h⟩ := part' h
    obtain ⟨⟨r, is⟩, _, g, to_, _⟩ := fields h q mem
    exact ⟨r, is, fun _ _ => ⟨_, to_⟩⟩
  entry n is := by cases is; exact ⟨_, _, entry_⟩
  exports a mem := by rw [asked_] at mem; cases mem
  helper some_ := absurd rfl some_

theorem rowed : link.Rowed where
  kinds f o n s ho hs is _ _ q mem := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := rows_ (part ho hs) is
    have mem : q ∈ [⟨0, 3, 0, 0⟩, ⟨4, 3, 0, 8⟩, ⟨8, 3, 0, 0⟩] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> rfl
  places _ f o n s p q h q' mem _ := by
    obtain ⟨_, _, g, to_, _⟩ := fields (part h.object h.section_) q' mem
    exact ⟨g, 0, 0, to_⟩

/-! ## The walk -/

/-- What the walk of Bald has to say of this link. -/
structure Walks (w : Walked) : Prop where
  chosen : ∀ o n, w.chosen o n = true ↔ o = 0 ∧ n < 3 ∨ o = 1 ∧ n < 4
  root : ∀ o n, w.root o n = true ↔ o = 0 ∧ n < 2
  parent : ∀ o n p, w.parent o n = some p ↔ o = 1 ∧ 0 < n ∧ n < 4 ∧ p = 0
  spared : ∀ o n, w.spared o n = false
  asked : w.asked = ["s", "_tls_used", "_load_config_used"]
  s : w.name "s" = some (0, 0)
  f : w.name "f" = some (1, 0)
  /-- Nothing has the other names. -/
  others : w.name "_tls_used" = none ∧ w.name "_load_config_used" = none

variable {w : Walked}

theorem fields' {o n : Nat} {b : ObjectFile} {s : Section} {y : Symbol} (hb : selected.file o = some b) (hs : b.sections[n]? = some s) {q : Fixup} (mem : q ∈ s.fixups.toList)
    (hy : b.symbols[q.target]? = some y) : y.isGlobal = true ∧ (y.name = "s" ∨ y.name = "f") := by
  cases at_ hb hs with
  | spare | function | unwind => cases mem
  | code | list | member => cases List.mem_singleton.mp mem; cases hy; decide
  | row =>
    have mem : q ∈ [⟨0, 3, 0, 0⟩, ⟨4, 3, 0, 8⟩, ⟨8, 3, 0, 0⟩] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> cases hy <;> decide

/-- Some roots may count for nothing. Here all of them do count. -/
def counts (_ _ : Nat) : Bool := true

theorem stay_ {o n : Nat} : stay o n = true ↔ o = 0 ∧ n < 2 ∨ o = 1 ∧ n < 4 := by simp [stay]

theorem reaches (h : Walks w) (o n : Nat) : (w.least selected counts).reached o n = stay o n := by
  refine Bool.eq_iff_iff.mpr (Walked.least_reached.trans ⟨fun needs => ?_, fun is => ?_⟩)
  · rw [stay_]
    have named {n r} (is : n = "s" ∨ n = "f") (to_ : w.name n = some r) : r.1 = 0 ∧ r.2 < 2 ∨ r.1 = 1 ∧ r.2 < 4 := by
      rcases is with rfl | rfl
      · cases h.s.symm.trans to_; simp
      · cases h.f.symm.trans to_; simp
    cases needs with
    | root _ root _ => exact .inl ((h.root _ _).mp root)
    | asked mem to_ =>
      rw [h.asked] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact named (.inl rfl) to_
      · cases h.others.1.symm.trans to_
      · cases h.others.2.symm.trans to_
    | child _ parent _ => obtain ⟨rfl, _, lt, _⟩ := (h.parent _ _ _).mp parent; exact .inr ⟨rfl, lt⟩
    | shared hb hs _ mem hy _ to_ => exact named (fields' hb hs mem hy).2 to_
    | local_ hb hs _ mem hy alone => rw [(fields' hb hs mem hy).1] at alone; cases alone
  · have zero (n : Nat) (lt : n < 2) : w.Needs selected counts 0 n := .root ((h.chosen _ _).mpr (.inl ⟨rfl, by omega⟩)) ((h.root _ _).mpr ⟨rfl, lt⟩) rfl
    have one : w.Needs selected counts 1 0 :=
      .shared (o := 0) (n := 0) (b := first) (s := code) (y := PeWalkLink.f) (q := ⟨4, 4, 1, 0⟩) (r := (1, 0)) rfl rfl (zero 0 (by decide)) (.head _) rfl rfl h.f
    rcases stay_.mp is with ⟨rfl, lt⟩ | ⟨rfl, lt⟩
    · exact zero n lt
    · by_cases first_ : n = 0
      · subst first_; exact one
      · exact .child ((h.chosen _ _).mpr (.inr ⟨rfl, lt⟩)) ((h.parent _ _ _).mpr ⟨rfl, by omega, lt, rfl⟩) one

theorem whole (w : Walked) : (w.least selected counts).Whole selected := by
  intro o b n s y t hb hs _ q mem hy alone _
  rw [(fields' hb hs mem hy).1] at alone
  cases alone

theorem inside {n : String} {h} (is : selected.names n = some h) : ∃ r, selected.within h = some r ∧ stay 0 0 = true ∧ h.filled .x64 = false := by
  simp only [selected] at is
  split at is
  · cases is; exact ⟨(1, 0), rfl, rfl, rfl⟩
  split at is
  · cases is; exact ⟨(0, 2), rfl, rfl, rfl⟩
  split at is
  · cases is; exact ⟨(1, 0), rfl, rfl, rfl⟩
  split at is
  · cases is; exact ⟨(0, 0), rfl, rfl, rfl⟩
  · cases is

theorem planned (h : Walks w) : marked.Planned selected (w.least selected counts) link.options.machine where
  part o n := by rw [reaches h, show (w.least selected counts).spared o n = false from h.spared o n]; exact (Bool.or_false _).symm
  spared o b n s _ _ _ is := by rw [show (w.least selected counts).spared o n = false from h.spared o n] at is; cases is
  names n h' _ is out := by obtain ⟨_, is, _⟩ := inside is; rw [is] at out; cases out
  common o b k y hb hy alone := by
    rcases file_ hb with ⟨rfl, _, hb⟩ | ⟨rfl, _, hb⟩ <;> rcases symbols_ hb hy with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases alone
  cells _ is := by cases is
  jumps _ is := by cases is

/-! ## The other assumptions of `walk_keeps` -/

theorem bare {f i o n s} (h : link.Bare selected kept f i o n s) : f = 1 ∧ i = 0 ∧ n = 1 ∧ o = first ∧ s = list ∨ f = 2 ∧ i = 1 ∧ n = 3 ∧ o = second ∧ s = member := by
  rcases listed_ (part h.object h.section_) h.listed with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · cases h.is; simp
  · cases h.is; simp

/-- Both members of the list are such sections. -/
theorem bare_list : link.Bare selected kept 1 0 first 1 list where
  is := rfl
  object := rfl
  section_ := rfl
  chosen := chosen_ .list
  listed := by simp only [Meaning.listed, own_, starts]; decide
  loaded := by decide
  used := ⟨1, 1, list, rfl, rfl, by simp only [Meaning.listed, own_, starts]; decide, rfl⟩

theorem bare_member : link.Bare selected kept 2 1 second 3 member where
  is := rfl
  object := rfl
  section_ := rfl
  chosen := chosen_ .member
  listed := by simp only [Meaning.listed, own_, starts]; decide
  loaded := by decide
  used := ⟨1, 1, list, rfl, rfl, by simp only [Meaning.listed, own_, starts]; decide, rfl⟩

theorem chosen' (h : Walks w) : ∀ f i o n s, link.Bare selected kept f i o n s → w.chosen i n = true := by
  intro f i o n s is
  rcases bare is with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
  · exact (h.chosen _ _).mpr (.inl ⟨rfl, by decide⟩)
  · exact (h.chosen _ _).mpr (.inr ⟨rfl, by decide⟩)

theorem functions (h : Walks w) : ∀ f i o n s p q, selected.object f = some i → link.Row kept f o n s p q → w.chosen i n = true ∧
    ((w.least selected counts).root i n = true ∨ ∃ p, w.parent i n = some p ∧ (w.least selected counts).reached i p = true) := by
  intro f i o n s p q is r
  obtain ⟨rfl, rfl, _⟩ := rows_ (part r.object r.section_) r.rows
  cases is
  exact ⟨(h.chosen _ _).mpr (.inr ⟨rfl, by decide⟩), .inr ⟨0, (h.parent _ _ _).mpr ⟨rfl, by decide, by decide, rfl⟩, (reaches h 1 0).trans rfl⟩⟩

/-- There is such a row. -/
theorem row_ : link.Row kept 2 second 1 row 0 ⟨0, 3, 0, 0⟩ where
  object := rfl
  section_ := rfl
  rows := by simp only [isRows, own_]; decide
  machine := by decide
  chosen := chosen_ .row
  named := rfl
  mem := .head _
  at_ := rfl
  function := ⟨2, 0, 0, means_f, rfl⟩

theorem plain : ∀ n ∈ link.wanted, ∀ h, selected.names n = some h → h.filled link.options.machine = false :=
  fun _ _ _ is => (inside is).choose_spec.2.2

theorem ends : ∀ o n s, link.Needed kept 0 o n s → link.Used kept (tableName link.options.job s.name) → marked.own n = true := by
  intro o n s h _
  cases part h.object h.section_

/-! ## The weak name -/

theorem named_ (n : String) : link.resolved.named n = if n = "w" ∨ n = "f" then some (2, 0) else if n = "g" then some (1, 2) else if n = "s" then some (1, 0) else none := by
  unfold Resolved.named
  rw [found]
  by_cases w : n = "w"
  · subst w; exact defined_w
  by_cases g : n = "g"
  · subst g; exact defined_g
  by_cases f : n = "f"
  · subst f; exact defined_f
  by_cases s : n = "s"
  · subst s; exact defined_s
  simp only [w, g, f, s, or_self, ite_false]
  rfl

/-- The section of Bald's objects that a name lies in. -/
theorem lies_ {n : String} {r : Nat × Nat} (h : link.Lies selected n r) : (n = "w" ∨ n = "f") ∧ r = (1, 0) ∨ n = "g" ∧ r = (0, 2) ∨ n = "s" ∧ r = (0, 0) := by
  obtain ⟨h, p, means, is, inside⟩ := h
  -- What stands for a place in a section lies in that section.
  have there {f n v} (is : h.Is selected link (.place (.part f n) v)) : f = r.1+1 ∧ n = r.2 := by
    cases h with
    | symbol o k =>
      obtain ⟨f', q, y, hf, hq, hy, is⟩ := is
      split at is
      · cases is
      · next l =>
        rw [slot_] at is
        cases is
        rcases object_ hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hq <;> simp only [Selected.within, selected, Option.bind_some, hy, l] at inside <;> cases inside <;>
          exact ⟨rfl, rfl⟩
      · exact is.elim
    | data => obtain ⟨_, no, _⟩ := is; cases no
    | _ => cases inside
  unfold Link.named at means
  rw [named_] at means
  have second_ := meaning_ (k := 0) (y := f') .function rfl rfl rfl
  split at means
  · next f g to_ =>
    split at to_
    · next e =>
      cases to_
      cases second_.symm.trans means
      obtain ⟨a, b⟩ := there is
      exact .inl ⟨e, Prod.ext (by omega) b.symm⟩
    split at to_
    · next e =>
      cases to_
      cases (meaning_ (y := g) .spare rfl rfl rfl).symm.trans means
      obtain ⟨a, b⟩ := there is
      exact .inr (.inl ⟨e, Prod.ext (by omega) b.symm⟩)
    split at to_
    · next e =>
      cases to_
      cases (meaning_ (y := s) .code rfl rfl rfl).symm.trans means
      obtain ⟨a, b⟩ := there is
      exact .inr (.inr ⟨e, Prod.ext (by omega) b.symm⟩)
    · cases to_
  · cases means

/-- What a name means for Bald, it means in the link. -/
theorem real {n : String} {h : Sense} {s' : Nat × Nat} (is : selected.names n = some h) (_ : selected.within h = some s') : ∃ p, link.named n = .ok p ∧ h.Is selected link p := by
  unfold Link.named
  rw [named_]
  have second_ := meaning_ (k := 0) (y := f') .function rfl rfl rfl
  simp only [selected] at is
  split at is
  · next e => subst e; cases is; exact ⟨_, second_, 2, second, f', rfl, rfl, rfl, by simp [f', slot_]⟩
  split at is
  · next e => subst e; cases is; exact ⟨_, meaning_ (y := g) .spare rfl rfl rfl, 1, first, g, rfl, rfl, rfl, by simp [g, slot_]⟩
  split at is
  · next e => subst e; cases is; exact ⟨_, second_, 2, second, f', rfl, rfl, rfl, by simp [f', slot_]⟩
  split at is
  · next e => subst e; cases is; exact ⟨_, meaning_ (y := s) .code rfl rfl rfl, 1, first, s, rfl, rfl, rfl, by simp [s, slot_]⟩
  · cases is

/-! ## The names of the sections -/

theorem unled {f n o s} (h : Part f n o s) (no : Unled s) : f = 2 ∧ n = 2 ∧ s = unwind := by
  cases h <;> first
    | exact ⟨rfl, rfl, rfl⟩
    | exact absurd rfl no.1
    | exact absurd rfl ((no.2 _ rfl).2 0)
    | cases (no.2 _ rfl).1

theorem suffixed1 : Suffixed first where
  first n s h no := by cases (unled (part (f := 1) rfl h) no).1
  bare n s h no := by cases (unled (part (f := 1) rfl h) no).1

theorem suffixed2 : Suffixed second where
  first n s h no pre mem n' is p at_ := by
    obtain ⟨_, rfl, rfl⟩ := unled (part (f := 2) rfl h) no
    rw [leaders_f] at at_
    split at at_
    · next e => subst e; cases at_; exact ⟨by decide, fun k lt => absurd lt (Nat.not_lt_zero _)⟩
    · cases at_
  bare n s h no is := by
    obtain ⟨_, rfl, rfl⟩ := unled (part (f := 2) rfl h) no
    exact absurd is (by decide)

end PeWalkLink
