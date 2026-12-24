import Mathlib.Data.List.SplitBy
import CommandInputs
import LibraryReference
import ScriptResolve
import BaldStageNames

/-! The files that one input of a command stands for: a file, or the files
that a library script names. The theorems compare the shipped choice of a
library and the shipped reader of these scripts with the reference. -/
open Aeneas Aeneas.Std Result
open bald_args
open ScriptLists (Spelling Names number view)
open ScriptWords (chars spell)
open LinkReference LinkReference.Command LinkReference.ScriptSource CommandWords CommandInputs
open CoreLink (Files Snapshot Disk)
open LinkObjects (ResultOf)
open BaldStage (Given Opens)
namespace CommandFiles

/-! ## The reference's reader on fixed files -/

theorem run_bind {α β : Type} {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β}
    (h : (x >>= f).run files = .ok y) : ∃ v, x.run files = .ok v ∧ (f v).run files = .ok y := CoreLink.bind_ok.mp h

/-- Files that are all known. Their reader cannot tell an unknown file. -/
def whole (files : Files) : Files := {files with known := fun _ => true}

theorem within (files : Files) : files.Within (whole files) := fun _ _ => ⟨rfl,rfl,rfl⟩

/-- The same reader without the condition that a lookup is known. -/
abbrev fixed (files : Files) : Disk ResultOf where
  present path := .ok (files.read path).isSome
  read path := match files.read path with
    | some b => .ok b
    | none => .error s!"cannot read {path}"
  canonical path := .ok (files.canonical path)
  fail e := .error e

theorem run_forIn {α β : Type} {files : Files} {f : α → β → Snapshot (ForInStep β)} {g : α → β → ResultOf (ForInStep β)}
    (same : ∀ a b, (f a b).run files = g a b) (xs : List α) (b : β) :
    (forIn xs b f).run files = forIn xs b g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    change ((f x b).run files >>= fun v => (match v with | .done b => pure b | .yield b => forIn xs b f : Snapshot β).run files) = _
    rw [same]
    congr 1
    funext v
    cases v
    · rfl
    · exact ih _

theorem bind_run {α β : Type} {files : Files} {x : Snapshot α} {y : ResultOf α} {f : α → Snapshot β} {g : α → ResultOf β}
    (first : x.run files = y) (rest : ∀ v, (f v).run files = g v) : (x >>= f).run files = y >>= g := by
  change (x.run files >>= fun v => (f v).run files) = _
  rw [first]
  congr 1
  exact funext rest

theorem ite_run {α : Type} {files : Files} {c : Prop} [Decidable c] {x y : Snapshot α} {a b : ResultOf α}
    (yes : x.run files = a) (no : y.run files = b) : (if c then x else y).run files = if c then a else b := by
  split <;> assumption

theorem present_run (files : Files) (p : String) :
    (Disk.present p : Snapshot Bool).run (whole files) = .ok (files.read p).isSome := rfl

/-- Whether a search takes this file. -/
def taken (files : Files) (p : String) : Bool :=
  match @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) p with
  | .ok b => b
  | .error _ => false

theorem suits_run (files : Files) (p : String) :
    (suits .x86 p : Snapshot Bool).run (whole files) = @suits ResultOf (fixed files) .x86 p := by
  unfold suits
  refine bind_run rfl fun b => ?_
  cases judge .x86 p b with
  | now => rfl
  | file => exact bind_run rfl fun _ => ite_run (bind_run rfl fun _ => rfl) rfl

theorem usable_run (files : Files) (p : String) : (usable (suits .x86) p : Snapshot Bool).run (whole files) =
    @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) p :=
  bind_run rfl fun _ => ite_run (suits_run files p) rfl

/-- The reference can judge every file that is there. -/
theorem usable_taken (files : Files) (p : String) :
    @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) p = .ok (taken files p) := by
  unfold taken
  have all : ∃ b, @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) p = .ok b := by
    have look (q : String) : @Disk.present ResultOf (fixed files) q = .ok (files.read q).isSome := rfl
    have open_ {q : String} {b : ByteArray} (h : files.read q = some b) : @Disk.read ResultOf (fixed files) q = .ok b := by
      change (match files.read q with | some b => Except.ok b | none => .error _) = _
      rw [h]
    unfold usable suits
    rw [look]
    cases there : files.read p with
    | none => exact ⟨false,rfl⟩
    | some b =>
      rw [open_ there]
      change ∃ v, (match judge .x86 p b with | .now ok => _ | .file member at_ => _) = Except.ok v
      cases judge .x86 p b with
      | now ok => exact ⟨ok,rfl⟩
      | file q at_ =>
        dsimp only
        rw [look]
        cases there : files.read q with
        | none => exact ⟨true,rfl⟩
        | some b => rw [open_ there]; exact ⟨_,rfl⟩
  obtain ⟨b,e⟩ := all
  rw [e]

attribute [local irreducible] usable suits

macro "same_run" : tactic => `(tactic| repeat first
  | exact rfl
  | exact usable_run _ _
  | dsimp only
  | (refine ite_run ?_ ?_)
  | (refine bind_run (run_forIn (fun _ _ => ?_) _ _) fun x => ?_)
  | (refine bind_run ?_ fun x => ?_)
  | (refine run_forIn (fun _ _ => ?_) _ _)
  | (rename_i x; rcases x with ⟨_ | _,_⟩))

theorem locate_run (files : Files) (dirs : List String) (n : String) :
    (locate (suits .x86) dirs n true : Snapshot String).run (whole files) =
      @locate ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) dirs n true := by
  unfold locate
  same_run

theorem library_run (files : Files) (dirs : List String) (n : String) (static : Bool) :
    (library (suits .x86) dirs n static : Snapshot String).run (whole files) =
      @library ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) dirs n static := by
  unfold library
  split
  · exact locate_run files dirs _
  · same_run

/-! ## One input -/

/-- What Bald gives `bald_input_selection::find`: its search directories, and a lookup
that finds a file exactly if it is there and is not for another machine, by GNU ld's rule. -/
structure Search (files : Files) (dirs : List String) : Type 1 where
  {D T F I J : Type}
  copy : core.marker.Copy D
  into : core.iter.traits.collect.IntoIterator J D I
  lookup : core.ops.function.FnMut F (D × Str) (Option T)
  places : J
  iter : I
  list : List D
  start : into.into_iter places = ok iter
  reads : IteratorStream.Reads into.iteratorInst.next iter list
  dir : D → String
  same : list.map dir = dirs
  /-- The state of the lookup at the start. -/
  first : F
  found : String → T
  injective : Function.Injective found
  honest : LibraryReference.Honest lookup dir (taken files) found

variable {files : Files} {dirs : List String}

/-- Bald's search for `-ln` returns this path. -/
def Search.Finds (S : Search files dirs) (n : String) (static : Bool) (path : String) : Prop :=
  ∀ (lib : Str) (f : S.F), LibraryReference.Bytes lib n → lib.utf8.IsValidUTF8 → 6 + lib.val.length ≤ Usize.max →
    bald_input_selection.find S.copy S.into S.lookup S.places lib static f = ok (some (S.found path))

/-- `-l:/x` is the file `/x` for the reference. GNU ld and Bald look for it below each directory. -/
def Relative (n : String) : Prop := ∀ r, n.dropPrefix? ":" = some r → (System.FilePath.mk r.copy).isAbsolute = false

theorem finds (S : Search files dirs) {n : String} {static : Bool} {p : String} (relative : Relative n)
    (h : (library (suits .x86) dirs n static : Snapshot String).run files = .ok p) :
    S.Finds n static p := by
  replace h := (library (suits .x86) dirs n static : Snapshot String).steady (within files) h
  rw [library_run] at h
  have named : ∀ r, n.dropPrefix? ":" = some r → r.copy.isEmpty = false ∧ r.copy.contains '\x00' = false ∧
      (System.FilePath.mk r.copy).isAbsolute = false := by
    intro r cut
    have both : (r.copy.isEmpty || r.copy.contains '\x00') = false := by
      by_contra bad
      simp only [Bool.not_eq_false] at bad
      simp only [library,cut,locate,ToString.toString] at h
      rw [ite_eq_left (show (r.toString.isEmpty || r.toString.contains '\x00') = true from bad)] at h
      cases h
    simp only [Bool.or_eq_false_iff] at both
    exact ⟨both.1,both.2,relative r cut⟩
  intro lib f text valid room
  obtain ⟨paths,reason,run,ref⟩ := @LibraryReference.same_library ResultOf (fixed files) inferInstance _ _ _ _ _ S.copy S.into S.lookup S.places S.iter S.list
      S.start S.reads lib n text static f valid room S.dir _ S.found S.honest _ (usable_taken files) named
  rw [S.same,h] at ref
  rw [run]
  unfold LibraryReference.firstOf at ref
  split at ref
  · rename_i q e
    cases ref
    rw [e]
    rfl
  · cases ref

/-- A file and its contents. -/
structure Found where
  path : String
  bytes : ByteArray

/-- What an input stands for. The files of a library script come with the numbers of their groups. -/
inductive Got where
  | file (f : Found)
  | script (path : String) (members : List (Nat × Found))

/-- All files whose contents the link reads. -/
def Got.found : Got → List Found
  | .file f => [f]
  | .script _ ms => ms.map Prod.snd

/-- Bald finds this path for an input. -/
def Picked (S : Search files dirs) (i : bald_args_common.Input) (p : String) : Prop :=
  match i.kind with
  | .File (.Borrowed a) => Text a p
  | .Lib n => S.Finds n i.link_static p
  | _ => False

/-- Bald finds this path for a name in a library script: a library, or an absolute path. -/
def Member (S : Search files dirs) (static : Bool) (n : Spelling) (p : String) : Prop :=
  (∃ l, n = '-'::'l'::l ∧ S.Finds (String.ofList l) static p) ∨ (∃ rest, n = '/'::rest ∧ p = String.ofList n)

/-- The file is a script with this text. -/
def Script (files : Files) (p text : String) : Prop := (libraryScript p : Snapshot _).run files = .ok (some text)

/-- Bald opens these files for an input. It reads the names in a script with `bald_library_script::read`. -/
inductive Opened (S : Search files dirs) (i : bald_args_common.Input) : Got → Prop
  | file {f} : Picked S i f.path → files.read f.path = some f.bytes → (∀ text, ¬ Script files f.path text) → Opened S i (.file f)
  | script {p b src} {text : Slice Std.U8} {format} {entries : alloc.vec.Vec bald_library_script.Entry} {ms} : Picked S i p →
      files.read p = some b → Script files p src → text.val.map (·.val.toUInt8) = b.data.toList →
      bald_library_script.read text = ok (some (format,entries)) →
      List.Forall₂ (fun e m => m.1 = e.group.val ∧ Member S i.link_static (spell text e.name) m.2.path ∧
        files.read m.2.path = some m.2.bytes) entries.val ms → Opened S i (.script p ms)

/-- Names that both linkers read in the same way, and that fit into memory with `lib` and `.so`. -/
def Usual (i : bald_args_common.Input) : Prop := ∀ n, i.kind = .Lib n → n ≠ "" ∧ Relative n ∧
  ∃ lib : Str, LibraryReference.Bytes lib n ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max

theorem Search.Finds.unique {S : Search files dirs} {n : String} {static : Bool} {p q : String} (a : S.Finds n static p)
    (b : S.Finds n static q) (text : ∃ lib : Str, LibraryReference.Bytes lib n ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max) :
    p = q := by
  obtain ⟨lib,text,valid,room⟩ := text
  have e := (a lib S.first text valid room).symm.trans (b lib S.first text valid room)
  exact S.injective (by simpa using e)

theorem Picked.unique {S : Search files dirs} {i : bald_args_common.Input} {p q : String} (x : Picked S i p) (y : Picked S i q)
    (usual : Usual i) : p = q := by
  unfold Picked at x y
  cases e : i.kind with
  | File c =>
    rw [e] at x y
    cases c with
    | Borrowed w => have e := x.symm.trans y; simpa using e
    | Owned => exact x.elim
  | Lib n =>
    rw [e] at x y
    exact x.unique y (usual n e).2.2
  | _ => rw [e] at x; exact x.elim

/-- A library that a script names. -/
theorem script_library {text : Slice Std.U8} {w : bald_library_script.Word} {l : Spelling} (h : spell text w = '-'::'l'::l)
    (short : text.val.length ≤ 65536) (small : ScriptWords.Ascii text text.val.length) :
    ∃ lib : Str, LibraryReference.Bytes lib (String.ofList l) ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max := by
  let bs := ((text.val.drop w.start.val).take (w.end.val - w.start.val)).drop 2
  have len : bs.length ≤ text.val.length := by simp [bs]; omega
  have bytes : bs.map ScriptWords.chr = l := by
    have e := congrArg (List.drop 2) h
    simpa [spell,chars,bs] using e
  have all : ∀ b ∈ bs, b.val < 128 := fun b m =>
    small b (by simpa using List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop m)))
  have code := ScriptWords.encode bs all
  rw [bytes] at code
  let lib : Str := Slice.from bs (by scalar_tac)
  have val : lib.val = bs := by simp [lib]
  have same : LibraryReference.Bytes lib (String.ofList l) := by
    unfold LibraryReference.Bytes
    rw [val,code]
  refine ⟨lib,same,?_,by rw [val]; scalar_tac⟩
  have : lib.utf8 = (String.ofList l).toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [← same]
    simp [Str.utf8]
  rw [this]
  exact String.isValidUTF8 _

theorem read_run {p : String} {b : ByteArray} (h : (Disk.read p : Snapshot ByteArray).run files = .ok b) :
    files.read p = some b := by
  change (if files.known p then (match files.read p with | some b => Except.ok b | none => .error _) else .error _) = _ at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem script_reads {p : String} {t : Option String} (h : (libraryScript p : Snapshot _).run files = .ok t) :
    ∃ b, files.read p = some b := by
  unfold libraryScript at h
  obtain ⟨b,r,_⟩ := run_bind h
  exact ⟨b,read_run r⟩

theorem library_word (n : String) (some_ : n ≠ "") :
    (("-l" ++ n).startsWith "-l" && ("-l" ++ n).length > 2) = true ∧ (("-l" ++ n).drop 2).toString = n := by
  have length : 0 < n.length := by
    rcases Nat.eq_zero_or_pos n.length with z | z
    · exact absurd (by simpa using z) some_
    · exact z
  refine ⟨?_,?_⟩
  · rw [Bool.and_eq_true]
    refine ⟨String.startsWith_string_iff.mpr ⟨n.toList,by simp⟩,?_⟩
    have two : "-l".length = 2 := by decide +kernel
    simp only [String.length_append,two,decide_eq_true_eq]
    omega
  · apply String.toList_inj.mp
    simp

theorem library_names {n w : String} (h : Names (.Lib n) w) : w = "-l" ++ n := by
  generalize e : bald_args_common.InputKind.Lib n = k at h
  cases h with
  | library => cases e; rfl
  | file => cases e

theorem file_word {w : String} (h : isFile w = true) : (w.startsWith "-l" && w.length > 2) = false := by
  unfold isFile at h
  rw [Bool.or_eq_true] at h
  rw [Bool.and_eq_false_iff]
  rcases h with h | h
  · left
    simp only [Bool.not_eq_true',String.startsWith_string_eq_false_iff] at h ⊢
    exact fun ⟨t,e⟩ => h ⟨'l'::t,by simpa using e⟩
  · right
    rw [beq_iff_eq] at h
    subst h
    decide +kernel

/-- One name of a script and its file. -/
def Reads (S : Search files dirs) (static : Bool) (n : Spelling × Bool × Nat) (m : Nat × Found) : Prop :=
  m.1 = n.2.2 ∧ Member S static n.1 m.2.path ∧ files.read m.2.path = some m.2.bytes

theorem member_unique {S : Search files dirs} {static : Bool} {n : Spelling} {p q : String} (x : Member S static n p) (y : Member S static n q)
    (text : ∀ l, n = '-'::'l'::l → ∃ lib : Str, LibraryReference.Bytes lib (String.ofList l) ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max) :
    p = q := by
  rcases x with ⟨l,e,x⟩ | ⟨r,e,rfl⟩ <;> rcases y with ⟨l',e',y⟩ | ⟨r',e',rfl⟩
  · subst e
    cases e'
    exact x.unique y (text l rfl)
  · subst e; cases e'
  · subst e; cases e'
  · rfl

theorem forall_unique {α β : Type} {r : α → β → Prop} {xs : List α} {ys zs : List β} (a : List.Forall₂ r xs ys) (b : List.Forall₂ r xs zs)
    (one : ∀ x ∈ xs, ∀ y z, r x y → r x z → y = z) : ys = zs := by
  induction a generalizing zs with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons k more => rw [one _ (by simp) _ _ h k,ih more fun x m => one x (by simp [m])]

/-- Bald has no choice. -/
theorem Opened.unique {S : Search files dirs} {i : bald_args_common.Input} {g h : Got} (a : Opened S i g) (b : Opened S i h)
    (usual : Usual i) : g = h := by
  cases a with
  | @file f picked read binary =>
    cases b with
    | @file f' picked' read' _ =>
      have path := picked.unique picked' usual
      obtain ⟨p,b⟩ := f
      obtain ⟨p',b'⟩ := f'
      cases path
      cases read.symm.trans read'
      rfl
    | script picked' _ script =>
      cases picked.unique picked' usual
      exact (binary _ script).elim
  | @script p c src text format entries ms picked read script bytes run members =>
    cases b with
    | file picked' _ binary =>
      cases picked.unique picked' usual
      exact (binary _ script).elim
    | @script p' b' src' text' format' entries' ms' picked' read' script' bytes' run' members' =>
      cases picked.unique picked' usual
      cases read.symm.trans read'
      have same : text = text' := by
        have h : text.val = text'.val := by
          have injective : Function.Injective (fun x : Std.U8 => x.val.toUInt8) := by
            intro x y h
            have back : ∀ z : Std.U8, z.val.toUInt8.toNat = z.val := fun z => Nat.mod_eq_of_lt (by scalar_tac)
            exact UScalar.eq_of_val_eq ((back x).symm.trans ((congrArg UInt8.toNat h).trans (back y)))
          exact List.map_injective_iff.mpr injective (bytes.trans bytes'.symm)
        exact Slice.eq_iff _ _ |>.mpr h
      subst same
      have e := run.symm.trans run'
      have e : entries = entries' := by simp at e; exact e.2
      subst e
      congr 1
      obtain ⟨r,ran,good⟩ := ScriptLists.read_run text
      have e := run.symm.trans ran
      have e : r = some (format,entries) := by simpa using e.symm
      obtain ⟨small,short,_⟩ := good _ _ e
      refine forall_unique members members' fun n _ x y ⟨a,b,c⟩ ⟨a',b',c'⟩ => ?_
      obtain ⟨k,p,c1⟩ := x
      obtain ⟨k',p',c2⟩ := y
      cases a.trans a'.symm
      cases member_unique b b' fun l h => script_library h short small
      cases c.symm.trans c'
      rfl

theorem all_unique {S : Search files dirs} {is : List bald_args_common.Input} {gs hs : List Got} (a : List.Forall₂ (Opened S) is gs)
    (b : List.Forall₂ (Opened S) is hs) (usual : ∀ i ∈ is, Usual i) : gs = hs :=
  forall_unique a b fun i m _ _ x y => x.unique y (usual i m)

/-- An input that this proof covers. In a script, Bald's small reader
accepts the text, which names libraries and absolute paths of files that are no scripts, and the input is
not inside --whole-archive. -/
def Readable (S : Search files dirs) (i : bald_args_common.Input) : Prop :=
  ∀ p src, Picked S i p → Script files p src → i.whole_archive = false ∧
    ∃ (b : ByteArray) (text : Slice Std.U8) (format : Bool) (entries : alloc.vec.Vec bald_library_script.Entry), files.read p = some b ∧
      text.val.map (·.val.toUInt8) = b.data.toList ∧ bald_library_script.read text = ok (some (format,entries)) ∧
      ∀ e ∈ entries.val, ((∃ l, spell text e.name = '-'::'l'::l) ∨ ∃ l, spell text e.name = '/'::l) ∧
        ∀ q, Member S i.link_static (spell text e.name) q → ∀ t, ¬ Script files q t

/-! ## The trees -/

def leaf (whole : Bool) (f : Found) : Sequence.Tree Given := .leaf ⟨f.path,whole,f.bytes⟩

/-- Two neighbours in a script are in the same GROUP. -/
def near (a b : Nat × Found) : Bool := a.1 == b.1 && a.1 != 0

def part (whole : Bool) : List (Nat × Found) → Sequence.Tree Given
  | [] => .group []
  | m::ms => if m.1 = 0 then leaf whole m.2 else .group ((m::ms).map fun x => leaf whole x.2)

/-- What an input stands for outside a bracket. -/
def Got.trees (whole : Bool) : Got → List (Sequence.Tree Given)
  | .file f => [leaf whole f]
  | .script _ ms => (ms.splitBy near).map (part whole)

/-- The reference's list stands for the same files. If no GROUP is in it, then the files are its elements. -/
structure Entered (files : Files) (whole : Bool) (trees : List (Sequence.Tree Given)) (found : List Found) (xs : List Argument) : Prop where
  trees : List.Forall₂ (Opens files) xs trees
  names : (filesOf xs).map Prod.fst = found.map Found.path
  flat : (∀ ys, .group ys ∉ xs) → List.Forall₂ (Opens files) xs (found.map (leaf whole))
  read : ∀ f ∈ found, files.read f.path = some f.bytes

theorem filesOf_append (xs ys : List Argument) : filesOf (xs ++ ys) = filesOf xs ++ filesOf ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filesOf,ih]

theorem Entered.append {whole : Bool} {ts us : List (Sequence.Tree Given)} {fs gs : List Found} {xs ys : List Argument}
    (a : Entered files whole ts fs xs) (b : Entered files whole us gs ys) : Entered files whole (ts ++ us) (fs ++ gs) (xs ++ ys) where
  trees := List.rel_append a.trees b.trees
  names := by
    rw [filesOf_append,List.map_append,a.names,b.names,List.map_append]
  flat none_ := by
    rw [List.map_append]
    exact List.rel_append (a.flat fun ys m => none_ ys (by simp [m])) (b.flat fun ys m => none_ ys (by simp [m]))
  read f m := by
    rcases List.mem_append.mp m with m | m
    · exact a.read f m
    · exact b.read f m

theorem entered_file {whole : Bool} {f : Found} {flags : Flags} (read : files.read f.path = some f.bytes) (w : flags.whole = whole) :
    Entered files whole [leaf whole f] [f] [.file f.path flags] where
  trees := .cons (by subst w; exact .file read) .nil
  names := rfl
  flat _ := .cons (by subst w; exact .file read) .nil
  read g m := by rw [List.mem_singleton.mp m]; exact read

/-! ## The reference on one name -/

theorem Same.refl (s : ScriptSource.State) : ScriptResolve.Same s s := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem Same.trans {s t u : ScriptSource.State} (a : ScriptResolve.Same s t) (b : ScriptResolve.Same t u) : ScriptResolve.Same s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.1.trans a.2.2.2.1,b.2.2.2.2.trans a.2.2.2.2⟩

/-- The state searches the directories `dirs` for x86-64, without a sysroot. -/
structure Usually (dirs : List String) (s : ScriptSource.State) : Prop where
  dirs : s.dirs = dirs
  root : s.sysroot = ""
  wanted : s.wanted = .x86

theorem Usually.same {s t : ScriptSource.State} (h : Usually dirs s) (same : ScriptResolve.Same s t) : Usually dirs t :=
  ⟨same.1.trans h.dirs,same.2.1.trans h.root,same.2.2.2.2.trans h.wanted⟩

/-- A file that is no script. -/
theorem resolve_file {k : Nat} {s t : ScriptSource.State} {flags : Flags} {p : String} {xs : List Argument}
    (h : (ScriptSource.resolve k s flags p : Snapshot _).run files = .ok (t,xs)) (binary : ∀ text, ¬ Script files p text) :
    t = s ∧ xs = [.file p flags] ∧ ∃ b, files.read p = some b := by
  cases k with
  | zero => cases h
  | succ k =>
    unfold ScriptSource.resolve at h
    obtain ⟨t,script,h⟩ := run_bind h
    cases t with
    | some t => exact (binary t script).elim
    | none => cases h; exact ⟨rfl,rfl,script_reads script⟩

/-- The names of one list, if none of its files is a script. -/
theorem items_entered (S : Search files dirs) {k : Nat} {flags : Flags} {script : String} (whole : flags.whole = false) {g : Nat} (ns : List (Spelling × Bool)) {s t : ScriptSource.State}
    {ys : List Argument} (u : Usually dirs s)
    (kinds : ∀ n ∈ ns, (∃ l, n.1 = '-'::'l'::l ∧ l ≠ [] ∧ Relative (String.ofList l)) ∨ ∃ l, n.1 = '/'::l)
    (binary : ∀ n ∈ ns, ∀ q, Member S flags.static n.1 q → ∀ t, ¬ Script files q t)
    (h : ScriptResolve.Items files k flags script s ns t ys) : ScriptResolve.Same s t ∧ ∃ fs : List Found,
      List.Forall₂ (Reads S flags.static) (ns.map fun n => (n.1,n.2,g)) (fs.map (g,·)) ∧
      Entered files false (fs.map (leaf false)) fs ys ∧ ∀ zs, .group zs ∉ ys := by
  induction ns generalizing s ys with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Same.refl _,[],.nil,⟨.nil,rfl,fun _ => .nil,by simp⟩,by simp⟩
  | cons n ns ih =>
    obtain ⟨p,m,us,vs,found,opened,more,rfl⟩ := h
    have picked : Member S flags.static n.1 p := by
      unfold scriptPath at found
      rcases kinds n (by simp) with ⟨l,e,some_,relative⟩ | ⟨l,e⟩
      · have spelled : String.ofList n.1 = "-l" ++ String.ofList l := by
          rw [e]; apply String.toList_inj.mp; simp
        obtain ⟨long,rest⟩ := library_word (String.ofList l) (by simpa using some_)
        simp only [spelled,long,↓reduceIte,rest,ScriptSource.State.suits,u.dirs,u.wanted] at found
        exact .inl ⟨l,e,finds S relative found⟩
      · have no : (String.ofList n.1).startsWith "-l" = false := by
          rw [e,String.startsWith_string_eq_false_iff]
          simp
        have eq : (String.ofList n.1).startsWith "=" = false := by
          rw [e,String.startsWith_string_eq_false_iff]
          simp
        have slash : (String.ofList n.1).startsWith "/" = true := by
          rw [e,String.startsWith_string_iff]
          simp
        have out : inside s.sysroot script = false := by simp [inside,u.root]
        simp only [no,eq,slash,out,Bool.false_and,Bool.false_eq_true,↓reduceIte] at found
        cases found
        exact .inr ⟨l,e,rfl⟩
    obtain ⟨rfl,rfl,b,read⟩ := resolve_file opened (binary n (by simp) p picked)
    obtain ⟨same,fs,reads,entered,none_⟩ := ih u (fun n m => kinds n (by simp [m])) (fun n m => binary n (by simp [m])) more
    refine ⟨same,⟨p,b⟩::fs,.cons ⟨rfl,picked,read⟩ reads,by simpa using (entered_file (f := ⟨p,b⟩) (flags := {flags with searched := true, asNeeded := flags.asNeeded || n.2}) read whole).append entered,?_⟩
    intro zs m
    simp only [List.cons_append,List.nil_append,List.mem_cons,reduceCtorEq,false_or] at m
    exact none_ zs m

/-- Numbers of later groups. -/
theorem number_above (k : Nat) (cs : List (Bool × List (Spelling × Bool))) : ∀ n ∈ number k cs, n.2.2 = 0 ∨ k < n.2.2 := by
  induction cs generalizing k with
  | nil => simp [number]
  | cons c cs ih =>
    obtain ⟨g,ns⟩ := c
    intro n m
    cases g <;> simp only [number,List.mem_append,List.mem_map] at m <;> rcases m with ⟨x,_,rfl⟩ | m
    · exact .inl rfl
    · exact ih k n m
    · exact .inr (by simp)
    · rcases ih (k+1) n m with h | h
      · exact .inl h
      · exact .inr (by omega)

theorem forall_right {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ r xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, r x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,by simp,one⟩
    · obtain ⟨x,m,h⟩ := ih y m
      exact ⟨x,by simp [m],h⟩

theorem trees_append {xs ys : List (Nat × Found)} (apart : ∀ x ∈ xs, ∀ y ∈ ys, near x y = false) :
    ((xs ++ ys).splitBy near).map (part false) = (xs.splitBy near).map (part false) ++ (ys.splitBy near).map (part false) := by
  rw [List.splitBy_append fun x hx y hy => apart x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy),List.map_append]

/-- All commands of a script. -/
theorem opened_entered (S : Search files dirs) {k : Nat} {flags : Flags} {script : String} (whole : flags.whole = false) (cs : List (Bool × List (Spelling × Bool)))
    (some_ : ∀ c ∈ cs, c.2 ≠ []) (j : Nat) {s t : ScriptSource.State} {ys : List Argument} (u : Usually dirs s)
    (kinds : ∀ n ∈ number j cs, (∃ l, n.1 = '-'::'l'::l ∧ l ≠ [] ∧ Relative (String.ofList l)) ∨ ∃ l, n.1 = '/'::l)
    (binary : ∀ n ∈ number j cs, ∀ q, Member S flags.static n.1 q → ∀ t, ¬ Script files q t)
    (h : ScriptResolve.Opened files k flags script s cs t ys) : ScriptResolve.Same s t ∧ ∃ ms : List (Nat × Found),
      List.Forall₂ (Reads S flags.static) (number j cs) ms ∧ Entered files false ((ms.splitBy near).map (part false)) (ms.map Prod.snd) ys := by
  induction cs generalizing j s ys with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Same.refl _,[],.nil,⟨.nil,rfl,fun _ => .nil,by simp⟩⟩
  | cons c cs ih =>
    obtain ⟨g,ns⟩ := c
    obtain ⟨m,us,vs,items,more,rfl⟩ := h
    have filled : ns ≠ [] := some_ (g,ns) (by simp)
    cases g with
    | false =>
      simp only [number,List.mem_append,List.mem_map] at kinds binary
      obtain ⟨same,fs,reads,entered,none_⟩ := items_entered S whole (g := 0) ns u (fun n m => kinds (n.1,n.2,0) (.inl ⟨n,m,rfl⟩))
        (fun n m => binary (n.1,n.2,0) (.inl ⟨n,m,rfl⟩)) items
      obtain ⟨same',ms,reads',entered'⟩ := ih (fun c m => some_ c (by simp [m])) j (u.same same)
        (fun n m => kinds n (.inr m)) (fun n m => binary n (.inr m)) more
      refine ⟨Same.trans same same',fs.map (0,·) ++ ms,List.rel_append reads reads',?_⟩
      rw [trees_append (by intro x mx y _; obtain ⟨f,_,rfl⟩ := List.mem_map.mp mx; simp [near]),List.map_append,List.map_map]
      have alone : ((fs.map fun f => (0,f)).splitBy near).map (part false) = fs.map (leaf false) := by
        clear * -
        induction fs with
        | nil => rfl
        | cons f fs ih =>
          rw [List.map_cons,← List.singleton_append,trees_append (by intro x mx y _; rw [List.mem_singleton.mp mx]; simp [near]),ih]
          rfl
      rw [alone]
      have := entered.append entered'
      simpa [Function.comp_def] using this
    | true =>
      simp only [number,List.mem_append,List.mem_map] at kinds binary
      obtain ⟨same,fs,reads,entered,none_⟩ := items_entered S whole (g := j+1) ns u (fun n m => kinds (n.1,n.2,j+1) (.inl ⟨n,m,rfl⟩))
        (fun n m => binary (n.1,n.2,j+1) (.inl ⟨n,m,rfl⟩)) items
      obtain ⟨same',ms,reads',entered'⟩ := ih (fun c m => some_ c (by simp [m])) (j+1) (u.same same)
        (fun n m => kinds n (.inr m)) (fun n m => binary n (.inr m)) more
      refine ⟨Same.trans same same',fs.map (j+1,·) ++ ms,List.rel_append reads reads',?_⟩
      rw [trees_append ?_,List.map_append,List.map_map]
      · have long : fs ≠ [] := by
          rintro rfl
          have := reads.length_eq
          simp at this
          exact filled this
        have one : ((fs.map fun f => (j+1,f)).splitBy near).map (part false) = [.group (fs.map (leaf false))] := by
          rw [List.splitBy_of_isChain (by simpa using long)]
          · cases fs with
            | nil => exact (long rfl).elim
            | cons f fs => simp [part]
          · refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ma b mb => ?_)
            obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
            obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
            simp [near]
        rw [one]
        have group : Entered files false [.group (fs.map (leaf false))] fs [.group us] :=
          ⟨.cons (.group entered.trees) .nil,by simpa [filesOf,Argument.files] using entered.names,fun no => (no us (by simp)).elim,entered.read⟩
        have := group.append entered'
        simpa [Function.comp_def,whole] using this
      · intro x mx y my
        obtain ⟨f,_,rfl⟩ := List.mem_map.mp mx
        obtain ⟨n,mn,r⟩ := forall_right reads' y my
        have := number_above (j+1) cs n mn
        rw [← r.1] at this
        simp only [near,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
        left
        omega

/-! ## One input -/

theorem split_letters {cs : List Char} {ws : List (List Char)} (h : ScriptSplit.Split cs ws) :
    ∀ w ∈ ws, w = ['('] ∨ w = [')'] ∨ ∀ c ∈ w, ScriptSplit.named c = true := by
  induction h with
  | nil => simp
  | space _ _ ih => exact ih
  | paren p _ ih =>
    intro w m
    rcases List.mem_cons.mp m with rfl | m
    · rcases p with rfl | rfl <;> simp
    · exact ih w m
  | comment _ _ ih => exact ih
  | word _ all _ _ ih =>
    intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact .inr (.inr all)
    · exact ih w m

theorem body_names {b : Bool} {body : List Spelling} {ns : List (Spelling × Bool)} (h : ScriptLists.Body b body ns) :
    ∀ n ∈ ns, n.1 ∈ body ∧ Names n.1 := by
  induction h with
  | nil => simp
  | file named _ ih =>
    intro n m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨by simp,named⟩
    · exact ⟨by simp [(ih n m).1],(ih n m).2⟩
  | «open» _ ih => exact fun n m => ⟨by simp [(ih n m).1],(ih n m).2⟩
  | close _ ih => exact fun n m => ⟨by simp [(ih n m).1],(ih n m).2⟩

theorem commands_names {ws : List Spelling} {cs : List (Bool × List (Spelling × Bool))} (h : ScriptLists.Commands ws cs) :
    (∀ c ∈ cs, c.2 ≠ []) ∧ ∀ j, ∀ n ∈ number j cs, n.1 ∈ ws ∧ Names n.1 := by
  induction h with
  | nil => simp [number]
  | @cons g body ns rest cs b some_ _ ih =>
    refine ⟨fun c m => ?_,fun j n m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact some_
      · exact ih.1 c m
    · cases g <;> simp only [number,List.mem_append,List.mem_map] at m <;> rcases m with ⟨x,mx,rfl⟩ | m
      · exact ⟨by simp [(body_names b x mx).1],(body_names b x mx).2⟩
      · exact ⟨by simp [(ih.2 _ n m).1],(ih.2 _ n m).2⟩
      · exact ⟨by simp [(body_names b x mx).1],(body_names b x mx).2⟩
      · exact ⟨by simp [(ih.2 _ n m).1],(ih.2 _ n m).2⟩

/-- No colon is in a name, so none asks for an exact file name. -/
theorem no_colon {l : Spelling} (h : ∀ c ∈ l, ScriptSplit.named c = true) : Relative (String.ofList l) := by
  intro r cut
  exfalso
  have whole := congrArg String.toList (String.eq_append_of_dropPrefix?_string_eq_some cut)
  have whole : l = ':'::r.copy.toList := by simpa using whole
  have := h ':' (by rw [whole]; simp)
  revert this
  decide +kernel

theorem script_text {p src : String} {b : ByteArray} (read : files.read p = some b) (h : Script files p src) : src.toByteArray = b := by
  unfold Script libraryScript at h
  obtain ⟨c,r,h⟩ := run_bind h
  cases read.symm.trans (read_run r)
  replace h : scriptText b = some src := Except.ok.inj h
  unfold scriptText at h
  split at h
  · cases h
  · unfold String.fromUTF8? at h
    split at h
    · cases h; rfl
    · cases h

/-- **One input.** The reference opens the files that Bald opens, also through a library script. -/
theorem expand_input (S : Search files dirs) {i : bald_args_common.Input} {k : Nat} {w : String} {f : Flags} {l : Bool}
    (is : Is k i (w,f,l)) (usual : Usual i) (readable : Readable S i) {s s' : ScriptSource.State} (u : Usually dirs s)
    {xs : List Argument}
    (h : (s.expand false (.file w f) : Snapshot _).run files = .ok (s',xs)) :
    ScriptResolve.Same s s' ∧ ∃ g, Opened S i g ∧ Entered files i.whole_archive (g.trees i.whole_archive) g.found xs := by
  unfold ScriptSource.State.expand at h
  obtain ⟨p,named,h⟩ := run_bind h
  have picked : Picked S i p := by
    have names := is.names
    unfold Picked
    cases e : i.kind with
    | Lib n =>
      rw [e] at names
      obtain rfl := library_names names
      obtain ⟨some_,relative,_⟩ := usual n e
      obtain ⟨long,rest⟩ := library_word n some_
      have static : f.static = i.link_static := congrArg Flags.static is.settings
      simp only [inputPath,long,↓reduceIte,rest,static,ScriptSource.State.suits,u.dirs,u.wanted] at named
      exact finds S relative named
    | File c =>
      rw [e] at names
      cases names
      rename_i a text file
      simp only [inputPath,file_word file,Bool.false_eq_true,↓reduceIte] at named
      cases named
      exact text
    | _ => rw [e] at names; cases names
  have whole : (searched w f).whole = i.whole_archive := by simpa [searched] using congrArg Flags.whole is.settings
  have static : (searched w f).static = i.link_static := by simpa [searched] using congrArg Flags.static is.settings
  by_cases script : ∃ src, Script files p src
  · obtain ⟨src,script⟩ := script
    obtain ⟨no,b,text,format,entries,read,bytes,run,kinds⟩ := readable p src picked script
    obtain ⟨r,ran,good⟩ := ScriptLists.read_run text
    have e : r = some (format,entries) := by simpa using (run.symm.trans ran).symm
    obtain ⟨small,short,rest,cs,split,commands,views,_⟩ := good _ _ e
    have letters := split_letters split
    rw [← ScriptWords.chars_text (bytes.trans (by rw [script_text read script])) small] at split
    obtain ⟨s0,same,opened⟩ := ScriptResolve.resolved h script (ScriptSplit.words_split split) commands
    obtain ⟨filled,names⟩ := commands_names commands
    have entry : ∀ n ∈ number 0 cs, ∃ e ∈ entries.val, view text e = n := fun n m => by
      rw [← views] at m; exact List.mem_map.mp m
    obtain ⟨same',ms,reads,entered⟩ := opened_entered S (whole.trans no) cs filled 0 (u.same same)
      (fun n m => by
        obtain ⟨e,me,rfl⟩ := entry n m
        obtain ⟨mem,named⟩ := names 0 _ m
        rcases (kinds e me).1 with ⟨l,is⟩ | absolute
        · refine .inl ⟨l,is,?_,no_colon fun c mc => ?_⟩
          · rcases named with ⟨c,r,e'⟩ | ⟨c,r,e',first⟩
            · have := e'.symm.trans is; cases this; simp
            · have := e'.symm.trans is; cases this; exact absurd first (by decide +kernel)
          · rcases letters _ (List.mem_append_right _ mem) with x | x | x
            · have := x.symm.trans is; cases this
            · have := x.symm.trans is; cases this
            · exact x c (by change c ∈ spell text e.name; rw [is]; simp [mc])
        · exact .inr absolute)
      (fun n m q => by
        obtain ⟨e,me,rfl⟩ := entry n m
        rw [static]
        exact (kinds e me).2 q) opened
    rw [← views,static,List.forall₂_map_left_iff] at reads
    exact ⟨Same.trans same same',.script p ms,.script picked read script bytes run reads,by rw [no]; exact entered⟩
  · obtain ⟨rfl,rfl,b,read⟩ := resolve_file h fun t x => script ⟨t,x⟩
    exact ⟨Same.refl _,.file ⟨p,b⟩,.file picked read fun t x => script ⟨t,x⟩,entered_file (f := ⟨p,b⟩) read whole⟩

#print axioms finds
#print axioms Opened.unique
#print axioms opened_entered
#print axioms expand_input
end CommandFiles
