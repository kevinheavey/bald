import Mathlib.Data.List.SplitBy
import CommandInputs
import LibraryReference
import ScriptPlaces
import ScriptResolve
import BaldStageNames

/-! The files that one input of a command stands for: a file, or the files that a library script and the scripts among
them name. The theorems compare the shipped choice of a library, the shipped reader of these scripts and the shipped
order of the places for their names with the reference. -/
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

/-- The path of a place for a name of a script. -/
def spot {N H D : Type} (near : N → String) (here : H → String) (dir : D → String) (n : String) :
    bald_input_selection.ScriptPlace N H D → String
  | .Near p => near p
  | .Here p => here p
  | .Below d => (System.FilePath.mk (dir d) / System.FilePath.mk n).toString

/-- What Bald gives `bald_input_selection::find` and `find_script_input`: its search directories, and lookups
that find a file exactly if it is there and is not for another machine, by GNU ld's rule. -/
structure Search (files : Files) (dirs : List String) : Type 1 where
  {D T F I J N H G : Type}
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
  /-- The lookup for a name of a script, its state, and the name that the state is for. -/
  ask : core.ops.function.FnMut G (bald_input_selection.ScriptPlace N H D) (Option T)
  about : G → String
  begins : ∀ n, ∃ g, about g = n
  /-- The paths that the lookup gets. Every path has a value. -/
  near : N → String
  here : H → String
  nears : ∀ p, ∃ a, near a = p
  heres : ∀ p, ∃ a, here a = p
  answers : ∀ g place, ∃ g', about g' = about g ∧ ask.call_mut g place =
    ok (if taken files (spot near here dir (about g) place) then some (found (spot near here dir (about g) place)) else none,g')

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

/-! ## The relative names of a script -/

/-- The directory that Bald takes for a script: the text before `end_`, or the working directory. -/
def Folder (path : Slice Std.U8) (end_ : Std.Usize) (d : String) : Prop :=
  if path.val.take end_.val = [] then d = "." else (path.val.take end_.val).map (·.val.toUInt8) = d.toByteArray.data.toList

/-- Bald's search for the name `n` in the script `p` returns this path. -/
def Search.Names (S : Search files dirs) (p n q : String) : Prop :=
  ∀ (path : Slice Std.U8) (end_ : Std.Usize) (d : String) (a : S.N) (b : S.H) (g : S.G), LibraryReference.Bytes path p →
    bald_input_selection.script_directory path = ok end_ → Folder path end_ d → S.near a = d ++ "/" ++ n → S.here b = n →
    S.about g = n → bald_input_selection.find_script_input S.into S.ask a b S.places g = ok (some (S.found q))

theorem folder_unique {path : Slice Std.U8} {end_ : Std.Usize} {d e : String} (x : Folder path end_ d) (y : Folder path end_ e) : d = e := by
  unfold Folder at x y
  split at x
  · rename_i h
    rw [ite_eq_left h] at y
    exact x.trans y.symm
  · rename_i h
    rw [ite_eq_right h] at y
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (x.symm.trans y)))

private theorem first_answer (S : Search files dirs) {n : String} (ps : List (bald_input_selection.ScriptPlace S.N S.H S.D)) {g : S.G}
    (about : S.about g = n) : LibrarySearch.first S.ask g ps =
      ok (((ps.map (spot S.near S.here S.dir n)).find? (taken files)).map S.found) := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨g',same,run⟩ := S.answers g p
    rw [about] at run
    simp only [LibrarySearch.first,run,Std.bind_ok,List.map_cons,List.find?_cons]
    cases taken files (spot S.near S.here S.dir n p) with
    | true => rfl
    | false => exact ih (same.trans about)

/-- A name that is no library and no absolute path. -/
theorem names_file (S : Search files dirs) {p n q : String} (relative : (System.FilePath.mk n).isAbsolute = false)
    (h : ((do
      if ← usable (suits .x86) (besides p ++ "/" ++ n) then return besides p ++ "/" ++ n
      if ← usable (suits .x86) n then return n
      locate (suits .x86) dirs n true) : Snapshot String).run files = .ok q) : S.Names p n q := by
  replace h := Snapshot.steady _ (within files) h
  replace h : ((do
      if ← @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) (besides p ++ "/" ++ n) then return besides p ++ "/" ++ n
      if ← @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) n then return n
      @locate ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) dirs n true) : ResultOf String) = .ok q := by
    rw [← h]
    symm
    refine bind_run (usable_run _ _) fun x => ite_run rfl ?_
    exact bind_run (usable_run _ _) fun x => ite_run rfl (locate_run _ _ _)
  have found : ((besides p ++ "/" ++ n) :: n :: LibraryReference.candidates dirs [n]).find? (taken files) = some q := by
    rw [usable_taken,usable_taken] at h
    rw [List.find?_cons,List.find?_cons]
    cases near : taken files (besides p ++ "/" ++ n) with
    | true => rw [near] at h; cases h; rfl
    | false =>
    cases here : taken files n with
    | true => rw [near,here] at h; cases h; rfl
    | false =>
    rw [near,here] at h
    replace h : @locate ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) dirs n true = .ok q := h
    have both : (n.isEmpty || n.contains '\x00') = false := by
      by_contra bad
      simp only [Bool.not_eq_false] at bad
      simp only [locate] at h
      rw [ite_eq_left bad] at h
      cases h
    simp only [Bool.or_eq_false_iff] at both
    rw [@LibraryReference.locate_eq ResultOf (fixed files) inferInstance _ _ (usable_taken files) dirs n both.1 both.2 relative] at h
    unfold LibraryReference.firstOf at h
    split at h
    · rename_i e; cases h; exact e
    · cases h
  intro path end_ d a b g text run folder near here about
  obtain ⟨m,ran,dir⟩ := ScriptPlaces.directory_exact text
  obtain rfl : m = end_ := by simpa using ran.symm.trans run
  rw [ScriptPlaces.places_in_order S.into S.ask S.places S.iter S.list S.start S.reads a b g,first_answer S _ about]
  have same : (ScriptPlaces.places a b S.list).map (spot S.near S.here S.dir n) =
      (besides p ++ "/" ++ n) :: n :: LibraryReference.candidates dirs [n] := by
    simp only [ScriptPlaces.places,List.map_cons,List.map_map,spot,near,here,LibraryReference.candidates,← S.same,List.flatMap_map]
    rw [folder_unique folder (show Folder path m (besides p) from dir)]
    simp only [List.map_nil,← List.map_eq_flatMap]
    rfl
  rw [same,found]
  rfl

theorem Search.Names.unique {S : Search files dirs} {p n q r : String} (x : S.Names p n q) (y : S.Names p n r)
    (text : ∃ path : Slice Std.U8, LibraryReference.Bytes path p) : q = r := by
  obtain ⟨path,text⟩ := text
  obtain ⟨m,run,dir⟩ := ScriptPlaces.directory_exact text
  obtain ⟨a,near⟩ := S.nears (besides p ++ "/" ++ n)
  obtain ⟨b,here⟩ := S.heres n
  obtain ⟨g,about⟩ := S.begins n
  exact S.injective (by simpa using (x path m _ a b g text run dir near here about).symm.trans (y path m _ a b g text run dir near here about))

/-- A file and its contents. -/
structure Found where
  path : String
  bytes : ByteArray

/-- What an input stands for. The files of a library script come with the numbers of their groups, and can be scripts. -/
inductive Got where
  | file (f : Found)
  | script (path : String) (groups : List Nat) (members : List Got)

mutual
/-- All files whose contents the link reads. -/
def Got.found : Got → List Found
  | .file f => [f]
  | .script _ _ gs => foundOf gs
def foundOf : List Got → List Found
  | [] => []
  | g::gs => g.found ++ foundOf gs
end

theorem foundOf_eq (gs : List Got) : foundOf gs = gs.flatMap Got.found := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [foundOf,ih,List.flatMap_cons]

/-- Bald finds this path for an input. -/
def Picked (S : Search files dirs) (i : bald_args_common.Input) (p : String) : Prop :=
  match i.kind with
  | .File (.Borrowed a) => Text a p
  | .Lib n => S.Finds n i.link_static p
  | _ => False

/-- Bald finds this path for a name in the script `p`: a library, an absolute path, or a file that can lie next to
the script. -/
def Member (S : Search files dirs) (static : Bool) (p : String) (n : Spelling) (q : String) : Prop :=
  (∃ l, n = '-'::'l'::l ∧ S.Finds (String.ofList l) static q) ∨ (∃ rest, n = '/'::rest ∧ q = String.ofList n) ∨
    ((∀ l, n ≠ '-'::'l'::l) ∧ (∀ l, n ≠ '/'::l) ∧ S.Names p (String.ofList n) q)

/-- The file is a script with this text. -/
def Script (files : Files) (p text : String) : Prop := (libraryScript p : Snapshot _).run files = .ok (some text)

/-- Bald's small reader finds these names in the script `p`. -/
structure Reader (files : Files) (p : String) (text : Slice Std.U8) (entries : List bald_library_script.Entry) : Prop where
  path : ∃ path : Slice Std.U8, LibraryReference.Bytes path p
  script : ∃ src, Script files p src
  bytes : ∃ b, files.read p = some b ∧ text.val.map (·.val.toUInt8) = b.data.toList
  run : ∃ format es, bald_library_script.read text = ok (some (format,es)) ∧ es.val = entries

/-- Bald opens these files for the path `p`, with at most `k` scripts inside each other. -/
def At (S : Search files dirs) (static : Bool) : Nat → String → Got → Prop
  | 0,_,_ => False
  | k+1,p,g => (∃ b, files.read p = some b ∧ (∀ t, ¬ Script files p t) ∧ g = .file ⟨p,b⟩) ∨
      ∃ text entries gs, Reader files p text entries ∧
        List.Forall₂ (fun (e : bald_library_script.Entry) g => ∃ q, Member S static p (spell text e.name) q ∧ At S static k q g) entries gs ∧
        g = .script p (entries.map (·.group.val)) gs

/-- Bald opens these files for an input. It reads the names in a script with `bald_library_script::read`. -/
def Opened (S : Search files dirs) (i : bald_args_common.Input) (g : Got) : Prop := ∃ p k, Picked S i p ∧ At S i.link_static k p g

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

theorem member_unique {S : Search files dirs} {static : Bool} {s : String} {n : Spelling} {p q : String} (x : Member S static s n p)
    (y : Member S static s n q) (path : ∃ path : Slice Std.U8, LibraryReference.Bytes path s)
    (text : ∀ l, n = '-'::'l'::l → ∃ lib : Str, LibraryReference.Bytes lib (String.ofList l) ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max) :
    p = q := by
  rcases x with ⟨l,e,x⟩ | ⟨r,e,rfl⟩ | ⟨a,b,x⟩ <;> rcases y with ⟨l',e',y⟩ | ⟨r',e',rfl⟩ | ⟨a',b',y⟩
  · subst e
    cases e'
    exact x.unique y (text l rfl)
  · subst e; cases e'
  · exact (a' _ e).elim
  · subst e; cases e'
  · rfl
  · exact (b' _ e).elim
  · exact (a _ e').elim
  · exact (b _ e').elim
  · exact x.unique y path

theorem forall_unique {α β : Type} {r : α → β → Prop} {xs : List α} {ys zs : List β} (a : List.Forall₂ r xs ys) (b : List.Forall₂ r xs zs)
    (one : ∀ x ∈ xs, ∀ y z, r x y → r x z → y = z) : ys = zs := by
  induction a generalizing zs with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons k more => rw [one _ (by simp) _ _ h k,ih more fun x m => one x (by simp [m])]

theorem Reader.unique {p : String} {t u : Slice Std.U8} {xs ys : List bald_library_script.Entry} (a : Reader files p t xs)
    (b : Reader files p u ys) : t = u ∧ xs = ys := by
  obtain ⟨c,read,bytes⟩ := a.bytes
  obtain ⟨c',read',bytes'⟩ := b.bytes
  cases read.symm.trans read'
  have same : t = u := by
    have h : t.val = u.val := by
      have injective : Function.Injective (fun x : Std.U8 => x.val.toUInt8) := by
        intro x y h
        have back : ∀ z : Std.U8, z.val.toUInt8.toNat = z.val := fun z => Nat.mod_eq_of_lt (by scalar_tac)
        exact UScalar.eq_of_val_eq ((back x).symm.trans ((congrArg UInt8.toNat h).trans (back y)))
      exact List.map_injective_iff.mpr injective (bytes.trans bytes'.symm)
    exact Slice.eq_iff _ _ |>.mpr h
  subst same
  obtain ⟨_,es,run,rfl⟩ := a.run
  obtain ⟨_,es',run',rfl⟩ := b.run
  have e := run.symm.trans run'
  have e : es = es' := by simp at e; exact e.2
  exact ⟨rfl,by rw [e]⟩

/-- A library that a script names fits into memory. -/
theorem Reader.library {p : String} {text : Slice Std.U8} {entries : List bald_library_script.Entry} (r : Reader files p text entries)
    (e : bald_library_script.Entry) (l : Spelling) (h : spell text e.name = '-'::'l'::l) :
    ∃ lib : Str, LibraryReference.Bytes lib (String.ofList l) ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max := by
  obtain ⟨_,_,run,_⟩ := r.run
  obtain ⟨o,ran,good⟩ := ScriptLists.read_run text
  have e' := run.symm.trans ran
  obtain ⟨small,short,_⟩ := good _ _ (by simpa using e'.symm)
  exact script_library h short small

theorem At.unique {S : Search files dirs} {static : Bool} {j k : Nat} {p : String} {g h : Got} (a : At S static j p g)
    (b : At S static k p h) : g = h := by
  induction j generalizing k p g h with
  | zero => exact a.elim
  | succ j ih =>
  cases k with
  | zero => exact b.elim
  | succ k =>
  rcases a with ⟨c,read,binary,rfl⟩ | ⟨text,entries,gs,r,members,rfl⟩ <;> rcases b with ⟨c',read',binary',rfl⟩ | ⟨text',entries',gs',r',members',rfl⟩
  · cases read.symm.trans read'; rfl
  · obtain ⟨_,s⟩ := r'.script; exact (binary _ s).elim
  · obtain ⟨_,s⟩ := r.script; exact (binary' _ s).elim
  · obtain ⟨rfl,rfl⟩ := r.unique r'
    congr 1
    have path := r.path
    have library := r.library
    clear r r'
    induction members generalizing gs' with
    | nil => cases members'; rfl
    | cons one _ more =>
      cases members' with
      | cons one' members' =>
      obtain ⟨q,m,o⟩ := one
      obtain ⟨q',m',o'⟩ := one'
      cases member_unique m m' path (library _)
      rw [ih o o']
      exact congrArg _ (more _ members')

/-- Bald has no choice. -/
theorem Opened.unique {S : Search files dirs} {i : bald_args_common.Input} {g h : Got} (a : Opened S i g) (b : Opened S i h)
    (usual : Usual i) : g = h := by
  obtain ⟨p,j,x,a⟩ := a
  obtain ⟨q,k,y,b⟩ := b
  cases x.unique y usual
  exact a.unique b

theorem all_unique {S : Search files dirs} {is : List bald_args_common.Input} {gs hs : List Got} (a : List.Forall₂ (Opened S) is gs)
    (b : List.Forall₂ (Opened S) is hs) (usual : ∀ i ∈ is, Usual i) : gs = hs :=
  forall_unique a b fun i m _ _ x y => x.unique y (usual i m)

/-- From the script `p`, Bald comes to the script or the file `q`. -/
inductive Reaches (S : Search files dirs) (static : Bool) : String → String → Prop
  | here {p} : Reaches S static p p
  | next {p q r text entries e} : Reader files p text entries → e ∈ entries → Member S static p (spell text e.name) q →
      Reaches S static q r → Reaches S static p r

/-- An input that this proof covers: Bald's small reader accepts every script that it comes to. -/
def Readable (S : Search files dirs) (i : bald_args_common.Input) : Prop :=
  ∀ p q, Picked S i p → Reaches S i.link_static p q → (∃ src, Script files q src) → ∃ text entries, Reader files q text entries

/-! ## The trees -/

def leaf (whole : Bool) (f : Found) : Sequence.Tree Given := .leaf ⟨f.path,whole,f.bytes⟩

/-- Two neighbours in a script are in the same GROUP. -/
def near {α : Type} (a b : Nat × α) : Bool := a.1 == b.1 && a.1 != 0

def part : List (Nat × List (Sequence.Tree Given)) → List (Sequence.Tree Given)
  | [] => []
  | m::ms => if m.1 = 0 then (m::ms).flatMap Prod.snd else [.group ((m::ms).flatMap Prod.snd)]

/-- The brackets of a script. Archives that are loaded whole need none: nothing is left for a second pass. -/
def brackets (whole : Bool) (ms : List (Nat × List (Sequence.Tree Given))) : List (Sequence.Tree Given) :=
  if whole then ms.flatMap Prod.snd else (ms.splitBy near).flatMap part

mutual
/-- What an input stands for outside a bracket. -/
def Got.trees (whole : Bool) : Got → List (Sequence.Tree Given)
  | .file f => [leaf whole f]
  | .script _ ks gs => brackets whole (ks.zip (treesOf whole gs))
def treesOf (whole : Bool) : List Got → List (List (Sequence.Tree Given))
  | [] => []
  | g::gs => g.trees whole :: treesOf whole gs
end

theorem treesOf_eq (whole : Bool) (gs : List Got) : treesOf whole gs = gs.map (Got.trees whole) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [treesOf,ih,List.map_cons]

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

/-- The kinds of names that a script has. -/
def Kind (n : Spelling) : Prop := (∃ l, n = '-'::'l'::l ∧ l ≠ [] ∧ Relative (String.ofList l)) ∨ (∃ l, n = '/'::l) ∨
  ∃ c l, n = c::l ∧ c ≠ '-' ∧ c ≠ '/' ∧ c ≠ '=' ∧ c ≠ '\\' ∧ ':' ∉ l

/-- Such a name is relative, whatever the system. -/
theorem relative_name {c : Char} {l : Spelling} (slash : c ≠ '/') (back : c ≠ '\\') (colon : ':' ∉ l) :
    (System.FilePath.mk (String.ofList (c::l))).isAbsolute = false := by
  have front : (String.ofList (c::l)).front = c := by simp [String.front,String.front?_eq]
  have one : System.FilePath.pathSeparators.contains c = false := by
    unfold System.FilePath.pathSeparators
    split <;> simp [slash,back]
  have two : ((String.ofList (c::l)).chars.atIdxSlow? 1 == some ':') = false := by
    rw [← Std.Iter.getElem?_toList_eq_atIdxSlow?]
    simp only [String.toList_chars,String.toList_ofList]
    rw [beq_eq_false_iff_ne]
    intro e
    exact colon (List.mem_of_getElem? (by simpa using e))
  unfold System.FilePath.isAbsolute
  rw [front,one,two]
  simp only [Bool.or_self,Bool.and_false]
  rfl

theorem member_found (S : Search files dirs) {s : ScriptSource.State} (u : Usually dirs s) {script p : String} {n : Spelling} {static : Bool}
    (kind : Kind n) (found : (scriptPath s script (String.ofList n) static : Snapshot _).run files = .ok p) : Member S static script n p := by
  unfold scriptPath at found
  rcases kind with ⟨l,e,some_,relative⟩ | ⟨l,e⟩ | ⟨c,l,e,dash,slash_,mark,back,colon⟩
  · have spelled : String.ofList n = "-l" ++ String.ofList l := by
      rw [e]; apply String.toList_inj.mp; simp
    obtain ⟨long,rest⟩ := library_word (String.ofList l) (by simpa using some_)
    simp only [spelled,long,↓reduceIte,rest,ScriptSource.State.suits,u.dirs,u.wanted] at found
    exact .inl ⟨l,e,finds S relative found⟩
  · have no : (String.ofList n).startsWith "-l" = false := by
      rw [e,String.startsWith_string_eq_false_iff]
      simp
    have eq : (String.ofList n).startsWith "=" = false := by
      rw [e,String.startsWith_string_eq_false_iff]
      simp
    have slash : (String.ofList n).startsWith "/" = true := by
      rw [e,String.startsWith_string_iff]
      simp
    have out : inside s.sysroot script = false := by simp [inside,u.root]
    simp only [no,eq,slash,out,Bool.false_and,Bool.false_eq_true,↓reduceIte] at found
    cases found
    exact .inr (.inl ⟨l,e,rfl⟩)
  · have no : (String.ofList n).startsWith "-l" = false := by
      rw [e,String.startsWith_string_eq_false_iff]
      simp [Ne.symm dash]
    have eq : (String.ofList n).startsWith "=" = false := by
      rw [e,String.startsWith_string_eq_false_iff]
      simp [Ne.symm mark]
    have slash : (String.ofList n).startsWith "/" = false := by
      rw [e,String.startsWith_string_eq_false_iff]
      simp [Ne.symm slash_]
    simp only [no,eq,slash,Bool.false_and,Bool.false_eq_true,↓reduceIte,ScriptSource.State.suits,u.dirs,u.wanted] at found
    refine .inr (.inr ⟨fun l' h => ?_,fun l' h => ?_,names_file S ?_ found⟩)
    · rw [e] at h; cases h; exact dash rfl
    · rw [e] at h; cases h; exact slash_ rfl
    · rw [e]; exact relative_name slash_ back colon

/-- Bald opens these files for a name of the script. -/
def Has (S : Search files dirs) (static : Bool) (k : Nat) (script : String) (n : Spelling) (g : Got) : Prop :=
  ∃ q, Member S static script n q ∧ At S static k q g

/-- What the reference does for a path at most `k` scripts deep is right. -/
def Right (S : Search files dirs) (k : Nat) : Prop := ∀ {s t : ScriptSource.State} {flags : Flags} {p : String} {xs : List Argument}, Usually dirs s →
  (∀ q, Reaches S flags.static p q → (∃ src, Script files q src) → ∃ text entries, Reader files q text entries) →
  (ScriptSource.resolve k s flags p : Snapshot _).run files = .ok (t,xs) →
  ScriptResolve.Same s t ∧ ∃ g, At S flags.static k p g ∧ Entered files flags.whole (g.trees flags.whole) g.found xs

/-- The names of one list. -/
theorem items_entered (S : Search files dirs) {k : Nat} (deep : Right S k) {flags : Flags} {script : String} (ns : List (Spelling × Bool))
    {s t : ScriptSource.State} {ys : List Argument} (u : Usually dirs s) (kinds : ∀ n ∈ ns, Kind n.1)
    (readable : ∀ n ∈ ns, ∀ p, Member S flags.static script n.1 p → ∀ q, Reaches S flags.static p q → (∃ src, Script files q src) →
      ∃ text entries, Reader files q text entries)
    (h : ScriptResolve.Items files k flags script s ns t ys) : ScriptResolve.Same s t ∧ ∃ gs : List Got,
      List.Forall₂ (fun n g => Has S flags.static k script n.1 g) ns gs ∧
      Entered files flags.whole (gs.flatMap (Got.trees flags.whole)) (gs.flatMap Got.found) ys := by
  induction ns generalizing s ys with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Same.refl _,[],.nil,⟨.nil,rfl,fun _ => .nil,by simp⟩⟩
  | cons n ns ih =>
    obtain ⟨p,m,us,vs,found,opened,more,rfl⟩ := h
    have picked := member_found S u (kinds n (by simp)) found
    obtain ⟨same,g,at_,entered⟩ := deep (flags := {flags with searched := true, asNeeded := flags.asNeeded || n.2}) u (readable n (by simp) p picked) opened
    obtain ⟨same',gs,has,rest⟩ := ih (u.same same) (fun n m => kinds n (by simp [m])) (fun n m => readable n (by simp [m])) more
    exact ⟨Same.trans same same',g::gs,.cons ⟨p,picked,at_⟩ has,by simpa using entered.append rest⟩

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

theorem brackets_append {whole : Bool} {xs ys : List (Nat × List (Sequence.Tree Given))} (apart : ∀ x ∈ xs, ∀ y ∈ ys, near x y = false) :
    brackets whole (xs ++ ys) = brackets whole xs ++ brackets whole ys := by
  unfold brackets
  split
  · exact List.flatMap_append
  · rw [List.splitBy_append fun x hx y hy => apart x (List.mem_of_getLast? hx) y (List.mem_of_mem_head? hy),List.flatMap_append]

/-- The files of INPUT are not in a bracket. -/
theorem brackets_input (whole : Bool) (ts : List (List (Sequence.Tree Given))) : brackets whole (ts.map (0,·)) = ts.flatten := by
  induction ts with
  | nil => cases whole <;> rfl
  | cons t ts ih =>
    rw [List.map_cons,← List.singleton_append,brackets_append (by intro x mx y _; rw [List.mem_singleton.mp mx]; simp [near]),ih,List.flatten_cons]
    congr 1
    have alone : [(0,t)].splitBy near = [[(0,t)]] := rfl
    cases whole <;> simp [brackets,part,alone]

/-- The files of one GROUP are in one bracket. -/
theorem brackets_group {k : Nat} (pos : k ≠ 0) (whole : Bool) (ts : List (List (Sequence.Tree Given))) (some_ : ts ≠ []) :
    brackets whole (ts.map (k,·)) = if whole then ts.flatten else [.group ts.flatten] := by
  unfold brackets
  have all : (ts.map fun t => (k,t)).flatMap Prod.snd = ts.flatten := by simp [List.flatMap_map]
  split
  · exact all
  · rw [List.splitBy_of_isChain (by simpa using some_)]
    · cases ts with
      | nil => exact (some_ rfl).elim
      | cons t ts => rw [← all]; simp [part,pos]
    · refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ma b mb => ?_)
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mb
      simp [near,pos]

/-- All commands of a script. -/
theorem opened_entered (S : Search files dirs) {k : Nat} (deep : Right S k) {flags : Flags} {script : String} (cs : List (Bool × List (Spelling × Bool)))
    (some_ : ∀ c ∈ cs, c.2 ≠ []) (j : Nat) {s t : ScriptSource.State} {ys : List Argument} (u : Usually dirs s)
    (kinds : ∀ n ∈ number j cs, Kind n.1)
    (readable : ∀ n ∈ number j cs, ∀ p, Member S flags.static script n.1 p → ∀ q, Reaches S flags.static p q → (∃ src, Script files q src) →
      ∃ text entries, Reader files q text entries)
    (h : ScriptResolve.Opened files k flags script s cs t ys) : ScriptResolve.Same s t ∧ ∃ gs : List Got,
      List.Forall₂ (fun n g => Has S flags.static k script n.1 g) (number j cs) gs ∧
      Entered files flags.whole (brackets flags.whole (((number j cs).map (·.2.2)).zip (gs.map (Got.trees flags.whole)))) (gs.flatMap Got.found) ys := by
  induction cs generalizing j s ys with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨Same.refl _,[],.nil,?_⟩
    have : brackets flags.whole [] = [] := by cases flags.whole <;> rfl
    simpa [number,this] using (⟨.nil,rfl,fun _ => .nil,by simp⟩ : Entered files flags.whole [] [] [])
  | cons c cs ih =>
    obtain ⟨g,ns⟩ := c
    obtain ⟨m,us,vs,items,more,rfl⟩ := h
    have filled : ns ≠ [] := some_ (g,ns) (by simp)
    -- The number of this command's files, and of the next GROUP.
    obtain ⟨here,next,numbers,far,kind_⟩ : ∃ here next, number j ((g,ns)::cs) = ns.map (fun n => (n.1,n.2,here)) ++ number next cs ∧
        (∀ n ∈ number next cs, here = 0 ∨ here ≠ n.2.2) ∧ (here = 0 ↔ g = false) := by
      cases g with
      | false => exact ⟨0,j,rfl,fun _ _ => .inl rfl,by simp⟩
      | true =>
        refine ⟨j+1,j+1,rfl,fun n m => .inr ?_,by simp⟩
        have := number_above (j+1) cs n m
        omega
    rw [numbers] at kinds readable ⊢
    simp only [List.mem_append,List.mem_map] at kinds readable
    obtain ⟨same,gs,has,entered⟩ := items_entered S deep ns u (fun n m => kinds (n.1,n.2,here) (.inl ⟨n,m,rfl⟩))
      (fun n m => readable (n.1,n.2,here) (.inl ⟨n,m,rfl⟩)) items
    obtain ⟨same',hs,has',entered'⟩ := ih (fun c m => some_ c (by simp [m])) next (u.same same)
      (fun n m => kinds n (.inr m)) (fun n m => readable n (.inr m)) more
    have marked : List.Forall₂ (fun (n : Spelling × Bool × Nat) g => Has S flags.static k script n.1 g) (ns.map fun n => (n.1,n.2,here)) gs :=
      List.forall₂_map_left_iff.mpr has
    refine ⟨Same.trans same same',gs ++ hs,List.rel_append marked has',?_⟩
    have len := has.length_eq
    have first_ : ((ns.map fun n => (n.1,n.2,here)).map (·.2.2)).zip (gs.map (Got.trees flags.whole)) = (gs.map (Got.trees flags.whole)).map (here,·) := by
      clear * - len
      induction ns generalizing gs with
      | nil => cases gs with | nil => rfl | cons => simp at len
      | cons n ns ih =>
        cases gs with
        | nil => simp at len
        | cons g gs => simpa using ih gs (by simpa using len)
    rw [List.map_append,List.map_append,List.zip_append (by simp [len]),first_,brackets_append ?_,List.flatMap_append]
    · refine Entered.append ?_ entered'
      rw [List.flatMap_def] at entered
      cases g with
      | false =>
        rw [kind_.mpr rfl,brackets_input]
        simpa using entered
      | true =>
        have pos : here ≠ 0 := fun z => by simpa using kind_.mp z
        rw [brackets_group pos _ _ (by
          intro z
          have : gs = [] := by simpa using z
          subst this
          exact filled (by simpa using len))]
        cases w : flags.whole with
        | true => simpa [w] using entered
        | false =>
          rw [w] at entered
          exact ⟨.cons (.group entered.trees) .nil,by simpa [filesOf,Argument.files] using entered.names,
            fun no => (no us (by simp)).elim,entered.read⟩
    · intro x mx y my
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
      obtain ⟨n,mn,e⟩ := List.mem_map.mp (List.of_mem_zip (a := y.1) (b := y.2) my).1
      have := far n mn
      simp only [near,Bool.and_eq_false_iff,beq_eq_false_iff_ne,bne_eq_false_iff_eq]
      rw [← e]
      tauto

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

/-- **One path.** The reference opens the files that Bald opens, also through library scripts. -/
theorem right (S : Search files dirs) (k : Nat) : Right S k := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ k deep =>
  intro s t flags p xs u readable h
  by_cases script : ∃ src, Script files p src
  · obtain ⟨text,entries,reader⟩ := readable p .here script
    obtain ⟨src,script⟩ := script
    obtain ⟨b,read,bytes⟩ := reader.bytes
    obtain ⟨format,es,run,rfl⟩ := reader.run
    obtain ⟨r,ran,good⟩ := ScriptLists.read_run text
    have e : r = some (format,es) := by simpa using (run.symm.trans ran).symm
    obtain ⟨small,short,rest,cs,split,commands,views,_⟩ := good _ _ e
    have letters := split_letters split
    rw [← ScriptWords.chars_text (bytes.trans (by rw [script_text read script])) small] at split
    obtain ⟨s0,same,opened⟩ := ScriptResolve.resolved h script (ScriptSplit.words_split split) commands
    obtain ⟨filled,names⟩ := commands_names commands
    have entry : ∀ n ∈ number 0 cs, ∃ e ∈ es.val, view text e = n := fun n m => by
      rw [← views] at m; exact List.mem_map.mp m
    obtain ⟨same',gs,has,entered⟩ := opened_entered S deep cs filled 0 (u.same same)
      (fun n m => by
        obtain ⟨mem,named⟩ := names 0 _ m
        rcases named with ⟨c,r,is⟩ | ⟨c,r,is,first⟩
        · refine .inl ⟨c::r,is,by simp,no_colon fun d md => ?_⟩
          rcases letters _ (List.mem_append_right _ mem) with x | x | x
          · have := x.symm.trans is; cases this
          · have := x.symm.trans is; cases this
          · exact x d (by rw [is]; simp only [List.mem_cons] at md ⊢; tauto)
        · by_cases slash : c = '/'
          · subst slash; exact .inr (.inl ⟨r,is⟩)
          · refine .inr (.inr ⟨c,r,is,?_,slash,?_,?_,?_⟩)
            iterate 3 (rintro rfl; exact absurd first (by decide +kernel))
            intro md
            rcases letters _ (List.mem_append_right _ mem) with x | x | x
            · have := x.symm.trans is; cases this; exact absurd first (by decide +kernel)
            · have := x.symm.trans is; cases this; exact absurd first (by decide +kernel)
            · exact absurd (x ':' (by rw [is]; simp [md])) (by decide +kernel))
      (fun n m q member r reach => by
        obtain ⟨e,me,rfl⟩ := entry n m
        exact readable r (.next reader me member reach)) opened
    refine ⟨Same.trans same same',_,.inr ⟨text,es.val,gs,reader,?_,rfl⟩,?_⟩
    · rw [← views,List.forall₂_map_left_iff] at has
      exact has
    · rw [← views,List.map_map] at entered
      rw [Got.trees,Got.found,treesOf_eq,foundOf_eq]
      exact entered
  · obtain ⟨rfl,rfl,b,read⟩ := resolve_file h fun t x => script ⟨t,x⟩
    exact ⟨Same.refl _,_,.inl ⟨b,read,fun t x => script ⟨t,x⟩,rfl⟩,entered_file (f := ⟨p,b⟩) read rfl⟩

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
  obtain ⟨same,g,at_,entered⟩ := right S _ u (fun q reach => readable p q picked (by rw [← static]; exact reach)) h
  exact ⟨same,g,⟨p,_,picked,by rw [← static]; exact at_⟩,by rw [← whole]; exact entered⟩

#print axioms finds
#print axioms names_file
#print axioms Opened.unique
#print axioms opened_entered
#print axioms right
#print axioms expand_input
end CommandFiles
