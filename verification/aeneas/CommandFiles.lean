import Mathlib.Data.List.SplitBy
import CommandInputs
import CommandLookup
import LibraryReference
import ScriptPlaces
import ScriptReader
import BaldStageNames

/-! The files that one input of a command stands for: a file, or the files that a library script and the scripts among
them name. The theorems compare the shipped choice of a library, the shipped reader of these scripts and the shipped
order of the places for their names with the reference. -/
open Aeneas Aeneas.Std Result
open bald_args
open ScriptLists (view Shown)
open ScriptResolve (Same Kept lists)
open ScriptGather (Holds Stands marks number)
open LinkReference LinkReference.Command LinkReference.ScriptSource CommandWords CommandInputs
open CoreLink (Files Snapshot Disk)
open LinkObjects (ResultOf)
open BaldStage (Given Opens)
namespace CommandFiles

attribute [local irreducible] usable suits

/-! ## One input -/

/-- The path of a place for a name of a script. -/
def spot {N H D : Type} (near : N → String) (here : H → String) (dir : D → String) (n : String) :
    bald_input_selection.ScriptPlace N H D → String
  | .Near p => near p
  | .Here p => here p
  | .Below d => dir d ++ "/" ++ n

/-- What Bald gives `bald_input_selection::find` and `find_script_input`: its search directories, and lookups
that find the files which a `Lookup` takes. -/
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
  /-- Whether the lookups take the file at a path. -/
  takes : String → Bool
  judges : Lookup files takes
  honest : LibraryReference.Honest lookup dir takes found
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
    ok (if takes (spot near here dir (about g) place) then some (found (spot near here dir (about g) place)) else none,g')

variable {files : Files} {dirs : List String}

/-- The bytes of the largest library script that the theorems are about. Those of glibc have less than 300. -/
def scriptBytes : Nat := 2^20

/-- A path has at most 4096 bytes on Linux, and the file is not larger than the memory. No library script is larger than `scriptBytes`. -/
structure Fits (files : Files) : Prop where
  disk : ∀ p b, files.read p = some b → p.utf8ByteSize ≤ 4096 ∧ b.size ≤ Usize.max
  scripts : ScriptWalk.Short files scriptBytes

/-- More parts than all library scripts of a command can have, of which the reference reads at most 1000. -/
def scriptParts : Nat := 1001 * (scriptBytes+1)

/-- What Bald gives `bald_input_selection::find_from_here` for the name of an INCLUDE: its search directories, and a
lookup that finds each file that is there. -/
structure Includes (files : Files) (dirs : List String) : Type 1 where
  {D T I J N H G : Type}
  into : core.iter.traits.collect.IntoIterator J D I
  places : J
  iter : I
  list : List D
  start : into.into_iter places = ok iter
  reads : IteratorStream.Reads into.iteratorInst.next iter list
  dir : D → String
  same : list.map dir = dirs
  found : String → T
  /-- The lookup, its state, and the name that the state is for. -/
  ask : core.ops.function.FnMut G (bald_input_selection.ScriptPlace N H D) (Option T)
  about : G → String
  near : N → String
  here : H → String
  answers : ∀ g place, ∃ g', about g' = about g ∧ ask.call_mut g place =
    ok (if (files.read (spot near here dir (about g) place)).isSome then some (found (spot near here dir (about g) place)) else none,g')

/-- An INCLUDE takes each file that is there. -/
private theorem any_run (files : Files) (p : String) :
    (usable (fun _ => pure true) p : Snapshot Bool).run (whole files) = .ok (files.read p).isSome := by
  unfold usable
  refine (bind_run (g := fun b => .ok b) (present_run files p) fun b => ?_).trans rfl
  cases b <;> rfl

private theorem included_run (files : Files) (dirs : List String) (n : String) :
    (locate (fun _ => pure true) dirs n false : Snapshot String).run (whole files) =
      @locate ResultOf (fixed files) (fun _ => pure true) dirs n false := by
  have look (p : String) : (usable (fun _ => pure true) p : Snapshot Bool).run (whole files) =
      @usable ResultOf (fixed files) (fun _ => pure true) p := by
    rw [any_run]
    unfold usable
    change _ = (Except.ok (files.read p).isSome >>= _ : ResultOf Bool)
    cases (files.read p).isSome <;> rfl
  unfold locate
  refine ite_run rfl (bind_run (look n) fun b => ite_run rfl (ite_run (bind_run (run_forIn (fun d s =>
    bind_run (look _) fun b => ite_run rfl rfl) _ _) fun x => ?_) rfl))
  obtain ⟨_ | _,_⟩ := x <;> rfl

/-- The reference takes the first of these paths that has a file. -/
theorem included_first {dirs : List String} {n q : String}
    (h : (locate (fun _ => pure true) dirs n false : Snapshot String).run files = .ok q) :
    (n :: dirs.map (· ++ "/" ++ n)).find? (fun p => (files.read p).isSome) = some q := by
  replace h := Snapshot.steady _ (within files) h
  rw [included_run] at h
  have yes : ∀ p, @usable ResultOf (fixed files) (fun _ => pure true) p = pure (files.read p).isSome := by
    intro p
    unfold usable
    change (Except.ok (files.read p).isSome >>= _ : ResultOf Bool) = _
    cases (files.read p).isSome <;> rfl
  have both : (n.isEmpty || n.contains '\x00') = false := by
    by_contra bad
    simp only [Bool.not_eq_false] at bad
    simp only [locate] at h
    rw [ite_eq_left bad] at h
    cases h
  rw [List.find?_cons]
  cases here : (files.read n).isSome with
  | true =>
    simp only [locate,both,yes,here] at h
    cases h
    rfl
  | false =>
    have rest : @locate ResultOf (fixed files) (fun _ => pure true) dirs n true = .ok q := by
      cases rooted : (System.FilePath.mk n).isAbsolute with
      | true =>
        simp only [locate,both,yes,here,rooted] at h
        cases h
      | false =>
        simp only [locate,both,yes,here,rooted] at h ⊢
        exact h
    simp only [Bool.or_eq_false_iff] at both
    rw [@LibraryReference.locate_eq ResultOf (fixed files) inferInstance _ _ yes dirs n both.1 both.2] at rest
    unfold LibraryReference.firstOf at rest
    have all : LibraryReference.candidates dirs [n] = dirs.map (· ++ "/" ++ n) := by
      simp only [LibraryReference.candidates,List.map_cons,List.map_nil,← List.map_eq_flatMap]
    rw [all] at rest
    split at rest
    · rename_i e; cases rest; exact e
    · cases rest

/-- What the search gives. -/
theorem Includes.takes (S : Includes files dirs) {n : String} {a : S.H} {g : S.G} (here : S.here a = n) (about : S.about g = n) :
    bald_input_selection.find_from_here S.into S.ask a S.places g =
      ok (((n :: dirs.map (· ++ "/" ++ n)).find? (fun p => (files.read p).isSome)).map S.found) := by
  have walk (ps : List (bald_input_selection.ScriptPlace S.N S.H S.D)) {g : S.G} (about : S.about g = n) :
      LibrarySearch.first S.ask g ps =
        ok (((ps.map (spot S.near S.here S.dir n)).find? (fun p => (files.read p).isSome)).map S.found) := by
    induction ps generalizing g with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨g',same,run⟩ := S.answers g p
      rw [about] at run
      simp only [LibrarySearch.first,run,Std.bind_ok,List.map_cons,List.find?_cons]
      cases (files.read (spot S.near S.here S.dir n p)).isSome with
      | true => rfl
      | false => exact ih (same.trans about)
  rw [ScriptPlaces.here_in_order S.into S.ask S.places S.iter S.list S.start S.reads a g,walk _ about]
  have same : (bald_input_selection.ScriptPlace.Here a :: S.list.map .Below).map (spot S.near S.here S.dir n) =
      n :: dirs.map (· ++ "/" ++ n) := by
    simp only [List.map_cons,List.map_map,spot,here,← S.same]
    rfl
  rw [same]

/-- Bald finds the file that the reference finds. -/
theorem Includes.reaches (S : Includes files dirs) {n q : String}
    (h : (locate (fun _ => pure true) dirs n false : Snapshot String).run files = .ok q) {a : S.H} {g : S.G}
    (here : S.here a = n) (about : S.about g = n) :
    bald_input_selection.find_from_here S.into S.ask a S.places g = ok (some (S.found q)) := by
  rw [S.takes here about,included_first h]
  rfl

/-- What the caller of Bald's reader of library scripts, `bald_library_script::parts::Reader`, does for it. `dirs` gives the directories that
scripts added behind `start`. There is room for `scriptParts` directories and files. -/
structure Scripts (files : Files) (base : String) (closed : Bool) (start : List String) : Type 1 where
  {F : Type}
  inst : bald_library_script.parts.Files F
  dirs : F → List String
  room : F → Nat
  fresh : ∀ more : List String, more.length ≤ scriptParts → ∃ f, dirs f = more ∧ scriptParts ≤ room f
  /-- It searches the directory of a SEARCH_DIR after the others. -/
  adds : ∀ f (s : Str) p, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok p → 0 < room f →
    ∃ f', inst.add f s = ok f' ∧ dirs f' = dirs f ++ (if closed then [] else [rooted base p]) ∧ room f ≤ room f' + 1
  /-- For an INCLUDE it reads the file that `find_from_here` finds in the directories so far. -/
  opens : ∀ f (s : Str) n, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok n → 0 < room f →
    ∃ (S : Includes files (start ++ dirs f)) (a : S.H) (g : S.G), S.here a = n ∧ S.about g = n ∧
      ∀ q b, bald_input_selection.find_from_here S.into S.ask a S.places g = ok (some (S.found q)) → files.read q = some b → b.size ≤ Usize.max →
        ∃ f' v, inst.open f s = ok (some v,f') ∧ ScriptWords.raw v.val = b.data.toList ∧ dirs f' = dirs f ∧ room f ≤ room f' + 1

/-- Bald's reader for them. -/
def Scripts.reader {base : String} {closed : Bool} {start : List String} (R : Scripts files base closed start) :
    bald_library_script.Gather (bald_library_script.parts.Reader R.F) Std.Usize :=
  bald_library_script.parts.Reader.Insts.Bald_library_scriptGatherUsize R.inst

def Scripts.state {base : String} {closed : Bool} {start : List String} (R : Scripts files base closed start) :
    bald_library_script.parts.Reader R.F → List String × ScriptReader.Made := ScriptReader.state R.dirs

/-- How many more parts it takes. -/
def Scripts.left {base : String} {closed : Bool} {start : List String} (R : Scripts files base closed start)
    (r : bald_library_script.parts.Reader R.F) : Nat := min (R.room r.files) (ScriptReader.space r.parts r.included)

theorem Scripts.keeps {base : String} {closed : Bool} {start : List String} (R : Scripts files base closed start) :
    ScriptWalk.Keeps files base closed start R.reader R.state ([],0) ScriptReader.join R.left scriptParts :=
  ScriptReader.keeps {
    fresh := R.fresh
    adds := R.adds
    opens := by
      intro f s n q b called enough found read size
      obtain ⟨S,a,g,here,about,reads⟩ := R.opens f s n called enough
      exact reads q b (S.reaches found here about) read size } (by rw [U32.max_eq]; decide)

/-- A search over a list. -/
private def listed (files : Files) (dirs : List String) : Includes files dirs where
  D := String
  T := String
  I := List String
  J := List String
  N := Empty
  H := String
  G := String
  into := {iteratorInst := {next := fun l => ok (l.head?,l.tail)}, into_iter := ok}
  places := dirs
  iter := dirs
  list := dirs
  start := rfl
  reads := by
    induction dirs with
    | nil => exact .nil rfl
    | cons d ds ih => exact .cons rfl ih
  dir := id
  same := List.map_id _
  found := id
  ask := {
    FnOnceInst := {call_once := fun _ _ => ok none}
    call_mut := fun n place => let p := spot Empty.elim id id n place; ok (if (files.read p).isSome then some p else none,n)}
  about := id
  near := Empty.elim
  here := id
  answers := fun g place => ⟨g,rfl,rfl⟩

open Classical in
/-- A caller can do all of this. -/
theorem scripts_possible (files : Files) (base : String) (closed : Bool) (start : List String) : Nonempty (Scripts files base closed start) := by
  let first (more : List String) (n : String) := (n :: (start ++ more).map (· ++ "/" ++ n)).find? fun p => (files.read p).isSome
  let wants (g : List String) (s : Str) (v : alloc.vec.Vec Std.U8) : Prop :=
    ∃ n q b, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok n ∧ first g n = some q ∧ files.read q = some b ∧
      ScriptWords.raw v.val = b.data.toList
  let named (s : Str) : String := if h : ∃ p, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok p then h.choose else ""
  have named_ {s : Str} {p : String} (h : alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok p) : named s = p := by
    have there : ∃ p, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok p := ⟨p,h⟩
    simp only [named,dite_eq_left there]
    have := there.choose_spec.symm.trans h
    simpa using this
  refine ⟨{
    F := List String
    inst := {
      add := fun g s => ok (g ++ if closed then [] else [rooted base (named s)])
      «open» := fun g s => ok (if h : ∃ v, wants g s v then some h.choose else none,g)}
    dirs := id
    room := fun _ => scriptParts
    fresh := fun more _ => ⟨more,rfl,Nat.le_refl _⟩
    adds := fun g s p called _ => ⟨_,rfl,by rw [named_ called]; rfl,by omega⟩
    opens := ?_}⟩
  intro g s n called _
  refine ⟨listed files (start ++ g),n,n,rfl,rfl,fun q b found read size => ?_⟩
  rw [(listed files (start ++ g)).takes (n := n) rfl rfl] at found
  have found : first g n = some q := by
    have same := found
    rw [ok.injEq] at same
    change (first g n).map id = some q at same
    rwa [Option.map_id_apply] at same
  have h : ∃ v, wants g s v := by
    let bs : List Std.U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩
    have len : bs.length = b.size := by simp only [bs,List.length_map,Array.length_toList]; rfl
    refine ⟨alloc.vec.Vec.from bs (by scalar_tac),n,q,b,called,found,read,?_⟩
    rw [show (alloc.vec.Vec.from bs _).val = bs from Slice.from_val _ _]
    unfold ScriptWords.raw
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)
  obtain ⟨m,p,c,called',found',read',same⟩ := h.choose_spec
  have called' : n = m := by have := called.symm.trans called'; simpa using this
  subst called'
  rw [found] at found'
  cases found'
  rw [read] at read'
  cases read'
  exact ⟨g,h.choose,by change ok (dite _ _ _,g) = _; rw [dite_eq_left h],same,rfl,by omega⟩

/-- Bald's search in a whole command. Scripts can add directories (`more`) behind those of the command (`start`). -/
structure Searches (files : Files) : Type 1 where
  /-- The directory in place of `/`, or nothing. -/
  base : String
  /-- `-nostdlib`: scripts add no directories. -/
  closed : Bool
  start : List String
  of : ∀ more, Search files (start ++ more)
  scripts : Scripts files base closed start

/-- Bald's search for `-ln` returns this path. -/
def Search.Finds (S : Search files dirs) (n : String) (static : Bool) (path : String) : Prop :=
  ∀ (lib : Str) (f : S.F), LibraryReference.Bytes lib n → lib.utf8.IsValidUTF8 → 6 + lib.val.length ≤ Usize.max →
    bald_input_selection.find S.copy S.into S.lookup S.places lib static f = ok (some (S.found path))

theorem finds (S : Search files dirs) {n : String} {static : Bool} {p : String}
    (h : (library (suits .x86) dirs n static : Snapshot String).run files = .ok p) :
    S.Finds n static p := by
  replace h := (library (suits .x86) dirs n static : Snapshot String).steady (within files) h
  rw [library_run] at h
  have named : ∀ r, n.dropPrefix? ":" = some r → r.copy.isEmpty = false ∧ r.copy.contains '\x00' = false := by
    intro r cut
    have both : (r.copy.isEmpty || r.copy.contains '\x00') = false := by
      by_contra bad
      simp only [Bool.not_eq_false] at bad
      simp only [library,cut,locate,ToString.toString] at h
      rw [ite_eq_left (show (r.toString.isEmpty || r.toString.contains '\x00') = true from bad)] at h
      cases h
    simp only [Bool.or_eq_false_iff] at both
    exact both
  intro lib f text valid room
  obtain ⟨paths,reason,run,ref⟩ := @LibraryReference.same_library ResultOf (fixed files) inferInstance _ _ _ _ _ S.copy S.into S.lookup S.places S.iter S.list
      S.start S.reads lib n text static f valid room S.dir _ S.found (S.judges.takes_taken ▸ S.honest) _ (usable_taken files) named
  rw [S.same,h] at ref
  rw [run]
  unfold LibraryReference.firstOf at ref
  split at ref
  · rename_i q e
    cases ref
    rw [e]
    rfl
  · cases ref

theorem taken_read {p : String} (h : taken files p = true) : ∃ b, files.read p = some b := by
  cases e : files.read p with
  | some b => exact ⟨b,rfl⟩
  | none =>
    have here : @Disk.present ResultOf (fixed files) p = .ok (files.read p).isSome := rfl
    have : @usable ResultOf (fixed files) (@suits ResultOf (fixed files) .x86) p = .ok false := by
      unfold usable
      rw [here,e]
      rfl
    unfold taken at h
    rw [this] at h
    cases h

/-- The file that a search finds has the name in its path. -/
theorem library_named {n : String} {static : Bool} {p : String}
    (h : (library (suits .x86) dirs n static : Snapshot String).run files = .ok p) :
    ∃ b, files.read p = some b ∧ n.utf8ByteSize ≤ p.utf8ByteSize + 1 := by
  replace h := (library (suits .x86) dirs n static : Snapshot String).steady (within files) h
  rw [library_run] at h
  have found {ns : List String} {why : String} (long : ∀ f ∈ ns, n.utf8ByteSize ≤ f.utf8ByteSize + 1)
      (h : (@LibraryReference.firstOf ResultOf (fixed files) (taken files) (LibraryReference.candidates dirs ns) why) = .ok p) :
      ∃ b, files.read p = some b ∧ n.utf8ByteSize ≤ p.utf8ByteSize + 1 := by
    unfold LibraryReference.firstOf at h
    split at h
    swap
    · cases h
    rename_i q e
    cases h
    obtain ⟨b,read⟩ := taken_read (List.find?_some e)
    refine ⟨b,read,?_⟩
    obtain ⟨d,_,m⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some e)
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp m
    have := long f mf
    simp only [String.utf8ByteSize_append]
    omega
  cases cut_ : n.dropPrefix? ":" with
  | none =>
    rw [@LibraryReference.library_eq ResultOf (fixed files) inferInstance _ _ (usable_taken files) dirs n cut_ static] at h
    refine found ?_ h
    intro f m
    cases static <;> simp only [ToString.toString,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at m
    · rcases m with rfl | rfl <;> simp only [String.utf8ByteSize_append] <;> omega
    · rw [m]; simp only [String.utf8ByteSize_append]; omega
  | some r =>
    simp only [library,cut_] at h
    have both : (r.toString.isEmpty || r.toString.contains '\x00') = false := by
      by_contra bad
      simp only [Bool.not_eq_false] at bad
      simp only [locate] at h
      rw [ite_eq_left (show (r.toString.isEmpty || r.toString.contains '\x00') = true from bad)] at h
      cases h
    simp only [Bool.or_eq_false_iff] at both
    rw [@LibraryReference.locate_eq ResultOf (fixed files) inferInstance _ _ (usable_taken files) dirs r.toString both.1 both.2] at h
    refine found ?_ h
    intro f m
    obtain rfl := List.mem_singleton.mp m
    have whole := String.eq_append_of_dropPrefix?_string_eq_some cut_
    have size := congrArg String.utf8ByteSize whole
    rw [String.utf8ByteSize_append] at size
    have : (":" : String).utf8ByteSize = 1 := by decide +kernel
    change _ ≤ r.copy.utf8ByteSize + 1
    omega

/-- A name of a library that is on the disk fits into memory with `lib` and `.so`. -/
theorem library_small (fits : Fits files) {n : String} {static : Bool} {p : String}
    (h : (library (suits .x86) dirs n static : Snapshot String).run files = .ok p) : 6 + n.utf8ByteSize ≤ Usize.max := by
  obtain ⟨b,read,size⟩ := library_named h
  have := (fits.disk p b read).1
  scalar_tac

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
    rw [about,S.judges.takes_taken] at run
    simp only [LibrarySearch.first,run,Std.bind_ok,List.map_cons,List.find?_cons]
    cases taken files (spot S.near S.here S.dir n p) with
    | true => rfl
    | false => exact ih (same.trans about)

/-- A name that is no library and no absolute path. -/
theorem names_file (S : Search files dirs) {p n q : String}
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
    rw [@LibraryReference.locate_eq ResultOf (fixed files) inferInstance _ _ (usable_taken files) dirs n both.1 both.2] at h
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

/-- Each step of a list takes the directories that the step before leaves. -/
inductive Chain {α β : Type} (step : List String → α → β → List String → Prop) : List String → List α → List β → List String → Prop
  | nil {more} : Chain step more [] [] more
  | cons {more x y mid xs ys after} : step more x y mid → Chain step mid xs ys after → Chain step more (x::xs) (y::ys) after

/-- Bald finds this path for an input. The names of libraries that this covers fit into memory. -/
def Picked (S : Searches files) (more : List String) (i : bald_args_common.Input) (p : String) : Prop :=
  match i.kind with
  | .File (.Borrowed a) => Text a p
  | .Lib n => (S.of more).Finds (rooted S.base n) i.link_static p ∧ 6 + (rooted S.base n).utf8ByteSize ≤ Usize.max
  | _ => False

/-- The file that an absolute name in the script `p` means. A script below the directory of `--sysroot` names files there. -/
def Searches.rooted (S : Searches files) (p : String) (n : String) : String :=
  if S.base != "" && inside (files.canonical S.base) (files.canonical p) then S.base ++ n else n

/-- Bald finds this path for a name in the script `p`: a library, a path below the directory of `--sysroot`, an absolute
path, or a file that can lie next to the script. A name in quotes is no library. The names of libraries that this covers
fit into memory, and the other names with a mark are absolute. -/
def Member (S : Searches files) (more : List String) (static : Bool) (p : String) (n : LibraryScript.Name) (q : String) : Prop :=
  if !n.quoted && n.text.startsWith "-l" then
    let l := ScriptSource.rooted S.base (n.text.drop 2).toString
    (S.of more).Finds l static q ∧ 6 + l.utf8ByteSize ≤ Usize.max
  else if n.text.startsWith "=" || n.text.startsWith "$SYSROOT" then q = ScriptSource.rooted S.base n.text ∧ q.startsWith "/" = true
  else if n.text.startsWith "/" then q = S.rooted p n.text
  else (S.of more).Names p n.text q

/-- The file is a script with this text. -/
def Script (files : Files) (p text : String) : Prop := (libraryScript p : Snapshot _).run files = .ok (some text)

/-- `bald_library_script::gather` leads Bald's reader from the directories `more` of scripts to these directories and files. -/
def Searches.Walks (S : Searches files) (more : List String) (text : Slice Std.U8) (mid : List String) (out : ScriptReader.Made) : Prop :=
  more.length ≤ scriptParts ∧ ∀ g, S.scripts.state g = (more,[],0) → scriptParts ≤ S.scripts.left g →
    ∃ g', bald_library_script.gather S.scripts.reader g text = ok (some (),g') ∧ S.scripts.state g' = (mid,out)

/-- The text of the script `p`. -/
structure Reader (files : Files) (p : String) (text : Slice Std.U8) : Prop where
  path : ∃ path : Slice Std.U8, LibraryReference.Bytes path p
  script : ∃ src, Script files p src
  bytes : Holds files p text

/-- Bald opens these files for the path `p`, with at most `k` scripts inside each other. It first reads all of a script with the files
of INCLUDE, and then opens the files that the script names. The directories of the scripts among them count for the next names. -/
def At (S : Searches files) (static : Bool) : Nat → List String → String → Got → List String → Prop
  | 0,_,_,_,_ => False
  | k+1,more,p,g,after => (∃ b, files.read p = some b ∧ (∀ t, ¬ Script files p t) ∧ g = .file ⟨p,b⟩ ∧ after = more) ∨
      ∃ text mid out gs, Reader files p text ∧ S.Walks more text mid out ∧
        Chain (fun more (m : Option LibraryScript.Name × Nat) g after => ∃ n q, m.1 = some n ∧ Member S more static p n q ∧ At S static k more q g after)
          mid out.1 gs after ∧
        g = .script p (out.1.map (·.2)) gs

/-- Bald opens these files for an input. It reads the names in a script with `bald_library_script::gather`. -/
def Opened (S : Searches files) (more : List String) (i : bald_args_common.Input) (g : Got) (after : List String) : Prop :=
  ∃ p k, Picked S more i p ∧ At S i.link_static k more p g after

/-- The bytes of such a name. -/
theorem name_bytes {n : String} (h : 6 + n.utf8ByteSize ≤ Usize.max) :
    ∃ lib : Str, LibraryReference.Bytes lib n ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max := by
  let bs : List Std.U8 := n.toByteArray.data.toList.map fun x => ⟨x.toBitVec⟩
  have len : bs.length = n.utf8ByteSize := by simp only [bs,List.length_map,Array.length_toList]; rfl
  let lib : Str := Slice.from bs (by omega)
  have val : lib.val = bs := by simp [lib]
  have same : LibraryReference.Bytes lib n := by
    unfold LibraryReference.Bytes
    rw [val,List.map_map]
    exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)
  refine ⟨lib,same,?_,by rw [val]; omega⟩
  have : lib.utf8 = n.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [← same]
    simp [Str.utf8]
  rw [this]
  exact String.isValidUTF8 _

theorem Search.Finds.unique {S : Search files dirs} {n : String} {static : Bool} {p q : String} (a : S.Finds n static p)
    (b : S.Finds n static q) (text : ∃ lib : Str, LibraryReference.Bytes lib n ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max) :
    p = q := by
  obtain ⟨lib,text,valid,room⟩ := text
  have e := (a lib S.first text valid room).symm.trans (b lib S.first text valid room)
  exact S.injective (by simpa using e)

theorem Picked.unique {S : Searches files} {more : List String} {i : bald_args_common.Input} {p q : String} (x : Picked S more i p)
    (y : Picked S more i q) : p = q := by
  unfold Picked at x y
  cases e : i.kind with
  | File c =>
    rw [e] at x y
    cases c with
    | Borrowed w => have e := x.symm.trans y; simpa using e
    | Owned => exact x.elim
  | Lib n =>
    rw [e] at x y
    exact x.1.unique y.1 (name_bytes x.2)
  | _ => rw [e] at x; exact x.elim

theorem canonical_run {p q : String} (h : (Disk.canonical p : Snapshot String).run files = .ok q) : files.canonical p = q := by
  change (if files.known p then Except.ok (files.canonical p) else .error _) = _ at h
  split at h
  · cases h; rfl
  · cases h

theorem script_reads {p : String} {t : Option String} (h : (libraryScript p : Snapshot _).run files = .ok t) :
    ∃ b, files.read p = some b := by
  unfold libraryScript at h
  obtain ⟨b,r,_⟩ := run_bind h
  exact ⟨b,ScriptGather.read_run r⟩

theorem library_word (n : String) : ("-l" ++ n).startsWith "-l" = true ∧ (("-l" ++ n).drop 2).toString = n :=
  ⟨String.startsWith_string_iff.mpr ⟨n.toList,by simp⟩,by apply String.toList_inj.mp; simp⟩

theorem long_word (n : String) (some_ : n ≠ "") :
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

theorem file_word {w : String} (h : isFile w = true) : w.startsWith "-l" = false := by
  unfold isFile at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.not_eq_true',String.startsWith_string_eq_false_iff] at h ⊢
    exact fun ⟨t,e⟩ => h ⟨'l'::t,by simpa using e⟩
  · rw [beq_iff_eq] at h
    subst h
    decide +kernel

theorem member_unique {S : Searches files} {more : List String} {static : Bool} {s : String} {n : LibraryScript.Name} {p q : String} (x : Member S more static s n p)
    (y : Member S more static s n q) (path : ∃ path : Slice Std.U8, LibraryReference.Bytes path s) : p = q := by
  unfold Member at x y
  split at x
  · rename_i h
    rw [ite_eq_left h] at y
    exact x.1.unique y.1 (name_bytes x.2)
  rename_i h
  rw [ite_eq_right h] at y
  split at x
  · rename_i h
    rw [ite_eq_left h] at y
    exact x.1.trans y.1.symm
  rename_i h
  rw [ite_eq_right h] at y
  split at x
  · rename_i h
    rw [ite_eq_left h] at y
    exact x.trans y.symm
  rename_i h
  rw [ite_eq_right h] at y
  exact x.unique y path

theorem forall_unique {α β : Type} {r : α → β → Prop} {xs : List α} {ys zs : List β} (a : List.Forall₂ r xs ys) (b : List.Forall₂ r xs zs)
    (one : ∀ x ∈ xs, ∀ y z, r x y → r x z → y = z) : ys = zs := by
  induction a generalizing zs with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons k more => rw [one _ (by simp) _ _ h k,ih more fun x m => one x (by simp [m])]

theorem Chain.unique {α β : Type} {r r' : List String → α → β → List String → Prop} {more a b : List String} {xs : List α} {ys zs : List β}
    (h : Chain r more xs ys a) (k : Chain r' more xs zs b) (one : ∀ more x y z a b, r more x y a → r' more x z b → y = z ∧ a = b) : ys = zs ∧ a = b := by
  induction h generalizing zs with
  | nil => cases k; exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    cases k with
    | cons k rest =>
      obtain ⟨rfl,rfl⟩ := one _ _ _ _ _ _ h k
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Chain.append {α β : Type} {r : List String → α → β → List String → Prop} {more mid after : List String} {xs xs' : List α} {ys ys' : List β}
    (h : Chain r more xs ys mid) (k : Chain r mid xs' ys' after) : Chain r more (xs ++ xs') (ys ++ ys') after := by
  induction h with
  | nil => exact k
  | cons one _ ih => exact .cons one (ih k)

theorem Chain.map {α β γ : Type} {r : List String → α → β → List String → Prop} {r' : List String → γ → β → List String → Prop} (f : α → γ)
    (one : ∀ more x y after, r more x y after → r' more (f x) y after) {more after : List String} {xs : List α} {ys : List β}
    (h : Chain r more xs ys after) : Chain r' more (xs.map f) ys after := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (one _ _ _ _ h) ih

theorem Chain.length_eq {α β : Type} {r : List String → α → β → List String → Prop} {more after : List String} {xs : List α} {ys : List β}
    (h : Chain r more xs ys after) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem At.unique {S : Searches files} {static : Bool} {j k : Nat} {more a b : List String} {p : String} {g h : Got} (x : At S static j more p g a)
    (y : At S static k more p h b) : g = h ∧ a = b := by
  induction j generalizing k more a b p g h with
  | zero => exact x.elim
  | succ j ih =>
  cases k with
  | zero => exact y.elim
  | succ k =>
  rcases x with ⟨c,read,binary,rfl,rfl⟩ | ⟨text,mid,out,gs,r,walks,members,rfl⟩ <;>
    rcases y with ⟨c',read',binary',rfl,rfl⟩ | ⟨text',mid',out',gs',r',walks',members',rfl⟩
  · cases read.symm.trans read'; exact ⟨rfl,rfl⟩
  · obtain ⟨_,s⟩ := r'.script; exact (binary _ s).elim
  · obtain ⟨_,s⟩ := r.script; exact (binary' _ s).elim
  · obtain rfl := r.bytes.unique r'.bytes
    obtain ⟨g,has,enough⟩ := S.scripts.keeps.fresh more walks.1
    obtain ⟨g₁,run,has₁⟩ := walks.2 g has enough
    obtain ⟨g₂,run',has₂⟩ := walks'.2 g has enough
    have e := run.symm.trans run'
    simp only [ok.injEq,Prod.mk.injEq,true_and] at e
    subst e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (has₁.symm.trans has₂)
    obtain ⟨rfl,rfl⟩ := members.unique members' (by
      rintro more m g h a b ⟨n,q,e,x,o⟩ ⟨n',q',e',x',o'⟩
      cases e.symm.trans e'
      cases member_unique x x' r.path
      exact ih o o')
    exact ⟨rfl,rfl⟩

/-- Bald has no choice. -/
theorem Opened.unique {S : Searches files} {more a b : List String} {i : bald_args_common.Input} {g h : Got} (x : Opened S more i g a)
    (y : Opened S more i h b) : g = h ∧ a = b := by
  obtain ⟨p,j,x,o⟩ := x
  obtain ⟨q,k,y,o'⟩ := y
  cases x.unique y
  exact o.unique o'

theorem all_unique {S : Searches files} {more a b : List String} {is : List bald_args_common.Input} {gs hs : List Got}
    (x : Chain (Opened S) more is gs a) (y : Chain (Opened S) more is hs b) : gs = hs :=
  (x.unique y fun _ _ _ _ _ _ x y => x.unique y).1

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

/-- The state searches for x86-64 in the directories of the command and those that scripts added. -/
structure Usually (S : Searches files) (more : List String) (s : ScriptSource.State) : Prop where
  stands : Stands S.base S.closed (S.start ++ more) s
  wanted : s.wanted = .x86
  /-- The scripts that were read can only name so many directories. -/
  few : more.length ≤ s.scripts.size * (scriptBytes+1)

theorem Usually.same {S : Searches files} {more : List String} {s t : ScriptSource.State} (h : Usually S more s) (same : Same s t) : Usually S more t :=
  ⟨⟨same.1.trans h.stands.dirs,same.2.1.trans h.stands.root,same.2.2.2.2.2.1.trans h.stands.shut,same.2.2.2.2.2.2.1.trans h.stands.plain⟩,same.2.2.2.2.1.trans h.wanted,
    h.few.trans (Nat.mul_le_mul_right _ same.2.2.2.2.2.2.2)⟩

/-- A file that is no script. -/
theorem resolve_file {k : Nat} {s t : ScriptSource.State} {flags : Flags} {p : String} {xs : List Argument}
    (h : (ScriptSource.resolve k s flags p : Snapshot _).run files = .ok (t,xs)) (plain : s.chroot = "")
    (binary : ∀ text, ¬ Script files p text) :
    t = s ∧ xs = [.file p flags] ∧ ∃ b, files.read p = some b := by
  cases k with
  | zero => cases h
  | succ k =>
    unfold ScriptSource.resolve at h
    obtain ⟨t,script,h⟩ := run_bind h
    rw [plain,ScriptResolve.below_empty] at script h
    cases t with
    | some t => exact (binary t script).elim
    | none => cases h; exact ⟨rfl,rfl,script_reads script⟩

theorem member_found (fits : Fits files) (S : Searches files) {more : List String} {s : ScriptSource.State} (u : Usually S more s) {script p : String} {n : LibraryScript.Name} {static : Bool}
    (found : (scriptPath s script n.text n.quoted static : Snapshot _).run files = .ok p) : Member S more static script n p := by
  have dirs := u.stands.dirs
  have root := u.stands.root
  unfold scriptPath at found
  unfold Member
  by_cases h : (!n.quoted && n.text.startsWith "-l") = true
  · simp only [h,↓reduceIte,ScriptSource.State.suits,dirs,u.wanted,root] at found ⊢
    exact ⟨finds (S.of more) (by simpa using found),library_small fits (by simpa using found)⟩
  simp only [h,↓reduceIte,Bool.false_eq_true] at found ⊢
  by_cases h : (n.text.startsWith "=" || n.text.startsWith "$SYSROOT") = true
  · simp only [h,↓reduceIte,root] at found ⊢
    by_cases slash : (ScriptSource.rooted S.base n.text).startsWith "/" = true
    · simp only [slash,↓reduceIte] at found
      cases found
      exact ⟨rfl,slash⟩
    · simp only [slash,↓reduceIte,Bool.false_eq_true] at found
      obtain ⟨_,no,_⟩ := run_bind found
      cases no
  simp only [h,↓reduceIte,Bool.false_eq_true] at found ⊢
  by_cases h : n.text.startsWith "/" = true
  · simp only [h,↓reduceIte,root] at found ⊢
    unfold Searches.rooted
    by_cases none_ : (S.base == "") = true
    · simp only [none_,↓reduceIte] at found
      cases found
      simp [show S.base = "" by simpa using none_]
    · simp only [none_,↓reduceIte,Bool.false_eq_true] at found
      obtain ⟨root,one,found⟩ := run_bind found
      obtain ⟨own,two,found⟩ := run_bind found
      cases canonical_run one
      cases canonical_run two
      cases found
      have some_ : (S.base != "") = true := by simpa using none_
      simp only [some_,Bool.true_and]
  simp only [h,↓reduceIte,Bool.false_eq_true,ScriptSource.State.suits,dirs,u.wanted] at found ⊢
  exact names_file (S.of more) found

/-- Bald opens these files for a name of the script. -/
def Has (S : Searches files) (static : Bool) (k : Nat) (script : String) (more : List String) (n : LibraryScript.Name) (g : Got) (after : List String) : Prop :=
  ∃ q, Member S more static script n q ∧ At S static k more q g after

/-- What the reference does for a path at most `k` scripts deep is right. -/
def Right (S : Searches files) (k : Nat) : Prop := ∀ {s t : ScriptSource.State} {flags : Flags} {p : String} {xs : List Argument} {more : List String},
  Usually S more s → (ScriptSource.resolve k s flags p : Snapshot _).run files = .ok (t,xs) →
  Kept s t ∧ ∃ g after, Usually S after t ∧ At S flags.static k more p g after ∧ Entered files flags.whole (g.trees flags.whole) g.found xs

/-- The names of one list. -/
theorem items_entered (fits : Fits files) (S : Searches files) {k : Nat} (deep : Right S k) {flags : Flags} {script : String} (ns : List LibraryScript.Name)
    {s t : ScriptSource.State} {ys : List Argument} {more : List String} (u : Usually S more s)
    (h : ScriptResolve.Items files k flags script s ns t ys) : Kept s t ∧ ∃ gs after, Usually S after t ∧
      Chain (Has S flags.static k script) more ns gs after ∧
      Entered files flags.whole (gs.flatMap (Got.trees flags.whole)) (gs.flatMap Got.found) ys := by
  induction ns generalizing s ys more with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Kept.refl _,[],more,u,.nil,⟨.nil,rfl,fun _ => .nil,by simp⟩⟩
  | cons n ns ih =>
    obtain ⟨p,m,us,vs,found,opened,rest_,rfl⟩ := h
    obtain ⟨same,g,mid,u',at_,entered⟩ := deep (flags := {flags with searched := true, asNeeded := flags.asNeeded || n.needed}) u opened
    obtain ⟨same',gs,after,u'',has,rest⟩ := ih u' rest_
    exact ⟨Kept.trans same same',g::gs,after,u'',.cons ⟨p,member_found fits S u found,at_⟩ has,by simpa using entered.append rest⟩

/-- Numbers of later groups. -/
theorem number_above (k : Nat) (cs : List (Bool × List LibraryScript.Name)) : ∀ n ∈ number k cs, n.2 = 0 ∨ k < n.2 := by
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
theorem opened_entered (fits : Fits files) (S : Searches files) {k : Nat} (deep : Right S k) {flags : Flags} {script : String}
    (cs : List (Bool × List LibraryScript.Name)) (some_ : ∀ c ∈ cs, c.2 ≠ []) (j : Nat) {s t : ScriptSource.State} {ys : List Argument}
    {more : List String} (u : Usually S more s)
    (h : ScriptResolve.Opened files k flags script s cs t ys) : Kept s t ∧ ∃ gs after, Usually S after t ∧
      Chain (fun more (n : LibraryScript.Name × Nat) => Has S flags.static k script more n.1) more (number j cs) gs after ∧
      Entered files flags.whole (brackets flags.whole (((number j cs).map (·.2)).zip (gs.map (Got.trees flags.whole)))) (gs.flatMap Got.found) ys := by
  induction cs generalizing j s ys more with
  | nil =>
    obtain ⟨same,rfl⟩ := h
    refine ⟨same.kept,[],more,u.same same,.nil,?_⟩
    have : brackets flags.whole [] = [] := by cases flags.whole <;> rfl
    simpa [number,this] using (⟨.nil,rfl,fun _ => .nil,by simp⟩ : Entered files flags.whole [] [] [])
  | cons c cs ih =>
    obtain ⟨g,ns⟩ := c
    obtain ⟨s0,m,us,vs,same0,items,rest_,rfl⟩ := h
    have filled : ns ≠ [] := some_ (g,ns) (by simp)
    -- The number of this command's files, and of the next GROUP.
    obtain ⟨here,next,numbers,far,kind_⟩ : ∃ here next, number j ((g,ns)::cs) = ns.map (·,here) ++ number next cs ∧
        (∀ n ∈ number next cs, here = 0 ∨ here ≠ n.2) ∧ (here = 0 ↔ g = false) := by
      cases g with
      | false => exact ⟨0,j,rfl,fun _ _ => .inl rfl,by simp⟩
      | true =>
        refine ⟨j+1,j+1,rfl,fun n m => .inr ?_,by simp⟩
        have := number_above (j+1) cs n m
        omega
    rw [numbers]
    obtain ⟨same,gs,mid,u',has,entered⟩ := items_entered fits S deep ns (u.same same0) items
    obtain ⟨same',hs,after,u'',has',entered'⟩ := ih (fun c m => some_ c (by simp [m])) next u' rest_
    refine ⟨same0.kept.trans (same.trans same'),gs ++ hs,after,u'',(has.map (·,here) fun _ _ _ _ x => x).append has',?_⟩
    have len := has.length_eq
    have first_ : ((ns.map (·,here)).map (·.2)).zip (gs.map (Got.trees flags.whole)) = (gs.map (Got.trees flags.whole)).map (here,·) := by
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

/-- A list has a name. -/
theorem list_some {ts r : List LibraryScript.Token} {needed : Bool} {ns : List LibraryScript.Name} (h : LibraryScript.list needed true ts = some (ns,r)) : ns ≠ [] := by
  generalize size : ts.length = k
  induction k using Nat.strong_induction_on generalizing ts needed with
  | _ k ih =>
  rw [LibraryScript.list.eq_def] at h
  split at h
  · cases h
  · cases h
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,⟨_,_⟩,_,h⟩ := h
    split at h
    · cases h
    · cases h; simp
  · split at h
    · split at h
      · split at h
        · cases h
        · exact ih _ (by rw [← size]; simp) h rfl
      · cases h
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨_,_⟩,_,h⟩ := h
      split at h
      · cases h; simp
      · cases h
  · cases h

theorem lists_some {k : Nat} {ts : List LibraryScript.Token} {cs : List LibraryScript.Command} (h : LibraryScript.commands k ts = some cs) :
    ∀ c ∈ lists cs, c.2 ≠ [] := by
  induction k generalizing ts cs with
  | zero =>
    cases ts <;> cases h
    simp [lists]
  | succ k ih =>
    rw [LibraryScript.commands.eq_def] at h
    split at h
    · cases h; simp [lists]
    · cases h
    · rename_i e; cases e; exact ih h
    · rename_i e _ _
      cases e
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨⟨c,r⟩,one,cs',more,rfl⟩ := h
      intro d m
      cases c with
      | files g ns =>
        rcases List.mem_cons.mp (show d ∈ (g,ns) :: lists cs' from m) with rfl | m
        · cases ScriptLists.shape one with
          | files names => exact list_some names
        · exact ih more d m
      | _ => exact ih more d m

/-- That holds for the files of INCLUDE too. -/
theorem gathers_some {d n : Nat} {base : String} {closed : Bool} {start more after : List String} {cs out : List LibraryScript.Command}
    (h : ScriptGather.Gathers files base closed start d n more cs after out) (all : ∀ c ∈ lists cs, c.2 ≠ []) : ∀ c ∈ lists out, c.2 ≠ [] := by
  induction h with
  | nil => exact all
  | dir _ ih => exact ih all
  | «include» _ _ _ commands_ _ _ ih ih' =>
    intro c m
    rw [show lists (_ ++ _) = _ from List.filterMap_append,List.mem_append] at m
    exact m.elim (ih (lists_some commands_) c) (ih' all c)
  | @other _ _ _ c cs _ out _ _ ih =>
    intro d m
    have split_ (xs : List LibraryScript.Command) : lists (c::xs) = lists [c] ++ lists xs := by
      rw [← List.singleton_append]; exact List.filterMap_append
    rw [split_,List.mem_append] at m
    rw [split_] at all
    exact m.elim (fun m => all d (by simp [m])) (ih (fun d m => all d (by simp [m])) d)

theorem script_text {p src : String} {b : ByteArray} (read : files.read p = some b) (h : Script files p src) : src.toByteArray = b := by
  unfold Script libraryScript at h
  obtain ⟨c,r,h⟩ := run_bind h
  cases read.symm.trans (ScriptGather.read_run r)
  replace h : scriptText b = some src := Except.ok.inj h
  unfold scriptText at h
  split at h
  · cases h
  · unfold String.fromUTF8? at h
    split at h
    · cases h; rfl
    · cases h

/-- **One path.** The reference opens the files that Bald opens, also through library scripts. -/
theorem right (fits : Fits files) (S : Searches files) (k : Nat) : Right S k := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ k deep =>
  intro s t flags p xs more u h
  by_cases script : ∃ src, Script files p src
  · obtain ⟨src,script⟩ := script
    obtain ⟨b,read⟩ := script_reads script
    have same_text := script_text read script
    obtain ⟨short,small⟩ := fits.disk p b read
    obtain ⟨seats,ts,cs,m,out,words_,commands_,gathered,knowns,opened⟩ := ScriptResolve.resolved h u.wanted u.stands.plain script
    have kept_ : Kept s m := Kept.trans (t := {s with scripts := s.scripts.push p}) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩ (ScriptResolve.gather_kept cs gathered)
    obtain ⟨mid,n,stands,size_,few,gathers⟩ := ScriptGather.gathers (start := S.start) (more := more) cs (s := {s with scripts := s.scripts.push p})
      ⟨u.stands.dirs,u.stands.root,u.stands.shut,u.stands.plain⟩ gathered
    have known_ := gathers.all_known knowns
    obtain ⟨text,items,bytes,run,count_,views⟩ := ScriptGather.source_run (by rw [← same_text] at small; exact small) words_ commands_ known_
    have brief := fits.scripts p src (by rw [read,same_text]) (by rw [words_]; rfl)
    have sizes := fun p b h => (fits.disk p b h).2
    simp only [Array.size_push] at size_
    unfold scriptFiles at few seats
    have room : (s.scripts.size + 1) * (scriptBytes+1) ≤ 1000 * (scriptBytes+1) := Nat.mul_le_mul_right _ (by omega)
    have before : more.length ≤ scriptParts := by have := u.few; unfold scriptParts; rw [Nat.add_mul] at room; omega
    have dirs_ : mid.length ≤ m.scripts.size * (scriptBytes+1) := by
      have := ScriptWalk.few_dirs sizes fits.scripts gathers knowns
      have same := congrArg List.length views
      simp only [List.length_map] at same
      have := u.few
      rw [size_,Nat.add_mul,Nat.add_mul]
      omega
    have walks : S.Walks more text mid (ScriptWalk.all ScriptReader.join (out.flatMap ScriptLists.saying) ([],0)) :=
      ⟨before,fun g has enough => ScriptWalk.gather_run S.scripts.keeps sizes fits.scripts gathers (by omega) knowns run (count_.trans brief) views has enough⟩
    have reader : Reader files p text :=
      ⟨(ScriptGather.text_bytes (n := p) (by scalar_tac)).imp fun _ h => h,⟨src,script⟩,⟨b,read,by rw [bytes,same_text]⟩⟩
    obtain ⟨same,gs,after,u',has,entered⟩ := opened_entered fits S deep (lists out) (gathers_some gathers (lists_some commands_)) 0
      (⟨stands,kept_.2.2.2.2.1.trans u.wanted,dirs_⟩ : Usually S mid m) opened
    have numbers := (ScriptReader.all_marks (out.flatMap ScriptLists.saying) [] 0).trans ((List.nil_append _).trans (ScriptGather.marks_same 0 out))
    refine ⟨kept_.trans same,_,after,u',.inr ⟨text,mid,_,gs,reader,walks,?_,rfl⟩,?_⟩
    · rw [numbers]
      exact has.map _ fun more n g after ⟨q,member,o⟩ => ⟨n.1,q,rfl,member,o⟩
    · rw [Got.trees,Got.found,treesOf_eq,foundOf_eq,numbers,List.map_map]
      exact entered
  · obtain ⟨rfl,rfl,b,read⟩ := resolve_file h u.stands.plain fun t x => script ⟨t,x⟩
    exact ⟨Kept.refl _,_,more,u,.inl ⟨b,read,fun t x => script ⟨t,x⟩,rfl,rfl⟩,entered_file (f := ⟨p,b⟩) read rfl⟩

/-- **One input.** The reference opens the files that Bald opens, also through a library script. -/
theorem expand_input (fits : Fits files) (S : Searches files) {more : List String} {i : bald_args_common.Input} {k : Nat} {w : String} {f : Flags} {l : Bool}
    (is : Is k i (w,f,l)) {s s' : ScriptSource.State} (u : Usually S more s) {xs : List Argument}
    (h : (s.expand false (.file w f) : Snapshot _).run files = .ok (s',xs)) :
    Kept s s' ∧ ∃ g after, Usually S after s' ∧ Opened S more i g after ∧ Entered files i.whole_archive (g.trees i.whole_archive) g.found xs := by
  have dirs := u.stands.dirs
  have root := u.stands.root
  unfold ScriptSource.State.expand at h
  obtain ⟨p,named,h⟩ := run_bind h
  have picked : Picked S more i p := by
    have names := is.names
    unfold Picked
    cases e : i.kind with
    | Lib n =>
      rw [e] at names
      obtain rfl := library_names names
      obtain ⟨dash,rest⟩ := library_word n
      have static : f.static = i.link_static := congrArg Flags.static is.settings
      simp only [inputPath,dash,Bool.not_false,Bool.or_true,Bool.and_true,↓reduceIte,rest,static,ScriptSource.State.suits,dirs,root,u.wanted] at named
      exact ⟨finds (S.of more) named,library_small fits named⟩
    | File c =>
      rw [e] at names
      cases names
      rename_i a text file
      simp only [inputPath,file_word file,Bool.false_and,Bool.false_eq_true,↓reduceIte] at named
      cases named
      exact text
    | _ => rw [e] at names; cases names
  have whole : (searched w f).whole = i.whole_archive := by simpa [searched] using congrArg Flags.whole is.settings
  have static : (searched w f).static = i.link_static := by simpa [searched] using congrArg Flags.static is.settings
  obtain ⟨same,g,after,u',at_,entered⟩ := right fits S _ u h
  exact ⟨same,g,after,u',⟨p,_,picked,by rw [← static]; exact at_⟩,by rw [← whole]; exact entered⟩

#print axioms Includes.reaches
#print axioms scripts_possible
#print axioms finds
#print axioms names_file
#print axioms Opened.unique
#print axioms opened_entered
#print axioms right
#print axioms expand_input
end CommandFiles
