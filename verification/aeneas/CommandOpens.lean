import Mathlib.Data.List.SplitBy
import CommandOptions
import LibraryReference
import BaldStageCommand

/-! From Bald's flat list of inputs to the files that a link reads. The
theorems compare the shipped choice of a library, and the groups that the
numbers of the inputs make, with the files that the reference opens. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Command LinkReference.ScriptSource CommandWords CommandInputs
open CoreLink (Files Snapshot Disk)
open bald_args
open LinkObjects (ResultOf)
open BaldStage (Given Opens)
namespace CommandOpens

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

macro "same_run" : tactic => `(tactic| repeat first
  | exact rfl
  | dsimp only
  | (refine ite_run ?_ ?_)
  | (refine bind_run (run_forIn (fun _ _ => ?_) _ _) fun x => ?_)
  | (refine bind_run ?_ fun x => ?_)
  | (refine run_forIn (fun _ _ => ?_) _ _)
  | (rename_i x; rcases x with ⟨_ | _,_⟩))

theorem locate_run (files : Files) (dirs : List String) (n : String) :
    (locate dirs n true : Snapshot String).run (whole files) = @locate ResultOf (fixed files) dirs n true := by
  unfold locate
  same_run

theorem library_run (files : Files) (dirs : List String) (n : String) (static : Bool) :
    (library dirs n static : Snapshot String).run (whole files) = @library ResultOf (fixed files) dirs n static := by
  unfold library
  split
  · exact locate_run files dirs _
  · same_run

/-! ## One input -/

/-- What Bald gives `bald_input_selection::find`: its search directories, and a lookup
that finds a file exactly if it is there. -/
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
  honest : LibraryReference.Honest lookup dir (fun p => (files.read p).isSome) found

variable {files : Files} {dirs : List String}

/-- Bald's search for `-ln` returns this path. -/
def Search.Finds (S : Search files dirs) (n : String) (static : Bool) (path : String) : Prop :=
  ∀ (lib : Str) (f : S.F), LibraryReference.Bytes lib n → lib.utf8.IsValidUTF8 → 6 + lib.val.length ≤ Usize.max →
    bald_input_selection.find S.copy S.into S.lookup S.places lib static f = ok (some (S.found path))

/-- `-l:/x` is the file `/x` for the reference. GNU ld and Bald look for it below each directory. -/
def Relative (n : String) : Prop := ∀ r, n.dropPrefix? ":" = some r → (System.FilePath.mk r.copy).isAbsolute = false

theorem finds (S : Search files dirs) {n : String} {static : Bool} {p : String} (relative : Relative n)
    (h : (library dirs n static : Snapshot String).run files = .ok p) :
    S.Finds n static p := by
  replace h := (library dirs n static : Snapshot String).steady (within files) h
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
      S.start S.reads lib n text static f valid room S.dir (fun p => (files.read p).isSome) S.found S.honest (fun _ => rfl) named
  rw [S.same,h] at ref
  rw [run]
  unfold LibraryReference.firstOf at ref
  split at ref
  · rename_i q e
    cases ref
    rw [e]
    rfl
  · cases ref

/-- The file that an input stands for. -/
structure Got where
  path : String
  bytes : ByteArray

/-- Bald opens this file for an input. -/
structure Opened (S : Search files dirs) (i : bald_args_common.Input) (g : Got) : Prop where
  chosen : match i.kind with
    | .File (.Borrowed a) => Text a g.path
    | .Lib n => S.Finds n i.link_static g.path
    | _ => False
  read : files.read g.path = some g.bytes

/-- Names that both linkers read in the same way, and that fit into memory with `lib` and `.so`. -/
def Usual (i : bald_args_common.Input) : Prop := ∀ n, i.kind = .Lib n → n ≠ "" ∧ Relative n ∧
  ∃ lib : Str, LibraryReference.Bytes lib n ∧ lib.utf8.IsValidUTF8 ∧ 6 + lib.val.length ≤ Usize.max

/-- Bald has no choice. -/
theorem Opened.unique {S : Search files dirs} {i : bald_args_common.Input} {g h : Got} (a : Opened S i g) (b : Opened S i h)
    (usual : Usual i) : g = h := by
  have path : g.path = h.path := by
    have x := a.chosen
    have y := b.chosen
    cases e : i.kind with
    | File c =>
      rw [e] at x y
      cases c with
      | Borrowed w => have e := x.symm.trans y; simpa using e
      | Owned => exact x.elim
    | Lib n =>
      rw [e] at x y
      obtain ⟨_,_,lib,text,valid,room⟩ := usual n e
      have e := (x lib S.first text valid room).symm.trans (y lib S.first text valid room)
      exact S.injective (by simpa using e)
    | _ => rw [e] at x; exact x.elim
  have bytes : g.bytes = h.bytes := Option.some.inj (a.read.symm.trans (path ▸ b.read))
  cases g; cases h; cases path; cases bytes; rfl

theorem all_unique {S : Search files dirs} {is : List bald_args_common.Input} {gs hs : List Got} (a : List.Forall₂ (Opened S) is gs)
    (b : List.Forall₂ (Opened S) is hs) (usual : ∀ i ∈ is, Usual i) : gs = hs := by
  induction a generalizing hs with
  | nil => cases b; rfl
  | cons x _ ih =>
    cases b with
    | cons y more => rw [x.unique y (usual _ (by simp)),ih more fun i m => usual i (by simp [m])]

/-- No file is a linker script. -/
def Binary (S : Search files dirs) (i : bald_args_common.Input) : Prop :=
  ∀ g, Opened S i g → ∀ text, (libraryScript g.path : Snapshot _).run files ≠ .ok (some text)

/-- The file in the reference's list that stands for an input. -/
def Entered (i : bald_args_common.Input) (g : Got) (a : Argument) : Prop :=
  ∃ f, a = .file g.path f ∧ f.whole = i.whole_archive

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

theorem expand_file (S : Search files dirs) {i : bald_args_common.Input} {k : Nat} {w : String} {f : Flags} {l : Bool}
    (is : Is k i (w,f,l)) (usual : Usual i) (binary : Binary S i) {s s' : ScriptSource.State} (d : s.dirs = dirs) {xs : List Argument}
    (h : (s.expand false (.file w f) : Snapshot _).run files = .ok (s',xs)) :
    s' = s ∧ ∃ g a, Opened S i g ∧ Entered i g a ∧ xs = [a] := by
  unfold ScriptSource.State.expand at h
  obtain ⟨p,named,h⟩ := run_bind h
  have one : ∀ (opened : ∀ b, files.read p = some b → Opened S i ⟨p,b⟩),
      s' = s ∧ ∃ g a, Opened S i g ∧ Entered i g a ∧ xs = [a] := by
    intro opened
    unfold scriptDepth resolve at h
    obtain ⟨t,script,h⟩ := run_bind h
    obtain ⟨b,r⟩ := script_reads script
    cases t with
    | some t => exact (binary _ (opened b r) t script).elim
    | none =>
      cases h
      refine ⟨rfl,_,_,opened b r,⟨_,rfl,?_⟩,rfl⟩
      have e := congrArg Flags.whole is.settings
      simpa [searched] using e
  have names := is.names
  cases e : i.kind with
  | Lib n =>
    rw [e] at names
    obtain rfl := library_names names
    obtain ⟨some_,relative,_⟩ := usual n e
    obtain ⟨long,rest⟩ := library_word n some_
    have static : f.static = i.link_static := congrArg Flags.static is.settings
    simp only [inputPath,long,↓reduceIte,rest,static,d] at named
    have picked := finds S relative named
    exact one fun b r => ⟨by rw [e]; exact picked,r⟩
  | File c =>
    rw [e] at names
    cases names
    rename_i a text file
    simp only [inputPath,file_word file,Bool.false_eq_true,↓reduceIte] at named
    cases named
    exact one fun b r => ⟨by rw [e]; exact text,r⟩
  | _ => rw [e] at names; cases names

/-! ## Lists of inputs -/

theorem expand_files (S : Search files dirs) {k : Nat} {l : Bool} {is : List bald_args_common.Input}
    {ps : List (String × Flags)} (each : List.Forall₂ (Is k) is (ps.map fun x => (x.1,x.2,l)))
    (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i) {s s' : ScriptSource.State} (d : s.dirs = dirs)
    {xs : List Argument}
    (h : (s.expandAll false (ps.map fun x => .file x.1 x.2) : Snapshot _).run files = .ok (s',xs)) :
    s' = s ∧ ∃ gs, List.Forall₂ (Opened S) is gs ∧ List.Forall₂ (fun x a => Entered x.1 x.2 a) (is.zip gs) xs := by
  induction ps generalizing is s s' xs with
  | nil =>
    cases each
    simp only [List.map_nil,ScriptSource.State.expandAll] at h
    cases h
    exact ⟨rfl,[],.nil,.nil⟩
  | cons p ps ih =>
    cases each with
    | cons one more =>
    simp only [List.map_cons,ScriptSource.State.expandAll] at h
    obtain ⟨⟨m,ys⟩,first,h⟩ := run_bind h
    obtain ⟨⟨t,zs⟩,rest,h⟩ := run_bind h
    cases h
    obtain ⟨rfl,g,a,o,e,rfl⟩ := expand_file S one (usual _ (by simp)) (binary _ (by simp)) d first
    obtain ⟨rfl,gs,os,es⟩ := ih more (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) d rest
    exact ⟨rfl,g::gs,.cons o os,.cons e es⟩

/-- A nested group is still nested in the reference's list. -/
theorem expand_nested {s s' : ScriptSource.State} {xs zs : List Argument} {ys : List Argument} (m : .group ys ∈ xs)
    (h : (s.expandAll false xs : Snapshot _).run files = .ok (s',zs)) : ∃ us, .group us ∈ zs := by
  induction xs generalizing s s' zs with
  | nil => cases m
  | cons x xs ih =>
    simp only [ScriptSource.State.expandAll] at h
    obtain ⟨⟨t,vs⟩,first,h⟩ := run_bind h
    obtain ⟨⟨t',bs⟩,rest,h⟩ := run_bind h
    cases h
    rcases List.mem_cons.mp m with rfl | m
    · simp only [ScriptSource.State.expand] at first
      obtain ⟨⟨_,us⟩,_,first⟩ := run_bind first
      cases first
      exact ⟨us,by simp⟩
    · obtain ⟨us,m⟩ := ih m rest
      exact ⟨us,by simp [m]⟩

/-! ## The groups -/

/-- An input and its file. -/
abbrev Row := bald_args_common.Input × Got

def number (x : Row) : Nat := x.1.group.val

/-- Two neighbours are in the same bracket. -/
def joined (a b : Row) : Bool := number a == number b && number a != 0

def leaf (x : Row) : Sequence.Tree Given := .leaf ⟨x.2.path,x.1.whole_archive,x.2.bytes⟩

/-- What one bracket stands for. The objects of a `--start-lib` list act as an archive. -/
def bracket : List Row → ResultOf (Sequence.Tree Given)
  | [] => .error "empty"
  | x::xs =>
    if number x = 0 then .ok (leaf x)
    else if x.1.lazy then do return .leaf ⟨"",false,← LinkEdit.Archives.collect ((x::xs).map fun y => (y.2.path,y.2.bytes))⟩
    else .ok (.group ((x::xs).map leaf))

/-- The inputs of the link, from Bald's flat list and the files that it opened. -/
def tree (xs : List Row) : ResultOf (List (Sequence.Tree Given)) := (xs.splitBy joined).mapM bracket

theorem mapM_append {α β : Type} {f : α → ResultOf β} {xs ys : List α} {zs : List β} (h : (xs ++ ys).mapM f = .ok zs) :
    ∃ us vs, xs.mapM f = .ok us ∧ ys.mapM f = .ok vs ∧ zs = us ++ vs := by
  rw [List.mapM_append] at h
  obtain ⟨us,first,h⟩ := CoreLink.bind_ok.mp h
  obtain ⟨vs,rest,h⟩ := CoreLink.bind_ok.mp h
  cases h
  exact ⟨us,vs,first,rest,rfl⟩

theorem tree_append {xs ys : List Row} (apart : ∀ x ∈ xs, ∀ y ∈ ys, joined x y = false)
    {ts : List (Sequence.Tree Given)} (h : tree (xs ++ ys) = .ok ts) :
    ∃ us vs, tree xs = .ok us ∧ tree ys = .ok vs ∧ ts = us ++ vs := by
  unfold tree at h
  rw [List.splitBy_append (fun x hx y hy => ?_)] at h
  · exact mapM_append h
  · exact apart _ (List.mem_of_getLast? hx) _ (List.mem_of_mem_head? hy)

theorem same_leaves {xs : List Row} {ys : List Argument} (h : List.Forall₂ (fun x a => Entered x.1 x.2 a) xs ys)
    (read : ∀ x ∈ xs, files.read x.2.path = some x.2.bytes) :
    List.Forall₂ (Opens files) ys (xs.map leaf) ∧
      (filesOf ys).map Prod.fst = (xs.map fun x => (x.2.path,x.2.bytes)).map Prod.fst := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @cons x a xs ys e _ ih =>
    obtain ⟨more,names⟩ := ih fun x m => read x (by simp [m])
    obtain ⟨f,rfl,w⟩ := e
    refine ⟨.cons ?_ more,?_⟩
    · unfold leaf
      rw [← w]
      exact .file (read x (by simp))
    · simp [filesOf,Argument.files,names]

theorem zip_read (S : Search files dirs) {is : List bald_args_common.Input} {gs : List Got} (h : List.Forall₂ (Opened S) is gs) :
    ∀ x ∈ is.zip gs, files.read x.2.path = some x.2.bytes := by
  induction h with
  | nil => simp
  | cons o _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact o.read
    · exact ih x m

theorem numbered {k : Nat} {is : List bald_args_common.Input} {es : List Entry} (h : List.Forall₂ (Is k) is es) :
    ∀ i ∈ is, i.group.val = k := by
  induction h with
  | nil => simp
  | cons one _ ih => exact List.forall_mem_cons.mpr ⟨one.group,ih⟩

/-- One bracket of the reference's list and its part of Bald's. -/
theorem same_bracket (S : Search files dirs) {k : Nat} (pos : 0 < k) {a : Argument} (solid : Solid a) (list : ∀ p f, a ≠ .file p f)
    {is : List bald_args_common.Input} (each : List.Forall₂ (Is k) is (entries false a))
    (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i) {s s' : ScriptSource.State} (d : s.dirs = dirs) {xs : List Argument}
    (h : (s.expand false a : Snapshot _).run files = .ok (s',xs)) (flat : ∀ ys, .group ys ∈ xs → ∀ zs, .group zs ∉ ys) :
    s' = s ∧ ∃ gs, List.Forall₂ (Opened S) is gs ∧ is ≠ [] ∧
      ∀ ts, tree (is.zip gs) = .ok ts → List.Forall₂ (Opens files) xs ts := by
  have block (l : Bool) (ps : List (String × Flags)) (some_ : ps ≠ []) {gs : List Got}
      (each : List.Forall₂ (Is k) is (ps.map fun x => (x.1,x.2,l))) (os : List.Forall₂ (Opened S) is gs) :
      ∃ x rows, is.zip gs = x::rows ∧ number x ≠ 0 ∧ x.1.lazy = l ∧ tree (x::rows) = (do return [← bracket (x::rows)]) := by
    have all : ∀ x ∈ is.zip gs, number x = k := by
      intro x m
      exact numbered each _ (List.of_mem_zip m).1
    cases ps with
    | nil => exact (some_ rfl).elim
    | cons p ps =>
    cases each with
    | @cons i _ is _ one more =>
    cases os with
    | @cons _ g _ gs o os =>
    refine ⟨(i,g),is.zip gs,rfl,by rw [all _ (by simp)]; omega,one.lib,?_⟩
    unfold tree
    rw [List.splitBy_of_isChain (by simp)]
    · simp only [List.mapM_cons,List.mapM_nil]
      cases bracket ((i,g)::is.zip gs) <;> rfl
    · refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ma b mb => ?_)
      simp only [joined,all a ma,all b mb]
      simp
      omega
  cases solid with
  | file p f => exact (list p f rfl).elim
  | @lib ps some_ =>
    have shape : entries false (.lib (ps.map fun x => .file x.1 x.2)) = ps.map fun x => (x.1,x.2,true) := by
      simp only [entries]
      clear * -
      induction ps <;> simp_all [entriesOf,entries]
    rw [shape] at each
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,ys⟩,inner,h⟩ := run_bind h
    cases h
    obtain ⟨rfl,gs,os,es⟩ := expand_files S each usual binary d inner
    obtain ⟨x,rows,z,n,l,t⟩ := block true ps some_ each os
    refine ⟨rfl,gs,os,by rintro rfl; simp at z,fun ts ok => ?_⟩
    obtain ⟨_,names⟩ := same_leaves es (zip_read S os)
    have read := zip_read S os
    rw [z] at ok names read
    rw [t] at ok
    simp only [bracket,n,l,↓reduceIte] at ok
    obtain ⟨t1,made,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨a,joint,rest⟩ := CoreLink.bind_ok.mp made
    cases rest
    cases ok
    refine .cons (.lib names (fun m mem => ?_) joint) .nil
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mem
    exact read y my
  | @group ys some_ solid apart =>
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,zs⟩,inner,h⟩ := run_bind h
    cases h
    have files_ : ∀ y ∈ ys, ∃ p f, y = .file p f := by
      intro y my
      cases y with
      | file p f => exact ⟨p,f,rfl⟩
      | lib => exact (apart _ my).elim
      | group =>
        obtain ⟨us,mu⟩ := expand_nested my inner
        exact (flat zs (by simp) us mu).elim
    obtain ⟨ps,rfl⟩ : ∃ ps : List (String × Flags), ys = ps.map fun x => .file x.1 x.2 := by
      clear * - files_
      induction ys with
      | nil => exact ⟨[],rfl⟩
      | cons y ys ih =>
        obtain ⟨p,f,rfl⟩ := files_ y (by simp)
        obtain ⟨ps,rfl⟩ := ih fun y m => files_ y (by simp [m])
        exact ⟨(p,f)::ps,rfl⟩
    have shape : entries false (.group (ps.map fun x => .file x.1 x.2)) = ps.map fun x => (x.1,x.2,false) := by
      simp only [entries]
      clear * -
      induction ps <;> simp_all [entriesOf,entries]
    rw [shape] at each
    obtain ⟨rfl,gs,os,es⟩ := expand_files S each usual binary d inner
    obtain ⟨x,rows,z,n,l,t⟩ := block false ps (by simpa using some_) each os
    refine ⟨rfl,gs,os,by rintro rfl; simp at z,fun ts ok => ?_⟩
    obtain ⟨leaves,_⟩ := same_leaves es (zip_read S os)
    rw [z] at ok leaves
    rw [t] at ok
    simp only [bracket,n,l,↓reduceIte,Bool.false_eq_true] at ok
    cases ok
    exact .cons (.group leaves) .nil

/-! ## The whole command -/

/-- The reference reads these items one after the other. -/
def Loads (files : Files) : ScriptSource.State → List Item → ScriptSource.State → Prop
  | s,[],t => t = s
  | s,item::js,t => ∃ a m, item = .input a ∧ (s.add a false : Snapshot _).run files = .ok m ∧ Loads files m js t

theorem Loads.split {js ks : List Item} {s t : ScriptSource.State} (h : Loads files s (js ++ ks) t) :
    ∃ m, Loads files s js m ∧ Loads files m ks t := by
  induction js generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons j js ih =>
    obtain ⟨a,m,e,one,more⟩ := h
    obtain ⟨n,x,y⟩ := ih more
    exact ⟨n,⟨a,m,e,one,x⟩,y⟩

theorem read_loads {js : List Item} (inputs : ∀ j ∈ js, ∃ a, j = .input a) {root : String} {t : ScriptSource.State}
    {script : Option String} (h : (ScriptSource.read dirs root js : Snapshot _).run files = .ok (t,script)) :
    Loads files {dirs,sysroot := root} js t := by
  unfold ScriptSource.read at h
  obtain ⟨⟨s,src⟩,loop,last⟩ := run_bind h
  cases last
  clear h
  generalize ({dirs,sysroot := root} : ScriptSource.State) = start at loop ⊢
  generalize (#[] : _root_.Array String) = acc at loop
  induction js generalizing start acc with
  | nil => cases loop; rfl
  | cons j js ih =>
    obtain ⟨a,rfl⟩ := inputs j (by simp)
    rw [List.forIn_cons] at loop
    obtain ⟨x,one,more⟩ := run_bind loop
    obtain ⟨m,first,made⟩ := run_bind one
    cases made
    exact ⟨a,m,rfl,first,ih (fun j m => inputs j (by simp [m])) _ _ more⟩

theorem add_run {s t : ScriptSource.State} {a : Argument} (h : (s.add a false : Snapshot _).run files = .ok t) :
    ∃ m xs, (s.expand false a : Snapshot _).run files = .ok (m,xs) ∧ t = {m with inputs := m.inputs ++ xs.toArray} := by
  unfold ScriptSource.State.add at h
  obtain ⟨⟨m,xs⟩,one,h⟩ := run_bind h
  cases h
  exact ⟨m,xs,one,rfl⟩

theorem closed_inputs {js : List Item} {is : List bald_args_common.Input} {n : Nat} (h : Closed js is n) :
    (∀ j ∈ js, ∃ a, j = .input a) ∧ ∀ i ∈ is, i.group.val ≤ n := by
  induction h with
  | nil => simp
  | file _ i ih =>
    refine ⟨fun j m => ?_,fun x m => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact ih.1 j m
      · exact ⟨_,List.mem_singleton.mp m⟩
    · rcases List.mem_append.mp m with m | m
      · exact ih.2 x m
      · rw [List.mem_singleton.mp m,i.group]
        omega
  | bracket _ lt _ _ each ih =>
    refine ⟨fun j m => ?_,fun x m => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact ih.1 j m
      · exact ⟨_,List.mem_singleton.mp m⟩
    · rcases List.mem_append.mp m with m | m
      · exact (ih.2 x m).trans lt.le
      · exact (numbered each x m).le

theorem forall_split {α β : Type} {r : α → β → Prop} {xs : List α} {ys zs : List β} (h : List.Forall₂ r xs (ys ++ zs)) :
    ∃ us vs, List.Forall₂ r us ys ∧ List.Forall₂ r vs zs ∧ xs = us ++ vs := by
  induction ys generalizing xs with
  | nil => exact ⟨[],xs,.nil,h,rfl⟩
  | cons y ys ih =>
    cases h with
    | @cons x _ _ _ one more =>
      obtain ⟨us,vs,a,b,rfl⟩ := ih more
      exact ⟨x::us,vs,.cons one a,b,rfl⟩

mutual
/-- Without scripts nothing changes the search directories. -/
theorem expand_same (S : Search files dirs) {k : Nat} {l : Bool} (a : Argument) {is : List bald_args_common.Input}
    (each : List.Forall₂ (Is k) is (entries l a)) (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i)
    {s t : ScriptSource.State} (d : s.dirs = dirs) {xs : List Argument}
    (h : (s.expand false a : Snapshot _).run files = .ok (t,xs)) : t = s := by
  cases a with
  | file p f =>
    simp only [entries] at each
    cases each with
    | cons one _ => exact (expand_file S one (usual _ (by simp)) (binary _ (by simp)) d h).1
  | group ys =>
    simp only [entries] at each
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,zs⟩,inner,h⟩ := run_bind h
    cases h
    exact expandAll_same S ys each usual binary d inner
  | lib ys =>
    simp only [entries] at each
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,zs⟩,inner,h⟩ := run_bind h
    cases h
    exact expandAll_same S ys each usual binary d inner
theorem expandAll_same (S : Search files dirs) {k : Nat} {l : Bool} (ys : List Argument) {is : List bald_args_common.Input}
    (each : List.Forall₂ (Is k) is (entriesOf l ys)) (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i)
    {s t : ScriptSource.State} (d : s.dirs = dirs) {xs : List Argument}
    (h : (s.expandAll false ys : Snapshot _).run files = .ok (t,xs)) : t = s := by
  cases ys with
  | nil =>
    simp only [ScriptSource.State.expandAll] at h
    cases h
    rfl
  | cons a ys =>
    simp only [entriesOf] at each
    obtain ⟨us,vs,first,more,rfl⟩ := forall_split each
    simp only [ScriptSource.State.expandAll] at h
    obtain ⟨⟨m,xs⟩,one,h⟩ := run_bind h
    obtain ⟨⟨m',zs⟩,rest,h⟩ := run_bind h
    cases h
    cases expand_same S a first (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) d one
    exact expandAll_same S ys more (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) d rest
end

theorem loads_same (S : Search files dirs) {js : List Item} {is : List bald_args_common.Input} {n : Nat} (closed : Closed js is n)
    (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i) {s t : ScriptSource.State} (d : s.dirs = dirs) (h : Loads files s js t) :
    ∃ xs : List Argument, t = {s with inputs := s.inputs ++ xs.toArray} := by
  induction closed generalizing t with
  | nil => cases h; exact ⟨[],by simp⟩
  | file _ one ih =>
    obtain ⟨m,before,a,m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨xs,rfl⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) before
    have same := (expand_file S one (usual _ (by simp)) (binary _ (by simp)) (by exact d) ran).1
    subst same
    exact ⟨xs ++ ys,by simp⟩
  | bracket _ _ _ _ each ih =>
    obtain ⟨m,before,a,m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨xs,rfl⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) before
    have same := expand_same S _ each (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) (by exact d) ran
    subst same
    exact ⟨xs ++ ys,by simp⟩

/-- **Bald's tree is the reference's**, if there are no nested groups. -/
theorem loads (S : Search files dirs) {js : List Item} {is : List bald_args_common.Input} {n : Nat} (closed : Closed js is n)
    (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i) {s t : ScriptSource.State} (d : s.dirs = dirs) (h : Loads files s js t)
    (flat : ∀ ys, .group ys ∈ t.inputs.toList → ∀ zs, .group zs ∉ ys) :
    ∃ gs xs, List.Forall₂ (Opened S) is gs ∧ t = {s with inputs := s.inputs ++ xs.toArray} ∧
      ∀ ts, tree (is.zip gs) = .ok ts → List.Forall₂ (Opens files) xs ts := by
  induction closed generalizing t with
  | nil =>
    cases h
    refine ⟨[],[],.nil,by simp,fun ts ok => ?_⟩
    cases ok
    exact .nil
  | @file js is n p f i closed one ih =>
    obtain ⟨m,before,a,m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨zs,shape⟩ := loads_same S closed (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) d before
    have dm : m.dirs = dirs := by rw [shape]; exact d
    obtain ⟨rfl,g,a,o,entered,rfl⟩ := expand_file S one (usual i (by simp)) (binary i (by simp)) dm ran
    obtain ⟨gs,xs,os,rfl,rest⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) before
      (fun ys m => flat ys (by simp at m ⊢; tauto))
    refine ⟨gs ++ [g],xs ++ [a],List.rel_append os (.cons o .nil),by simp,fun ts ok => ?_⟩
    rw [List.zip_append os.length_eq] at ok
    obtain ⟨us,vs,ok1,ok2,rfl⟩ := tree_append (fun x _ y my => by
      have : number y = 0 := by rw [List.mem_singleton.mp my]; exact one.group
      simp only [joined,this]
      by_cases z : number x = 0 <;> simp [z]) ok
    refine List.rel_append (rest _ ok1) ?_
    have : tree [(i,g)] = .ok [leaf (i,g)] := by simp [tree,List.splitBy,List.splitBy.loop,bracket,number,one.group]
    rw [List.zip_cons_cons,List.zip_nil_right,this] at ok2
    cases ok2
    exact (same_leaves (xs := [(i,g)]) (.cons entered .nil) (by simpa using o.read)).1
  | @bracket js is n a new k closed lt list solid each ih =>
    obtain ⟨m,before,a',m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨zs,shape⟩ := loads_same S closed (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) d before
    have dm : m.dirs = dirs := by rw [shape]; exact d
    obtain ⟨rfl,hs,oh,_,made⟩ := same_bracket S (by omega) solid list each (fun i m => usual i (by simp [m]))
      (fun i m => binary i (by simp [m])) dm ran (fun ys m => flat ys (by simp [m]))
    obtain ⟨gs,xs,os,rfl,rest⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => binary i (by simp [m])) before
      (fun ys m => flat ys (by simp at m ⊢; tauto))
    refine ⟨gs ++ hs,xs ++ ys,List.rel_append os oh,by simp,fun ts ok => ?_⟩
    rw [List.zip_append os.length_eq] at ok
    obtain ⟨us,vs,ok1,ok2,rfl⟩ := tree_append (fun x mx y my => by
      have low : number x ≤ n := (closed_inputs closed).2 _ (List.of_mem_zip mx).1
      have high : number y = k := numbered each _ (List.of_mem_zip my).1
      have : number x ≠ number y := by omega
      simp [joined,this]) ok
    exact List.rel_append (rest _ ok1) (made _ ok2)

/-- The files of one command. Bald searches the same directories (`S`), finds a file for every
input, and the groups that it makes from the numbers are the reference's. -/
theorem opens {j : Job} (S : Search files j.searchDirs) {is : List bald_args_common.Input} {n : Nat} (closed : Closed j.inputs is n)
    (usual : ∀ i ∈ is, Usual i) (binary : ∀ i ∈ is, Binary S i) {src : ScriptSource.State} {script : Option String}
    (read : (j.read : Snapshot _).run files = .ok (src,script)) (flat : Equivalence.Flat src.files) :
    ∃ gs, List.Forall₂ (Opened S) is gs ∧ ∀ ts, tree (is.zip gs) = .ok ts → List.Forall₂ (Opens files) src.files ts := by
  unfold Job.read at read
  obtain ⟨⟨t,text⟩,first,rest⟩ := run_bind read
  have same : src.files = t.files := by
    dsimp only at rest
    split at rest
    · split at rest
      · cases rest
        rfl
      · obtain ⟨_,bad,_⟩ := run_bind rest
        cases bad
    · cases rest
      rfl
  rw [same] at flat ⊢
  have steps := read_loads (closed_inputs closed).1 first
  obtain ⟨zs,shape⟩ := loads_same S closed usual binary rfl steps
  have list : t.files = t.inputs.toList := by rw [shape]; simp [ScriptSource.State.files]
  rw [list] at flat ⊢
  obtain ⟨gs,xs,os,shape,made⟩ := loads S closed usual binary rfl steps flat
  refine ⟨gs,os,fun ts ok => ?_⟩
  rw [shape]
  simpa using made ts ok

/-- **Stage 90 for covered lines without scripts.** `options` says what `b'` holds. Bald opens a file for
each input, and the tree of these files is what the claim `Arguments` asks for. -/
theorem opened_arguments {σ : Type} [bald_args.Foreign σ] {args raw words : List String}
    (expanded : (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw)
    (spelled : CommandSpelled.Spelled raw words) {rust : Slice Str} (texts : List.Forall₂ Text rust.val raw) {s : Command.State}
    (accepted : (interpret args : Snapshot Command.State).run files = .ok s) (short : words.length ≤ U32.max)
    {b : CommandOptions.Bald σ} (start : BaldStageCommand.Default b) (S : Search files s.job.searchDirs)
    {src : ScriptSource.State} {script : Option String} (read : (s.job.read : Snapshot _).run files = .ok (src,script))
    (flat : Equivalence.Flat src.files) :
    ∃ b', BaldStageCommand.ReadAll rust b b' ∧ let is := b'.input.inputs.val
      (∀ i ∈ is, Usual i) → (∀ i ∈ is, Binary S i) → (∃ gs, List.Forall₂ (Opened S) is gs) ∧
        ∀ gs ts, List.Forall₂ (Opened S) is gs → tree (is.zip gs) = .ok ts →
          BaldStage.Arguments files args (BaldStageCommand.settings b' args) ts := by
  obtain ⟨b',last,run,same,items,_,_⟩ := BaldStageCommand.options expanded spelled texts accepted short start
  obtain ⟨done,rest,n,e,closed,none_,_⟩ := items
  cases none_
  rw [List.append_nil] at e
  refine ⟨b',run,fun usual binary => ?_⟩
  rw [e] at usual binary ⊢
  obtain ⟨gs,os,made⟩ := opens S closed usual binary read flat
  refine ⟨⟨gs,os⟩,fun hs ts theirs ok => ⟨s,src,script,accepted,read,same,?_⟩⟩
  rw [all_unique theirs os usual] at ok
  exact made ts ok

#print axioms finds
#print axioms Opened.unique
#print axioms same_bracket
#print axioms opens
#print axioms opened_arguments
end CommandOpens
