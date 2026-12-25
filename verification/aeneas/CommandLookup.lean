import Mathlib.Data.List.SplitBy
import LibraryReference
import LibraryJudge
import LinkObjects

/-! Which files a search for a library takes: the reference's rule on fixed files, and the shipped judgement
of the first bytes of a file with what the lookup around it does. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.ScriptSource
open CoreLink (Files Snapshot Disk)
open LinkObjects (ResultOf)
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

/-! ## The shipped judgement -/

/-- What Bald's lookup finds at the path `p`. It opens the file and reads its first 20 bytes. `Of` gives the states of its reader. -/
inductive Finds {L : Type} (files : Files) (Of : String → ByteArray → L → Prop) (p : String) : bald_library_target.Found L → Prop
  | nothing : files.read p = none → Finds files Of p .Nothing
  | unread {b} : files.read p = some b → b.size < 20 → Finds files Of p .Unread
  | file {b first f} : files.read p = some b → 20 ≤ b.size → LibraryFormats.raw first.val = (b.extract 0 20).data.toList → Of p b f →
      Finds files Of p (.File first f)

/-- How Bald's lookup treats the file at a path: it follows `bald_library_target::takes`. -/
structure Lookup (files : Files) (takes : String → Bool) : Type 1 where
  {L : Type}
  reader : bald_library_target.Library L
  machine : Array Std.U8 4#usize
  machine_is : LibraryFormats.raw machine.val = [2,1,62,0]
  format : Slice Std.U8
  alias_ : Slice Std.U8
  format_is : LibraryFormats.raw format.val = "elf64-x86-64".toUTF8.data.toList
  alias_is : LibraryFormats.raw alias_.val = "elf64-x86-64".toUTF8.data.toList
  /-- The states of the reader for the file at this path with these bytes. -/
  Of : String → ByteArray → L → Prop
  reads : ∀ p b, LibraryMember.Reads reader b (Of p b)
  beside : ∀ p b, LibraryJudge.Beside reader (Of p b) (LibraryJudge.neighbour files.read p)
  /-- Files fit in the address space. -/
  small : ∀ p b, files.read p = some b → b.size ≤ Usize.max
  opens : ∀ p, ∃ found, Finds files Of p found ∧
    ∀ yes g, bald_library_target.takes reader machine format alias_ found = ok (yes,g) → takes p = yes

theorem taken_absent {files : Files} {p : String} (h : files.read p = none) : taken files p = false := by
  have look : @Disk.present ResultOf (fixed files) p = .ok false := by
    change Except.ok (files.read p).isSome = _
    rw [h]; rfl
  unfold taken usable
  rw [look]
  rfl

theorem taken_verdict {files : Files} {p : String} {b : ByteArray} (h : files.read p = some b) :
    taken files p = LibraryJudge.verdict .x86 files.read p b := by
  have look (q : String) : @Disk.present ResultOf (fixed files) q = .ok (files.read q).isSome := rfl
  have open_ {q : String} {c : ByteArray} (h : files.read q = some c) : @Disk.read ResultOf (fixed files) q = .ok c := by
    change (match files.read q with | some b => Except.ok b | none => .error _) = _
    rw [h]
  unfold taken usable suits LibraryJudge.verdict
  rw [look,open_ h,h]
  change (match (match judge .x86 p b with | .now ok => _ | .file member at_ => _ : ResultOf Bool) with | .ok b => b | .error _ => false) = _
  cases judge .x86 p b with
  | now ok => rfl
  | file q at_ =>
    dsimp only
    rw [look]
    cases there : files.read q with
    | none => rfl
    | some c => rw [open_ there]; rfl

/-- The lookup takes the files of the reference. -/
theorem Lookup.takes_taken {files : Files} {takes : String → Bool} (K : Lookup files takes) : takes = taken files := by
  funext p
  obtain ⟨found,finds,tells⟩ := K.opens p
  obtain ⟨t1,t2,t3⟩ := LibraryJudge.takes_table K.reader K.machine K.format K.alias_
  cases finds with
  | nothing h => rw [tells _ _ t1,taken_absent h]
  | @unread b h short =>
    rw [tells _ _ t2,taken_verdict h]
    unfold LibraryJudge.verdict judge
    have : (b.extract 0 20).data.toList.length < 20 := by simp [ByteArray.size_data] ; omega
    simp only [this,ite_true]
  | @file b first f h long start here =>
    have names (w : List UInt8) : LibraryFormats.named K.format K.alias_ w = fits .x86 w := by
      unfold LibraryFormats.named
      rw [K.format_is,K.alias_is,Bool.or_self,LibraryJudge.names_x86]
    obtain ⟨g,run,_⟩ := LibraryJudge.judged .x86 files.read p K.machine (K.machine_is.trans LibraryJudge.bytes_x86.symm)
      K.format K.alias_ names first start (K.reads p b) (K.beside p b) (K.small p b h) K.small f here
    rw [tells _ _ (t3 _ _ _ _ run),taken_verdict h]

#print axioms Lookup.takes_taken
end CommandFiles
