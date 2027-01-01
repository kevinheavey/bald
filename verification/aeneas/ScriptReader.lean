import ScriptWalk

/-! Bald's reader of library scripts, `bald_library_script::parts::Reader`. It keeps the files that a script names, with the number of the
GROUP that lists each, and does what `ScriptWalk.Keeps` asks (`keeps`). Only two steps are left to its caller (`Serves`): to look in one more
directory, and to open the file of an INCLUDE. -/
open Aeneas Aeneas.Std Result
open bald_library_script
open LinkReference.ScriptSource hiding Item gather
open LinkReference ScriptLists ScriptWords ScriptGather ScriptWalk
open LinkReference.LibraryScript (Name)
open CoreLink (Files Snapshot Disk)
namespace ScriptReader

/-- The files so far with the numbers of their groups, and how many groups there were. -/
abbrev Made := List (Option Name × Nat) × Nat

/-- What a part changes. The other commands of a library script say nothing about its files. -/
def join : Shown → Made → Made
  | .group,(ms,j) => (ms,j+1)
  | .file n grouped,(ms,j) => (ms ++ [(n,if grouped then j else 0)],j)
  | _,m => m

/-- The files are those that `marks` numbers. -/
theorem all_marks (xs : List Shown) (ms : List (Option Name × Nat)) (j : Nat) : (all join xs (ms,j)).1 = ms ++ marks j xs := by
  induction xs generalizing ms j with
  | nil => simp [all,marks]
  | cons x xs ih => cases x <;> simp [all,join,marks] <;> exact (ih _ _).trans (by simp)

/-- What the caller's two steps do. `dirs` gives the directories that scripts added behind `start`. It can take `room` more directories and
files, and starts with room for `most`. -/
structure Serves {F : Type} (files : Files) (base : String) (closed : Bool) (start : List String) (inst : parts.Files F)
    (dirs : F → List String) (room : F → Nat) (most : Nat) : Prop where
  fresh : ∀ more : List String, more.length ≤ most → ∃ f, dirs f = more ∧ most ≤ room f
  adds : ∀ f (s : Str) p, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok p → 0 < room f →
    ∃ f', inst.add f s = ok f' ∧ dirs f' = dirs f ++ (if closed then [] else [rooted base p]) ∧ room f ≤ room f' + 1
  /-- It opens the first file with this name in the working directory and the directories so far. -/
  opens : ∀ f (s : Str) n q b, alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok n → 0 < room f →
    (locate (fun _ => pure true) (start ++ dirs f) n false : Snapshot _).run files = .ok q → files.read q = some b → b.size ≤ Usize.max →
    ∃ f' v, inst.open f s = ok (some v,f') ∧ raw v.val = b.data.toList ∧ dirs f' = dirs f ∧ room f ≤ room f' + 1

/-- What the reader made of the parts. -/
def made (p : parts.Parts) : Made := (p.files.val.map fun f => (some ⟨f.name,f.quoted,f.as_needed⟩,f.group.val),p.groups.val)

/-- How many more parts its lists and numbers can take. -/
def space (p : parts.Parts) (included : Std.Usize) : Nat :=
  min (U32.max - p.groups.val) (min (U32.max - p.files.val.length) (min (U32.max - p.dirs.val.length)
    (min (U32.max - p.formats.val.length) (U32.max - included.val))))

variable {files : Files} {base : String} {closed : Bool} {start : List String} {F : Type} {inst : parts.Files F} {dirs : F → List String}
  {room : F → Nat} {most : Nat}

/-- The text of a word. -/
theorem spell_run {text : Slice Std.U8} {w : Word} {n : String} (h : textOf text w = some n) : parts.spell text w = ok (some n) := by
  unfold textOf at h
  split at h
  case isFalse => cases h
  rename_i inside
  obtain ⟨s,cut,is⟩ : ∃ s : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text
      { start := w.start, «end» := w.end } = ok s ∧ raw s.val = bytes text w := by
    obtain ⟨s,run,is⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := w.start, «end» := w.end } text
      (by simpa using inside.1) (by simpa using inside.2))
    refine ⟨s,run,?_⟩
    rw [is.1]
    rfl
  have valid : String.fromUTF8? ⟨(s.val.map fun b => b.val.toUInt8).toArray⟩ = some n := by
    rw [show (s.val.map fun b => b.val.toUInt8) = raw s.val from rfl,is]; exact h
  have good : (Str.utf8 s).validateUTF8 = true := by
    unfold String.fromUTF8? at valid
    split at valid
    · rename_i good; exact ByteArray.validateUTF8_eq_true_iff.mpr good
    · cases valid
  unfold parts.spell
  simp only [cut,bind_ok,core.str.converts.from_utf8,good,ite_true,core.convert.IntoFrom.into,
    alloc.string.String.Insts.CoreConvertFromShared0Str.from,valid]

/-- Every text of a name is one that Rust can borrow. -/
theorem borrow_run {text : Slice Std.U8} {w : Word} {n : String} (h : textOf text w = some n) :
    ∃ s : Str, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref n = ok s ∧ alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok n := by
  unfold textOf at h
  split at h
  case isFalse => cases h
  have long : n.toByteArray.data.toList.length ≤ Usize.max := by
    rw [← spell_bytes h]
    unfold bytes
    rw [raw_length]
    have := text.property
    simp only [List.length_take,List.length_drop]
    scalar_tac
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref alloc.string.String.Insts.CoreBorrowBorrowStr.borrow
  rw [dite_eq_left (by simpa using long)]
  refine ⟨_,rfl,?_⟩
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  have back : (⟨((Slice.from (n.toByteArray.data.toList.map fun b => (⟨b.toBitVec⟩ : Std.U8)) (by simpa using long)).val.map fun b =>
      b.val.toUInt8).toArray⟩ : ByteArray) = n.toByteArray := by
    apply ByteArray.ext
    rw [Slice.from_val,List.map_map]
    exact (congrArg List.toArray ((List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _))).trans Array.toArray_toList
  rw [back]
  unfold String.fromUTF8?
  rw [dite_eq_left n.isValidUTF8]
  rfl

private theorem push {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < U32.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

set_option maxHeartbeats 1000000 in
/-- What `Parts::take` does with one part. -/
theorem part_taken (p : parts.Parts) (include_ : Option Std.Usize) (text : Slice Std.U8) (item : Item) (included : Std.Usize)
    (good : spelled (view text item)) (enough : 0 < space p included) :
    ∃ p', parts.Parts.take p include_ text item = ok (.Ok (),p') ∧ made p' = join (view text item) (made p) ∧
      space p included ≤ space p' included + 1 := by
  unfold space at *
  unfold parts.Parts.take
  cases item with
  | Group =>
    obtain ⟨v,add,is⟩ : ∃ v, U32.checked_add p.groups 1#u32 = some v ∧ v.val = p.groups.val + 1 := by
      have := U32.checked_add_bv_spec p.groups 1#u32
      cases e : U32.checked_add p.groups 1#u32 with
      | none => rw [e] at this; simp at this; scalar_tac
      | some v => rw [e] at this; exact ⟨v,rfl,by simpa using this.2.1⟩
    refine ⟨{p with groups := v},by simp only [lift,add,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch],?_,by simp only [is]; omega⟩
    simp only [made,is]; rfl
  | File e =>
    simp only [view,spelled] at good
    obtain ⟨n,name_⟩ : ∃ n, textOf text e.name = some n := Option.isSome_iff_exists.mp (by simpa using good)
    obtain ⟨v,pushed,is⟩ := push p.files (⟨n,e.quoted,e.as_needed,if e.grouped then p.groups else 0#u32,alloc.vec.Vec.len p.dirs,include_⟩ : parts.File)
      (by omega)
    refine ⟨{p with files := v},?_,?_,by simp only [is,List.length_append,List.length_singleton]; omega⟩
    · cases g : e.grouped <;> simp only [g,Bool.false_eq_true,ite_true,ite_false] at pushed ⊢ <;>
        simp only [spell_run name_,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,pushed]
    · simp only [made,is,view,name_]
      cases e.grouped <;> simp [join]
  | Format o =>
    cases o with
    | none =>
      obtain ⟨v,pushed,is⟩ := push p.formats (⟨alloc.vec.Vec.len p.files,none⟩ : parts.Format) (by omega)
      exact ⟨{p with formats := v},by simp only [pushed,bind_ok],rfl,by simp only [is,List.length_append,List.length_singleton]; omega⟩
    | some bl =>
      obtain ⟨b,l⟩ := bl
      simp only [view,Option.map_some,spelled] at good
      obtain ⟨x,big⟩ : ∃ n, textOf text b = some n := Option.isSome_iff_exists.mp good.1
      obtain ⟨y,little⟩ : ∃ n, textOf text l = some n := Option.isSome_iff_exists.mp good.2
      obtain ⟨v,pushed,is⟩ := push p.formats (⟨alloc.vec.Vec.len p.files,some (x,y)⟩ : parts.Format) (by omega)
      have grown : v.val.length = p.formats.val.length + 1 := by rw [is]; simp
      refine ⟨{p with formats := v},?_,?_,?_⟩
      · simp only [uncurry,spell_run big,spell_run little,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,pushed,bind_ok]
      · simp only [view,made,join]
      · simp only [grown]
        clear * - enough
        omega
  | Arch => exact ⟨_,rfl,rfl,by simp only; omega⟩
  | Target => exact ⟨_,rfl,rfl,by simp only; omega⟩
  | Dir w =>
    simp only [view,spelled] at good
    obtain ⟨n,name_⟩ : ∃ n, textOf text w = some n := Option.isSome_iff_exists.mp good
    obtain ⟨v,pushed,is⟩ := push p.dirs n (by omega)
    exact ⟨{p with dirs := v},by simp only [spell_run name_,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,pushed,bind_ok],by simp only [view,name_]; rfl,
      by simp only [is,List.length_append,List.length_singleton]; omega⟩
  | Include w => exact ⟨_,rfl,rfl,by omega⟩

/-- What the reader shows of its state. -/
def state (dirs : F → List String) (r : parts.Reader F) : List String × Made := (dirs r.files,made r.parts)

/-- **Bald's reader does what `ScriptWalk` asks of it.** -/
theorem keeps (serves : Serves files base closed start inst dirs room most) (limit : most ≤ U32.max) :
    Keeps files base closed start (parts.Reader.Insts.Bald_library_scriptGatherUsize inst) (state dirs) ([],0) join
      (fun r => min (room r.files) (space r.parts r.included)) most where
  fresh more short := by
    obtain ⟨f,is,enough⟩ := serves.fresh more short
    refine ⟨⟨⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,false,0#u32⟩,f,0#usize⟩,by simp [state,made,is],?_⟩
    have none_ (T : Type) : (alloc.vec.Vec.new T).val = [] := by simp
    simp only [space,none_,List.length_nil,UScalar.ofNatCore_val_eq]
    omega
  takes r src text item good no enough := by
    obtain ⟨p,taken,is,left⟩ := part_taken r.parts src text item r.included good (by omega)
    have same : core.option.Option.copied core.marker.CopyUsize src = ok src := by cases src <;> rfl
    cases item with
    | Dir w =>
      simp only [view,spelled] at good
      obtain ⟨n,name_⟩ : ∃ n, textOf text w = some n := Option.isSome_iff_exists.mp good
      obtain ⟨s,borrow,back⟩ := borrow_run name_
      obtain ⟨f,add,now,left'⟩ := serves.adds r.files s n back (by omega)
      refine ⟨{r with parts := p, files := f},?_,?_,by simp only; omega⟩
      · change parts.Reader.Insts.Bald_library_scriptGatherUsize.take inst r src text (.Dir w) = _
        unfold parts.Reader.Insts.Bald_library_scriptGatherUsize.take
        simp only [spell_run name_,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,borrow,add,same,taken,uncurry]
      · simp only [state,now,is,view,name_,ScriptWalk.after]; rfl
    | Include w => exact absurd rfl (no w)
    | _ =>
      refine ⟨{r with parts := p},?_,?_,by simp only; omega⟩
      · dsimp only [parts.Reader.Insts.Bald_library_scriptGatherUsize,parts.Reader.Insts.Bald_library_scriptGatherUsize.take]
        simp only [same,bind_ok,taken,uncurry]
      · simp only [state,is]; rfl
  includes r text w n q b name_ enough found read size := by
    obtain ⟨s,borrow,back⟩ := borrow_run name_
    obtain ⟨f,v,opened,bytes_,same,left⟩ := serves.opens r.files s n q b back (by omega) found read size
    have fits : r.included.val < U32.max := by simp only [space] at enough; omega
    obtain ⟨m,add,is⟩ : ∃ v, Usize.checked_add r.included 1#usize = some v ∧ v.val = r.included.val + 1 := by
      have := Usize.checked_add_bv_spec r.included 1#usize
      cases e : Usize.checked_add r.included 1#usize with
      | none => rw [e] at this; simp at this; scalar_tac
      | some v => rw [e] at this; exact ⟨v,rfl,by simpa using this.2.1⟩
    refine ⟨{r with files := f, included := m},v,r.included,?_,bytes_,by simp only [state,same],by simp only [space,is] at enough ⊢; omega⟩
    change parts.Reader.Insts.Bald_library_scriptGatherUsize.include inst r text w = _
    unfold parts.Reader.Insts.Bald_library_scriptGatherUsize.include
    simp only [spell_run name_,bind_ok,core.option.Try.branch,borrow,opened,lift,add,uncurry]

/-- The state from which `parse` starts: that of the caller's files, with no parts. -/
theorem begins (f : F) : ∃ r, parts.Reader.new inst f = ok r ∧ state dirs r = (dirs f,([],0)) ∧
    min (room f) U32.max ≤ min (room r.files) (space r.parts r.included) := by
  refine ⟨⟨⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false,false,0#u32⟩,f,0#usize⟩,?_,by simp [state,made],?_⟩
  · simp [parts.Reader.new,parts.Parts.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default,core.default.DefaultU32.default]
    rfl
  have none_ (T : Type) : (alloc.vec.Vec.new T).val = [] := by simp
  simp only [space,none_,List.length_nil,UScalar.ofNatCore_val_eq]
  omega

#print axioms all_marks
#print axioms keeps
#print axioms begins
end ScriptReader
