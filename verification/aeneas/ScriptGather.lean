import ScriptResolve

/-! The commands of a library script and of the scripts that it includes. The reference reads all of them before it
opens the files that they name, and so does Bald: `bald-input-library-script` calls the shipped
`bald_library_script::read` for each of these scripts. -/
open Aeneas Aeneas.Std Result
open bald_library_script
open LinkReference.ScriptSource LinkReference ScriptLists ScriptWords
open LinkReference.LibraryScript (Token Name Command commands)
open CoreLink (Files Snapshot Disk)
open ScriptResolve (bound_run lists)
namespace ScriptGather

/-! ## What Bald's reader finds -/

/-- The file at this path holds this text. -/
def Holds (files : Files) (p : String) (text : Slice Std.U8) : Prop := ∃ b, files.read p = some b ∧ raw text.val = b.data.toList

/-- Whether a part of a script says something about other parts: the next INCLUDE looks in the directory of a SEARCH_DIR. -/
def steers : Shown → Bool
  | .dir _ | .include _ => true
  | _ => false

/-- Bald's reader goes through the parts of a script in order. `more` holds the directories that scripts added behind
`start`. It adds each SEARCH_DIR to them, unless the command has `-nostdlib`. For an INCLUDE it reads the first file with
this name in the working directory and the directories so far, and puts its parts in this place. The rest is `out`. -/
inductive Told (files : Files) (base : String) (closed : Bool) (start : List String) : List String → List Shown → List String → List Shown → Prop
  | nil {more} : Told files base closed start more [] more []
  | dir {more p xs after out} : Told files base closed start (more ++ if closed then [] else [rooted base p]) xs after out →
      Told files base closed start more (.dir (some p) :: xs) after out
  | «include» {more n q text items xs mid after inner out} :
      (locate (fun _ => pure true) (start ++ more) n false : Snapshot _).run files = .ok q → Holds files q text →
      bald_library_script.read text = ok (some items) → Told files base closed start more (items.val.map (view text)) mid inner →
      Told files base closed start mid xs after out → Told files base closed start more (.include (some n) :: xs) after (inner ++ out)
  | other {more x xs after out} : steers x = false → Told files base closed start more xs after out →
      Told files base closed start more (x :: xs) after (x :: out)

variable {files : Files} {base : String} {closed : Bool} {start : List String}

theorem Holds.unique {p : String} {t u : Slice Std.U8} (a : Holds files p t) (b : Holds files p u) : t = u := by
  obtain ⟨x,read,bytes⟩ := a
  obtain ⟨y,read',bytes'⟩ := b
  cases read.symm.trans read'
  exact Slice.eq_iff _ _ |>.mpr (raw_injective (bytes.trans bytes'.symm))

/-- The reader has no choice. -/
theorem Told.unique {more a b : List String} {xs out out' : List Shown} (h : Told files base closed start more xs a out)
    (k : Told files base closed start more xs b out') : a = b ∧ out = out' := by
  induction h generalizing b out' with
  | nil => cases k; exact ⟨rfl,rfl⟩
  | dir _ ih =>
    cases k with
    | dir k => exact ih k
    | other no => cases no
  | «include» found holds run _ _ ih ih' =>
    cases k with
    | other no => cases no
    | «include» found' holds' run' inner rest =>
      cases found.symm.trans found'
      cases holds.unique holds'
      have e := run.symm.trans run'
      simp only [ok.injEq,Option.some.injEq] at e
      subst e
      obtain ⟨rfl,rfl⟩ := ih inner
      obtain ⟨rfl,rfl⟩ := ih' rest
      exact ⟨rfl,rfl⟩
  | other yes _ ih =>
    cases k with
    | dir => cases yes
    | «include» => cases yes
    | other _ k => obtain ⟨rfl,rfl⟩ := ih k; exact ⟨rfl,rfl⟩

theorem Told.append {more mid after : List String} {xs ys out out' : List Shown} (h : Told files base closed start more xs mid out)
    (k : Told files base closed start mid ys after out') : Told files base closed start more (xs ++ ys) after (out ++ out') := by
  induction h with
  | nil => exact k
  | dir _ ih => exact .dir (ih k)
  | «include» found holds run inner _ _ ih => rw [List.append_assoc]; exact .include found holds run inner (ih k)
  | other no _ ih => exact .other no (ih k)

/-! ## The bytes of a script -/

theorem read_run {p : String} {b : ByteArray} (h : (Disk.read p : Snapshot ByteArray).run files = .ok b) :
    files.read p = some b := by
  change (if files.known p then (match files.read p with | some b => Except.ok b | none => .error _) else .error _) = _ at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- The bytes of a text that fits into memory. -/
theorem text_bytes {n : String} (h : n.utf8ByteSize ≤ Usize.max) : ∃ text : Slice Std.U8, raw text.val = n.toByteArray.data.toList := by
  let bs : List Std.U8 := n.toByteArray.data.toList.map fun x => ⟨x.toBitVec⟩
  have len : bs.length = n.utf8ByteSize := by simp only [bs,List.length_map,Array.length_toList]; rfl
  refine ⟨Slice.from bs (by omega),?_⟩
  unfold raw
  rw [show (Slice.from bs (by omega)).val = bs from Slice.from_val _ _,List.map_map]
  exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)

/-- Bald's reader finds the commands of a text that the reference takes. -/
theorem source_run {src : String} (small : src.utf8ByteSize ≤ Usize.max) {ts : List Token} {cs : List Command}
    (words_ : libraryWords src = some ts) (commands_ : commands ts.length ts = some cs) (all : ∀ c ∈ cs, known c = true) :
    ∃ text items, raw text.val = src.toByteArray.data.toList ∧ bald_library_script.read text = ok (some items) ∧
      items.val.map (view text) = cs.flatMap saying := by
  obtain ⟨text,bytes⟩ := text_bytes small
  obtain ⟨items,run,views⟩ := ScriptLists.read_run text (by rw [bytes]; exact words_) commands_ all
  exact ⟨text,items,bytes,run,views⟩

/-! ## The reference does the same -/

/-- No SEARCH_DIR and no INCLUDE. -/
def flat (c : Command) : Prop := ∀ x ∈ saying c, steers x = false

theorem told_flat {more : List String} {c : Command} (h : flat c) : Told files base closed start more (saying c) more (saying c) := by
  unfold flat at h
  generalize saying c = xs at h
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .other (h x (by simp)) (ih fun y m => h y (by simp [m]))

/-- What the reference reads. -/
inductive Gathers (files : Files) (base : String) (closed : Bool) (start : List String) : List String → List Command → List String → List Command → Prop
  | nil {more} : Gathers files base closed start more [] more []
  | dir {more p cs after out} : Gathers files base closed start (more ++ if closed then [] else [rooted base p]) cs after out →
      Gathers files base closed start more (.dir p :: cs) after out
  | «include» {more n q src ts inner cs mid after x y} :
      (locate (fun _ => pure true) (start ++ more) n false : Snapshot _).run files = .ok q → (Disk.text q : Snapshot _).run files = .ok src →
      libraryWords src = some ts → commands ts.length ts = some inner → Gathers files base closed start more inner mid x →
      Gathers files base closed start mid cs after y → Gathers files base closed start more (.include n :: cs) after (x ++ y)
  | other {more c cs after out} : flat c → Gathers files base closed start more cs after out → Gathers files base closed start more (c :: cs) after (c :: out)

theorem Gathers.append {more mid after : List String} {xs ys out out' : List Command} (h : Gathers files base closed start more xs mid out)
    (k : Gathers files base closed start mid ys after out') : Gathers files base closed start more (xs ++ ys) after (out ++ out') := by
  induction h with
  | nil => exact k
  | dir _ ih => exact .dir (ih k)
  | «include» found text words_ commands_ inner _ _ ih => rw [List.append_assoc]; exact .include found text words_ commands_ inner (ih k)
  | other no _ ih => exact .other no (ih k)

/-- The state searches these directories. -/
structure Stands (base : String) (closed : Bool) (dirs : List String) (s : ScriptSource.State) : Prop where
  dirs : s.dirs = dirs
  root : s.sysroot = base
  shut : s.closed = closed

theorem gathers {k : Nat} (cs : List Command) {s t : ScriptSource.State} {out : List Command} {more : List String}
    (stands : Stands base closed (start ++ more) s) (h : (gather k s cs : Snapshot _).run files = .ok (t,out)) :
    ∃ after, Stands base closed (start ++ after) t ∧ Gathers files base closed start more cs after out := by
  induction k generalizing cs s t out more with
  | zero => cases h
  | succ k deep =>
  have go (cs : List Command) (f : ScriptSource.State × List Command → Command → Snapshot (ScriptSource.State × List Command))
      (step : ∀ st c r (more : List String), Stands base closed (start ++ more) st.1 → (f st c).run files = .ok r →
        ∃ new mid, r.2 = st.2 ++ new ∧ Stands base closed (start ++ mid) r.1 ∧ Gathers files base closed start more [c] mid new)
      {st r : ScriptSource.State × List Command} {more : List String} (stands : Stands base closed (start ++ more) st.1)
      (h : (cs.foldlM f st : Snapshot _).run files = .ok r) :
      ∃ new after, r.2 = st.2 ++ new ∧ Stands base closed (start ++ after) r.1 ∧ Gathers files base closed start more cs after new := by
    clear * - step stands h
    induction cs generalizing st more with
    | nil => cases h; exact ⟨[],more,by simp,stands,.nil⟩
    | cons c cs ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨m,one,rest⟩ := bound_run h
      obtain ⟨x,mid,e,stands,first⟩ := step _ _ _ _ stands one
      obtain ⟨y,after,e',stands,more_⟩ := ih stands rest
      exact ⟨x ++ y,after,by rw [e',e,List.append_assoc],stands,first.append more_⟩
  unfold gather at h
  obtain ⟨new,after,e,stands,all⟩ := go cs _ (by
    rintro ⟨s,acc⟩ c r more stands one
    dsimp only at stands one
    cases c with
    | dir p =>
      cases one
      exact ⟨[],_,by simp,⟨by simp only [stands.dirs,stands.root,stands.shut]; rw [List.append_assoc],stands.root,stands.shut⟩,.dir .nil⟩
    | «include» n =>
      obtain ⟨q,found,one⟩ := bound_run one
      obtain ⟨src,text,one⟩ := bound_run one
      split at one
      swap
      · cases one
      rename_i ts words_
      split at one
      swap
      · cases one
      rename_i inner commands_
      obtain ⟨⟨m,x⟩,ran,one⟩ := bound_run one
      cases one
      obtain ⟨mid,stands',all⟩ := deep inner (s := {s with scripts := s.scripts.push q}) ⟨stands.dirs,stands.root,stands.shut⟩ ran
      exact ⟨x,mid,rfl,stands',by simpa using Gathers.include (stands.dirs ▸ found) text words_ commands_ all .nil⟩
    | files g ns => cases one; exact ⟨[_],more,rfl,stands,.other (by unfold flat; cases g <;> simp [saying,numbered,steers]) .nil⟩
    | _ => cases one; exact ⟨[_],more,rfl,stands,.other (by simp [flat,saying,steers]) .nil⟩) stands h
  obtain rfl : out = new := by simpa using e
  exact ⟨after,stands,all⟩

/-- **All commands of a script.** Bald comes to the same directories, and finds the same commands in the same order. -/
theorem told (small : ∀ p b, files.read p = some b → b.size ≤ Usize.max) {more after : List String} {cs out : List Command}
    (h : Gathers files base closed start more cs after out) (all : ∀ c ∈ out, known c = true) :
    Told files base closed start more (cs.flatMap saying) after (out.flatMap saying) ∧ (∀ c ∈ cs, known c = true) ∧ ∀ c ∈ out, flat c := by
  induction h with
  | nil => exact ⟨.nil,by simp,by simp⟩
  | dir _ ih =>
    obtain ⟨t,k,f⟩ := ih all
    exact ⟨.dir t,List.forall_mem_cons.mpr ⟨rfl,k⟩,f⟩
  | @«include» _ _ q src _ _ _ _ _ _ _ found text words_ commands_ _ _ ih ih' =>
    obtain ⟨t,k,f⟩ := ih fun c m => all c (by simp [m])
    obtain ⟨t',k',f'⟩ := ih' fun c m => all c (by simp [m])
    obtain ⟨b,read,text⟩ := bound_run text
    have read := read_run read
    have same : src.toByteArray = b := by
      unfold String.fromUTF8? at text
      split at text
      · rename_i e
        split at e
        · cases e; cases text; rfl
        · cases e
      · cases text
    obtain ⟨slice,items,bytes,run,views⟩ := source_run (by have := small q b read; rw [← same] at this; exact this) words_ commands_ k
    refine ⟨?_,List.forall_mem_cons.mpr ⟨rfl,k'⟩,fun c m => (List.mem_append.mp m).elim (f c) (f' c)⟩
    rw [List.flatMap_append]
    exact .include found ⟨b,read,by rw [bytes,same]⟩ run (by rw [views]; exact t) t'
  | other no _ ih =>
    obtain ⟨t,k,f⟩ := ih fun c m => all c (by simp [m])
    exact ⟨(told_flat no).append t,List.forall_mem_cons.mpr ⟨all _ (by simp),k⟩,List.forall_mem_cons.mpr ⟨no,f⟩⟩

/-! ## The numbers of the groups -/

/-- The files that Bald opens for a script, with the numbers of their groups. `j` groups were before. -/
def marks : Nat → List Shown → List (Option Name × Nat)
  | _,[] => []
  | j,.group :: xs => marks (j+1) xs
  | j,.file n grouped :: xs => (n,if grouped then j else 0) :: marks j xs
  | j,_ :: xs => marks j xs

/-- The same for the lists of the reference: the groups have numbers from one. -/
def number : Nat → List (Bool × List Name) → List (Name × Nat)
  | _,[] => []
  | j,(true,ns)::cs => ns.map (·,j+1) ++ number (j+1) cs
  | j,(false,ns)::cs => ns.map (·,0) ++ number j cs

theorem marks_list (j : Nat) (g : Bool) (ns : List Name) (xs : List Shown) :
    marks j (numbered g ns ++ xs) = ns.map (fun n => (some n,if g then j else 0)) ++ marks j xs := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simpa [numbered,marks] using ih

theorem marks_same (j : Nat) (cs : List Command) : marks j (cs.flatMap saying) = (number j (lists cs)).map fun n => (some n.1,n.2) := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons]
    cases c with
    | files g ns =>
      have e : lists (.files g ns :: cs) = (g,ns) :: lists cs := rfl
      rw [e]
      cases g with
      | true => simp [saying,marks,marks_list,number,ih]
      | false => simp [saying,marks_list,number,ih]
    | _ => exact ih j

#print axioms gathers
#print axioms told
#print axioms marks_same
end ScriptGather
