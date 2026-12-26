import ScriptResolve

/-! The commands of a library script and of the scripts that it includes. The reference reads all of them before it
opens the files that they name. `ScriptWalk` shows that Bald does the same. -/
open Aeneas Aeneas.Std Result
open bald_library_script hiding gather
open LinkReference.ScriptSource LinkReference ScriptLists ScriptWords
open LinkReference.LibraryScript (Token Name Command commands)
open CoreLink (Files Snapshot Disk)
open ScriptResolve (bound_run lists)
namespace ScriptGather

/-! ## What Bald's reader finds -/

/-- The file at this path holds this text. -/
def Holds (files : Files) (p : String) (text : Slice Std.U8) : Prop := ∃ b, files.read p = some b ∧ raw text.val = b.data.toList

variable {files : Files} {base : String} {closed : Bool} {start : List String}

theorem Holds.unique {p : String} {t u : Slice Std.U8} (a : Holds files p t) (b : Holds files p u) : t = u := by
  obtain ⟨x,read,bytes⟩ := a
  obtain ⟨y,read',bytes'⟩ := b
  cases read.symm.trans read'
  exact Slice.eq_iff _ _ |>.mpr (raw_injective (bytes.trans bytes'.symm))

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
      items.val.length ≤ src.utf8ByteSize ∧ items.val.map (view text) = cs.flatMap saying := by
  obtain ⟨text,bytes⟩ := text_bytes small
  obtain ⟨items,run,few,views⟩ := ScriptLists.read_run text (by rw [bytes]; exact words_) commands_ all
  have size : text.val.length = src.utf8ByteSize := by rw [← ScriptLists.raw_length,bytes]; rfl
  exact ⟨text,items,bytes,run,by omega,views⟩

/-! ## The reference does the same -/

/-- No SEARCH_DIR and no INCLUDE: the next INCLUDE looks in the directory of a SEARCH_DIR. -/
def flat (c : Command) : Prop := match c with
  | .dir _ | .include _ => False
  | _ => True

/-- What the reference reads. `d` bounds the depth of the scripts inside each other, and `n` is their number. -/
inductive Gathers (files : Files) (base : String) (closed : Bool) (start : List String) : Nat → Nat → List String → List Command → List String → List Command → Prop
  | nil {d more} : Gathers files base closed start d 0 more [] more []
  | dir {d n more p cs after out} : Gathers files base closed start d n (more ++ if closed then [] else [rooted base p]) cs after out →
      Gathers files base closed start d n more (.dir p :: cs) after out
  | «include» {d i j more n q src ts inner cs mid after x y} :
      (locate (fun _ => pure true) (start ++ more) n false : Snapshot _).run files = .ok q → (Disk.text q : Snapshot _).run files = .ok src →
      libraryWords src = some ts → commands ts.length ts = some inner → Gathers files base closed start d i more inner mid x →
      Gathers files base closed start (d+1) j mid cs after y → Gathers files base closed start (d+1) (1+i+j) more (.include n :: cs) after (x ++ y)
  | other {d n more c cs after out} : flat c → Gathers files base closed start d n more cs after out →
      Gathers files base closed start d n more (c :: cs) after (c :: out)

theorem Gathers.append {d i j : Nat} {more mid after : List String} {xs ys out out' : List Command} (h : Gathers files base closed start d i more xs mid out)
    (k : Gathers files base closed start d j mid ys after out') : Gathers files base closed start d (i+j) more (xs ++ ys) after (out ++ out') := by
  induction h with
  | nil => simpa using k
  | dir _ ih => exact .dir (ih k)
  | «include» found text words_ commands_ inner _ _ ih =>
    rw [List.append_assoc,Nat.add_assoc]
    exact .include found text words_ commands_ inner (ih k)
  | other no _ ih => exact .other no (ih k)

/-- The state searches these directories. -/
structure Stands (base : String) (closed : Bool) (dirs : List String) (s : ScriptSource.State) : Prop where
  dirs : s.dirs = dirs
  root : s.sysroot = base
  shut : s.closed = closed
  plain : s.chroot = ""

theorem gathers {k : Nat} (cs : List Command) {s t : ScriptSource.State} {out : List Command} {more : List String}
    (stands : Stands base closed (start ++ more) s) (h : (gather k s cs : Snapshot _).run files = .ok (t,out)) :
    ∃ after n, Stands base closed (start ++ after) t ∧ t.scripts.size = s.scripts.size + n ∧ (n = 0 ∨ t.scripts.size ≤ scriptFiles) ∧
      Gathers files base closed start k n more cs after out := by
  induction k generalizing cs s t out more with
  | zero => cases h
  | succ k deep =>
  have go (cs : List Command) (f : ScriptSource.State × List Command → Command → Snapshot (ScriptSource.State × List Command))
      (step : ∀ st c r (more : List String), Stands base closed (start ++ more) st.1 → (f st c).run files = .ok r →
        ∃ new mid n, r.2 = st.2 ++ new ∧ Stands base closed (start ++ mid) r.1 ∧ r.1.scripts.size = st.1.scripts.size + n ∧
          (n = 0 ∨ r.1.scripts.size ≤ scriptFiles) ∧ Gathers files base closed start (k+1) n more [c] mid new)
      {st r : ScriptSource.State × List Command} {more : List String} (stands : Stands base closed (start ++ more) st.1)
      (h : (cs.foldlM f st : Snapshot _).run files = .ok r) :
      ∃ new after n, r.2 = st.2 ++ new ∧ Stands base closed (start ++ after) r.1 ∧ r.1.scripts.size = st.1.scripts.size + n ∧
        (n = 0 ∨ r.1.scripts.size ≤ scriptFiles) ∧ Gathers files base closed start (k+1) n more cs after new := by
    clear * - step stands h
    induction cs generalizing st more with
    | nil => cases h; exact ⟨[],more,0,by simp,stands,rfl,.inl rfl,.nil⟩
    | cons c cs ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨m,one,rest⟩ := bound_run h
      obtain ⟨x,mid,i,e,stands,size,few,first⟩ := step _ _ _ _ stands one
      obtain ⟨y,after,j,e',stands,size',few',more_⟩ := ih stands rest
      exact ⟨x ++ y,after,i+j,by rw [e',e,List.append_assoc],stands,by omega,by omega,first.append more_⟩
  unfold gather at h
  obtain ⟨new,after,n,e,stands,size,few,all⟩ := go cs _ (by
    rintro ⟨s,acc⟩ c r more stands one
    dsimp only at stands one
    cases c with
    | dir p =>
      cases one
      exact ⟨[],_,0,by simp,⟨by simp only [stands.dirs,stands.root,stands.shut]; rw [List.append_assoc],stands.root,stands.shut,stands.plain⟩,rfl,.inl rfl,.dir .nil⟩
    | «include» n =>
      dsimp only at one
      split at one
      · obtain ⟨_,no,_⟩ := bound_run one
        cases no
      rename_i few
      obtain ⟨q,found,one⟩ := bound_run one
      rw [show below s.chroot q = q by rw [stands.plain,ScriptResolve.below_empty]] at one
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
      obtain ⟨mid,i,stands',size,bound,all⟩ := deep inner (s := {s with scripts := s.scripts.push q}) ⟨stands.dirs,stands.root,stands.shut,stands.plain⟩ ran
      simp only [Array.size_push] at size
      exact ⟨x,mid,1+i+0,rfl,stands',by dsimp only; omega,by dsimp only; omega,by simpa using Gathers.include (stands.dirs ▸ found) text words_ commands_ all .nil⟩
    | _ => cases one; exact ⟨[_],more,0,rfl,stands,rfl,.inl rfl,.other trivial .nil⟩) stands h
  obtain rfl : out = new := by simpa using e
  exact ⟨after,n,stands,size,few,all⟩

/-- The text of a file. -/
theorem text_read {q src : String} (text : (Disk.text q : Snapshot _).run files = .ok src) : files.read q = some src.toByteArray := by
  obtain ⟨b,read,text⟩ := bound_run text
  have read := read_run read
  unfold String.fromUTF8? at text
  split at text
  · rename_i e
    split at e
    · cases e; cases text; exact read
    · cases e
  · cases text

/-- Bald knows the commands that were read too, and what was read has no SEARCH_DIR and no INCLUDE. -/
theorem Gathers.all_known {d n : Nat} {more after : List String} {cs out : List Command} (h : Gathers files base closed start d n more cs after out)
    (all : ∀ c ∈ out, known c = true) : ∀ c ∈ cs, known c = true := by
  induction h with
  | nil => simp
  | dir _ ih => exact List.forall_mem_cons.mpr ⟨rfl,ih all⟩
  | «include» _ _ _ _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨rfl,ih fun c m => all c (by simp [m])⟩
  | other _ _ ih => exact List.forall_mem_cons.mpr ⟨all _ (by simp),ih fun c m => all c (by simp [m])⟩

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
#print axioms text_read
#print axioms Gathers.all_known
#print axioms marks_same
end ScriptGather
