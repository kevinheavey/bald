import PeLinkBald
import PeLinkStored

/-! What the stage of exceptions owes, in terms of the rows that Bald sorts. See clanker-docs/pe-link-claim.md.

Bald copies the row sections of the objects next to each other, fills in their fields and then sorts the whole table. So a row section has no
address of its own in the finished file, and the claim's `Image` gives it none. `Rowed` says what the table holds: the rows of every function
that has an address, and otherwise only rows of functions that the linker adds. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr

/-- Four bytes at `p` of a row section are for `v`: as the input has them, or the address that the relocation there asks for. -/
def Link.Word (l : Link) (im : Image) (f : Nat) (s : Section) (p v : Nat) : Prop :=
  ∃ w, CoreLink.field s.data p 4 = .ok w ∧ match (Section.byOffset s)[p]? with
    | none => v = w
    | some q => ∃ g k offset a, l.referent f q.target = .ok (.place (.part g k) offset) ∧ im.at (.part g k) = some a ∧
      ((a+offset : Nat) : Int)+Reloc.extend 32 w+q.addend = v

/-- The size of a row. -/
def rowSize (m : Machine) : Nat := if m = .arm64 then 8 else 12

/-- Row `i` of section `n` of a file says `r` once its fields are filled in. -/
def Link.Says (l : Link) (im : Image) (f : Nat) (s : Section) (i : Nat) (r : Nat × Nat × Nat) : Prop :=
  if l.options.machine = .arm64 then l.Word im f s (8*i) r.1 ∧ r.2.1 = 0 ∧ l.Word im f s (8*i+4) r.2.2 else
    l.Word im f s (12*i) r.1 ∧ l.Word im f s (12*i+4) r.2.1 ∧ l.Word im f s (12*i+8) r.2.2

/-- Row `i` of section `n` of file `f` is about a function that has an address. -/
structure Link.RowOf (l : Link) (im : Image) (f n : Nat) (s : Section) (i : Nat) : Prop where
  file : ∃ o, l.object? f = some o ∧ o.sections[n]? = some s ∧ l.resolved.discarded f o n = false
  rows : isRows l.options.job s.name = true
  inside : i < s.data.size/rowSize l.options.machine
  function : ∃ q g k offset, (Section.byOffset s)[rowSize l.options.machine*i]? = some q ∧ l.referent f q.target = .ok (.place (.part g k) offset) ∧
    (im.at (.part g k)).isSome = true

/-- **The table that Bald sorts.** -/
structure Rowed (l : Link) (im : Image) (table own : List (Nat × Nat × Nat)) : Prop where
  /-- Each row of a function that has an address is in it. -/
  each : ∀ f n s i, l.RowOf im f n s i → ∃ r ∈ table, l.Says im f s i r
  /-- Any other row is one of the linker's `own`, for the functions that load a delayed DLL. -/
  only : ∀ r ∈ table, (∃ f n s i, l.RowOf im f n s i ∧ l.Says im f s i r) ∨ r ∈ own

/-- The inputs relocate rows only in the one way that makes sense there. -/
def Link.Ruled (l : Link) : Prop :=
  ∃ r, (l.rule? ⟨0,if l.options.machine = .arm64 then 2 else 3,0,0⟩).toOption.join = some r ∧ ∀ (f : Nat) o (n : Nat) s, l.object? f = some o → o.sections[n]? = some s →
    isRows l.options.job s.name = true → l.resolved.discarded f o n = false → (s.fixups.all fun q => ((l.rule? q).toOption.join).all (· == r)) = true

private theorem flat {F : α → Result (List β)} {T : β → Prop} {W : α → β → Prop} : ∀ {xs : List α},
    (∀ a ∈ xs, ∃ ys, F a = .ok ys ∧ (∀ r ∈ ys, T r) ∧ ∀ r, W a r → r ∈ ys) →
    ∃ ys, (xs.mapM F >>= fun all => pure all.flatten) = .ok ys ∧ (∀ r ∈ ys, T r) ∧ ∀ a ∈ xs, ∀ r, W a r → r ∈ ys
  | [], _ => ⟨[],rfl,by simp,by simp⟩
  | x :: xs, h => by
    obtain ⟨y,hy,p,w⟩ := h x (.head _)
    obtain ⟨ys,hys,one,two⟩ := flat fun a mem => h a (.tail _ mem)
    obtain ⟨all,ha,e⟩ := bind_ok.mp hys
    cases e
    refine ⟨y++all.flatten,by simp [List.mapM_cons,hy,ha,bind,Except.bind,pure,Except.pure],?_,?_⟩
    · intro z mem
      exact (List.mem_append.mp mem).elim (p z) (one z)
    · intro a mem r hr
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_left _ (w r hr)
      · exact List.mem_append_right _ (two a mem r hr)

private theorem some_flat {F : α → Result (Option β)} {T : β → Prop} {W : α → β → Prop} : ∀ {xs : List α},
    (∀ a ∈ xs, ∃ y, F a = .ok y ∧ (∀ r, y = some r → T r) ∧ ∀ r, W a r → y = some r) →
    ∃ ys, (xs.mapM F >>= fun all => pure (all.filterMap id)) = .ok ys ∧ (∀ r ∈ ys, T r) ∧ ∀ a ∈ xs, ∀ r, W a r → r ∈ ys
  | [], _ => ⟨[],rfl,by simp,by simp⟩
  | x :: xs, h => by
    obtain ⟨y,hy,p,w⟩ := h x (.head _)
    obtain ⟨ys,hys,one,two⟩ := some_flat fun a mem => h a (.tail _ mem)
    obtain ⟨all,ha,e⟩ := bind_ok.mp hys
    cases e
    refine ⟨y.toList++all.filterMap id,by cases y <;> simp [List.mapM_cons,hy,ha,bind,Except.bind,pure,Except.pure],?_,?_⟩
    · intro z mem
      exact (List.mem_append.mp mem).elim (fun h => p z (by simpa using h)) (one z)
    · intro a mem r hr
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_left _ (by simp [w r hr])
      · exact List.mem_append_right _ (two a mem r hr)

/-- A word has one meaning. -/
theorem Link.Word.unique {l : Link} {im : Image} {f : Nat} {s : Section} {p v w : Nat} (hv : l.Word im f s p v) (hw : l.Word im f s p w) : v = w := by
  obtain ⟨a,ha,hv⟩ := hv
  obtain ⟨b,hb,hw⟩ := hw
  cases ha.symm.trans hb
  split at hv
  · simp_all
  · rename_i q e
    simp only [e] at hw
    obtain ⟨_,_,_,_,h1,h2,h3⟩ := hv
    obtain ⟨_,_,_,_,k1,k2,k3⟩ := hw
    cases h1.symm.trans k1
    cases h2.symm.trans k2
    omega

/-- The reader of a word, as `Link.rows` has it. -/
private theorem word_read {l : Link} {im : Image} {f : Nat} {s : Section} {p v : Nat} {reason : String} (h : l.Word im f s p v) :
    (label reason do
      let w ← CoreLink.field s.data p 4
      let some q := (Section.byOffset s)[p]? | return some (w,false)
      match ← l.referent f q.target with
      | .place (.part g k) offset => match im.at (.part g k) with
        | some a =>
          let v := ((a+offset : Nat) : Int)+Reloc.extend 32 w+q.addend
          require (0 ≤ v) "negative address"
          return some (v.toNat,true)
        | none => return none
      | _ => throw "not a function" : Result (Option (Nat × Bool))) = .ok (some (v,((Section.byOffset s)[p]?).isSome)) := by
  obtain ⟨w,hw,h⟩ := h
  cases e : (Section.byOffset s)[p]? with
  | none =>
    simp only [e] at h
    subst h
    simp [hw,label,Except.mapError,bind,Except.bind,pure,Except.pure]
  | some q =>
    simp only [e] at h
    obtain ⟨g,k,offset,a,hr,ha,sum⟩ := h
    have : decide ((0 : Int) ≤ (v : Int)) = true := by simp
    simp only [hw,hr,ha,bind,Except.bind,require,pure,Except.pure,label,Except.mapError,sum,Int.toNat_natCast,Option.isSome_some,this,ite_true]

/-- **The claim reads the same rows out of the inputs.** -/
theorem rows_read {l : Link} {x : Output} {im : Image} {table own : List (Nat × Nat × Nat)} (machine : l.options.machine ≠ .i386) (ruled : l.Ruled)
    (h : Rowed l im table own) (listed : ∀ r ∈ table, x.functions.contains r.1 = true) :
    ∃ rows, l.rows x im = .ok rows ∧ (∀ r ∈ rows, r ∈ table) ∧ ∀ f n s i r, l.RowOf im f n s i → l.Says im f s i r → r ∈ rows := by
  obtain ⟨rule,hrule,ruled⟩ := ruled
  unfold Link.rows
  simp only [machine,ite_false]
  have shape : ∀ {F : Nat → Result (List (Nat × Nat × Nat))},
      (∀ f ∈ List.range l.resolved.files.size, ∃ ys, F f = .ok ys ∧ (∀ r ∈ ys, r ∈ table) ∧
        ∀ r, (∃ n s i, l.RowOf im f n s i ∧ l.Says im f s i r) → r ∈ ys) →
      ∃ ys, ((List.range l.resolved.files.size).mapM F >>= fun all => pure all.flatten) = .ok ys ∧ (∀ r ∈ ys, r ∈ table) ∧
        ∀ f n s i r, l.RowOf im f n s i → l.Says im f s i r → r ∈ ys := by
    intro F hF
    obtain ⟨ys,run,one,two⟩ := flat hF
    refine ⟨ys,run,one,fun f n s i r row says => two f (List.mem_range.mpr ?_) r ⟨n,s,i,row,says⟩⟩
    obtain ⟨o,ho,_⟩ := row.file
    unfold Link.object? at ho
    split at ho
    · rename_i e; exact (Array.getElem?_eq_some_iff.mp e).1
    · cases ho
  refine shape fun f _ => ?_
  clear shape
  cases ho : l.object? f with
  | none => exact ⟨[],rfl,by simp,fun r ⟨n,s,i,row,_⟩ => by obtain ⟨_,e,_⟩ := row.file; rw [ho] at e; cases e⟩
  | some o =>
  have shape : ∀ {F : Nat → Result (List (Nat × Nat × Nat))},
      (∀ n ∈ List.range o.sections.size, ∃ ys, F n = .ok ys ∧ (∀ r ∈ ys, r ∈ table) ∧
        ∀ r, (∃ s i, l.RowOf im f n s i ∧ l.Says im f s i r) → r ∈ ys) →
      ∃ ys, ((List.range o.sections.size).mapM F >>= fun all => pure all.flatten) = .ok ys ∧ (∀ r ∈ ys, r ∈ table) ∧
        ∀ r, (∃ n s i, l.RowOf im f n s i ∧ l.Says im f s i r) → r ∈ ys := by
    intro F hF
    obtain ⟨ys,run,one,two⟩ := flat hF
    refine ⟨ys,run,one,fun r ⟨n,s,i,row,says⟩ => two n (List.mem_range.mpr ?_) r ⟨s,i,row,says⟩⟩
    obtain ⟨o',ho',hs,_⟩ := row.file
    cases ho.symm.trans ho'
    exact (Array.getElem?_eq_some_iff.mp hs).1
  refine shape fun n _ => ?_
  clear shape
  cases hs : o.sections[n]? with
  | none => exact ⟨[],rfl,by simp,fun r ⟨s,i,row,_⟩ => by obtain ⟨_,e,e',_⟩ := row.file; cases ho.symm.trans e; rw [hs] at e'; cases e'⟩
  | some s =>
  dsimp only
  split
  · rename_i no
    refine ⟨[],rfl,by simp,fun r ⟨s',i,row,_⟩ => ?_⟩
    obtain ⟨_,e,e',live⟩ := row.file
    cases ho.symm.trans e
    cases hs.symm.trans e'
    simp [row.rows,live] at no
  rename_i yes
  simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_false,Bool.not_eq_true] at yes
  simp only [hrule]
  have whole := ruled f o n s ho hs yes.1 yes.2
  rw [show (require (s.fixups.all fun q => ((l.rule? q).toOption.join).all (· == rule)) s!"{o.path}: unsupported relocation in exception rows") = .ok ()
    from require_ok.mpr whole]
  have shape : ∀ {F : Nat → Result (Option (Nat × Nat × Nat))},
      (∀ i ∈ List.range (s.data.size/rowSize l.options.machine), ∃ y, F i = .ok y ∧ (∀ r, y = some r → r ∈ table) ∧
        ∀ r, (l.RowOf im f n s i ∧ l.Says im f s i r) → y = some r) →
      ∃ ys, ((List.range (s.data.size/rowSize l.options.machine)).mapM F >>= fun all => pure (all.filterMap id)) = .ok ys ∧ (∀ r ∈ ys, r ∈ table) ∧
        ∀ r, (∃ s i, l.RowOf im f n s i ∧ l.Says im f s i r) → r ∈ ys := by
    intro F hF
    obtain ⟨ys,run,one,two⟩ := some_flat hF
    refine ⟨ys,run,one,fun r ⟨s',i,row,says⟩ => ?_⟩
    obtain ⟨o',ho',hs',_⟩ := row.file
    cases ho.symm.trans ho'
    cases hs.symm.trans hs'
    exact two i (List.mem_range.mpr row.inside) r ⟨row,says⟩
  refine shape fun i lt => ?_
  clear shape
  have here := fun q g k offset e hr there => show l.RowOf im f n s i from
    ⟨⟨o,ho,hs,yes.2⟩,yes.1,List.mem_range.mp lt,q,g,k,offset,e,hr,there⟩
  unfold rowSize at here
  split
  · rename_i g k offset e
    obtain ⟨q,hq,hr⟩ := Option.map_eq_some_iff.mp e
    split
    · rename_i gone
      refine ⟨none,rfl,by simp,fun r ⟨row,_⟩ => ?_⟩
      obtain ⟨q',g',k',offset',hq',hr',there⟩ := row.function
      unfold rowSize at hq'
      cases hq.symm.trans hq'
      cases hr.symm.trans hr'
      simp only [Option.isNone_iff_eq_none] at gone
      rw [gone] at there
      cases there
    rename_i there
    have row := here q g k offset hq hr (by cases h : im.at (.part g k) <;> simp_all)
    obtain ⟨r,mem,says⟩ := h.each f n s i row
    have same : ∀ r', (l.RowOf im f n s i ∧ l.Says im f s i r') → some r = some r' := by
      rintro ⟨r1,r2,r3⟩ ⟨_,says'⟩
      obtain ⟨r1',r2',r3'⟩ := r
      unfold Link.Says at says says'
      split at says
      · rename_i arm
        rw [ite_eq_left arm] at says'
        cases says.1.unique says'.1
        cases says.2.2.unique says'.2.2
        cases says.2.1.trans says'.2.1.symm
        rfl
      · rename_i arm
        rw [ite_eq_right arm] at says'
        cases says.1.unique says'.1
        cases says.2.1.unique says'.2.1
        cases says.2.2.unique says'.2.2
        rfl
    have known : (Section.nameless s && !x.functions.contains r.1) = false := by rw [listed r mem]; simp
    refine ⟨some r,?_,fun r' e => by cases e; exact mem,same⟩
    unfold Link.Says at says
    by_cases arm : l.options.machine = .arm64
    · rw [ite_eq_left arm] at says
      simp only [arm,ite_true]
      erw [word_read says.1]
      simp only [bind,Except.bind]
      rw [known]
      erw [word_read says.2.2]
      simp [pure,Except.pure,← says.2.1]
    · rw [ite_eq_right arm] at says
      simp only [arm,ite_false]
      erw [word_read says.1]
      simp only [bind,Except.bind]
      rw [known]
      erw [word_read says.2.1]
      erw [word_read says.2.2]
      simp [pure,Except.pure]
  · rename_i no
    refine ⟨none,rfl,by simp,fun r ⟨row,_⟩ => ?_⟩
    obtain ⟨q,g,k,offset,hq,hr,_⟩ := row.function
    unfold rowSize at hq
    exact absurd (by rw [hq]; exact congrArg some hr) (no g k offset)

/-! ## The rows of the finished file -/

private theorem mapM_map {f : α → Result β} {g : β → γ} {h : α → γ} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    (∀ x ∈ xs, ∀ y, f x = .ok y → g y = h x) → ys.map g = xs.map h
  | [], _, e, _ => by cases e; rfl
  | x :: xs, ys, e, one => by
    rw [List.mapM_cons] at e
    obtain ⟨y,hy,e⟩ := bind_ok.mp e
    obtain ⟨zs,hz,e⟩ := bind_ok.mp e
    cases e
    rw [List.map_cons,List.map_cons,one x (.head _) y hy,mapM_map hz fun x mem => one x (.tail _ mem)]

/-- The row at `p` in a file, as `rowKey` has it. -/
def rowAt (m : Machine) (b : ByteArray) (p : Nat) : Nat × Nat × Nat :=
  (Elf.number b p 4,if m = .arm64 then 0 else Elf.number b (p+4) 4,Elf.number b (p+rowSize m-4) 4)

/-- Without a directory Windows finds no rows. -/
theorem no_rows {x : Output} {r : Runtime} {b : ByteArray} (formed : Formed x r b) (none_ : (x.view.directory 3).1 = 0) : x.view.unwind.toList = [] := by
  have read := formed.runtime.frames.read
  have gone : (x.view.memory b).directory 3 = none := by
    unfold Memory.directory
    change (do let (d : Nat × Nat) ← x.view.directories[3]?; if d.1 = 0 then none else some d) = none
    unfold View.directory at none_
    rw [Array.getD_eq_getD_getElem?] at none_
    cases e : x.view.directories[3]? with
    | none => rfl
    | some d => rw [e] at none_; simp only [Option.getD_some] at none_; simp [none_]
  unfold Memory.functions at read
  rw [gone] at read
  injection read with read
  rw [formed.unwind,← read]

/-- Windows finds the rows that a section of the file stores where the directory says. -/
theorem rows_stored {x : Output} {r : Runtime} {b : ByteArray} (formed : Formed x r b) (some_ : (x.view.directory 3).1 ≠ 0) {s : Region}
    (mem : s ∈ x.view.regions.toList) (low : s.address ≤ (x.view.directory 3).1)
    (high : (x.view.directory 3).1+(x.view.directory 3).2 ≤ s.address+min s.size s.stored) :
    x.view.unwind.toList.map (rowKey x.view.machine) = (List.range ((x.view.directory 3).2/rowSize x.view.machine)).map
      fun i => rowAt x.view.machine b (s.offset+((x.view.directory 3).1-s.address)+rowSize x.view.machine*i) := by
  have read := formed.runtime.frames.read
  have there : (x.view.memory b).directory 3 = some (x.view.directory 3) := by
    unfold Memory.directory
    change (do let (d : Nat × Nat) ← x.view.directories[3]?; if d.1 = 0 then none else some d) = _
    unfold View.directory at some_ ⊢
    rw [Array.getD_eq_getD_getElem?] at some_ ⊢
    cases e : x.view.directories[3]? with
    | none => rw [e] at some_; simp at some_
    | some d => rw [e] at some_; simp only [Option.getD_some] at some_; simp [some_]
  generalize x.view.directory 3 = d at *
  obtain ⟨a,n⟩ := d
  dsimp only at *
  unfold Memory.functions at read
  rw [there] at read
  dsimp only at read
  have word : ∀ p, a ≤ p → p+4 ≤ a+n → (x.view.memory b).number p 4 = .ok (Elf.number b (s.offset+(p-s.address)) 4) := fun p lo hi =>
    stored_number formed.sound mem (by omega) (by omega) (by omega)
  have machine : (x.view.memory b).machine = x.view.machine := rfl
  rw [machine] at read
  cases hm : x.view.machine with
  | i386 => simp only [hm] at read; cases read
  | x64 =>
    simp only [hm] at read
    obtain ⟨⟨_,_⟩,e,read⟩ := bind_ok.mp read
    cases e
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨rows,hr,read⟩ := bind_ok.mp read
    injection read with read
    rw [formed.unwind,← read]
    refine mapM_map hr fun i hi u hu => ?_
    have inside : 12*i+12 ≤ n := by have := List.mem_range.mp hi; simp only [rowSize,reduceCtorEq,ite_false] at this; omega
    obtain ⟨u1,h1,hu⟩ := bind_ok.mp hu
    obtain ⟨u2,h2,hu⟩ := bind_ok.mp hu
    obtain ⟨u3,h3,hu⟩ := bind_ok.mp hu
    cases hu
    cases (word _ (by omega) (by omega)).symm.trans h1
    cases (word _ (by omega) (by omega)).symm.trans h2
    cases (word _ (by omega) (by omega)).symm.trans h3
    simp only [rowKey,rowAt,rowSize,reduceCtorEq,ite_false,Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> congr 1 <;> omega
  | arm64 =>
    simp only [hm] at read
    obtain ⟨⟨_,_⟩,e,read⟩ := bind_ok.mp read
    cases e
    obtain ⟨_,_,read⟩ := bind_ok.mp read
    obtain ⟨rows,hr,read⟩ := bind_ok.mp read
    injection read with read
    rw [formed.unwind,← read]
    refine mapM_map hr fun i hi u hu => ?_
    have inside : 8*i+8 ≤ n := by have := List.mem_range.mp hi; simp only [rowSize,ite_true] at this; omega
    obtain ⟨u1,h1,hu⟩ := bind_ok.mp hu
    obtain ⟨u2,h2,hu⟩ := bind_ok.mp hu
    cases (word _ (by omega) (by omega)).symm.trans h1
    cases (word _ (by omega) (by omega)).symm.trans h2
    have is : u.start = Elf.number b (s.offset+(a+8*i-s.address)) 4 ∧ u.data = Elf.number b (s.offset+(a+8*i+4-s.address)) 4 := by
      split at hu
      · obtain ⟨_,_,hu⟩ := bind_ok.mp hu; cases hu; exact ⟨rfl,rfl⟩
      · cases hu
      · cases hu; exact ⟨rfl,rfl⟩
    simp only [rowKey,rowAt,rowSize,ite_true,Prod.mk.injEq,is,true_and]
    refine ⟨?_,?_⟩ <;> congr 1 <;> omega

/-! ## The stage -/

/-- `n` bytes at `a` are no part of a section of the inputs. -/
def Link.Away (l : Link) (im : Image) (a n : Nat) : Prop :=
  ∀ s ∈ im.place.toList.filterMap (l.span? im), s.start+s.size ≤ a ∨ a+n ≤ s.start

/-- **What the linker adds has memory of its own:** import slots, pointers that move with the image, corrections, functions and handlers. -/
structure Clear (l : Link) (x : Output) (im : Image) (own : List (Nat × Nat × Nat)) : Prop where
  slots : ∀ m ∈ x.view.imports.toList, ∀ s ∈ m.slots.toList, l.Away im s.1 x.view.machine.width
  moved : ∀ r ∈ x.view.relocations.toList, (l.moving x im).contains r.1 = false → x.imports.contains r.1 = false → l.Away im r.1 x.view.machine.width
  corrected : ∀ c ∈ im.corrections, (l.corrected im).contains c.2.1 = false → l.Away im c.2.1 (c.2.2/8)
  functions : ∀ u ∈ x.view.unwind.toList, rowKey x.view.machine u ∈ own → l.Away im u.start (u.stop-u.start)
  handlers : ∀ a ∈ x.handlers, a ∉ l.handlers im → l.Away im a 1

/-- **Exceptions are right if the table is,** what the linker adds is apart, and the handlers of i386 are listed. -/
theorem excepted {l : Link} {x : Output} {im : Image} {r : Runtime} {b : ByteArray} {kept : Thing → Bool} {table own : List (Nat × Nat × Nat)}
    (formed : Formed x r b) (machine : x.view.machine = l.options.machine) (places : Places l kept im) (fresh : im.routes = {})
    (ruled : l.options.machine ≠ .i386 → l.Ruled) (rowed : l.options.machine ≠ .i386 → Rowed l im table own)
    (sorted : ∀ k, k ∈ x.view.unwind.toList.map (rowKey x.view.machine) ↔ k ∈ table) (clear : Clear l x im own)
    (handled : l.Handled x im) : Excepted l x im := by
  have out : x.rows = .ofList (x.view.unwind.toList.map (rowKey x.view.machine)) ∧ x.functions = .ofList (x.view.unwind.toList.map (·.start)) := by
    have h := formed.read
    unfold output at h
    split at h <;> obtain ⟨_,_,h⟩ := bind_ok.mp h <;> simp only [pure,Except.pure,Except.ok.injEq] at h <;> rw [← h] <;> exact ⟨rfl,rfl⟩
  have ⟨rows,run,inside,all⟩ : ∃ rows, l.rows x im = .ok rows ∧ (∀ k ∈ rows, k ∈ table) ∧
      ∀ u ∈ x.view.unwind.toList, rowKey x.view.machine u ∈ rows ∨ rowKey x.view.machine u ∈ own := by
    by_cases i386 : l.options.machine = .i386
    · refine ⟨[],by unfold Link.rows; simp [i386,pure,Except.pure],by simp,?_⟩
      have read := formed.runtime.frames.read
      have : (x.view.memory b).machine = .i386 := machine.trans i386
      unfold Memory.functions at read
      split at read
      · injection read with read
        rw [formed.unwind,← read]
        simp
      · rw [this] at read; cases read
    · obtain ⟨rows,run,inside,all⟩ := rows_read (x := x) i386 (ruled i386) (rowed i386) fun k mem => by
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((sorted k).mpr mem)
        rw [out.2]
        simp only [Std.HashSet.contains_ofList,List.contains_eq_mem,decide_eq_true_eq]
        exact List.mem_map.mpr ⟨u,hu,rfl⟩
      refine ⟨rows,run,inside,fun u hu => ?_⟩
      rcases (rowed i386).only _ ((sorted _).mp (List.mem_map.mpr ⟨u,hu,rfl⟩)) with ⟨f,n,s,i,row,says⟩ | mem
      · exact .inl (all f n s i _ row says)
      · exact .inr mem
  refine ⟨⟨rows,run,fun k mem => ?_,?_⟩,handled⟩
  · rw [out.1]
    simpa using (sorted k).mpr (inside k mem)
  · have jumps : im.jumps x.view.machine = [] := by unfold Image.jumps; rw [fresh]; simp
    have system : ∀ s ∈ l.strays x im rows, s.use = .system ∧ l.Away im s.start s.size := by
      intro s mem
      unfold Link.strays at mem
      simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at mem
      rcases mem with (((⟨m,hm,s,hs,rfl⟩ | ⟨p,⟨hp,no,no'⟩,rfl⟩) | ⟨c,⟨hc,no⟩,rfl⟩) | ⟨u,⟨hu,no⟩,rfl⟩) | ⟨a,⟨ha,no⟩,rfl⟩
      · exact ⟨rfl,clear.slots m hm s hs⟩
      · exact ⟨rfl,clear.moved p hp no no'⟩
      · exact ⟨rfl,clear.corrected c hc no⟩
      · refine ⟨rfl,clear.functions u hu ((all u hu).resolve_left fun mem => ?_)⟩
        simp [mem] at no
      · exact ⟨rfl,clear.handlers a ha (by simpa using no)⟩
    rw [jumps,List.append_nil]
    refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp places.apart).1,?_,fun s hs t ht => ?_⟩
    · exact List.pairwise_of_forall_mem_list fun s hs t ht => .inr (.inr (by rw [(system s hs).1,(system t ht).1]; simp))
    · exact ((system t ht).2 s hs).imp id .inl

end PeLink.Meaning
