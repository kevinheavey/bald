import MachoLinkRecords

/-! Where `Pieces.make` puts the atoms of each file. -/
namespace MachoLink.Pieces
open CoreLink Std Read

/-- Atom `a` of section `s`, which is number `k` in file `file`. -/
def ofAtom (file k : Nat) (s : Section) (a : Atom) : Piece :=
  ⟨some file,k,s.segment,s.name,s.flags,if s.type == 0x13 then max s.align 8 else if Read.isFrames s then 1 else s.align,a.start,s.address+a.start,a.size,
    if Read.zeroFilled s.flags then .empty else s.data.extract a.start (a.start+a.size),a.fixups,a.symbols⟩

/-- Sections that have no pieces in the output. -/
def leftOut (r : Resolved) (file : Nat) (s : Section) : Bool := s.dropped || isInfo s && r.made != some file

/-- Section `k` of a file: its atoms follow each other from `first` on. -/
def Placed (all : Array Piece) (r : Resolved) (file k : Nat) (s : Section) (atoms : Array Atom) (first : Option Nat) : Prop :=
  if leftOut r file s = true then first = none else ∃ n, first = some n ∧ ∀ (j : Nat) (a : Atom), atoms[j]? = some a → all[n+j]? = some (ofAtom file k s a)

/-- What a file has. -/
structure Laid (x : Pieces) (r : Resolved) (file : Nat) : Prop where
  all : ∃ (atoms : Array (Array Atom)) (first : Array (Option Nat)), (r.files[file]!).divide = .ok atoms ∧ x.atoms[file]? = some atoms ∧ x.first[file]? = some first ∧
    first.size = (r.files[file]!).sections.size ∧ ∀ (k : Nat), k < (r.files[file]!).sections.size → ∃ o, first[k]? = some o ∧ Placed x.all r file k (r.files[file]!).sections[k]! atoms[k]! o

theorem Placed.grow {all all' : Array Piece} {r : Resolved} {file k : Nat} {s : Section} {atoms : Array Atom} {first : Option Nat} (h : Placed all r file k s atoms first)
    (keeps : ∀ (i : Nat) (p : Piece), all[i]? = some p → all'[i]? = some p) : Placed all' r file k s atoms first := by
  unfold Placed at h ⊢
  split
  · next out => rw [ite_eq_left out] at h; exact h
  · next out =>
    rw [ite_eq_right out] at h
    obtain ⟨n,is,each_⟩ := h
    exact ⟨n,is,fun j a at_ => keeps _ _ (each_ j a at_)⟩

theorem Laid.grow {x y : Pieces} {r : Resolved} {file : Nat} (h : Laid x r file) (atoms : ∀ (i : Nat) a, x.atoms[i]? = some a → y.atoms[i]? = some a)
    (first : ∀ (i : Nat) a, x.first[i]? = some a → y.first[i]? = some a) (keeps : ∀ (i : Nat) (p : Piece), x.all[i]? = some p → y.all[i]? = some p) : Laid y r file := by
  obtain ⟨as,fs,run,a,f,size,each_⟩ := h.all
  exact ⟨as,fs,run,atoms _ _ a,first _ _ f,size,fun k h => by obtain ⟨o,at_,p⟩ := each_ k h; exact ⟨o,at_,p.grow keeps⟩⟩

private theorem kept_push {α : Type} {a : Array α} {b : α} (i : Nat) (x : α) (h : a[i]? = some x) : (a.push b)[i]? = some x := by
  have lt := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push_lt lt]; exact (Array.getElem?_eq_getElem lt).symm.trans h

/-- **Where the pieces are.** -/
theorem laid {r : Resolved} {x : Pieces} (run : make r = .ok x) : ∀ file, file < r.files.size → Laid x r file := by
  unfold make at run
  obtain ⟨x0,one_,run⟩ := bind_ok.mp run
  obtain ⟨x1,two,run⟩ := bind_ok.mp run
  obtain ⟨x2,three,run⟩ := bind_ok.mp run
  cases run
  have start := range_loop (I := fun n (y : Pieces) => y.atoms.size = n ∧ y.first.size = n ∧ ∀ file, file < n → Laid y r file) (fun file lt y z now one => by
    obtain ⟨as,fs,each_⟩ := now
    obtain ⟨_,_,one⟩ := bind_ok.mp one
    obtain ⟨atoms,divide,one⟩ := bind_ok.mp one
    obtain ⟨⟨all,first⟩,inner,one⟩ := bind_ok.mp one
    cases one
    have := range_loop (I := fun n (s : Array Piece × Array (Option Nat)) => s.2.size = n ∧ (∀ (i : Nat) (p : Piece), y.all[i]? = some p → s.1[i]? = some p) ∧
        ∀ k, k < n → ∃ o, s.2[k]? = some o ∧ Placed s.1 r file k (r.files[file]!).sections[k]! atoms[k]! o) (fun k _ s z now one => by
      obtain ⟨all,first⟩ := s
      obtain ⟨size,keeps,each_⟩ := now
      simp only at size keeps each_ one
      -- The new section has number `k`, and the others stay.
      have ends : ∀ (all' : Array Piece) (o : Option Nat), (∀ (i : Nat) (p : Piece), all[i]? = some p → all'[i]? = some p) →
          Placed all' r file k (r.files[file]!).sections[k]! atoms[k]! o → (first.push o).size = k+1 ∧ (∀ (i : Nat) (p : Piece), y.all[i]? = some p → all'[i]? = some p) ∧
            ∀ j, j < k+1 → ∃ q, (first.push o)[j]? = some q ∧ Placed all' r file j (r.files[file]!).sections[j]! atoms[j]! q := by
        intro all' o more placed
        refine ⟨by simp [size],fun i p h => more i p (keeps i p h),fun j lt => ?_⟩
        by_cases old : j < k
        · obtain ⟨q,at_,h⟩ := each_ j old
          exact ⟨q,kept_push _ _ at_,h.grow more⟩
        · obtain rfl : j = k := by omega
          exact ⟨o,by simp only [← size]; simp,placed⟩
      split at one
      · next out =>
        have out : leftOut r file (r.files[file]!).sections[k]! = true := out
        cases one
        exact ⟨_,rfl,ends all none (fun _ _ h => h) (by unfold Placed; rw [ite_eq_left out])⟩
      · next out =>
        have out : ¬ leftOut r file (r.files[file]!).sections[k]! = true := out
        obtain ⟨all',loop,one⟩ := bind_ok.mp one
        cases one
        rw [← Array.forIn_toList] at loop
        have := list_loop (I := fun n (a' : Array Piece) => a'.size = all.size+n ∧ (∀ (i : Nat) (p : Piece), all[i]? = some p → a'[i]? = some p) ∧
            ∀ (j : Nat) (a : Atom), j < n → atoms[k]!.toList[j]? = some a → a'[all.size+j]? = some (ofAtom file k (r.files[file]!).sections[k]! a)) _ 0 _ _
          (fun i h b z now one => by
            simp only [Nat.zero_add] at now ⊢
            obtain ⟨size',keeps',each'⟩ := now
            cases one
            refine ⟨_,rfl,by simp [size']; omega,fun j p at_ => kept_push _ _ (keeps' j p at_),fun j a lt at_ => ?_⟩
            by_cases old : j < i
            · exact kept_push _ _ (each' j a old at_)
            · obtain rfl : j = i := by omega
              rw [List.getElem?_eq_getElem h] at at_
              cases at_
              simp only [← size']
              rw [Array.getElem?_push_size]; rfl) ⟨rfl,fun _ _ h => h,fun j a h => by omega⟩ loop
        obtain ⟨_,more,put⟩ := this
        refine ⟨_,rfl,ends all' (some all.size) more ?_⟩
        unfold Placed
        rw [ite_eq_right out]
        refine ⟨_,rfl,fun j a at_ => put j a ?_ (by simpa using at_)⟩
        have := (Array.getElem?_eq_some_iff.mp at_).1
        simpa using this) ⟨rfl,fun _ _ h => h,fun k h => by omega⟩ inner
    obtain ⟨size,keeps,placed⟩ := this
    refine ⟨_,rfl,by simp [as],by simp [fs],fun g lt => ?_⟩
    by_cases old : g < file
    · exact (each_ g old).grow (fun i a h => kept_push i a h) (fun i a h => kept_push i a h) keeps
    · obtain rfl : g = file := by omega
      refine ⟨atoms,first,divide,?_,?_,size,placed⟩
      · simp only [← as]; simp
      · simp only [← fs]; simp) ⟨rfl,rfl,fun f h => by omega⟩ one_
  have middle : ∀ file, file < r.files.size → Laid x1 r file := by
    rw [← Array.forIn_toList] at two
    refine list_loop (fun _ (y : Pieces) => ∀ file, file < r.files.size → Laid y r file) _ 0 _ _ (fun i _ y z now one => ?_) start.2.2 two
    split at one
    · cases one
      exact ⟨_,rfl,fun f lt => (now f lt).grow (fun _ _ h => h) (fun _ _ h => h) fun i p h => kept_push _ _ h⟩
    · cases one; exact ⟨_,rfl,now⟩
  refine range_loop (I := fun _ (y : Pieces) => ∀ file, file < r.files.size → Laid y r file) (fun i _ y z now one => ?_) middle three
  obtain ⟨_,_,one⟩ := bind_ok.mp one
  obtain ⟨_,_,one⟩ := bind_ok.mp one
  obtain ⟨_,_,one⟩ := bind_ok.mp one
  cases one
  exact ⟨_,rfl,fun f lt => (now f lt).grow (fun _ _ h => h) (fun _ _ h => h) fun _ _ h => h⟩

private theorem go_ok {α β : Type} {f : Nat → α → Result β} : ∀ (l : List α) (acc : Array β) (out : List β), List.mapIdxM.go f l acc = .ok out →
    out.length = acc.size+l.length ∧ (∀ (i : Nat) b, acc[i]? = some b → out[i]? = some b) ∧ ∀ (i : Nat) a, l[i]? = some a → ∃ b, out[acc.size+i]? = some b ∧ f (acc.size+i) a = .ok b
  | [], acc, out, run => by
    unfold List.mapIdxM.go at run; cases run
    exact ⟨by simp,fun i b h => by simpa using h,fun i a h => by simp at h⟩
  | x :: l, acc, out, run => by
    unfold List.mapIdxM.go at run
    obtain ⟨b,one,run⟩ := bind_ok.mp run
    obtain ⟨len,keeps,each_⟩ := go_ok l _ out run
    refine ⟨by simp [len]; omega,fun i c h => keeps i c (kept_push i c h),fun i a h => ?_⟩
    cases i with
    | zero => cases h; exact ⟨b,keeps _ _ (by simp),one⟩
    | succ i =>
      obtain ⟨c,at_,run⟩ := each_ i a (by simpa using h)
      simp only [Array.size_push] at at_ run
      rw [show acc.size+1+i = acc.size+(i+1) by omega] at at_ run
      exact ⟨c,at_,run⟩

/-- Each section of a file is divided by itself. -/
theorem divided_file {f : ObjectFile} {atoms : Array (Array Atom)} (run : f.divide = .ok atoms) : atoms.size = f.sections.size ∧
    ∀ (k : Nat) (s : Section), f.sections[k]? = some s → ∃ as rows, atoms[k]? = some as ∧ Read.divide f k s rows = .ok as := by
  unfold ObjectFile.divide at run
  have run := label_ok.mp run
  obtain ⟨rows,_,run⟩ := bind_ok.mp run
  have list : (f.sections.toList.mapIdxM fun i s => label s!"{s.segment},{s.name}" (Read.divide f i s rows[i]!)) = .ok atoms.toList := by
    rw [← Array.toList_mapIdxM,run]; rfl
  obtain ⟨len,-,each_⟩ := go_ok _ #[] _ list
  refine ⟨by simpa using len,fun k s h => ?_⟩
  obtain ⟨as,at_,one⟩ := each_ k s (by simpa using h)
  simp only [List.size_toArray,List.length_nil,Nat.zero_add] at at_ one
  exact ⟨as,_,by simpa using at_,label_ok.mp one⟩

#print axioms laid

end MachoLink.Pieces
