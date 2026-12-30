import MachoLinkBaldPlaces

/-! The strings that the claim cuts a section into, in the words of Bald's check of the bytes between two places. -/
namespace MachoLink.Read
open CoreLink

private def half (start : Nat → Nat) (p : Nat) (x : Nat × Nat) : Nat × Nat :=
  if x.1+1 < x.2 then (if start ((x.1+x.2)/2) ≤ p then ((x.1+x.2)/2,x.2) else (x.1,(x.1+x.2)/2)) else x

private theorem search (start : Nat → Nat) (n p : Nat) : lastBefore start n p = ((List.range' 0 (n.log2+1)).foldl (fun x _ => half start p x) (0,n)).1 := by
  have go : ∀ (m : List Nat) (x : Nat × Nat), (forIn m x fun _ (x : Nat × Nat) => (if x.1+1 < x.2 then
        if start ((x.1+x.2)/2) ≤ p then pure (ForInStep.yield ((x.1+x.2)/2,x.2)) else pure (ForInStep.yield (x.1,(x.1+x.2)/2))
      else pure (ForInStep.yield (x.1,x.2)) : Id (ForInStep (Nat × Nat)))).run = m.foldl (fun x _ => half start p x) x := by
    intro m
    induction m with
    | nil => intro x; rfl
    | cons _ m ih =>
      intro x
      rw [List.forIn_cons,List.foldl_cons,← ih]
      unfold half
      split
      · split <;> rfl
      · rfl
  unfold lastBefore
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  simp [← go]

/-- The bounds close in on the answer, and each round halves the distance. -/
private theorem closes {start : Nat → Nat} {n p : Nat} : ∀ (m : List Nat) (x : Nat × Nat), x.1 < x.2 → x.2 ≤ n → start x.1 ≤ p → (x.2 < n → p < start x.2) →
    x.2-x.1 ≤ 2^m.length → let y := m.foldl (fun x _ => half start p x) x
      y.2 = y.1+1 ∧ y.2 ≤ n ∧ start y.1 ≤ p ∧ (y.2 < n → p < start y.2) := by
  intro m
  induction m with
  | nil => intro x a b c d e; exact ⟨by simp at e ⊢; omega,b,c,d⟩
  | cons _ m ih =>
    intro x a b c d e
    rw [List.length_cons,Nat.pow_succ] at e
    generalize 2^m.length = w at e ih
    rw [List.foldl_cons]
    by_cases h : x.1+1 < x.2
    · by_cases g : start ((x.1+x.2)/2) ≤ p
      · rw [show half start p x = ((x.1+x.2)/2,x.2) by simp [half,h,g]]
        exact ih _ (by simp only; omega) b g d (by simp only; omega)
      · rw [show half start p x = (x.1,(x.1+x.2)/2) by simp [half,h,g]]
        exact ih _ (by simp only; omega) (by simp only; omega) c (fun _ => by simp only; omega) (by simp only; omega)
    · rw [show half start p x = x by simp [half,h]]
      exact ih x a b c d (by omega)

/-- **The last start that isn't after a place**, if the first one isn't. -/
private theorem lastBefore_is {start : Nat → Nat} {n p : Nat} (some_ : 0 < n) (first : start 0 ≤ p) :
    lastBefore start n p < n ∧ start (lastBefore start n p) ≤ p ∧ (lastBefore start n p+1 < n → p < start (lastBefore start n p+1)) := by
  rw [search]
  have := closes (start := start) (n := n) (p := p) (List.range' 0 (n.log2+1)) (0,n) some_ (Nat.le_refl _) first (fun h => absurd h (Nat.lt_irrefl _))
    (by simp only [List.length_range']; exact Nat.le_of_lt Nat.lt_log2_self)
  obtain ⟨a,b,c,d⟩ := this
  rw [a] at b d
  exact ⟨b,c,d⟩

/-- Atoms that cover a section come one after another. -/
theorem tiles_order {size : Nat} : ∀ {ps : List (Nat × Nat)} {p : Nat}, Tiles size p ps → ∀ {i j : Nat} {x y : Nat × Nat}, i < j → ps[i]? = some x → ps[j]? = some y →
    x.1+x.2 ≤ y.1
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | q :: ps, p, t, i, j, x, y, lt, at_, at' => by
    have low : ∀ {ps : List (Nat × Nat)} {p : Nat}, Tiles size p ps → ∀ y ∈ ps, p ≤ y.1 := by
      intro ps
      induction ps with
      | nil => intro _ _ _ h; cases h
      | cons q ps ih =>
        intro p t y mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.le_of_eq t.1.symm
        · have := ih t.2 y mem; omega
    cases j with
    | zero => omega
    | succ j =>
      rw [List.getElem?_cons_succ] at at'
      cases i with
      | zero =>
        cases at_
        have := low t.2 y (List.mem_of_getElem? at')
        have := t.1; omega
      | succ i => exact tiles_order t.2 (Nat.lt_of_succ_lt_succ lt) (by simpa using at_) at'

/-- Atoms are in their section. -/
theorem tiles_in {size : Nat} : ∀ {ps : List (Nat × Nat)} {p : Nat}, Tiles size p ps → ∀ {x : Nat × Nat}, x ∈ ps → p ≤ x.1 ∧ x.1+x.2 ≤ size
  | q :: ps, p, h, x, mem => by
    have last : ∀ {ps : List (Nat × Nat)} {p : Nat}, Tiles size p ps → p ≤ size := by
      intro ps
      induction ps with
      | nil => intro _ h; exact Nat.le_of_eq h
      | cons q ps ih => intro p h; have := ih h.2; omega
    rcases List.mem_cons.mp mem with rfl | mem
    · have := last h.2; have := h.1; omega
    · have := tiles_in h.2 mem; omega

/-- Each place of a section is in one of its atoms. -/
theorem tiles_cover {size : Nat} : ∀ {ps : List (Nat × Nat)} {p t : Nat}, Tiles size p ps → p ≤ t → t < size → ∃ (i : Nat) (x : Nat × Nat), ps[i]? = some x ∧ x.1 ≤ t ∧ t < x.1+x.2
  | [], p, t, h, a, b => by have : p = size := h; omega
  | q :: ps, p, t, h, a, b => by
    by_cases here : t < q.1+q.2
    · exact ⟨0,q,rfl,by have := h.1; omega,here⟩
    · obtain ⟨i,x,at_,in_⟩ := tiles_cover h.2 (by have := h.1; omega) b
      exact ⟨i+1,x,by simpa using at_,in_⟩

/-- **An address is in the atom that `atomAt` says.** -/
theorem atomAt_is {size : Nat} {atoms : Array Atom} (tiles : Tiles size 0 (atoms.toList.map fun a => (a.start,a.size))) {k t : Nat} {a : Atom}
    (at_ : atoms[k]? = some a) (low : a.start ≤ t) (high : t < a.start+a.size) : atomAt atoms t = some k := by
  have order {i j : Nat} {x y : Atom} (lt : i < j) (hx : atoms[i]? = some x) (hy : atoms[j]? = some y) : x.start+x.size ≤ y.start :=
    tiles_order tiles lt (x := (x.start,x.size)) (y := (y.start,y.size)) (by simp [hx]) (by simp [hy])
  obtain ⟨k_in,is⟩ := Array.getElem?_eq_some_iff.mp at_
  have get {i : Nat} (h : i < atoms.size) : atoms[i]? = some atoms[i]! := by simp [h]
  have first : atoms[0]!.start ≤ t := by
    by_cases zero : k = 0
    · subst zero; rw [Option.some.inj ((get k_in).symm.trans at_)]; exact low
    · have := order (Nat.pos_of_ne_zero zero) (get (by omega)) at_; omega
  obtain ⟨m_in,le,next⟩ := lastBefore_is (start := (atoms[·]!.start)) (n := atoms.size) (p := t) (by omega) first
  generalize m_is : lastBefore (atoms[·]!.start) atoms.size t = m at m_in le next
  have : m = k := by
    rcases Nat.lt_trichotomy m k with lt | eq | gt
    · have := next (by omega)
      rcases Nat.eq_or_lt_of_le lt with e | lt
      · have e : m+1 = k := e
        rw [e,Option.some.inj ((get k_in).symm.trans at_)] at this; omega
      · have := order lt (get (Nat.lt_trans lt k_in)) at_
        rw [Nat.succ_eq_add_one] at this; omega
    · exact eq
    · have := order gt at_ (get m_in); omega
  subst this
  unfold atomAt
  rw [m_is]
  simp only [at_]
  rw [ite_eq_left ⟨low,Nat.le_of_lt high⟩]

/-- What `pieces` makes starts and ends at cuts, or where the section does, and has none in between. -/
theorem pieces_are {cs : List Nat} (sorted : cs.Pairwise (· ≤ ·)) {size p : Nat} (fits : p < size) {x : Nat × Nat} (mem : x ∈ pieces size p cs) :
    p ≤ x.1 ∧ 0 < x.2 ∧ x.1+x.2 ≤ size ∧ (x.1 = p ∨ x.1 ∈ cs) ∧ (x.1+x.2 = size ∨ x.1+x.2 ∈ cs) ∧ ∀ c ∈ cs, ¬(x.1 < c ∧ c < x.1+x.2) := by
  induction cs generalizing p with
  | nil =>
    simp only [pieces,List.mem_singleton] at mem
    subst mem
    exact ⟨Nat.le_refl _,by simp; omega,by simp; omega,.inl rfl,.inl (by simp; omega),nofun⟩
  | cons c cs ih =>
    rw [List.pairwise_cons] at sorted
    simp only [pieces] at mem
    split at mem
    · rename_i here
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨Nat.le_refl _,by simp; omega,by simp; omega,.inl rfl,.inr (by simp; omega),fun d d_in => ?_⟩
        rcases List.mem_cons.mp d_in with rfl | d_in
        · simp; omega
        · have := sorted.1 d d_in; simp; omega
      · obtain ⟨a,b,g,d,e,h⟩ := ih sorted.2 here.2 mem
        refine ⟨by omega,b,g,.inr (d.elim (fun d => d ▸ List.mem_cons_self) (List.mem_cons_of_mem _)),e.imp id (List.mem_cons_of_mem _),fun d d_in => ?_⟩
        rcases List.mem_cons.mp d_in with rfl | d_in
        · omega
        · exact h d d_in
    · rename_i here
      obtain ⟨a,b,g,d,e,h⟩ := ih sorted.2 fits mem
      refine ⟨a,b,g,d.imp id (List.mem_cons_of_mem _),e.imp id (List.mem_cons_of_mem _),fun d d_in => ?_⟩
      rcases List.mem_cons.mp d_in with rfl | d_in
      · omega
      · exact h d d_in

/-- **One string.** It ends with its only NUL, and starts after another or with the section. -/
theorem string_is {f : ObjectFile} {index : Nat} {s : Section} {rows : Array Nat} {atoms : Array Atom} (h : divide f index s rows = .ok atoms)
    (strings : s.flags%256 = 2) (some_ : 0 < s.size) {k : Nat} {x : Atom} (at_ : atoms[k]? = some x) :
    0 < x.size ∧ x.start+x.size ≤ s.size ∧ (x.start = 0 ∨ s.data.get! (x.start-1) = 0) ∧ s.data.get! (x.start+x.size-1) = 0 ∧
      ∀ i, x.start ≤ i → i+1 < x.start+x.size → s.data.get! i ≠ 0 := by
  have filled : zeroFilled s.flags = false := by simp [zeroFilled,strings]
  obtain ⟨cuts,cut,h⟩ := bind_ok.mp h
  obtain ⟨fixups,_,h⟩ := bind_ok.mp h
  cases h
  -- Its cuts are after the NULs.
  obtain ⟨last,rfl⟩ : s.data.get! (s.size-1) = 0 ∧ cuts = (List.range s.size).filterMap fun i => if s.data.get! i == 0 then some (i+1) else none := by
    simp only [cutsOf,recordCuts,filled,strings,bind,Except.bind,pure,Except.pure,require] at cut
    by_cases last : (s.size == 0 || s.data.get! (s.size-1) == 0) = true
    · simp only [last] at cut
      have : s.data.get! (s.size-1) = 0 := by simpa [show s.size ≠ 0 by omega] using last
      exact ⟨this,by simpa using cut.symm⟩
    · simp [last] at cut
  have sorted : ((List.range s.size).filterMap fun i => if s.data.get! i == 0 then some (i+1) else none).Pairwise (· ≤ ·) := by
    refine List.Pairwise.filterMap _ (R := (· < ·)) (fun a b lt c hc d hd => ?_) List.pairwise_lt_range
    split at hc <;> simp at hc
    split at hd <;> simp at hd
    omega
  have isCut (c : Nat) : c ∈ ((List.range s.size).filterMap fun i => if s.data.get! i == 0 then some (i+1) else none) ↔
      ∃ i < s.size, s.data.get! i = 0 ∧ c = i+1 := by
    simp only [List.mem_filterMap,List.mem_range]
    constructor
    · rintro ⟨i,lt,h⟩
      split at h <;> simp at h
      exact ⟨i,lt,by simp_all,h.symm⟩
    · rintro ⟨i,lt,zero,rfl⟩
      exact ⟨i,lt,by simp [zero]⟩
  simp only [Array.getElem?_mapIdx,Option.map_eq_some_iff] at at_
  obtain ⟨part,part_at,rfl⟩ := at_
  rw [List.getElem?_toArray] at part_at
  have mem := List.mem_of_getElem? part_at
  obtain ⟨_,pos,le,first,end_,none_⟩ := pieces_are sorted some_ mem
  refine ⟨pos,le,?_,?_,fun i low high zero => ?_⟩
  · rcases first with first | first
    · exact .inl first
    · obtain ⟨i,_,zero,is⟩ := (isCut _).mp first
      right; simp only [is]; simpa using zero
  · rcases end_ with end_ | end_
    · simp only [end_]; exact last
    · obtain ⟨i,_,zero,is⟩ := (isCut _).mp end_
      simp only [is]; simpa using zero
  · simp only at low high
    exact none_ (i+1) ((isCut _).mpr ⟨i,by omega,zero,rfl⟩) ⟨by omega,high⟩

/-- **Where an atom starts** in a section that isn't cut into records: with it, or at a symbol that divides it. No other such symbol is inside. -/
theorem atom_starts {f : ObjectFile} {index : Nat} {s : Section} {rows : Array Nat} {atoms : Array Atom} (h : divide f index s rows = .ok atoms)
    (records : recordCuts s = .ok none) (some_ : 0 < s.size) {k : Nat} {x : Atom} (at_ : atoms[k]? = some x) :
    (x.start = 0 ∨ f.atoms = true ∧ ∃ i ∈ rows, Symbol.divides f.symbols[i]! = true ∧ f.symbols[i]!.value-s.address = x.start) ∧
      (f.atoms = true → ∀ i ∈ rows, Symbol.divides f.symbols[i]! = true → ¬(x.start < f.symbols[i]!.value-s.address ∧ f.symbols[i]!.value-s.address < x.start+x.size)) := by
  obtain ⟨cuts,cut,h⟩ := bind_ok.mp h
  obtain ⟨fixups,_,h⟩ := bind_ok.mp h
  cases h
  simp only [Array.getElem?_mapIdx,Option.map_eq_some_iff] at at_
  obtain ⟨part,part_at,rfl⟩ := at_
  rw [List.getElem?_toArray] at part_at
  have mem := List.mem_of_getElem? part_at
  simp only [cutsOf,records,bind,Except.bind,pure,Except.pure] at cut
  by_cases atoms_ : f.atoms = true
  · simp only [atoms_,Bool.not_true,Bool.false_eq_true,ite_false] at cut
    have cut := Except.ok.inj cut
    have isCut (c : Nat) : c ∈ cuts ↔ ∃ i ∈ rows, Symbol.divides f.symbols[i]! = true ∧ f.symbols[i]!.value-s.address = c := by
      rw [← cut,List.mem_mergeSort]
      simp [and_assoc]
    have sorted : cuts.Pairwise (· ≤ ·) := by
      rw [← cut]
      exact (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) (fun _ _ _ a b => by simp at *; omega) (fun _ _ => by simp; omega) _).imp (by simp)
    obtain ⟨_,_,_,first,_,none_⟩ := pieces_are sorted some_ mem
    exact ⟨first.imp id fun h => ⟨atoms_,(isCut _).mp h⟩,fun _ i i_in divides => none_ _ ((isCut _).mpr ⟨i,i_in,divides,rfl⟩)⟩
  · have atoms_ : f.atoms = false := by simpa using atoms_
    simp only [atoms_,Bool.not_false,ite_true] at cut
    cases cut
    obtain ⟨_,_,_,first,_⟩ := pieces_are List.Pairwise.nil some_ mem
    exact ⟨first.imp id nofun,fun h => by simp [atoms_] at h⟩

/-- Between two places of a section, only the last byte before the second may be a NUL. -/
def Joined (data : ByteArray) (a t : Nat) : Prop :=
  if t < a then ∀ i, t ≤ i → i < a → data.get! i ≠ 0 else ∀ i, a ≤ i → i < t-1 → data.get! i ≠ 0

/-- **The end of a string.** Two places are in one string, or the second is at its end, if only the last byte before the second may be a NUL. -/
theorem string_same {f : ObjectFile} {index : Nat} {s : Section} {rows : Array Nat} {atoms : Array Atom} (h : divide f index s rows = .ok atoms)
    (strings : s.flags%256 = 2) (some_ : 0 < s.size) {k : Nat} {x : Atom} (at_ : atoms[k]? = some x) {a t : Nat} (low : x.start ≤ a)
    (high : a < x.start+x.size) (_inside : t ≤ s.size) :
    x.start ≤ t ∧ t ≤ x.start+x.size ↔ Joined s.data a t := by
  unfold Joined
  obtain ⟨pos,le,first,last,none_⟩ := string_is h strings some_ at_
  constructor
  · rintro ⟨from_,to_⟩
    split
    · exact fun i one two => none_ i (by omega) (by omega)
    · exact fun i one two => none_ i (by omega) (by omega)
  · intro joined
    split at joined
    · refine ⟨?_,by omega⟩
      refine Decidable.byContradiction fun before => ?_
      rcases first with first | first
      · omega
      · exact joined (x.start-1) (by omega) (by omega) first
    · refine ⟨by omega,?_⟩
      refine Decidable.byContradiction fun beyond => ?_
      exact joined (x.start+x.size-1) (by omega) (by omega) last

end MachoLink.Read

namespace MachoLink.Bald
open CoreLink Read

/-- **How `Pieces.make` numbers the atoms** of section `k` of file `f`. -/
structure Numbered (x : Pieces) (r : Resolved) (f k : Nat) (s : Section) (atoms : Array Atom) (first : Nat) : Prop where
  at_ : (r.files[f]?).bind (·.sections[k]?) = some s
  held : (x.atoms[f]?).bind (·[k]?) = some atoms
  from_ : ((x.first[f]?).bind (·[k]?)).join = some first
  divided : ∃ file rows, Read.divide file k s rows = .ok atoms
  sizes : ∀ (i : Nat) (a : Atom), atoms[i]? = some a → x.all[first+i]!.size = a.size

variable {x : Pieces} {r : Resolved} {f k : Nat} {s : Section} {atoms : Array Atom} {first : Nat}

theorem locate_is (n : Numbered x r f k s atoms first) (t : Nat) : x.locate r f k t = if t < s.address then none else
    (atomAt atoms (t-s.address)).bind fun i => atoms[i]?.map fun a => (first+i,t-s.address-a.start) := by
  obtain ⟨file,hf,hs⟩ := Option.bind_eq_some_iff.mp n.at_
  obtain ⟨cuts,ha,hc⟩ := Option.bind_eq_some_iff.mp n.held
  obtain ⟨start,hb,hd⟩ := Option.bind_eq_some_iff.mp (show (x.first[f]?).bind (fun y => (y[k]?).join) = some first by
    have := n.from_
    cases e : x.first[f]? <;> rw [e] at this <;> first | exact this | simp at this)
  unfold Pieces.locate
  simp only [hf,hs,ha,hc,hb,hd,Option.bind_eq_bind,Option.bind_some]
  split
  · simp
  · cases atomAt atoms (t-s.address) with
    | none => rfl
    | some i => cases e : atoms[i]? <;> simp [e]

variable {file : ObjectFile} {j : Nat} {y : Symbol}

/-- The symbol of a string whose offsets can lead to others. -/
structure Counted (r : Resolved) (f k : Nat) (s : Section) (file : ObjectFile) (j : Nat) (y : Symbol) : Prop where
  held : r.files[f]? = some file
  symbol : file.symbols[j]? = some y
  location : y.location = .inside k
  strings : s.flags%256 = 2
  own : (y.external && (file.arch == .x64 || y.desc &&& 0x80 != 0)) = false
  low : s.address ≤ y.value
  high : y.value < s.address+s.size

private theorem string_ (n : Numbered x r f k s atoms first) (c : Counted r f k s file j y) : ∃ i a, atoms[i]? = some a ∧
    a.start ≤ y.value-s.address ∧ y.value-s.address < a.start+a.size ∧ ∀ addend, x.string r f j addend =
      if addend = 0 ∨ ((y.value : Int)-s.address-a.start+addend = a.size) then some (first+i,some (first+i,((y.value : Int)-s.address-a.start+addend).toNat))
      else some (first+i,if (y.value : Int)+addend < 0 then none else x.locate r f k ((y.value : Int)+addend).toNat) := by
  obtain ⟨object,rows,divided⟩ := n.divided
  have tiles := divide_tiles divided
  have low := c.low
  have high := c.high
  obtain ⟨i,q,q_at,from_,to_⟩ := tiles_cover tiles (Nat.zero_le _) (show y.value-s.address < s.size by omega)
  rw [List.getElem?_map,Option.map_eq_some_iff] at q_at
  obtain ⟨a,a_at,rfl⟩ := q_at
  rw [Array.getElem?_toList] at a_at
  refine ⟨i,a,a_at,from_,to_,fun addend => ?_⟩
  have own : x.locate r f k y.value = some (first+i,y.value-s.address-a.start) := by
    rw [locate_is n,ite_eq_right (by omega),atomAt_is tiles a_at from_ to_]
    simp [a_at]
  obtain ⟨file',hf,hs⟩ := Option.bind_eq_some_iff.mp n.at_
  rw [c.held] at hf
  cases hf
  have off : ((y.value-s.address-a.start : Nat) : Int) = (y.value : Int)-s.address-a.start := by simp only at from_; omega
  have type : isStrings s = true := by simp [isStrings,Section.type,c.strings]
  unfold Pieces.string
  simp only [c.held,c.symbol,c.location,hs,own,c.own,type,off,n.sizes i a a_at,Option.bind_eq_bind,Option.bind_some,Bool.not_true,Bool.false_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  rfl

/-- **An offset stays in its string** if only the last byte in between may be a NUL. -/
theorem stays_joined (n : Numbered x r f k s atoms first) (c : Counted r f k s file j y) (addend : Int) :
    x.stays r f j addend = true ↔ s.address ≤ y.value+addend ∧ y.value+addend ≤ s.address+s.size ∧
      Joined s.data (y.value-s.address) (y.value+addend-s.address).toNat := by
  obtain ⟨object,rows,divided⟩ := n.divided
  obtain ⟨i,a,a_at,from_,to_,is⟩ := string_ n c
  have low := c.low
  have high := c.high
  have some_ : 0 < s.size := by omega
  have inside : a.start+a.size ≤ s.size := (string_is divided c.strings some_ a_at).2.1
  -- In the atom or at its end.
  have near : x.stays r f j addend = true ↔ (s.address+a.start : Int) ≤ y.value+addend ∧ y.value+addend ≤ s.address+a.start+a.size := by
    unfold Pieces.stays
    rw [is]
    split
    · rename_i h
      simp only [Option.any_some,beq_self_eq_true,true_iff]
      rcases h with rfl | h <;> omega
    · rename_i h
      rw [not_or] at h
      simp only [Option.any_some]
      by_cases before : (y.value : Int)+addend < 0
      · simp only [before,ite_true,Option.any_none,Bool.false_eq_true,false_iff]; omega
      · obtain ⟨t,ht⟩ : ∃ t : Nat, (y.value : Int)+addend = t := ⟨((y.value : Int)+addend).toNat,by omega⟩
        have positive : ¬(t : Int) < 0 := by omega
        simp only [ht,positive,ite_false,Int.toNat_natCast,locate_is n]
        by_cases out : t < s.address
        · simp only [out,ite_true,Option.any_none,Bool.false_eq_true,false_iff]; omega
        · simp only [out,ite_false]
          constructor
          · intro same
            cases found : atomAt atoms (t-s.address) with
            | none => simp [found] at same
            | some m =>
              obtain ⟨b,b_at,b1,b2⟩ := atomAt_contains found
              have : m = i := by simpa [found,b_at] using same
              subst this
              cases Option.some.inj (a_at.symm.trans b_at)
              omega
          · rintro ⟨one,two⟩
            have := atomAt_is (divide_tiles divided) a_at (t := t-s.address) (by omega) (by omega)
            simp [this,a_at]
  rw [near]
  constructor
  · rintro ⟨one,two⟩
    refine ⟨by omega,by omega,?_⟩
    exact (string_same divided c.strings some_ a_at from_ to_ (by omega)).mp ⟨by omega,by omega⟩
  · rintro ⟨one,two,joined⟩
    have := (string_same divided c.strings some_ a_at from_ to_ (by omega)).mpr joined
    omega

/-- An offset that leaves it leads to the string with the place. -/
theorem other_locate (n : Numbered x r f k s atoms first) (c : Counted r f k s file j y) {addend : Int} (leaves : x.stays r f j addend = false) :
    x.other r f j addend = if (y.value : Int)+addend < 0 then none else x.locate r f k ((y.value : Int)+addend).toNat := by
  obtain ⟨i,a,_,_,_,is⟩ := string_ n c
  unfold Pieces.stays at leaves
  unfold Pieces.other
  rw [is] at leaves ⊢
  split at leaves
  · simp at leaves
  · rename_i h
    simp only [h,ite_false,Option.bind_eq_bind,Option.bind_some]
    simp only [Option.any_some] at leaves
    generalize (if (y.value : Int)+addend < 0 then none else x.locate r f k ((y.value : Int)+addend).toNat) = to at leaves ⊢
    cases to with
    | none => rfl
    | some to =>
      simp only [Option.any_some] at leaves
      simpa using leaves

#print axioms Read.atomAt_is
#print axioms Read.atom_starts
#print axioms Read.string_is
#print axioms Read.string_same
#print axioms stays_joined
#print axioms other_locate

end MachoLink.Bald
