import MachoLinkBaldPieces

/-! The offsets at which Bald cuts sections, against the Lean linker's. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink Read

/-- `__cfstring` of Objective-C and Swift: records of 32 bytes. -/
def stringObjects (s : Section) : Prop := s.segment = "__DATA" ∧ s.name = "__cfstring" ∧ zeroFilled s.flags = false

/-- An offset that Bald proposes for section `k`. -/
inductive Proposed (h : Held) (k c : Nat) : Prop
  /-- Between two numbers. -/
  | number {s w} (at_ : h.sections[k]? = some s) (kind : (s.flags % 256,w) ∈ [(3,4),(4,8),(0xe,16)]) (step : w ∣ c) (inside : c ≤ s.size)
  /-- After the end of a string, or at the end of the section. -/
  | string {s} (at_ : h.sections[k]? = some s) (kind : s.flags % 256 = 2) (low : 0 < c) (inside : c ≤ s.size) (ends : c < s.size → s.data.data[c-1]? = some 0)
  | object {s} (at_ : h.sections[k]? = some s) (kind : s.flags % 256 ∉ [2,3,4,0xe]) (which : stringObjects s) (step : 32 ∣ c) (inside : c ≤ s.size)
  /-- Where a symbol is, in a section without records. -/
  | symbol {s} {r : Row} {i : Nat} (at_ : h.sections[k]? = some s) (row : h.rows[i]? = some r) (plain : r.stab = false) (kind : r.kind = 0xe) (divides : r.desc &&& 0x200 = 0) (sect : k = r.sect-1)
      (low : s.address ≤ r.value) (place : c = r.value-s.address) (inside : c ≤ s.size) (other : s.flags % 256 ∉ [2,3,4,0xe]) (not : ¬stringObjects s)

theorem Proposed.inside {h : Held} {k c : Nat} (p : Proposed h k c) (s : Section) (at_ : h.sections[k]? = some s) : c ≤ s.size := by
  cases p with
  | number a _ _ le | string a _ _ le _ | object a _ _ _ le | symbol a _ _ _ _ _ _ _ le _ _ => rw [a] at at_; cases at_; exact le

/-- A zero-filled section so large that Bald places its symbols one by one, also in an object whose sections can't be divided. -/
def large (s : Section) : Prop := zeroFilled s.flags = true ∧ 2^31-1 < s.size

/-- What Bald makes sure of before it cuts a section. -/
structure Cuttable (h : Held) (s : Section) : Prop where
  pointers : s.flags % 256 ≠ 5
  linker : s.segment ≠ "__LD"
  frames : s.name ≠ "__eh_frame"
  atoms : h.atoms = true ∨ large s ∨ s.flags % 256 ∈ [2,3,4,0xe]

/-- An atom of section `k` starts at `c`. -/
def Starts (atoms : Array (Array Atom)) (k c : Nat) : Prop := ∃ as a, atoms[k]? = some as ∧ a ∈ as ∧ a.start = c

theorem mapped {α β : Type} {f : Nat → α → Result β} {xs : Array α} {ys : Array β} (h : xs.mapIdxM f = .ok ys) {k : Nat} {x : α} (hx : xs[k]? = some x) : ∃ y, ys[k]? = some y ∧ f k x = .ok y := by
  have go : ∀ (l : List α) (acc : Array β) (zs : List β), List.mapIdxM.go f l acc = .ok zs → (∀ (j : Nat) (y : β), acc[j]? = some y → zs[j]? = some y) ∧
      ∀ (j : Nat) x, l[j]? = some x → ∃ y, zs[acc.size+j]? = some y ∧ f (acc.size+j) x = .ok y := by
    intro l
    induction l with
    | nil =>
      intro acc zs h
      cases h
      exact ⟨fun j y e => by simpa using e,fun j x e => by simp at e⟩
    | cons a l ih =>
      intro acc zs h
      unfold List.mapIdxM.go at h
      obtain ⟨y,one,h⟩ := bind_ok.mp h
      obtain ⟨kept,more⟩ := ih _ _ h
      refine ⟨fun j z e => kept j z ?_,fun j x e => ?_⟩
      · have lt := (Array.getElem?_eq_some_iff.mp e).1
        rw [Array.getElem?_push,ite_eq_right (by omega)]; exact e
      · cases j with
        | zero => cases e; exact ⟨y,kept _ y (by simp),one⟩
        | succ j =>
          obtain ⟨z,a,b⟩ := more j x (by simpa using e)
          rw [Array.size_push] at a b
          exact ⟨z,by rw [show acc.size+(j+1) = acc.size+1+j by omega]; exact a,by rw [show acc.size+(j+1) = acc.size+1+j by omega]; exact b⟩
  have h2 := congrArg (fun r => Array.toList <$> r) h
  rw [Array.toList_mapIdxM] at h2
  obtain ⟨y,a,b⟩ := (go xs.toList #[] ys.toList h2).2 k x (by simpa using hx)
  simp only [List.size_toArray,List.length_nil,Nat.zero_add] at a b
  exact ⟨y,by simpa using a,b⟩

/-- Symbol `i` goes to the list of its section. -/
def file (f : ObjectFile) (rows : Array (Array Nat)) (i : Nat) : Array (Array Nat) :=
  match f.symbols[i]? with
  | some y => match y.location with
    | .inside k => rows.modify k (·.push i)
    | _ => rows
  | none => rows

theorem loop_folds {f : ObjectFile} : ∀ (l : List Nat) (rows : Array (Array Nat)) (body : (i : Nat) → i ∈ l → Array (Array Nat) → Result (ForInStep (Array (Array Nat)))),
    (∀ i m r, body i m r = .ok (.yield (file f r i))) → forIn' l rows body = .ok (l.foldl (file f) rows)
  | [], _, _, _ => rfl
  | i :: l, rows, body, step => by
    rw [List.forIn'_cons,step]
    exact loop_folds l _ _ fun j m r => step j (List.mem_cons_of_mem _ m) r

theorem filed {f : ObjectFile} {k i : Nat} {y : Symbol} (hy : f.symbols[i]? = some y) (inside : y.location = .inside k) : ∀ (l : List Nat) (rows : Array (Array Nat)), k < rows.size →
    (i ∈ l ∨ i ∈ rows[k]!) → i ∈ (l.foldl (file f) rows)[k]! := by
  intro l
  induction l with
  | nil => intro rows _ m; simpa using m
  | cons j l ih =>
    intro rows lt m
    have size : (file f rows j).size = rows.size := by
      unfold file
      repeat' split
      all_goals simp
    refine ih _ (by rw [size]; exact lt) ?_
    by_cases more : i ∈ l
    · exact .inl more
    refine .inr ?_
    have kept : i ∈ rows[k]! → i ∈ (file f rows j)[k]! := by
      intro m
      unfold file
      repeat' split
      · rename_i n _
        simp only [getElem!_def,Array.getElem?_modify] at m ⊢
        by_cases e : n = k
        · subst e
          simp [lt] at m ⊢
          exact .inl m
        · simpa [e] using m
      · exact m
      · exact m
    rcases m with m | m
    · rcases List.mem_cons.mp m with rfl | m
      · unfold file
        rw [hy]
        dsimp only
        rw [inside]
        simp only [getElem!_def,Array.getElem?_modify]
        simp [lt]
      · exact absurd m more
    · exact kept m

/-- What `divide` does with one section. -/
theorem divided {f : ObjectFile} {atoms} (h : f.divide = .ok atoms) {k : Nat} {p : Section} (hp : f.sections[k]? = some p) :
    ∃ as rows, atoms[k]? = some as ∧ Read.divide f k p rows = .ok as ∧ ∀ i y, f.symbols[i]? = some y → y.location = .inside k → i ∈ rows := by
  unfold ObjectFile.divide at h
  have h := label_ok h
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range',Std.Legacy.Range.size] at h
  obtain ⟨rows,loop_,h⟩ := bind_ok.mp h
  rw [loop_folds (f := f)] at loop_
  · obtain rfl := Except.ok.inj loop_
    obtain ⟨as,at_,one⟩ := mapped h hp
    refine ⟨as,_,at_,label_ok one,fun i y hy inside => filed hy inside _ _ ?_ (.inl ?_)⟩
    · simpa using (Array.getElem?_eq_some_iff.mp hp).1
    · have := (Array.getElem?_eq_some_iff.mp hy).1
      rw [List.mem_range'_1]; omega
  · intro i m r
    have lt : i < f.symbols.size := by rw [List.mem_range'_1] at m; omega
    unfold file
    rw [Array.getElem?_eq_getElem lt]
    dsimp only
    split <;> simp_all <;> rfl

/-- An atom starts at each cut inside of a section. -/
theorem started {f : ObjectFile} {k : Nat} {p : Section} {rows as cuts} (h : Read.divide f k p rows = .ok as) (own : cutsOf f p rows = .ok cuts) (sorted : cuts.Pairwise (· ≤ ·)) {c : Nat} (m : c ∈ cuts)
    (low : 0 < c) (high : c < p.size) : ∃ a ∈ as, a.start = c := by
  unfold Read.divide at h
  rw [own] at h
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases e
  obtain ⟨fixups,_,h⟩ := bind_ok.mp h
  cases h
  obtain ⟨x,mx,rfl⟩ := pieces_cut sorted m low high
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mx
  refine ⟨_,Array.mem_iff_getElem.mpr ⟨j,by simpa using lt,rfl⟩,?_⟩
  simp

theorem multiples_up (w n : Nat) : ((List.range n).map (w*·)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => Nat.mul_le_mul_left w (Nat.le_of_lt h)

theorem ends_up (p : Nat → Bool) (n : Nat) : ((List.range n).filterMap fun i => if p i then some (i+1) else none).Pairwise (· ≤ ·) := by
  rw [List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp fun {a b} lt x hx y hy => ?_
  split at hx <;> split at hy <;> simp_all <;> omega

theorem up (l : List Nat) : l.mergeSort.Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b)) (by simp; omega) (by simp; omega) l
  simpa using this

/-- **Bald only cuts where the Lean linker does,** except at the end of a section and in large zero-filled sections of an object that can't be divided. -/
theorem Proposed.starts {h : Held} {f : ObjectFile} (means : h.Means f) {atoms} (ok : f.divide = .ok atoms) {k c : Nat} (p : Proposed h k c) (may : ∀ s, h.sections[k]? = some s → Cuttable h s) :
    ∃ s, h.sections[k]? = some s ∧ (c = 0 ∨ c = s.size ∨ (large s ∧ h.atoms = false) ∨ Starts atoms k c) := by
  have base {s} (at_ : h.sections[k]? = some s) : ∃ q as rows, f.sections[k]? = some q ∧ SameSection s q ∧ atoms[k]? = some as ∧ Read.divide f k q rows = .ok as ∧ ∀ i y, f.symbols[i]? = some y → y.location = .inside k → i ∈ rows := by
    have lt : k < f.sections.size := by rw [means.count]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨as,rows,a,b,c⟩ := divided ok (Array.getElem?_eq_getElem lt)
    exact ⟨_,as,rows,Array.getElem?_eq_getElem lt,means.sections _ _ _ at_ (Array.getElem?_eq_getElem lt),a,b,c⟩
  -- A section of records of one size.
  have records {s q as rows w} (same_ : SameSection s q) (at_ : atoms[k]? = some as) (run : Read.divide f k q rows = .ok as) (flat : zeroFilled q.flags = false) (other : q.flags % 256 ≠ 2)
      (size : recordSize q = some w) (step : w ∣ c) (pos : 0 < w) (inside : c ≤ s.size) : c = 0 ∨ c = s.size ∨ (large s ∧ h.atoms = false) ∨ Starts atoms k c := by
    have run' := run
    unfold Read.divide at run'
    obtain ⟨cuts,own,_⟩ := bind_ok.mp run'
    have list : cuts = (List.range (q.size/w)).map (w*·) ∧ q.size % w = 0 := by
      unfold cutsOf recordCuts at own
      simp only [flat,size,beq_iff_eq,other,Bool.false_eq_true,ite_false] at own
      obtain ⟨x,one,own⟩ := bind_ok.mp own
      obtain ⟨_,whole,one⟩ := bind_ok.mp one
      cases one
      cases own
      exact ⟨rfl,by simpa using require_ok.mp whole⟩
    obtain ⟨rfl,whole⟩ := list
    by_cases z : c = 0
    · exact .inl z
    by_cases e : c = s.size
    · exact .inr (.inl e)
    have small : c < q.size := by rw [same_.size]; omega
    obtain ⟨a,m,e⟩ := started run own (multiples_up _ _) (c := c) (List.mem_map.mpr ⟨c/w,List.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero whole) small),Nat.mul_div_cancel' step⟩) (by omega) small
    exact .inr (.inr (.inr ⟨as,a,at_,m,e⟩))
  cases p with
  | @number s w at_ kind step inside =>
    refine ⟨s,at_,?_⟩
    obtain ⟨q,as,rows,hq,same_,ha,run,_⟩ := base at_
    have flags := same_.flags
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at kind
    have type_ : (q.flags % 256 = 3 ∧ w = 4) ∨ (q.flags % 256 = 4 ∧ w = 8) ∨ (q.flags % 256 = 0xe ∧ w = 16) := by rw [flags]; exact kind
    refine records same_ ha run ?_ ?_ (w := w) ?_ step ?_ inside
    · unfold zeroFilled; rcases type_ with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> rfl
    · omega
    · unfold recordSize; rcases type_ with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> rw [e] <;> rfl
    · omega
  | @string s at_ kind low inside ends =>
    refine ⟨s,at_,?_⟩
    obtain ⟨q,as,rows,hq,same_,ha,run,_⟩ := base at_
    have type_ : q.flags % 256 = 2 := by rw [same_.flags]; exact kind
    have data : q.data = s.data := same_.data fun yes => by rw [type_] at yes; exact absurd yes.2 (by decide)
    by_cases e : c = s.size
    · exact .inr (.inl e)
    have small : c < q.size := by rw [same_.size]; omega
    have run' := run
    unfold Read.divide at run'
    obtain ⟨cuts,own,_⟩ := bind_ok.mp run'
    have list : cuts = (List.range q.size).filterMap fun i => if q.data.get! i == 0 then some (i+1) else none := by
      unfold cutsOf recordCuts at own
      have flat : zeroFilled q.flags = false := by unfold zeroFilled; rw [type_]; rfl
      simp only [flat,type_,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true] at own
      obtain ⟨x,one,own⟩ := bind_ok.mp own
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      cases one
      cases own
      rfl
    subst list
    obtain ⟨a,m,e⟩ := started run own (ends_up _ _) (c := c) (List.mem_filterMap.mpr ⟨c-1,List.mem_range.mpr (by omega),by
      have : q.data.get! (c-1) = 0 := by
        rw [data]
        show s.data.data[c-1]! = 0
        rw [getElem!_def,ends (by rw [← same_.size]; exact small)]
      rw [this]
      simp only [beq_self_eq_true,ite_true]
      congr 1; omega⟩) low small
    exact .inr (.inr (.inr ⟨as,a,ha,m,e⟩))
  | @object s at_ kind which step inside =>
    refine ⟨s,at_,?_⟩
    obtain ⟨q,as,rows,hq,same_,ha,run,_⟩ := base at_
    have type_ : q.flags % 256 ∉ [2,3,4,5,0xe] := by
      have := (may s at_).pointers
      rw [same_.flags]
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at kind ⊢
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at type_
    refine records same_ ha run ?_ type_.1 (w := 32) ?_ step (by omega) inside
    · rw [same_.flags]; exact which.2.2
    · unfold recordSize
      split
      · omega
      · omega
      · omega
      · omega
      · rw [same_.segment,same_.name,which.1,which.2.1]; rfl
  | @symbol s r i at_ row plain kind divides sect low place inside other not =>
    refine ⟨s,at_,?_⟩
    obtain ⟨q,as,rows,hq,same_,ha,run,all⟩ := base at_
    have can := may s at_
    by_cases z : c = 0
    · exact .inl z
    by_cases e : c = s.size
    · exact .inr (.inl e)
    have small : c < q.size := by rw [same_.size]; omega
    -- The Lean linker's symbol.
    obtain ⟨j,y,_,hy,read⟩ := means.symbols i r row plain
    have there : y.location = .inside k ∧ y.value = r.value ∧ y.desc = r.desc := by
      unfold readSymbol at read
      obtain ⟨location,found,read⟩ := bind_ok.mp read
      obtain ⟨_,_,read⟩ := bind_ok.mp read
      obtain ⟨_,_,read⟩ := bind_ok.mp read
      cases read
      refine ⟨?_,rfl,rfl⟩
      unfold symbolLocation at found
      split at found
      all_goals try (rename_i e; rw [kind] at e; exact absurd e (by decide))
      split at found
      rotate_left
      · cases found
      obtain ⟨_,_,found⟩ := bind_ok.mp found
      obtain ⟨_,_,found⟩ := bind_ok.mp found
      cases found
      rw [sect]
    have member := all j y hy there.1
    have run' := run
    unfold Read.divide at run'
    obtain ⟨cuts,own,_⟩ := bind_ok.mp run'
    have none_ : recordCuts q = .ok none := by
      unfold recordCuts
      by_cases z : zeroFilled q.flags = true
      · rw [ite_eq_left z]; rfl
      rw [ite_eq_right z]
      have flat : zeroFilled s.flags = false := by rw [← same_.flags]; simpa using z
      have pointers := can.pointers
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,← same_.flags] at other pointers
      rw [ite_eq_right (by simpa using other.1)]
      have size : recordSize q = none := by
        unfold recordSize
        split
        · omega
        · omega
        · omega
        · omega
        · rw [same_.segment,same_.name]
          have a : (s.segment == "__DATA" && s.name == "__cfstring") = false := by
            rw [Bool.eq_false_iff]
            intro yes
            simp only [Bool.and_eq_true,beq_iff_eq] at yes
            exact not ⟨yes.1,yes.2,flat⟩
          have b : (s.segment == "__LD" && s.name == "__compact_unwind") = false := by simp [can.linker]
          rw [a,b]; rfl
      have frames : isFrames q = false := by unfold isFrames; rw [same_.name]; simp [can.frames]
      rw [size,frames]; rfl
    unfold cutsOf at own
    rw [none_] at own
    cases divisible : h.atoms with
    | false =>
      rcases can.atoms with yes | big | records_
      · rw [divisible] at yes; cases yes
      · exact .inr (.inr (.inl ⟨big,rfl⟩))
      · exact absurd records_ other
    | true =>
      obtain ⟨x,one,own⟩ := bind_ok.mp own
      cases one
      have : f.atoms = true := by rw [means.atoms]; exact divisible
      simp only [this,Bool.not_true,Bool.false_eq_true,ite_false] at own
      cases own
      have value : f.symbols[j]! = y := by rw [getElem!_def,hy]
      obtain ⟨a,m,e⟩ := started run (c := c) (by
        unfold cutsOf
        rw [none_]
        simp only [this,Bool.not_true,Bool.false_eq_true,ite_false]
        rfl) (up _) (by
          rw [(List.mergeSort_perm _ _).mem_iff]
          simp only [Array.toList_map,Array.toList_filter,List.mem_map,List.mem_filter,Array.mem_toList_iff]
          refine ⟨j,⟨member,?_⟩,?_⟩
          · rw [value]; unfold Symbol.divides; rw [there.2.2,divides]; rfl
          · rw [value,there.2.1,same_.address,place]) (by omega) small
      exact .inr (.inr (.inr ⟨as,a,ha,m,e⟩))
#print axioms Proposed.starts

end MachoLink.Bald
