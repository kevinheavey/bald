import LinkFinishStage

/-! When the finishing stage can read an image. A linker proves the
assumptions about its own file, so that the stage cannot refuse it. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

/-- A loop that never leaves early keeps an invariant. -/
theorem visit {α β : Type} (f : α → β → ResultOf (ForInStep β)) (I : Nat → β → Prop) :
    ∀ (xs : List α) (k : Nat) (s : β), I k s →
      (∀ (j : Nat) (x : α) (s : β), xs[j]? = some x → I (k+j) s → ∃ t, f x s = .ok (.yield t) ∧ I (k+j+1) t) →
      ∃ t, forIn xs s f = .ok t ∧ I (k+xs.length) t
  | [], _, s, h, _ => ⟨s,rfl,h⟩
  | x :: xs, k, s, h, step => by
    obtain ⟨t,run,i⟩ := step 0 x s rfl h
    obtain ⟨u,rest,j⟩ := visit f I xs (k+1) t i fun j y s at_ i => by
      obtain ⟨t,run,i⟩ := step (j+1) y s at_ (by rwa [show k+(j+1) = k+1+j by omega])
      exact ⟨t,run,by rwa [show k+1+j+1 = k+(j+1)+1 by omega]⟩
    refine ⟨u,?_,by rwa [List.length_cons,show k+(xs.length+1) = k+1+xs.length by omega]⟩
    rw [List.forIn_cons,run]
    exact rest

theorem visit_all {α β : Type} {f : α → β → ResultOf (ForInStep β)} {xs : List α} {s : β} {Q : β → Prop} (I : Nat → β → Prop)
    (start : I 0 s) (step : ∀ (j : Nat) (x : α) (s : β), xs[j]? = some x → I j s → ∃ t, f x s = .ok (.yield t) ∧ I (j+1) t)
    (last : ∀ t, I xs.length t → Q t) : ∃ t, forIn xs s f = .ok t ∧ Q t := by
  obtain ⟨t,run,i⟩ := visit f I xs 0 s start (by simpa using step)
  exact ⟨t,run,last t (by simpa using i)⟩

theorem through {α β : Type} {m : ResultOf α} {f : α → ResultOf β} {P : β → Prop} (I : α → Prop) (one : ∃ t, m = .ok t ∧ I t)
    (rest : ∀ t, I t → ∃ x, f t = .ok x ∧ P x) : ∃ x, (m >>= f) = .ok x ∧ P x := by
  obtain ⟨t,run,i⟩ := one
  subst run
  exact rest t i

/-! ## Strings -/

/-- A string of `n` bytes starts here, and its zero lies before `stop`. -/
structure Ends (b : ByteArray) (start stop n : Nat) : Prop where
  inside : start + n < stop
  letters : ∀ i < n, b.get! (start+i) ≠ 0
  last : b.get! (start+n) = 0

theorem Ends.read {b : ByteArray} {start stop n : Nat} (h : Ends b start stop n) (whole : stop ≤ b.size) :
    cstring b start stop = .ok (b.extract start (start+n)) := by
  have go : ∀ (xs : List Nat) (k : Nat), k ≤ n → n < k + xs.length →
      forIn (m := ResultOf) xs ((none : Option Name),start+k) (fun _ r =>
        if (b.get! r.2 == 0) = true then pure (ForInStep.done (some (b.extract start r.2),r.2)) else
          if (r.2+1 == stop) = true then pure (ForInStep.done (none,r.2+1)) else pure (ForInStep.yield (none,r.2+1))) =
        .ok (some (b.extract start (start+n)),start+n) := by
    intro xs
    induction xs with
    | nil => intro k le lt; simp at lt; omega
    | cons x xs ih =>
      intro k le lt
      rw [List.forIn_cons]
      by_cases done : k = n
      · subst done
        simp only [h.last,beq_self_eq_true,ite_true]
        rfl
      · have some_ := h.letters k (by omega)
        have more : start+k+1 ≠ stop := by have := h.inside; omega
        rw [ite_eq_right (by simpa using some_),ite_eq_right (by simpa using more)]
        exact ih (k+1) (by omega) (by simp at lt; omega)
  have inside := h.inside
  unfold cstring
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',need]
  rw [ite_eq_left (by simp; omega)]
  have run := go (List.range' start [start:stop].size) 0 (Nat.zero_le _) (by simp [Std.Legacy.Range.size]; omega)
  rw [Nat.add_zero] at run
  change (do let s ← forIn (m := ResultOf) (List.range' start [start:stop].size) ((none : Option Name),start) _; _) = _
  rw [run]
  rfl

/-! ## The image -/

/-- A row as the stage reads it, apart from its name. -/
def rowOf (b : ByteArray) (i : Nat) (name : Name) : Row :=
  let f := Format.of b
  let p := f.sections b+f.section_*i
  let s := f.readSection b i p
  ⟨name,s.kind,s.flags,f.address b (p+8+f.word),s.start,s.size,s.link,s.info,f.sectionAlign b p,s.stride⟩

/-- The place of the section names. -/
def stringsOf (b : ByteArray) : Objects.Section :=
  let f := Format.of b
  f.readSection b 0 (f.sections b+f.section_*f.sectionNames b)

/-- The name of a section starts here. -/
def nameOf (b : ByteArray) (i : Nat) : Nat :=
  let f := Format.of b
  (stringsOf b).start+f.number b (f.sections b+f.section_*i) 4

/-- What the stage checks. -/
structure Readable (b : ByteArray) : Prop where
  head : b.size ≥ (Format.of b).header ∧ (List.range 6).all (fun i => bytes b i == (((Format.of b).ident[i]?).getD 0).toNat) = true ∧
    (Format.of b).number b ((Format.of b).header-10) 2 = (Format.of b).program ∧
    (Format.of b).number b ((Format.of b).header-6) 2 = (Format.of b).section_
  directory : 0 < (Format.of b).sectionCount b ∧ (Format.of b).header ≤ (Format.of b).sections b ∧
    (Format.of b).sections b+(Format.of b).section_*(Format.of b).sectionCount b ≤ b.size
  strings : (stringsOf b).start+(stringsOf b).size ≤ b.size
  names : ∀ i, 0 < i → i < (Format.of b).sectionCount b → ∃ n, Ends b (nameOf b i) ((stringsOf b).start+(stringsOf b).size) n
  programs : ((Format.of b).programs b).1+(Format.of b).program*((Format.of b).programs b).2 ≤ b.size ∧
    ∀ h ∈ LinkFinish.programs b, h.offset+h.filesz ≤ b.size
  sections : ∀ i < (Format.of b).sectionCount b, (rowOf b i .empty).laid = true → fileEnd (rowOf b i .empty) ≤ b.size

theorem largest {m : Nat} : ∀ {xs : List Nat} {a : Nat}, a ≤ m → (∀ x ∈ xs, x ≤ m) → xs.foldl max a ≤ m
  | [], _, h, _ => h
  | x :: xs, a, h, all => largest (xs := xs) (Nat.max_le.mpr ⟨h,all x (by simp)⟩) fun y m => all y (by simp [m])

theorem Readable.read {b : ByteArray} (h : Readable b) : ∃ x, Image.read b = .ok x ∧ x.file = b ∧ x.cut ≤ b.size ∧
    x.rows.size = (Format.of b).sectionCount b ∧ ∀ i < (Format.of b).sectionCount b, ∃ name, x.rows[i]? = some (rowOf b i name) ∧
      (0 < i → ∀ n, Ends b (nameOf b i) ((stringsOf b).start+(stringsOf b).size) n → name = b.extract (nameOf b i) (nameOf b i+n)) := by
  unfold Image.read
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine through (fun _ => True) ⟨(),?_,trivial⟩ fun _ _ => ?_
  · unfold need
    rw [ite_eq_left]
    obtain ⟨a,b,c,d⟩ := h.head
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨a,b⟩,c⟩,d⟩
  refine through (fun _ => True) ⟨(),?_,trivial⟩ fun _ _ => ?_
  · unfold need
    rw [ite_eq_left]
    obtain ⟨a,b,c⟩ := h.directory
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨a,b⟩,c⟩
  have count : [:(Format.of b).sectionCount b].size = (Format.of b).sectionCount b := by simp [Std.Legacy.Range.size]
  let Row_ (i : Nat) (name : Name) : Prop :=
    0 < i → ∀ n, Ends b (nameOf b i) ((stringsOf b).start+(stringsOf b).size) n → name = b.extract (nameOf b i) (nameOf b i+n)
  refine through (fun rows => rows.size = (Format.of b).sectionCount b ∧ ∀ i < rows.size, ∃ name, rows[i]? = some (rowOf b i name) ∧ Row_ i name) ?_ ?_
  · refine visit_all (fun k rows => rows.size = k ∧ ∀ i < k, ∃ name, rows[i]? = some (rowOf b i name) ∧ Row_ i name)
      ⟨rfl,by simp⟩ ?_ ?_
    · intro j i s at_ ⟨size,rows⟩
      obtain ⟨lt,rfl⟩ : j < (Format.of b).sectionCount b ∧ i = j := by
        obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
        rw [List.length_range',count] at lt
        exact ⟨lt,by simpa using is.symm⟩
      have grow (name : Name) (good : Row_ i name) : (s.push (rowOf b i name)).size = i+1 ∧
          ∀ k < i+1, ∃ name', (s.push (rowOf b i name))[k]? = some (rowOf b k name') ∧ Row_ k name' := by
        refine ⟨by rw [Array.size_push,size],fun k small => ?_⟩
        by_cases last : k = i
        · subst last
          exact ⟨name,by rw [← size]; simp,good⟩
        · obtain ⟨name',there,good'⟩ := rows k (by omega)
          exact ⟨name',by rw [Array.getElem?_push,ite_eq_right (by omega)]; exact there,good'⟩
      by_cases first : i = 0
      · subst first
        exact ⟨_,rfl,grow .empty (fun lt => absurd lt (Nat.lt_irrefl _))⟩
      · obtain ⟨n,ends⟩ := h.names i (by omega) lt
        have read := ends.read h.strings
        refine ⟨s.push (rowOf b i (b.extract (nameOf b i) (nameOf b i+n))),?_,grow _ fun _ m ends' => ?_⟩
        · rw [ite_eq_right (by simpa using first)]
          change (cstring b (nameOf b i) ((stringsOf b).start+(stringsOf b).size) >>= _) = _
          rw [read]
          rfl
        · have : n = m := by
            rcases Nat.lt_trichotomy n m with lt | eq | gt
            · exact absurd ends.last (ends'.letters n lt)
            · exact eq
            · exact absurd ends'.last (ends.letters m gt)
          rw [this]
    · rintro t ⟨size,rows⟩
      rw [List.length_range',count] at size rows
      exact ⟨size,by rw [size]; exact rows⟩
  · rintro rows ⟨size,all⟩
    have small : List.foldl max (max (Format.of b).header (((Format.of b).programs b).1+(Format.of b).program*((Format.of b).programs b).2))
        ((LinkFinish.programs b).map (fun h => if h.filesz == 0 then 0 else h.offset+h.filesz) ++ (rows.toList.filter (·.laid)).map fileEnd) ≤ b.size := by
      refine largest (Nat.max_le.mpr ⟨h.head.1,h.programs.1⟩) fun x mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨p,there,rfl⟩ := List.mem_map.mp mem
        have := h.programs.2 p there
        split <;> omega
      · obtain ⟨r,there,rfl⟩ := List.mem_map.mp mem
        obtain ⟨there,laid⟩ := List.mem_filter.mp there
        obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem there
        rw [Array.length_toList] at lt
        obtain ⟨name,is,_⟩ := all i lt
        rw [Array.getElem?_eq_getElem lt,Option.some.injEq] at is
        rw [Array.getElem_toList,is] at laid ⊢
        exact h.sections i (size ▸ lt) laid
    refine through (fun _ => True) ⟨(),?_,trivial⟩ fun _ _ => ?_
    · unfold need
      rw [ite_eq_left (decide_eq_true small)]
    · exact ⟨_,rfl,rfl,small,size,fun i lt => all i (size ▸ lt)⟩

/-! ## The build ID -/

theorem bytes_zero {b : ByteArray} {i : Nat} (h : b.data[i]? = some 0) : bytes b i = 0 := by
  obtain ⟨lt,is⟩ := Array.getElem?_eq_some_iff.mp h
  have size : i < b.size := lt
  unfold bytes
  rw [dite_eq_left size]
  exact congrArg UInt8.toNat is

/-- There is no note among zeros. -/
theorem noteIn_zeros {b : ByteArray} {stop : Nat} : ∀ (fuel p : Nat), (∀ i, p ≤ i → i < stop → bytes b i = 0) →
    noteIn (Format.of b) b stop fuel p = none
  | 0, _, _ => rfl
  | fuel+1, p, zero => by
    unfold noteIn
    split
    · rfl
    have none_ : (Format.of b).number b p 4 = 0 := by
      have z (k : Nat) (lt : k < 4) : bytes b (p+k) = 0 := zero _ (by omega) (by omega)
      have z0 : bytes b p = 0 := z 0 (by omega)
      have z1 := z 1 (by omega); have z2 := z 2 (by omega); have z3 := z 3 (by omega)
      unfold Format.number
      split
      · simp_all [bigNumber,Nat.add_assoc]
      · simp [number,Relr.Store.read,List.range_succ,z0,z1,z2,z3,Relr.value]
    simp only [none_,ite_true]
    rw [noteIn_zeros fuel _ fun i lo hi => zero i (by omega) hi]
    simp

/-- The stage finds the note if one loaded section has its name. -/
theorem identified {b : ByteArray} {x : Image} {r : Row} {k n : Nat} (file : x.file = b) (row : x.rows[k]? = some r)
    (loaded : r.allocated = true) (named : r.name = ascii idName)
    (alone : ∀ (i : Nat) r, x.rows[i]? = some r → r.allocated = true → r.name = ascii idName → i = k)
    (kind : r.kind = 7) (size : 16+n ≤ r.size) (head : (Format.of b).number b r.start 4 = 4) (field : (Format.of b).number b (r.start+4) 4 = n)
    (rest : ∀ i, r.start+16+n ≤ i → i < r.start+r.size → bytes b i = 0) : x.identity = some (r.start+16,n) := by
  have found : x.official = some r := by
    unfold Image.official
    cases h : x.rows.find? fun r => r.allocated && r.name == ascii idName with
    | none =>
      have := Array.find?_eq_none.mp h r (Array.mem_of_getElem? row)
      simp [loaded,named] at this
    | some q =>
      obtain ⟨i,lt,rfl⟩ := Array.getElem_of_mem (Array.mem_of_find?_eq_some h)
      have good := Array.find?_some h
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      obtain rfl := alone i _ (Array.getElem?_eq_getElem lt) good.1 good.2
      rw [Array.getElem?_eq_getElem lt] at row
      exact row
  have here : (x.blank r).getD r.start = r.start := by
    unfold Image.blank Image.format
    rw [file]
    cases e : r.size with
    | zero => rfl
    | succ m =>
      unfold noteIn
      rw [← e]
      split
      · rfl
      simp only [head,field,show ¬(4 = 0) by decide,ite_false]
      rw [noteIn_zeros m _ fun i lo hi => rest i (by omega) hi]
      simp only [Option.orElse_eq_orElse,Option.orElse]
      split <;> rfl
  unfold Image.identity
  simp only [found,Image.format,file]
  simp [guard,here]
  rw [field,ite_eq_left ⟨kind,by omega⟩]
  rfl

/-- Filling in the build ID keeps the program. -/
theorem Extends.stamped {b new : ByteArray} {x : Image} {p n : Nat} (read : Image.read b = .ok x) (note : x.identity = some (p,n))
    (same : ∀ i, i < p ∨ p+n ≤ i → new.data[i]? = b.data[i]?) : Extends b new :=
  .inr ⟨x,read,fun i _ _ apart => same i (apart p n note)⟩

/-! ## The bytes of the note -/

theorem push_four (v : Nat) (b : ByteArray) :
    (push 4 v b).data.toList = b.data.toList ++ [v.toUInt8,(v/256).toUInt8,(v/256/256).toUInt8,(v/256/256/256).toUInt8] := by
  unfold push
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  simp only [List.range',Id.run,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  change ((((b.data.push _).push _).push _).push _).toList = _
  simp

/-- The note for an ID of `n` bytes: its header, and zeros. -/
theorem note_list (n : Nat) : (idNote n).data.toList = [4,0,0,0,n.toUInt8,(n/256).toUInt8,(n/256/256).toUInt8,(n/256/256/256).toUInt8,3,0,0,0,71,78,85,0] ++
    List.replicate n 0 := by
  unfold idNote
  have front : ByteArray.empty.data.toList = [] := rfl
  simp only [ByteArray.data_append,Array.toList_append,push_four,front,Array.toList_replicate]
  rfl

end LinkFinish
