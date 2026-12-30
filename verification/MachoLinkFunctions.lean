import MachoLinkLive

/-! Which functions a link has, from the compact records and those of `__eh_frame` in its files. -/
namespace MachoLink.Pieces
open CoreLink Std

/-- What a loop keeps, it has at the end. -/
theorem list_loop {α β : Type} {f : α → β → Result (ForInStep β)} (I : Nat → β → Prop) : ∀ (l : List α) (k : Nat) (b c : β),
    (∀ i (h : i < l.length) b r, I (k+i) b → f l[i] b = .ok r → ∃ b', r = .yield b' ∧ I (k+i+1) b') → I k b → forIn l b f = .ok c → I (k+l.length) c
  | [], k, b, c, _, start, run => by cases run; simpa using start
  | a :: l, k, b, c, step, start, run => by
    rw [List.forIn_cons] at run
    obtain ⟨r,one,run⟩ := bind_ok.mp run
    obtain ⟨b',rfl,next⟩ := step 0 (by simp) b r (by simpa using start) (by simpa using one)
    have := list_loop I l (k+1) b' c (fun i h b r now one => by
      have := step (i+1) (by simpa using h) b r (by rw [show k+(i+1) = k+1+i by omega]; exact now) (by simpa using one)
      rw [show k+(i+1)+1 = k+1+i+1 by omega] at this; exact this) (by simpa using next) run
    rw [List.length_cons,show k+(l.length+1) = k+1+l.length by omega]; exact this

theorem range_loop {β : Type} {n : Nat} {f : Nat → β → Result (ForInStep β)} (I : Nat → β → Prop) {b c : β}
    (step : ∀ i, i < n → ∀ b r, I i b → f i b = .ok r → ∃ b', r = .yield b' ∧ I (i+1) b') (start : I 0 b) (run : forIn [0:n] b f = .ok c) : I n c := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  have := list_loop I (List.range' 0 n) 0 b c (fun i h b r now one => by
    simp only [List.length_range',List.getElem_range'] at h one
    simpa using step i h b r (by simpa using now) (by simpa using one)) start (by simpa [Std.Legacy.Range.size] using run)
  simpa using this

theorem label_ok {α : Type} {path : String} {r : Result α} {v : α} : label path r = .ok v ↔ r = .ok v := by
  unfold label; cases r <;> simp [Except.mapError]

/-- Where a function is. -/
def _root_.MachoLink.Function.place (f : Function) : Nat × Nat := (f.piece,f.offset)

private theorem placed {l : List Function} {s : HashSet (Nat × Nat)} {p : Nat × Nat} :
    (l.foldl (fun (s : HashSet (Nat × Nat)) f => s.insert (f.piece,f.offset)) s).contains p = true ↔ s.contains p = true ∨ ∃ f ∈ l, f.place = p := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    simp only [HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,List.mem_cons,exists_eq_or_imp,Function.place]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

/-- A compact record stands for its function unless it refers to `__eh_frame`, or has no rules where `__eh_frame` has some. -/
def Stands (arch : Arch) (frames : Array Function) (f : Function) : Prop :=
  f.encoding/2^24 ≠ dwarfMode arch ∧ (f.encoding ≠ 0 ∨ ∀ g ∈ frames, g.place ≠ f.place)

/-- One record for each function. -/
theorem combined {arch : Arch} {compact frames out : Array Function} (run : combine arch compact frames = .ok out) :
    (∀ f ∈ compact, f.encoding/2^24 = dwarfMode arch → ∃ g ∈ frames, g.place = f.place) ∧
    ∀ g, g ∈ out ↔ (g ∈ compact ∧ Stands arch frames g) ∨ (g ∈ frames ∧ ∀ f ∈ compact, Stands arch frames f → f.place ≠ g.place) := by
  unfold combine at run
  simp only at run
  generalize framed_ : frames.foldl (fun (s : HashSet (Nat × Nat)) f => s.insert (f.piece,f.offset)) {} = framed at run
  have framed_is : ∀ p, framed.contains p = true ↔ ∃ g ∈ frames, g.place = p := fun p => by
    rw [← framed_,← Array.foldl_toList,placed]; simp
  obtain ⟨⟨done,kept⟩,loop,run⟩ := bind_ok.mp run
  rw [← Array.forIn_toList] at loop
  have := list_loop (I := fun k (s : HashSet (Nat × Nat) × Array Function) =>
      (∀ f ∈ compact.toList.take k, f.encoding/2^24 = dwarfMode arch → ∃ g ∈ frames, g.place = f.place) ∧
      (∀ g, g ∈ s.2 ↔ g ∈ compact.toList.take k ∧ Stands arch frames g) ∧ ∀ p, s.1.contains p = true ↔ ∃ g ∈ compact.toList.take k, Stands arch frames g ∧ g.place = p)
    compact.toList 0 _ _ (fun i h s r now one => by
      simp only [Nat.zero_add] at now ⊢
      obtain ⟨sent,kept_is,done_is⟩ := now
      have more : compact.toList.take (i+1) = compact.toList.take i ++ [compact.toList[i]] := List.take_succ_eq_append_getElem h
      generalize compact.toList[i] = f at one more
      rw [more]
      by_cases dwarf : f.encoding/2^24 = dwarfMode arch
      · simp only [dwarf,beq_self_eq_true,ite_true] at one
        obtain ⟨_,there,one⟩ := bind_ok.mp one
        cases one
        have there := (framed_is _).mp (require_ok.mp there)
        have not : ¬ Stands arch frames f := fun s => s.1 dwarf
        refine ⟨s,rfl,fun g m d => ?_,fun g => ?_,fun p => ?_⟩
        · rcases List.mem_append.mp m with m | m
          · exact sent g m d
          · rw [List.mem_singleton.mp m]; exact there
        · rw [kept_is]; simp only [List.mem_append,List.mem_singleton]
          exact ⟨fun h => ⟨.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right fun e => not (e ▸ h.2),h.2⟩⟩
        · rw [done_is]; simp only [List.mem_append,List.mem_singleton]
          exact ⟨fun ⟨g,m,r⟩ => ⟨g,.inl m,r⟩,fun ⟨g,m,r⟩ => ⟨g,m.resolve_right fun e => not (e ▸ r.1),r⟩⟩
      · have sent' : ∀ g ∈ compact.toList.take i ++ [f], g.encoding/2^24 = dwarfMode arch → ∃ q ∈ frames, q.place = g.place := fun g m d => by
          rcases List.mem_append.mp m with m | m
          · exact sent g m d
          · rw [List.mem_singleton.mp m] at d; exact absurd d dwarf
        have stands : Stands arch frames f ↔ (f.encoding != 0 || !framed.contains (f.piece,f.offset)) = true := by
          have := framed_is f.place
          unfold Stands
          simp only [ne_eq,dwarf,not_false_eq_true,true_and,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true']
          refine or_congr Iff.rfl ?_
          constructor
          · intro none
            cases c : framed.contains (f.piece,f.offset) with
            | false => rfl
            | true => obtain ⟨g,m,e⟩ := this.mp c; exact absurd e (none g m)
          · intro c g m e
            have := this.mpr ⟨g,m,e⟩
            rw [show f.place = (f.piece,f.offset) from rfl,c] at this; cases this
        have dwarf' : (f.encoding/2^24 == dwarfMode arch) = false := by simpa using dwarf
        simp only [dwarf',Bool.false_eq_true,ite_false] at one
        split at one
        · next yes =>
          have yes := stands.mpr yes
          cases one
          refine ⟨_,rfl,sent',fun g => ?_,fun p => ?_⟩
          · simp only [Array.mem_push,kept_is,List.mem_append,List.mem_singleton]
            constructor
            · rintro (h | rfl)
              · exact ⟨.inl h.1,h.2⟩
              · exact ⟨.inr rfl,yes⟩
            · rintro ⟨m | rfl,h⟩
              · exact .inl ⟨m,h⟩
              · exact .inr rfl
          · simp only [HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,done_is,List.mem_append,List.mem_singleton]
            constructor
            · rintro (e | ⟨g,m,r⟩)
              · exact ⟨f,.inr rfl,yes,e⟩
              · exact ⟨g,.inl m,r⟩
            · rintro ⟨g,m | rfl,r⟩
              · exact .inr ⟨g,m,r⟩
              · exact .inl r.2
        · next no =>
          have not : ¬ Stands arch frames f := fun s => no (stands.mp s)
          cases one
          refine ⟨s,rfl,sent',fun g => ?_,fun p => ?_⟩
          · rw [kept_is]; simp only [List.mem_append,List.mem_singleton]
            exact ⟨fun h => ⟨.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right fun e => not (e ▸ h.2),h.2⟩⟩
          · rw [done_is]; simp only [List.mem_append,List.mem_singleton]
            exact ⟨fun ⟨g,m,r⟩ => ⟨g,.inl m,r⟩,fun ⟨g,m,r⟩ => ⟨g,m.resolve_right fun e => not (e ▸ r.1),r⟩⟩) (by simp) loop
  simp only [Nat.zero_add,List.take_length] at this
  obtain ⟨sent,kept_is,done_is⟩ := this
  cases run
  refine ⟨fun f m => sent f (by simpa using m),fun g => ?_⟩
  have free : done.contains (g.piece,g.offset) = false ↔ ∀ f ∈ compact, Stands arch frames f → f.place ≠ g.place := by
    rw [← Bool.not_eq_true,done_is]
    simp only [Array.mem_toList_iff,not_exists,not_and]; exact Iff.rfl
  simp only [Array.mem_append,Array.mem_filter,kept_is,Array.mem_toList_iff,Bool.not_eq_true',free]

/-- The parts of `make` that say what a file has. -/
structure Adds (x : Pieces) (r : Resolved) (file : Nat) (fs : Array Function) : Prop where
  all : ∃ (compact frames : Array Function), combine (r.files[file]!).arch compact frames = .ok fs ∧
    (∀ g, g ∈ compact ↔ ∃ k, k < (r.files[file]!).sections.size ∧ isUnwind (r.files[file]!).sections[k]! = true ∧ ∃ a ∈ x.atoms[file]![k]!, a.size ≠ 0 ∧
      readFunction x r file r.files[file]! a (r.files[file]!).sections[k]!.data = .ok (some g)) ∧
    (∀ k, k < (r.files[file]!).sections.size → isUnwind (r.files[file]!).sections[k]! = true → ∀ a ∈ x.atoms[file]![k]!, a.size ≠ 0 →
      ∃ o, readFunction x r file r.files[file]! a (r.files[file]!).sections[k]!.data = .ok o) ∧
    (r.files[file]!).frames.mapM (readFrame x r file r.files[file]!) = .ok frames

/-- One section of compact records. -/
theorem atoms_loop {x : Pieces} {r : Resolved} {file : Nat} {f : ObjectFile} {data : ByteArray} {atoms : Array Atom} {c0 c : Array Function}
    (run : (forIn atoms c0 fun a compact => if (a.size == 0) = true then pure (.yield compact) else do
      match ← label f.path (readFunction x r file f a data) with
      | some y => pure (.yield (compact.push y))
      | _ => pure (.yield compact)) = Except.ok (ε := String) c) :
    (∀ g, g ∈ c ↔ g ∈ c0 ∨ ∃ a ∈ atoms, a.size ≠ 0 ∧ readFunction x r file f a data = .ok (some g)) ∧
      ∀ a ∈ atoms, a.size ≠ 0 → ∃ o, readFunction x r file f a data = .ok o := by
  rw [← Array.forIn_toList] at run
  have := list_loop (I := fun k (c : Array Function) => (∀ g, g ∈ c ↔ g ∈ c0 ∨ ∃ a ∈ atoms.toList.take k, a.size ≠ 0 ∧ readFunction x r file f a data = .ok (some g)) ∧
      ∀ a ∈ atoms.toList.take k, a.size ≠ 0 → ∃ o, readFunction x r file f a data = .ok o) atoms.toList 0 _ _ (fun i h c z now one => by
    simp only [Nat.zero_add] at now ⊢
    obtain ⟨has,reads⟩ := now
    rw [show atoms.toList.take (i+1) = atoms.toList.take i ++ [atoms.toList[i]] from List.take_succ_eq_append_getElem h]
    generalize atoms.toList[i] = a at one
    by_cases empty : a.size = 0
    · simp only [empty,beq_self_eq_true,ite_true] at one
      cases one
      refine ⟨c,rfl,fun g => ?_,fun b m some_ => ?_⟩
      · rw [has]; simp only [List.mem_append,List.mem_singleton]
        exact or_congr Iff.rfl ⟨fun ⟨b,m,h⟩ => ⟨b,.inl m,h⟩,fun ⟨b,m,h⟩ => ⟨b,m.resolve_right fun e => h.1 (e ▸ empty),h⟩⟩
      · rcases List.mem_append.mp m with m | m
        · exact reads b m some_
        · rw [List.mem_singleton.mp m] at some_; exact absurd empty some_
    · have empty' : (a.size == 0) = false := by simpa using empty
      simp only [empty',Bool.false_eq_true,ite_false] at one
      obtain ⟨o,read,one⟩ := bind_ok.mp one
      have read := label_ok.mp read
      have reads' : ∀ b ∈ atoms.toList.take i ++ [a], b.size ≠ 0 → ∃ o, readFunction x r file f b data = .ok o := fun b m some_ => by
        rcases List.mem_append.mp m with m | m
        · exact reads b m some_
        · rw [List.mem_singleton.mp m]; exact ⟨o,read⟩
      cases o with
      | none =>
        cases one
        refine ⟨c,rfl,fun g => ?_,reads'⟩
        rw [has]; simp only [List.mem_append,List.mem_singleton]
        refine or_congr Iff.rfl ⟨fun ⟨b,m,h⟩ => ⟨b,.inl m,h⟩,fun ⟨b,m,h⟩ => ⟨b,m.resolve_right fun e => ?_,h⟩⟩
        rw [e,read] at h; cases h.2
      | some y =>
        cases one
        refine ⟨_,rfl,fun g => ?_,reads'⟩
        simp only [Array.mem_push,has,List.mem_append,List.mem_singleton]
        constructor
        · rintro ((h | ⟨b,m,h⟩) | rfl)
          · exact .inl h
          · exact .inr ⟨b,.inl m,h⟩
          · exact .inr ⟨a,.inr rfl,empty,read⟩
        · rintro (h | ⟨b,m | rfl,h⟩)
          · exact .inl (.inl h)
          · exact .inl (.inr ⟨b,m,h⟩)
          · rw [read] at h; cases h.2; exact .inr rfl) (by simp) run
  simp only [Nat.zero_add,List.take_length,Array.mem_toList_iff] at this
  exact this

/-- What a record says doesn't depend on the functions so far. -/
theorem same_record (x : Pieces) (fs : Array Function) : readFunction { x with functions := fs } = readFunction x ∧ readFrame { x with functions := fs } = readFrame x := by
  constructor <;> rfl

theorem Adds.other {x : Pieces} {r : Resolved} {file : Nat} {fs : Array Function} (h : Adds x r file fs) (gs : Array Function) : Adds { x with functions := gs } r file fs := by
  obtain ⟨compact,frames,h⟩ := h.all
  exact ⟨compact,frames,h⟩

/-- **The functions of a link** are those of its files. -/
theorem made {r : Resolved} {x : Pieces} (run : make r = .ok x) : ∃ parts : List (Array Function), parts.length = r.files.size ∧
    (∀ g, g ∈ x.functions ↔ ∃ fs ∈ parts, g ∈ fs) ∧ ∀ (file : Nat) (fs : Array Function), parts[file]? = some fs → Adds x r file fs := by
  unfold make at run
  obtain ⟨x0,_,run⟩ := bind_ok.mp run
  obtain ⟨x1,_,run⟩ := bind_ok.mp run
  obtain ⟨x2,loop,run⟩ := bind_ok.mp run
  cases run
  have none1 : x1.functions = #[] := by
    have none0 : x0.functions = #[] := by
      refine range_loop (fun _ (y : Pieces) => y.functions = #[]) (fun i _ y z now one => ?_) rfl (by assumption)
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      cases one
      exact ⟨_,rfl,now⟩
    rename_i second
    rw [← Array.forIn_toList] at second
    refine list_loop (fun _ (y : Pieces) => y.functions = #[]) _ 0 _ _ (fun i _ y z now one => ?_) none0 second
    split at one
    · cases one; exact ⟨_,rfl,now⟩
    · cases one; exact ⟨_,rfl,now⟩
  -- The pieces no longer change.
  have := range_loop (I := fun k (y : Pieces) => (∃ fs, y = { x1 with functions := fs }) ∧ ∃ parts : List (Array Function), parts.length = k ∧
      (∀ g, g ∈ y.functions ↔ ∃ fs ∈ parts, g ∈ fs) ∧ ∀ (file : Nat) (fs : Array Function), parts[file]? = some fs → Adds x1 r file fs)
    (fun i lt y z now one => by
      obtain ⟨⟨fs0,rfl⟩,parts,len,has,adds⟩ := now
      simp only at one has
      obtain ⟨compact,loop,one⟩ := bind_ok.mp one
      obtain ⟨frames,read,one⟩ := bind_ok.mp one
      obtain ⟨fs,join,one⟩ := bind_ok.mp one
      cases one
      have join := label_ok.mp join
      have read := label_ok.mp read
      refine ⟨_,rfl,⟨_,rfl⟩,parts ++ [fs],by simp [len],fun g => ?_,fun file gs at_ => ?_⟩
      · simp only [Array.mem_append,has,List.mem_append,List.mem_singleton]
        constructor
        · rintro (⟨f,m,h⟩ | h)
          · exact ⟨f,.inl m,h⟩
          · exact ⟨fs,.inr rfl,h⟩
        · rintro ⟨f,m | rfl,h⟩
          · exact .inl ⟨f,m,h⟩
          · exact .inr h
      · by_cases old : file < parts.length
        · rw [List.getElem?_append_left old] at at_; exact adds file gs at_
        have : file = parts.length := by
          have := (List.getElem?_eq_some_iff.mp at_).1
          simp at this; omega
        subst this
        rw [List.getElem?_append_right (Nat.le_refl _)] at at_
        simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at at_
        subst at_
        rw [len]
        have := range_loop (I := fun k (c : Array Function) => (∀ g, g ∈ c ↔ ∃ n, n < k ∧ isUnwind (r.files[i]!).sections[n]! = true ∧ ∃ a ∈ x1.atoms[i]![n]!, a.size ≠ 0 ∧
              readFunction x1 r i r.files[i]! a (r.files[i]!).sections[n]!.data = .ok (some g)) ∧
            ∀ n, n < k → isUnwind (r.files[i]!).sections[n]! = true → ∀ a ∈ x1.atoms[i]![n]!, a.size ≠ 0 →
              ∃ o, readFunction x1 r i r.files[i]! a (r.files[i]!).sections[n]!.data = .ok o)
          (fun n _ c z now one => by
            obtain ⟨has,reads⟩ := now
            split at one
            · next unwind =>
              obtain ⟨c',inner,one⟩ := bind_ok.mp one
              cases one
              simp only [(same_record x1 fs0).1] at inner
              obtain ⟨has',reads'⟩ := atoms_loop inner
              refine ⟨_,rfl,fun g => ?_,fun m lt u => ?_⟩
              · rw [has',has]
                constructor
                · rintro (⟨m,lt,h⟩ | h)
                  · exact ⟨m,by omega,h⟩
                  · exact ⟨n,by omega,unwind,h⟩
                · rintro ⟨m,lt,h⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
                  · exact .inl ⟨m,lt,h⟩
                  · exact .inr h.2
              · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
                · exact reads m lt u
                · exact reads'
            · next plain =>
              cases one
              refine ⟨_,rfl,fun g => ?_,fun m lt u => ?_⟩
              · rw [has]
                exact ⟨fun ⟨m,lt,h⟩ => ⟨m,by omega,h⟩,fun ⟨m,lt,h⟩ => ⟨m,by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
                  · exact lt
                  · exact absurd h.1 plain,h⟩⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
                · exact reads m lt u
                · exact absurd u plain) (by simp) loop
        exact ⟨compact,frames,join,this.1,this.2,read⟩) ⟨⟨x1.functions,rfl⟩,[],rfl,by simp [none1],by simp⟩ loop
  obtain ⟨⟨fs,rfl⟩,parts,len,has,adds⟩ := this
  exact ⟨parts,len,has,fun file gs at_ => (adds file gs at_).other fs⟩

#print axioms made
end MachoLink.Pieces
