import UnwindRegistered
import UnwindWritten

/-! The records that a file has from an address on are the pieces that `Follows` asks for, if each is a copy of an input's. -/
namespace SystemLink.Frames
open Relr.Elf

variable {b b' : ByteArray} {p p' n : Nat}

/-- What `Laid` asks for one record at `p`. -/
def Step (b : ByteArray) (off addr p : Nat) (x : Piece) : Prop := 8 ≤ x.size ∧ number b p 4+4 = x.size ∧ (match x.row with
  | none => number b (p+4) 4 = 0
  | some r => number b (p+4) 4 ≠ 0 ∧ r.record = addr+(p-off) ∧ ∃ enc, encoding b (p+4-number b (p+4) 4) = .ok enc ∧
      address b enc (p+8) (addr+(p+8-off)) = .ok r.code ∧ extent b enc (p+8) = .ok r.size)

theorem Step.laid {off addr : Nat} {x : Piece} {xs : List Piece} (h : Step b off addr p x) (rest : Laid b off addr (p+x.size) xs) : Laid b off addr p (x :: xs) :=
  ⟨h.1,h.2.1,h.2.2,rest⟩

/-- Records that follow each other without gaps, up to an end mark. -/
theorem laid_of_steps {off addr : Nat} : ∀ (xs : List Piece) (p : Nat), (∀ i (h : i < xs.length), Step b off addr (p+total (xs.take i)) xs[i]) →
    number b (p+total xs) 4 = 0 → p+total xs+4 ≤ b.size → Laid b off addr p xs
  | [], p, _, mark, room => ⟨by simpa [total] using mark,by simpa [total] using room⟩
  | x :: xs, p, steps, mark, room => by
    have sum : total (x :: xs) = x.size+total xs := by simp [total]
    refine Step.laid (steps 0 (Nat.succ_pos _)) (laid_of_steps xs _ (fun i h => ?_) (by rwa [sum,← Nat.add_assoc] at mark) (by omega))
    have := steps (i+1) (by simpa using h)
    simpa [total,Nat.add_assoc] using this

/-- What a reader skips of a CIE's data: the pointer to the personality routine, which a relocation changes. -/
def pointers (b : ByteArray) (m : Machine) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | c::cs, q => match Char.ofNat c with
    | 'R' | 'L' => pointers b m cs (q+1)
    | 'P' => match pointerSize m (bytes b q) with
      | some n => (q+1,n) :: pointers b m cs (q+1+n)
      | none => []
    | _ => pointers b m cs q

/-- Those of the CIE at `p`. -/
def personality (b : ByteArray) (p : Nat) (m : Machine := .x86) : List (Nat × Nat) :=
  let cs := (text b (p+9)).tail
  let q := (leb b (p+9+cs.length+2)).2
  let q := (leb b q).2
  let q := if bytes b (p+8) == 1 then q+1 else (leb b q).2
  pointers b m cs (leb b q).2

/-- The bytes `[q,p+n)` agree but for some fields. -/
def Agree (b b' : ByteArray) (p p' n : Nat) (free : List (Nat × Nat)) : Prop :=
  p+n ≤ b.size ∧ p'+n ≤ b'.size ∧ ∀ i < n, (∀ f ∈ free, ¬(f.1 ≤ p+i ∧ p+i < f.1+f.2)) → bytes b (p+i) = bytes b' (p'+i)

theorem text_zero {q : Nat} (zero : bytes b q = 0) : text b q = [] := by
  unfold text; simp [zero]

theorem text_next {q : Nat} (lt : q < b.size) (not : bytes b q ≠ 0) : text b q = bytes b q :: text b (q+1) := by
  rw [text.eq_def,dite_eq_left ⟨lt,not⟩]

theorem leb_short {q : Nat} (small : bytes b q < 128) : leb b q = (bytes b q,q+1) := by
  unfold leb; simp [small]

theorem leb_long {q : Nat} (big : ¬bytes b q < 128) (lt : q < b.size) : leb b q = (bytes b q%128+128*(leb b (q+1)).1,(leb b (q+1)).2) := by
  rw [leb.eq_def]
  simp only [show ¬(bytes b q < 128 ∨ q ≥ b.size) by omega,dite_false]

theorem past_grows {stop : Nat} : ∀ (k a q : Nat), past b stop k a = some q → a < q
  | 0, _, _, h => by cases h
  | k+1, a, q, h => by
    unfold past at h
    split at h
    · split at h
      · cases h; omega
      · have := past_grows _ _ _ h; omega
    · cases h

theorem past_leb {stop : Nat} (room : stop ≤ b.size) : ∀ (k a q : Nat), past b stop k a = some q → (leb b a).2 = q
  | 0, _, _, h => by cases h
  | k+1, a, q, h => by
    unfold past at h
    split at h
    · split at h
      · rename_i small; cases h; rw [leb_short small]
      · rename_i big; rw [leb_long big (by omega)]; exact past_leb room k _ q h
    · cases h

theorem text_same : ∀ (k i : Nat), (text b (p+i)).length = k → i+k < n → p+n ≤ b.size → p'+n ≤ b'.size →
    (∀ j, i ≤ j → j ≤ i+k → bytes b (p+j) = bytes b' (p'+j)) → text b' (p'+i) = text b (p+i)
  | k, i, len, lt, s, s', same => by
    have here := same i (Nat.le_refl _) (by omega)
    by_cases zero : bytes b (p+i) = 0
    · rw [text_zero zero,text_zero (here ▸ zero)]
    · rw [text_next (by omega) zero] at len ⊢
      rw [text_next (by omega) (here ▸ zero),here]
      match k with
      | 0 => simp at len
      | k+1 =>
        exact congrArg _ (text_same k (i+1) (by simpa [Nat.add_assoc] using len) (by omega) s s' fun j a c => same j (by omega) (by omega))

/-- A number that `past` finds the end of is read the same. -/
theorem leb_same : ∀ (k i q : Nat), past b (p+n) k (p+i) = some q → p+n ≤ b.size → p'+n ≤ b'.size →
    (∀ j, i ≤ j → p+j < q → bytes b (p+j) = bytes b' (p'+j)) →
    ∃ e, q = p+e ∧ i < e ∧ e ≤ n ∧ (leb b (p+i)).2 = p+e ∧ leb b' (p'+i) = ((leb b (p+i)).1,p'+e)
  | 0, _, _, h, _, _, _ => by cases h
  | k+1, i, q, h, s, s', same => by
    have grows := past_grows _ _ _ h
    have here := same i (Nat.le_refl _) grows
    unfold past at h
    split at h
    · rename_i lt
      split at h
      · rename_i small
        cases h
        exact ⟨i+1,rfl,by omega,by omega,by rw [leb_short small]; rfl,by rw [leb_short small,leb_short (here ▸ small),here]; rfl⟩
      · rename_i big
        obtain ⟨e,is,a,c,d,f⟩ := leb_same k (i+1) q h s s' fun j x y => same j (by omega) y
        refine ⟨e,is,by omega,c,?_,?_⟩
        · rw [leb_long big (by omega)]; exact d
        · rw [leb_long big (by omega),leb_long (here ▸ big) (by omega),here]
          rw [show p'+i+1 = p'+(i+1) from rfl,f]; rfl
    · cases h

theorem pointers_from {m : Machine} : ∀ (cs : List Nat) (q : Nat), ∀ f ∈ pointers b m cs q, q ≤ f.1
  | [], _, _, h => by cases h
  | c :: cs, q, f, h => by
    unfold pointers at h
    split at h
    · have := pointers_from cs _ f h; omega
    · have := pointers_from cs _ f h; omega
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_succ q
        · have := pointers_from cs _ f h; omega
      · cases h
    · exact pointers_from cs _ f h

theorem letters_same {m : Machine} : ∀ (cs : List Nat) (i enc : Nat), lettersFit b m (p+n) cs (p+i) = true →
    (∀ j, i ≤ j → j < n → (∀ f ∈ pointers b m cs (p+i), ¬(f.1 ≤ p+j ∧ p+j < f.1+f.2)) → bytes b (p+j) = bytes b' (p'+j)) →
    lettersEncoding b' m cs (p'+i) enc = lettersEncoding b m cs (p+i) enc
  | [], _, _, _, _ => rfl
  | c :: cs, i, enc, fit, same => by
    unfold lettersFit at fit
    unfold pointers at same
    unfold lettersEncoding
    split at fit <;> rename_i is <;> simp only [is] at same ⊢
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      rw [← same i (Nat.le_refl _) (by omega) fun f mem => by have := pointers_from _ _ f mem; omega]
      exact letters_same cs (i+1) _ fit.2 fun j a c free => same j (by omega) c free
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      exact letters_same cs (i+1) _ fit.2 fun j a c free => same j (by omega) c free
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      obtain ⟨lt,fit⟩ := fit
      cases size : pointerSize m (bytes b (p+i)) with
      | none => simp [size] at fit
      | some k =>
        simp only [size,Bool.and_eq_true,decide_eq_true_eq] at fit same
        have here := same i (Nat.le_refl _) (by omega) fun f mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · simp only; omega
          · have := pointers_from _ _ f mem; omega
        simp only [← here,size]
        rw [show p'+i+1+k = p'+(i+1+k) from Nat.add_assoc p' (i+1) k,show p+i+1+k = p+(i+1+k) from Nat.add_assoc p (i+1) k]
        refine letters_same cs (i+1+k) enc (by rw [← Nat.add_assoc p (i+1) k]; exact fit.2) fun j a c free => same j (by omega) c fun f mem => ?_
        rcases List.mem_cons.mp mem with rfl | mem
        · simp only; omega
        · exact free f (by rw [← Nat.add_assoc p (i+1) k]; exact mem)
    · exact letters_same cs i enc fit fun j a c free => same j a c free
    · exact letters_same cs i enc fit fun j a c free => same j a c free

/-- **A copy of a readable CIE gives the same encoding**, whatever the relocation makes of the pointer to the personality routine. -/
theorem encoding_same {m : Machine} (fit : readable b m p (p+n) = true) (room : p+n ≤ b.size) (room' : p'+n ≤ b'.size)
    (same : ∀ i < n, 8 ≤ i → (∀ f ∈ personality b p m, ¬(f.1 ≤ p+i ∧ p+i < f.1+f.2)) → bytes b (p+i) = bytes b' (p'+i)) :
    encoding b' p' m = encoding b p m := by
  unfold readable at fit
  simp only [Option.bind_eq_bind] at fit
  by_cases v : ¬((bytes b (p+8) == 1 || bytes b (p+8) == 3) && decide (p+9+(text b (p+9)).length+1 ≤ p+n)) = true
  · simp [guard,v,show (failure : Option Unit) = none from rfl] at fit
  have v := Decidable.not_not.mp v
  simp only [guard,v,ite_true,Option.pure_def,Option.bind_some] at fit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨kind,short⟩ := v
  cases a : past b (p+n) 9 (p+9+(text b (p+9)).length+1) with
  | none => simp [a] at fit
  | some q1 =>
  simp only [a,Option.bind_some] at fit
  cases c : past b (p+n) 9 q1 with
  | none => simp [c] at fit
  | some q2 =>
  simp only [c,Option.bind_some] at fit
  cases d : pastRegister b (p+n) (bytes b (p+8)) q2 with
  | none => simp [d] at fit
  | some q3 =>
  simp only [d,Option.bind_some] at fit
  cases letters : text b (p+9) with
  | nil =>
    have only : ∀ f ∈ personality b p m, False := by
      unfold personality; simp [letters,pointers]
    have same : ∀ i < n, 8 ≤ i → bytes b (p+i) = bytes b' (p'+i) := fun i lt le => same i lt le fun f mem => (only f mem).elim
    rw [letters] at short
    simp only [List.length_nil] at short
    have text_ := text_same (b := b) (b' := b') (p := p) (p' := p') (n := n) 0 9 (by rw [letters]; rfl) (by omega) room room' fun j _ lt => same j (by omega) (by omega)
    rw [letters] at text_
    unfold encoding
    simp only [← same 8 (by omega) (by omega),text_,letters]
  | cons z cs =>
    simp only [letters,List.length_cons] at fit short a
    cases l : Char.ofNat z == 'z' with
    | false => simp [l,show (failure : Option Unit) = none from rfl] at fit
    | true =>
    simp only [l,ite_true,Option.bind_some] at fit
    cases e : past b (p+n) 9 q3 with
    | none => simp [e] at fit
    | some q4 =>
    simp only [e,Option.bind_some,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at fit
    have g1 := past_grows _ _ _ a
    have g2 := past_grows _ _ _ c
    have g3 : q2 < q3 := by
      unfold pastRegister at d
      split at d
      · split at d
        · cases d; omega
        · cases d
      · exact past_grows _ _ _ d
    have g4 := past_grows _ _ _ e
    have start : p+9+cs.length+2 = p+(9+cs.length+2) := by simp only [Nat.add_assoc]
    have start' : p'+9+cs.length+2 = p'+(9+cs.length+2) := by simp only [Nat.add_assoc]
    have a : past b (p+n) 9 (p+(9+cs.length+2)) = some q1 := by simpa only [Nat.add_assoc] using a
    have l1 := past_leb room _ _ _ a
    have l2 := past_leb room _ _ _ c
    have l4 := past_leb room _ _ _ e
    have version (h : ¬(bytes b (p+8) == 1) = true) : past b (p+n) 9 q2 = some q3 := by unfold pastRegister at d; rwa [ite_eq_right h] at d
    have register (h : (bytes b (p+8) == 1) = true) : q2+1 = q3 := by
      unfold pastRegister at d; rw [ite_eq_left h] at d
      split at d
      · cases d; rfl
      · cases d
    have third : (if (bytes b (p+8) == 1) = true then q2+1 else (leb b q2).2) = q3 := by
      split
      · exact register ‹_›
      · exact past_leb room _ _ _ (version ‹_›)
    have skip : personality b p m = pointers b m cs q4 := by
      unfold personality
      simp only [letters,List.tail_cons,start,l1,l2,third,l4]
    have bound := Nat.le_trans (Nat.le_add_right q4 _) fit.1
    have early (i : Nat) (le : 8 ≤ i) (h : p+i < q4) : bytes b (p+i) = bytes b' (p'+i) :=
      same i (Nat.lt_of_add_lt_add_left (Nat.lt_of_lt_of_le h bound)) le fun f mem overlap => by
        rw [skip] at mem
        exact Nat.not_le_of_lt h (Nat.le_trans (pointers_from _ _ f mem) overlap.1)
    -- All four reads end before the first possible personality pointer.
    have readLeb {i q : Nat} (read : past b (p+n) 9 (p+i) = some q) (lo : p+8 ≤ p+i) (hi : q ≤ q4) :=
      leb_same _ _ _ read room room' fun j hj lt =>
        early j (Nat.le_of_add_le_add_left (Nat.le_trans lo (Nat.add_le_add_left hj p))) (Nat.lt_of_lt_of_le lt hi)
    have lo : p+8 ≤ p+(9+cs.length+2) := by omega
    have lo1 := Nat.le_trans lo (Nat.le_of_lt (past_grows _ _ _ a))
    have lo2 := Nat.le_trans lo1 (Nat.le_of_lt g2)
    have lo3 := Nat.le_trans lo2 (Nat.le_of_lt g3)
    have hi2 := Nat.le_trans (Nat.le_of_lt g3) (Nat.le_of_lt g4)
    have text_ := text_same (b := b) (b' := b') (p := p) (p' := p') (n := n) (cs.length+1) 9 (by rw [letters]; rfl) (by omega) room room'
      fun j hj _ => early j (Nat.le_trans (by decide : 8 ≤ 9) hj) (by omega)
    obtain ⟨e1,rfl,_,_,_,m1⟩ := readLeb a lo (Nat.le_trans (Nat.le_of_lt g2) hi2)
    obtain ⟨e2,rfl,_,_,_,m2⟩ := readLeb c lo1 hi2
    obtain ⟨e3,rfl,le3,third'⟩ : ∃ e3, q3 = p+e3 ∧ e3 ≤ n ∧ (if (bytes b (p+8) == 1) = true then p'+e2+1 else (leb b' (p'+e2)).2) = p'+e3 := by
      split
      · have h := register ‹_›
        exact ⟨e2+1,h.symm,Nat.le_of_add_le_add_left (h.symm ▸ Nat.le_trans (Nat.le_of_lt g4) bound : p+e2+1 ≤ p+n),rfl⟩
      · obtain ⟨e3,is,_,le,_,m3⟩ := readLeb (version ‹_›) lo2 (Nat.le_of_lt g4)
        exact ⟨e3,is,le,by rw [m3]⟩
    obtain ⟨e4,rfl,_,_,_,m4⟩ := readLeb e lo3 (Nat.le_refl _)
    rw [letters] at text_
    unfold encoding
    simp only [← early 8 (Nat.le_refl _) (Nat.lt_of_le_of_lt lo3 g4),text_,letters,start,start',l1,l2,third,l4,m1,m2,third',m4]
    have stop := Nat.add_assoc p e4 (leb b (p+e3)).1
    rw [stop] at fit
    rw [letters_same cs e4 0 fit.2 fun j le lt free => same j (Nat.lt_of_lt_of_le lt (Nat.le_of_add_le_add_left fit.1)) (by omega) fun f mem => free f (by rw [skip] at mem; exact mem)]

#print axioms encoding_same
end SystemLink.Frames

namespace SystemLink.Stages
open Relr Meaning Frames

/-- The `n` bytes at address `a` are at `p` in the file. -/
structure Held (c : Case) (a p n : Nat) : Prop where
  near : ∀ k m, 0 < m → k+m ≤ n → c.near (a+k) m = some (p+k)
  inside : p+n ≤ c.bytes.size

/-- What the program sees is in the file. -/
theorem near_inside {c : Case} {a n p : Nat} (h : c.near a n = some p) : p+n ≤ c.bytes.size := by
  unfold Case.near View.offset Mapping.mapRange at h
  cases found : c.view.segments.find? (Mapping.hit a) with
  | none => simp [found] at h
  | some s =>
    have hits := List.find?_some found
    simp only [found,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · rename_i ok_
      simp only [Mapping.hit,Mapping.well,Mapping.translate,decide_eq_true_eq,Option.some.injEq] at hits ok_ h
      omega
    · cases h

theorem Copied.words {c : Case} {i a p : Nat} {r : Frames.Record} (h : Copied c i r a p) (held : Held c a p r.size) : Elf.number c.bytes p 4+4 = r.size := by
  have long := h.long
  have := h.length
  have at_ := held.near 0 4 (by omega) (by omega)
  simp only [Nat.add_zero] at at_
  simp only [Case.number,at_,Option.map_some,Option.some.injEq] at this
  omega

/-- A copied header is a piece. -/
theorem Copied.header {c : Case} {i a p off addr : Nat} {r : Frames.Record} (h : Copied c i r a p) (held : Held c a p r.size)
    (zero : Elf.number c.bytes (p+4) 4 = 0) : Step c.bytes off addr p ⟨r.size,none⟩ :=
  ⟨h.long,h.words held,zero⟩

/-- **So is a copied frame description**, if relocations of its header change nothing but the pointer to the personality routine, and its own ones leave the size
of the code alone. -/
theorem Copied.description {c : Case} {i a p ah ph off addr enc code size w : Nat} {r h : Frames.Record} (copy : Copied c i r a p) (held : Held c a p r.size)
    (its : Copied c i h ah ph) (heldIts : Held c ah ph h.size) (origin : off ≤ p) (place : a = addr+(p-off)) (behind : ah < a+4) (files : ph+(a+4-ah) = p+4)
    (back : Elf.number c.bytes (p+4) 4 = a+4-ah) (fit : readable (c.data i).data .x86 h.start (h.start+h.size) = true) (room : h.start+h.size ≤ (c.data i).data.size)
    (calm : ∀ s ∈ h.relocs, ∀ rule, X86.rule s.code = some rule → ∀ q, s.offset-h.start ≤ q → q < s.offset-h.start+rule.width →
      ∃ f ∈ personality (c.data i).data h.start, f.1 ≤ h.start+q ∧ h.start+q < f.1+f.2)
    (encodes : encoding (c.data i).data h.start = .ok enc) (width : pointerSize .x86 enc = some w) (long_ : 8+2*w ≤ r.size)
    (still : ∀ s ∈ r.relocs, ∀ rule, X86.rule s.code = some rule → s.offset-r.start+rule.width ≤ 8+w ∨ 8+2*w ≤ s.offset-r.start)
    (reads : address c.bytes enc (p+8) (a+8) = .ok code) (extent_ : extent (c.data i).data enc (r.start+8) = .ok size) :
    Step c.bytes off addr p ⟨r.size,some ⟨code,size,a⟩⟩ := by
  refine ⟨copy.long,copy.words held,by rw [back]; omega,place,enc,?_,?_,?_⟩
  · rw [back,show p+4-(a+4-ah) = ph by omega,← encodes]
    refine encoding_same fit room heldIts.inside fun q lt le free => (its.rest q le lt fun s m rule known inside => ?_).symm
    obtain ⟨f,mem,x,y⟩ := calm s m rule known q inside.1 inside.2
    exact free f mem ⟨x,y⟩
  · rw [← reads]; congr 1; omega
  · rw [← extent_]
    unfold extent
    simp only [width]
    refine congrArg _ (?_ : Elf.number c.bytes (p+8+w) w = Elf.number (c.data i).data (r.start+8+w) w)
    unfold Elf.number Store.read
    refine congrArg _ (List.map_congr_left fun q lt => ?_)
    have lt := List.mem_range.mp lt
    have := copy.rest (8+w+q) (by omega) (by omega) fun s m rule known inside => by have := still s m rule known; omega
    simpa only [Nat.add_assoc] using this

/-! ## The whole section -/

theorem total_append (xs ys : List Piece) : total (xs ++ ys) = total xs+total ys := by simp [total]

/-- A reader can start at any record. -/
theorem laid_from {b : ByteArray} {off addr : Nat} : ∀ (ys zs : List Piece) (p : Nat), off ≤ p → Laid b off addr p (ys ++ zs) →
    Laid b (p+total ys) (addr+(p+total ys-off)) (p+total ys) zs
  | [], zs, p, le, h => by
    have same : ∀ (zs : List Piece) (q : Nat), p ≤ q → Laid b off addr q zs → Laid b p (addr+(p-off)) q zs := by
      intro zs
      induction zs with
      | nil => exact fun _ _ h => h
      | cons z zs ih =>
        intro q le' ⟨big,words,row,rest⟩
        refine ⟨big,words,?_,ih _ (by omega) rest⟩
        cases is : z.row with
        | none => simpa [is] using row
        | some r =>
          simp only [is] at row ⊢
          obtain ⟨not,record,enc,x,y,z⟩ := row
          exact ⟨not,by omega,enc,x,by rw [← y]; congr 1; omega,z⟩
    simpa [total] using same zs p (Nat.le_refl _) h
  | y :: ys, zs, p, le, h => by
    have := laid_from ys zs (p+y.size) (Nat.le_trans le (Nat.le_add_right _ _)) h.2.2.2
    simpa only [total,List.map_cons,List.sum_cons,Nat.add_assoc] using this

/-- The records in front of a place start before it. -/
theorem laid_before {b : ByteArray} {off addr : Nat} : ∀ (ys zs : List Piece) (p : Nat), off ≤ p → Laid b off addr p (ys ++ zs) →
    ∀ s ∈ spans ys, s.record < addr+(p+total ys-off)
  | [], _, _, _, _, s, m => by simp [spans] at m
  | y :: ys, zs, p, le, h, s, m => by
    have later := laid_before ys zs (p+y.size) (Nat.le_trans le (Nat.le_add_right _ _)) h.2.2.2
    have big := h.1
    have sum : total (y :: ys) = y.size+total ys := by simp [total]
    rw [sum]
    cases is : y.row with
    | none =>
      have := later s (by simpa [spans,is] using m)
      omega
    | some r =>
      have row := h.2.2.1
      simp only [is] at row
      simp only [spans,List.filterMap_cons,is,List.map_cons,List.mem_filter,List.mem_cons] at m
      rcases m with ⟨rfl | m,big'⟩
      · simp only [spanOf,row.2.1]; omega
      · have := later s (List.mem_filter.mpr ⟨m,big'⟩)
        omega

theorem spans_append (ys zs : List Piece) : spans (ys ++ zs) = spans ys ++ spans zs := by simp [spans]

/-- A frame description at `p` leads back to a header in the section, which starts at `off`. -/
def Back (b : ByteArray) (off p : Nat) (x : Piece) : Prop :=
  x.row.isSome = true → 16 ≤ x.size ∧ off+Elf.number b (p+4) 4 ≤ p+4 ∧ Elf.number b (p+4-Elf.number b (p+4) 4+4) 4 = 0

/-- So do all from `p` on. -/
def Backs (b : ByteArray) (off : Nat) : Nat → List Piece → Prop
  | _, [] => True
  | p, x :: xs => Back b off p x ∧ Backs b off (p+x.size) xs

theorem backs_of_each {b : ByteArray} {off : Nat} : ∀ (xs : List Piece) (p : Nat), (∀ i (h : i < xs.length), Back b off (p+total (xs.take i)) xs[i]) → Backs b off p xs
  | [], _, _ => trivial
  | x :: xs, p, each => ⟨each 0 (Nat.succ_pos _),backs_of_each xs _ fun i h => by
      have := each (i+1) (by simpa using h)
      simpa [total,Nat.add_assoc] using this⟩

/-- What the file has for one of the functions. -/
theorem laid_row {b : ByteArray} {off addr : Nat} : ∀ (xs : List Piece) (p : Nat), off ≤ p → Laid b off addr p xs → Backs b off p xs → ∀ s ∈ spans xs,
    ∃ q enc, p ≤ q ∧ q+16 ≤ p+total xs ∧ s.record = addr+(q-off) ∧ off+Elf.number b (q+4) 4 ≤ q+4 ∧ Elf.number b (q+4-Elf.number b (q+4) 4+4) 4 = 0 ∧
      encoding b (q+4-Elf.number b (q+4) 4) = .ok enc ∧ address b enc (q+8) (addr+(q+8-off)) = .ok s.code
  | [], _, _, _, _, s, m => by simp [spans] at m
  | x :: xs, p, le, laid, backs, s, m => by
    have sum : total (x :: xs) = x.size+total xs := by simp [total]
    have rest (m : s ∈ spans xs) := laid_row xs (p+x.size) (by omega) laid.2.2.2 backs.2 s m
    rw [sum]
    cases is : x.row with
    | none =>
      obtain ⟨q,enc,a,b,more⟩ := rest (by simpa [spans,is] using m)
      exact ⟨q,enc,by omega,by omega,more⟩
    | some r =>
      have row := laid.2.2.1
      simp only [is] at row
      obtain ⟨long,inside,zero⟩ := backs.1 (by rw [is]; rfl)
      obtain ⟨_,record,enc,x1,x2,_⟩ := row
      simp only [spans,List.filterMap_cons,is,List.map_cons,List.mem_filter,List.mem_cons] at m
      rcases m with ⟨rfl | m,big⟩
      · exact ⟨p,enc,Nat.le_refl _,by omega,record,inside,zero,x1,x2⟩
      · obtain ⟨q,enc,a,b,more⟩ := rest (List.mem_filter.mpr ⟨m,big⟩)
        exact ⟨q,enc,by omega,by omega,more⟩

/-- The section at `base`, which is at `p` in the file: its records, then an end mark. They say what the inputs do. -/
structure Filled (c : Case) (base p : Nat) (xs : List Piece) (ds : List (Described × Nat)) : Prop where
  laid : Laid c.bytes p base p xs
  backs : Backs c.bytes p p xs
  held : Held c base p (total xs+4)
  disjoint : Disjoint (spans xs)
  written : ∀ x ∈ ds, Listing.written c x.1 x.2 = true
  has : ∀ x ∈ ds, ∃ code, Listing.codeOf c x.1 = some code ∧ ⟨code,x.1.size,x.2⟩ ∈ spans xs

/-- The search table is about these records. -/
structure Header (c : Case) (xs : List Piece) : Prop where
  machine : c.view.machine = .x86
  held : ∃ s p frames, c.view.segments.find? (·.kind == 0x6474e550) = some s ∧ c.near s.vaddr s.filesz = some p ∧ 12+8*(spans xs).length ≤ s.filesz ∧
    Unwind.Tabled c.bytes p s.vaddr frames ((ordered (spans xs)).map Span.row)

/-- A startup file has its own place in the section between two records. The records of its file and of later ones come after it, and the loader maps all of them. -/
def Starts (c : Case) (base p : Nat) (xs : List Piece) (ds : List (Described × Nat)) (i start : Nat) : Prop := ∃ ys zs room, xs = ys ++ zs ∧ start = base+total ys ∧
  (c.view.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none) = some room ∧
  c.near start room = some (p+total ys) ∧ total zs+4 ≤ room ∧ p+total ys+room ≤ c.bytes.size ∧
  ∀ x ∈ ds, c.program.atoms[i]!.file ≤ c.program.atoms[x.1.atom]!.file → start ≤ x.2

theorem Filled.follows {c : Case} {base p : Nat} {xs : List Piece} {ds : List (Described × Nat)} (h : Filled c base p xs ds) {i start : Nat}
    (starts : Starts c base p xs ds i start) :
    ∃ room q zs, Follows c start (ds.filter fun (d,_) => c.program.atoms[i]!.file ≤ c.program.atoms[d.atom]!.file) room q zs := by
  obtain ⟨ys,zs,room,rfl,rfl,segment,near,fits,whole,after⟩ := starts
  have laid := laid_from ys zs p (Nat.le_refl _) h.laid
  have before := laid_before ys zs p (Nat.le_refl _) h.laid
  rw [Nat.add_sub_cancel_left] at laid before
  refine ⟨room,_,zs,segment,near,laid,fits,whole,?_,fun x m => ?_⟩
  · have := h.disjoint
    rw [spans_append] at this
    exact ⟨fun s m => this.1 s (List.mem_append_right _ m),(List.pairwise_append.mp this.2).2.1⟩
  · obtain ⟨m,file⟩ := List.mem_filter.mp m
    obtain ⟨code,is,mem⟩ := h.has x m
    refine ⟨code,is,?_⟩
    rw [spans_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · have low := before _ mem
      have high := after x m (by simpa using file)
      simp only at low; omega
    · exact mem

variable {c : Case} {base p : Nat} {xs : List Piece} {ds : List (Described × Nat)}

theorem Filled.subject (h : Filled c base p xs ds) {s : Span} (m : s ∈ spans xs) : c.subject s.record = some s.code ∧ Listing.headed c s.record = true := by
  obtain ⟨q,enc,low,high,record,back,zero,encodes,reads⟩ := laid_row xs p (Nat.le_refl _) h.laid h.backs s m
  have near (k n : Nat) (some_ : 0 < n) (fits : p ≤ k) (room : k+n ≤ p+total xs+4) : c.near (base+(k-p)) n = some k := by
    have := h.held.near (k-p) n some_ (by omega)
    rwa [Nat.add_sub_of_le fits] at this
  have word : c.number (s.record+4) 4 = some (Elf.number c.bytes (q+4) 4) := by
    have := near (q+4) 4 (by decide) (by omega) (by omega)
    rw [show base+(q+4-p) = s.record+4 by omega] at this
    simp only [Case.number,this,Option.map_some]
  have code := near (q+8) 8 (by decide) (Nat.le_trans low (Nat.le_add_right _ _)) (Nat.le_trans high (Nat.le_add_right _ _))
  rw [show base+(q+8-p) = s.record+8 by omega] at code reads
  generalize Elf.number c.bytes (q+4) 4 = n at *
  have first := near (q+4-n) 4 (by decide) (by omega) (by omega)
  rw [show base+(q+4-n-p) = s.record+4-n by omega] at first
  have second := near (q+4-n+4) 4 (by decide) (by omega) (by omega)
  rw [show base+(q+4-n+4-p) = s.record+4-n+4 by omega] at second
  have le : n ≤ s.record+4 := by omega
  constructor
  · unfold Case.subject
    simp only [word,bind,Option.bind_some,guard,le,ite_true,pure,first,encodes,Except.toOption,code,reads]
  · have third : c.number (s.record+4-n+4) 4 = some 0 := by simp [Case.number,second,zero]
    unfold Listing.headed
    simp only [word,Option.any_some,le,decide_true,Bool.true_and,third,beq_self_eq_true]

theorem Filled.rows (h : Filled c base p xs ds) {ys : List Span} (part : ∀ s ∈ ys, s ∈ spans xs) (disjoint : Disjoint ys) :
    Listing.ordered c ((ordered ys).map Span.row).toArray = true := by
  have apart : Apart (ordered ys) := disjoint.apart
  simp only [Listing.ordered,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro i lt
    have size : ((ordered ys).map Span.row).toArray.size = (ordered ys).length := by simp
    rw [getElem!_pos _ i (by omega),getElem!_pos _ (i+1) (by omega)]
    have := (List.pairwise_iff_getElem.mp apart i (i+1) (by omega) (by omega) (by omega)).1
    simpa [Span.row] using this
  · rw [Array.all_eq_true_iff_forall_mem]
    intro x m
    simp only [List.mem_toArray,List.mem_map] at m
    obtain ⟨s,m,rfl⟩ := m
    have := (h.subject (part s (List.mem_mergeSort.mp m))).1
    simp [Span.row,this]

/-- **What the section holds gives the condition of the claim.** -/
theorem lists_of_filled {l : Listing} {ds : List Described} (length : l.length = ds.length)
    (filled : Filled c base p xs (ds.zip l)) (header : c.options.frameHeader = true → Header c xs)
    (starts : c.options.static = true → ∀ x ∈ c.present, Frames.named (c.data x.1) = true → Starts c base p xs (ds.zip l) x.1 x.2) : l.Lists c ds := by
  have size : (ordered (spans xs)).length = (spans xs).length := List.length_mergeSort _
  have table : c.options.frameHeader = true → Listing.indexed c (ds.zip l) = true ∧ Listing.tableOrdered c = true := fun asked => by
    obtain ⟨machine,s,q,frames,segment,loaded,room,table⟩ := header asked
    have rows := Unwind.unwind_tabled machine segment loaded (by simp only [List.length_map,size]; exact room) table
    refine ⟨indexed_of_tabled machine segment loaded (by rw [size]; exact room) table filled.disjoint.apart fun x m => ?_,?_⟩
    · obtain ⟨code,is,mem⟩ := filled.has x m
      exact ⟨code,is,List.mem_mergeSort.mpr mem⟩
    · simp [Listing.tableOrdered,rows,filled.rows (fun _ m => m) filled.disjoint]
  have register : c.options.static = true → Listing.registered c (ds.zip l) = true ∧ Listing.registeredOrdered c = true := fun static => by
    refine ⟨registered_of_follows fun x m named => filled.follows (starts static x m named),?_⟩
    simp only [Listing.registeredOrdered,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine .inr fun x mem => (Bool.eq_false_or_eq_true (Frames.named (c.data x.1))).symm.imp id fun named => ?_
    obtain ⟨ys,zs,room,rfl,start,segment,near,fits,whole,_⟩ := starts static x mem named
    have laid := laid_from ys zs p (Nat.le_refl _) filled.laid
    rw [Nat.add_sub_cancel_left,← start] at laid
    have disjoint : Disjoint (spans zs) := by
      have := filled.disjoint
      rw [spans_append] at this
      exact ⟨fun s m => this.1 s (List.mem_append_right _ m),(List.pairwise_append.mp this.2).2.1⟩
    rw [listing_laid segment near laid fits whole disjoint,Option.all_some]
    exact filled.rows (fun s m => by rw [spans_append]; exact List.mem_append_right _ m) disjoint
  intro x m
  simp only [Listing.conditions,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using length
  · exact List.all_eq_true.mpr fun y m => filled.written y m
  · cases asked : c.options.frameHeader with
    | false => simp [Listing.indexed,asked]
    | true => exact (table asked).1
  · cases static : c.options.static with
    | false => simp [Listing.registered,static]
    | true => exact (register static).1
  · refine List.all_eq_true.mpr fun a mem => ?_
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    have both : (ds[i],l[i]) ∈ ds.zip l := List.mem_iff_getElem.mpr ⟨i,by simp; omega,by simp⟩
    obtain ⟨code,_,m⟩ := filled.has _ both
    exact (filled.subject m).2
  · cases asked : c.options.frameHeader with
    | false => simp [Listing.tableOrdered,asked]
    | true => exact (table asked).2
  · cases static : c.options.static with
    | false => simp [Listing.registeredOrdered,static]
    | true => exact (register static).2

#print axioms lists_of_filled
#print axioms Copied.header
#print axioms Copied.description
end SystemLink.Stages
