import ResponseSplit
import CoreLinkCommand

/-! Bald splits a response file into the words that the reference reads. The reference works on characters, and
Bald on their bytes. -/
open Aeneas Aeneas.Std Result bald_response_bytes bald_response_bytes.quoting
open CoreLink.Command (Word gnuFrom splitGnu unixSpace escapes)
namespace CliResponse.Extracted
set_option linter.unusedSimpArgs false

/-- The bytes of characters as the translated code stores them. -/
def encoded (cs : List Char) : Octets := cs.flatMap fun c => (String.utf8EncodeChar c).map fun b => ⟨b.toBitVec⟩

theorem encoded_append (xs ys : List Char) : encoded (xs ++ ys) = encoded xs ++ encoded ys := List.flatMap_append
theorem encoded_cons (c : Char) (cs : List Char) : encoded (c :: cs) = encoded [c] ++ encoded cs := encoded_append [c] cs

private theorem ascii {c : Char} (h : c.toNat < 128) : ∃ b : Std.U8, encoded [c] = [b] ∧ b.val = c.toNat := by
  refine ⟨⟨c.toNat.toUInt8.toBitVec⟩,?_,?_⟩
  · have : c.val.toNat ≤ 0x7f := by change c.toNat ≤ _; omega
    simp only [encoded,List.flatMap_cons,List.flatMap_nil,List.append_nil,String.utf8EncodeChar,this,ite_true]
    rfl
  · change c.toNat % 256 = _
    omega

private theorem high {c : Char} (h : ¬ c.toNat < 128) : ∀ b ∈ encoded [c], 128 ≤ b.val := by
  intro b mem
  simp only [encoded,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] at mem
  obtain ⟨u,mem,rfl⟩ := mem
  change 128 ≤ u.toNat
  have big : ¬ c.val.toNat ≤ 0x7f := by change ¬ c.toNat ≤ _; omega
  simp only [String.utf8EncodeChar,big,ite_false] at mem
  split at mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
  split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
  · rcases mem with rfl | rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega

/-- The kinds of a character, as numbers. -/
private theorem space_nat (c : Char) : unixSpace c = decide (c.toNat = 9 ∨ c.toNat = 10 ∨ c.toNat = 11 ∨ c.toNat = 12 ∨ c.toNat = 13 ∨ c.toNat = 32) := by
  have eq (d : Char) : (c == d) = decide (c.toNat = d.toNat) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    exact ⟨congrArg Char.toNat,fun e => Char.ext (UInt32.toNat_inj.mp e)⟩
  have white : c.isWhitespace = (c == ' ' || c == '\t' || c == '\r' || c == '\n') := by
    simp only [Char.isWhitespace,beq_eq_decide]
  rw [unixSpace,white]
  simp only [eq,Char.reduceToNat]
  rw [Bool.eq_iff_iff]
  simp
  omega

private def mode : Quote → Option Char
  | .Unquoted => none
  | .Single => some '\''
  | .Double => some '"'

/-- Bytes that stand for themselves whatever comes next. -/
private theorem literal (q : Quote) (xs t : Octets) (h : ∀ b ∈ xs, ∀ n, parseStep true q b n = (⟨1#usize,some b⟩,q)) :
    posixText true q (xs ++ t) = (xs ++ (posixText true q t).1,xs.length + (posixText true q t).2) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rw [List.cons_append,posixText.eq_def]
    simp [h b (by simp),ih fun b m => h b (by simp [m])]
    omega

private theorem kind_high (gnu : Bool) {n : Nat} (h : 128 ≤ n) : byteKind gnu n = .plain := by
  unfold byteKind
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- A character that stands for itself inside `q`. -/
private def Plain (q : Quote) (c : Char) : Prop :=
  c ≠ '\\' ∧ match q with
    | .Unquoted => c ≠ '"' ∧ c ≠ '\'' ∧ unixSpace c = false
    | .Single => c ≠ '\''
    | .Double => c ≠ '"'

private theorem nat_ne {c d : Char} (h : c ≠ d) : c.toNat ≠ d.toNat := fun e => h (Char.ext (UInt32.toNat_inj.mp e))

private theorem plain_char (q : Quote) (c : Char) (h : Plain q c) (t : Octets) :
    posixText true q (encoded [c] ++ t) = (encoded [c] ++ (posixText true q t).1,(encoded [c]).length + (posixText true q t).2) := by
  apply literal
  intro b mem n
  by_cases low : c.toNat < 128
  · obtain ⟨x,e,v⟩ := ascii low
    rw [e] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨slash,rest⟩ := h
    have slash := nat_ne slash
    simp only [Char.reduceToNat] at slash
    have s : b ≠ 92#u8 := fun h => slash (by rw [← v,h]; rfl)
    cases q with
    | Unquoted =>
      obtain ⟨a,b',c'⟩ := rest
      have a := nat_ne a
      have b' := nat_ne b'
      rw [space_nat] at c'
      simp only [Char.reduceToNat,decide_eq_false_iff_not] at a b' c'
      have : byteKind true b.val = .plain := by
        unfold byteKind
        rw [ite_eq_right (by simp; omega),ite_eq_right (by omega)]
      simp [parseStep,this]
    | Single =>
      have a := nat_ne rest
      simp only [Char.reduceToNat] at a
      have : b ≠ 39#u8 := fun h => a (by rw [← v,h]; rfl)
      cases k : byteKind true b.val <;> simp [parseStep,k,s,this]
    | Double =>
      have a := nat_ne rest
      simp only [Char.reduceToNat] at a
      have : b ≠ 34#u8 := fun h => a (by rw [← v,h]; rfl)
      cases k : byteKind true b.val <;> simp [parseStep,k,s,this]
  · have := kind_high true (high low b mem)
    simp [parseStep,this]

private theorem slash_byte : encoded ['\\'] = [92#u8] := by decide
private theorem double_byte : encoded ['"'] = [34#u8] := by decide
private theorem single_byte : encoded ['\''] = [39#u8] := by decide

private theorem step (q r : Quote) (b : Std.U8) (t : Octets) (h : parseStep true q b t.head? = (⟨1#usize,none⟩,r)) :
    posixText true q (b :: t) = ((posixText true r t).1,1 + (posixText true r t).2) := by
  rw [posixText.eq_def]
  simp [h]

/-- A character after a backslash that escapes it. -/
private theorem escaped (q : Quote) (d : Char) (t : Octets) (on : q = .Unquoted ∨ q = .Double ∧ escapes d = true) (line : d ≠ '\n') :
    posixText true q (92#u8 :: (encoded [d] ++ t)) = (encoded [d] ++ (posixText true q t).1,1 + (encoded [d]).length + (posixText true q t).2) := by
  have line := nat_ne line
  simp only [Char.reduceToNat] at line
  by_cases low : d.toNat < 128
  · obtain ⟨x,e,v⟩ := ascii low
    have able : q = .Double → x.val = 10 ∨ x.val = 34 ∨ x.val = 36 ∨ x.val = 92 ∨ x.val = 96 := by
      intro h
      obtain h' | ⟨_,h⟩ := on
      · rw [h] at h'; cases h'
      · simp only [escapes,Bool.or_eq_true,beq_iff_eq] at h
        rcases h with (((h | h) | h) | h) | h <;> subst h <;> simp [v]
    have go : parseStep true q 92#u8 (some x) = (⟨2#usize,some x⟩,q) := by
      have k : byteKind true 92 = .syntax := by decide
      have ne : x.val ≠ 10 := by omega
      cases q with
      | Unquoted => simp [parseStep,k,escape,ne]
      | Double => rcases able rfl with h | h | h | h | h <;> simp [parseStep,k,escape,h]; omega
      | Single => simp at on
    rw [e,posixText.eq_def]
    simp [go]
  · have big := high low
    have unquoted : q = .Unquoted := by
      rcases on with h | ⟨_,h⟩
      · exact h
      · simp only [escapes,Bool.or_eq_true,beq_iff_eq] at h
        rcases h with (((h | h) | h) | h) | h <;> subst h <;> simp at low
    subst unquoted
    cases e : encoded [d] with
    | nil =>
      have : (encoded [d]).length = d.utf8Size := by simp [encoded]
      rw [e] at this
      have := d.utf8Size_pos
      simp at *
      omega
    | cons x xs =>
      rw [e] at big
      have go : parseStep true .Unquoted 92#u8 (some x) = (⟨2#usize,some x⟩,.Unquoted) := by
        have k : byteKind true 92 = .syntax := by decide
        have ne : x.val ≠ 10 := by have := big x (by simp); omega
        simp [parseStep,k,escape,ne]
      rw [posixText.eq_def]
      simp only [List.cons_append,List.head?_cons,go]
      have more := literal .Unquoted xs t fun b m n => by simp [parseStep,kind_high true (big b (by simp [m]))]
      simp [more]
      omega

/-- One word, read by both from the same characters. -/
private theorem one (n : Nat) (q : Quote) (cs : List Char) (size : cs.length ≤ n) :
    ∃ text used rest, cs = used ++ rest ∧ posixText true q (encoded cs) = (encoded text,(encoded used).length) ∧
      ∀ w done, gnuFrom (mode q) (some w) done cs = gnuFrom none none (String.ofList (w.reverse ++ text) :: done) rest := by
  induction n generalizing q cs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp size)
    exact ⟨[],[],[],rfl,by simp [encoded,posixText],fun w done => by simp [gnuFrom,Word.finish]⟩
  | succ n ih =>
    cases cs with
    | nil => exact ⟨[],[],[],rfl,by simp [encoded,posixText],fun w done => by simp [gnuFrom,Word.finish]⟩
    | cons c cs =>
    simp only [List.length_cons] at size
    by_cases plain : Plain q c
    · obtain ⟨text,used,rest,split,bytes,words⟩ := ih q cs (by omega)
      refine ⟨c :: text,c :: used,rest,by rw [split]; rfl,?_,fun w done => ?_⟩
      · rw [encoded_cons,plain_char q c plain,bytes,encoded_cons c text,encoded_cons c used,List.length_append]
      · obtain ⟨slash,plain⟩ := plain
        have go := words (c :: w) done
        rw [List.reverse_cons,List.append_assoc] at go
        rw [← show ([c] ++ text) = c :: text from rfl,← go]
        cases q <;> simp only [mode] at plain ⊢ <;> rw [gnuFrom] <;> simp [plain,Word.push] <;> simpa using slash
    by_cases slash : c = '\\'
    · subst slash
      have kept (h : ∀ m, parseStep true q 92#u8 (encoded cs).head? = m → m = (⟨1#usize,some 92#u8⟩,q))
          (g : ∀ w done, gnuFrom (mode q) (some w) done ('\\' :: cs) = gnuFrom (mode q) (some ('\\' :: w)) done cs) :
          ∃ text used rest, '\\' :: cs = used ++ rest ∧ posixText true q (encoded ('\\' :: cs)) = (encoded text,(encoded used).length) ∧
            ∀ w done, gnuFrom (mode q) (some w) done ('\\' :: cs) = gnuFrom none none (String.ofList (w.reverse ++ text) :: done) rest := by
        obtain ⟨text,used,rest,split,bytes,words⟩ := ih q cs (by omega)
        refine ⟨'\\' :: text,'\\' :: used,rest,by rw [split]; rfl,?_,fun w done => ?_⟩
        · rw [encoded_cons,encoded_cons _ text,encoded_cons _ used,slash_byte,List.singleton_append,posixText.eq_def]
          simp [h _ rfl,bytes]
          omega
        · rw [g,words]
          simp
      have k : byteKind true 92 = .syntax := by decide
      by_cases single : q = .Single
      · subst single
        refine kept (fun m e => by rw [← e]; simp [parseStep,k,escape]) fun w done => ?_
        rw [gnuFrom.eq_def]
        simp [mode,Word.push]
      have open_ : (mode q == some '\'') = false := by cases q <;> simp [mode] at single ⊢
      cases cs with
      | nil =>
        refine ⟨[],['\\'],[],rfl,?_,fun w done => ?_⟩
        · rw [slash_byte,posixText.eq_def]
          cases q <;> simp [parseStep,k,escape,encoded,posixText] at single ⊢
        · rw [gnuFrom.eq_def]
          simp [open_,gnuFrom,Word.finish]
      | cons d cs =>
      simp only [List.length_cons] at size
      by_cases on : q = .Unquoted ∨ q = .Double ∧ escapes d = true
      · obtain ⟨text,used,rest,split,bytes,words⟩ := ih q cs (by omega)
        have lit : (mode q == some '"' && !escapes d) = false := by
          rcases on with rfl | ⟨rfl,h⟩
          · simp [mode]
          · simp [mode,h]
        by_cases line : d = '\n'
        · subst line
          refine ⟨text,'\\' :: '\n' :: used,rest,by rw [split]; rfl,?_,fun w done => ?_⟩
          · have lf : encoded ['\n'] = [10#u8] := by decide
            rw [encoded_cons,encoded_cons '\n',encoded_cons _ (_ :: used),encoded_cons _ used,slash_byte,lf,List.singleton_append,posixText.eq_def]
            have go : parseStep true q 92#u8 (some 10#u8) = (⟨2#usize,none⟩,q) := by
              rcases on with rfl | ⟨rfl,_⟩ <;> simp [parseStep,k,escape]
            simp [go,bytes]
            omega
          · rw [← words,gnuFrom.eq_def]
            simp [open_,lit]
        · refine ⟨d :: text,'\\' :: d :: used,rest,by rw [split]; rfl,?_,fun w done => ?_⟩
          · rw [encoded_cons,encoded_cons d,encoded_cons _ (_ :: used),encoded_cons _ used,encoded_cons _ text,slash_byte,List.singleton_append,
              escaped q d _ on line,bytes]
            simp
            omega
          · have go := words (d :: w) done
            rw [List.reverse_cons,List.append_assoc] at go
            rw [← show ([d] ++ text) = d :: text from rfl,← go,gnuFrom.eq_def]
            simp [open_,lit,line,Word.push]
      · obtain rfl : q = .Double := by cases q <;> simp at single on ⊢
        have off : escapes d = false := by simpa using on
        have ne : d ≠ '"' ∧ d ≠ '\\' := by constructor <;> rintro rfl <;> simp [escapes] at off
        refine kept (fun m e => ?_) fun w done => ?_
        · rw [← e]
          have never : ∀ x ∈ (encoded (d :: cs)).head?, ¬ [10,34,36,92,96].contains x.val := by
            intro x m
            by_cases low : d.toNat < 128
            · obtain ⟨y,e,v⟩ := ascii low
              rw [encoded_cons,e] at m
              obtain rfl : y = x := by simpa using m
              rw [v]
              intro h
              simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at h
              have same (c : Char) : d.toNat = c.toNat → d = c := fun e => Char.ext (UInt32.toNat_inj.mp e)
              rcases h with h | h | h | h | h
              · rw [same '\n' h] at off; simp [escapes] at off
              · rw [same '"' h] at off; simp [escapes] at off
              · rw [same '$' h] at off; simp [escapes] at off
              · rw [same '\\' h] at off; simp [escapes] at off
              · rw [same '`' h] at off; simp [escapes] at off
            · have big := high low
              rw [encoded_cons,List.head?_append] at m
              cases e : encoded [d] with
              | nil =>
                have : (encoded [d]).length = d.utf8Size := by simp [encoded]
                rw [e] at this
                have := d.utf8Size_pos
                simp at *
                omega
              | cons y ys =>
                rw [e] at m big
                obtain rfl : y = x := by simpa using m
                have := big y (by simp)
                simp
                omega
          have some_ : ∃ x, (encoded (d :: cs)).head? = some x := by
            have : (encoded (d :: cs)).length ≠ 0 := by
              rw [encoded_cons,List.length_append]
              have : (encoded [d]).length = d.utf8Size := by simp [encoded]
              have := d.utf8Size_pos
              omega
            cases h : encoded (d :: cs) with
            | nil => rw [h] at this; simp at this
            | cons x xs => exact ⟨x,rfl⟩
          obtain ⟨x,hx⟩ := some_
          have never := never x hx
          rw [hx]
          have k : byteKind true (92#u8 : Std.U8).val = .syntax := k
          simp only [parseStep,k,ite_true,escape,never]
          simp
        · have l : (d == '\n') = false := by
            simp only [beq_eq_false_iff_ne]
            rintro rfl
            simp [escapes] at off
          rw [gnuFrom.eq_def]
          conv => rhs; rw [gnuFrom.eq_def]
          simp [mode,off,l,Word.push,ne]
    by_cases space : q = .Unquoted ∧ unixSpace c = true
    · obtain ⟨rfl,space⟩ := space
      refine ⟨[],[],c :: cs,rfl,?_,fun w done => ?_⟩
      · rw [space_nat,decide_eq_true_eq] at space
        obtain ⟨b,e,v⟩ := ascii (c := c) (by omega)
        have : byteKind true b.val = .space := by
          unfold byteKind
          rw [ite_eq_left (by simp; omega)]
        rw [encoded_cons,e,List.singleton_append,posixText.eq_def]
        simp [parseStep,this,encoded]
      · have quotes : c ≠ '"' ∧ c ≠ '\'' := by constructor <;> rintro rfl <;> simp [unixSpace] at space
        have go (word : CoreLink.Command.Word) (done : List String) : gnuFrom none word done (c :: cs) = gnuFrom none none (word.finish done) cs := by
          rw [gnuFrom]
          · simp [space,quotes]
          · simpa using slash
        rw [mode,go,go]
        simp [Word.finish]
    have turn (r : Quote) (b : Std.U8) (e : encoded [c] = [b]) (h : ∀ n, parseStep true q b n = (⟨1#usize,none⟩,r))
        (g : ∀ w done, gnuFrom (mode q) (some w) done (c :: cs) = gnuFrom (mode r) (some w) done cs) :
        ∃ text used rest, c :: cs = used ++ rest ∧ posixText true q (encoded (c :: cs)) = (encoded text,(encoded used).length) ∧
          ∀ w done, gnuFrom (mode q) (some w) done (c :: cs) = gnuFrom none none (String.ofList (w.reverse ++ text) :: done) rest := by
      obtain ⟨text,used,rest,split,bytes,words⟩ := ih r cs (by omega)
      refine ⟨text,c :: used,rest,by rw [split]; rfl,?_,fun w done => by rw [g,words]⟩
      rw [encoded_cons,encoded_cons _ used,e,List.singleton_append,step q r b _ (h _),bytes]
      simp
      omega
    have k1 : byteKind true 34 = .syntax := by decide
    have k2 : byteKind true 39 = .syntax := by decide
    by_cases double : c = '"'
    · subst double
      cases q with
      | Unquoted => exact turn .Double _ double_byte (fun n => by simp [parseStep,k1]) fun w done => by rw [gnuFrom.eq_def]; simp [mode]
      | Double => exact turn .Unquoted _ double_byte (fun n => by simp [parseStep,k1]) fun w done => by rw [gnuFrom.eq_def]; simp [mode]
      | Single => exact absurd ⟨by decide,by decide⟩ plain
    by_cases tick : c = '\''
    · subst tick
      cases q with
      | Unquoted => exact turn .Single _ single_byte (fun n => by simp [parseStep,k2]) fun w done => by rw [gnuFrom.eq_def]; simp [mode]
      | Single => exact turn .Unquoted _ single_byte (fun n => by simp [parseStep,k2]) fun w done => by rw [gnuFrom.eq_def]; simp [mode]
      | Double => exact absurd ⟨by decide,by decide⟩ plain
    refine absurd ⟨slash,?_⟩ plain
    cases q
    · exact ⟨double,tick,by simpa using space⟩
    · exact tick
    · exact double

/-- Bald and the reference find the same words. -/
theorem same_words (s : String) : posixTexts true (encoded s.toList) = (splitGnu s).map fun w => encoded w.toList := by
  suffices ∀ n cs done, cs.length ≤ n → (gnuFrom none none done cs).map (fun w => encoded w.toList) =
      (done.reverse.map fun w => encoded w.toList) ++ posixTexts true (encoded cs) by
    simpa [splitGnu] using (this _ s.toList [] le_rfl).symm
  intro n
  induction n with
  | zero =>
    intro cs done size
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp size)
    simp [gnuFrom,Word.finish,encoded,posixTexts]
  | succ n ih =>
    intro cs done size
    cases cs with
    | nil => simp [gnuFrom,Word.finish,encoded,posixTexts]
    | cons c cs =>
    simp only [List.length_cons] at size
    by_cases space : unixSpace c = true
    · have nat := space
      rw [space_nat,decide_eq_true_eq] at nat
      obtain ⟨b,e,v⟩ := ascii (c := c) (by omega)
      have kind_ : byteKind true b.val = .space := by
        unfold byteKind
        rw [ite_eq_left (by simp; omega)]
      have quotes : c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '\\' := by refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> revert space <;> decide
      have go := ih cs done (by omega)
      rw [encoded_cons,e,texts_spaces true [b] _ (by simpa using kind_),← go,gnuFrom]
      · simp [space,quotes,Word.finish]
      · simpa using quotes.2.2
    · have fresh : gnuFrom none none done (c :: cs) = gnuFrom none (some []) done (c :: cs) := by
        rw [gnuFrom.eq_def]
        conv => rhs; rw [gnuFrom.eq_def]
        split <;> rename_i e
        · cases e
        · rfl
        · cases e
          simp [Word.push,space]
      obtain ⟨text,used,rest,split,bytes,words⟩ := one _ .Unquoted (c :: cs) le_rfl
      have first : ∃ b more, encoded (c :: cs) = b :: more ∧ byteKind true b.val ≠ .space := by
        cases e : encoded [c] with
        | nil =>
          have : (encoded [c]).length = c.utf8Size := by simp [encoded]
          rw [e] at this
          have := c.utf8Size_pos
          simp at *
          omega
        | cons b more =>
          refine ⟨b,more ++ encoded cs,by rw [encoded_cons,e]; rfl,?_⟩
          by_cases low : c.toNat < 128
          · obtain ⟨x,e',v⟩ := ascii low
            rw [e] at e'
            obtain ⟨rfl,_⟩ := List.cons.inj e'
            rw [space_nat,decide_eq_true_eq] at space
            unfold byteKind
            rw [ite_eq_right (by simp; omega)]
            split <;> simp
          · rw [kind_high true (high low b (by rw [e]; simp))]
            simp
      obtain ⟨b,more,e,ns⟩ := first
      have moves := word_moves true b more ns
      rw [← e,bytes] at moves
      have some_ : used ≠ [] := by rintro rfl; simp [encoded] at moves
      have smaller : rest.length ≤ n := by
        have := congrArg List.length split
        have := List.length_pos_iff.mpr some_
        simp at *
        omega
      have go := ih rest (String.ofList text :: done) smaller
      have cut := texts_word true b more ns
      rw [← e,bytes] at cut
      have w := words [] done
      simp only [List.reverse_nil,List.nil_append] at w
      rw [fresh,show (none : Option Char) = mode .Unquoted from rfl,w,go,cut,split,encoded_append,List.drop_left]
      simp

/-- For the bytes of a text, `posix_words` gives the arguments that the reference reads from it. -/
theorem reads_reference (s : String) (bytes : Slice Std.U8) (same : bytes.val = encoded s.toList)
    (room : 2 * bytes.val.length ≤ Std.Usize.max) :
    ∃ words v, posix_words true bytes (alloc.vec.Vec.new Std.U8) = ok (words,v) ∧
      words.val.map (wordOf bytes v) = (splitGnu s).map fun w => encoded w.toList := by
  obtain ⟨words,v,run,texts⟩ := posix_words_exact true bytes room
  exact ⟨words,v,run,by rw [texts,same,same_words]⟩

/-- `-o 'a b' "c\\"d"` -/
theorem reference_example : ∃ bytes : Slice Std.U8, bytes.val = encoded "-o 'a b' \"c\\\"d\"".toList ∧
    ∃ words v, posix_words true bytes (alloc.vec.Vec.new Std.U8) = ok (words,v) ∧
      words.val.map (wordOf bytes v) = ["-o","a b","c\"d"].map fun w => encoded w.toList := by
  have few : (encoded "-o 'a b' \"c\\\"d\"".toList).length = 15 := by decide +kernel
  let bytes : Slice Std.U8 := .from (encoded "-o 'a b' \"c\\\"d\"".toList) (by rw [few]; scalar_tac)
  have is : bytes.val = encoded "-o 'a b' \"c\\\"d\"".toList := by simp [bytes]
  have words : splitGnu "-o 'a b' \"c\\\"d\"" = ["-o","a b","c\"d"] := by decide +kernel
  exact ⟨bytes,is,words ▸ reads_reference _ bytes is (by rw [is,few]; scalar_tac)⟩

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms reads_reference
#print axioms reference_example
