import CommandSpelled

/-! Bald's own loop over the words of a command line: what `bald_args_plain::words::read` does with the
words of a covered line. The general parser starts after the last word that it read. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions CommandLine CommandRead CommandSpelled
open bald_args_plain.words
namespace CommandTaken
variable {σ : Type} [Foreign σ]

abbrev Machine := Option bald_elf_types.Arch

/-- What `word` returns for a state. -/
def packed (n : Std.Usize) (b : Bald σ) (e : Machine) := (n,b.input,b.common,b.stack,b.layout,b.link,b.dynamic,b.macho,e)

abbrev taken (a : Str) (next : Option Str) (b : Bald σ) (e : Machine) :=
  word a next b.input b.stack b.common b.layout b.link b.dynamic b.macho e

theorem reads_value (o : Option Str) :
    IteratorStream.Reads Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next ⟨o⟩ o.toList := by
  cases o with
  | none => exact .nil (j := ⟨none⟩) rfl
  | some x => exact .cons (j := ⟨none⟩) rfl (.nil (j := ⟨none⟩) rfl)

theorem left_value {v : Value} {o : Option Str}
    (h : IteratorStream.Reads Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next v o.toList) : v = ⟨o⟩ := by
  obtain ⟨v⟩ := v
  cases o with
  | none =>
    cases h with
    | nil stop =>
      cases v with
      | none => rfl
      | some x => simp [Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next,core.option.Option.take] at stop
  | some x =>
    cases h with
    | cons step rest =>
      cases v with
      | none => simp [Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next,core.option.Option.take] at step
      | some y =>
        simp [Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr.next,core.option.Option.take] at step
        rw [step.1]

/-- `str` for the short words of this file, in a form that can be computed. -/
def lit (w : String) : Str :=
  if h : w.toByteArray.size ≤ 64 then toStr w (h.trans (by rw [U32.max_eq]; omega)) else toStr ""

theorem str_lit {w : String} (h : w.toByteArray.size ≤ 64) : str w = lit w := by
  rw [lit,dite_eq_left h,toStr_str]

theorem plain_took {a : Str} {o o' : Option Str} {b b' : Bald σ} (h : Took a o.toList b o'.toList b') :
    plain Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr a ⟨o⟩ b.input b.stack b.common b.layout b.link
      b.dynamic b.macho = ok ((true,⟨o'⟩),b'.input,b'.common,b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho) := by
  obtain ⟨j,rest,e⟩ := h Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr _ (reads_value o)
  cases left_value rest
  unfold plain
  rw [show (⟨false,false⟩ : bald_args_plain.Grammar) = gnu from rfl,e]
  simp only [bind_ok]
  rfl

/-- `word` gives such a word to `joined` first. -/
def reaches (a : Str) : Bool :=
  a ≠ lit "-" && ([45#u8] : List Std.U8).isPrefixOf a.val && a ≠ lit "-z" && a ≠ lit "-m" && a ≠ lit "--dll"

theorem lits : str "-" = lit "-" ∧ str "-z" = lit "-z" ∧ str "-m" = lit "-m" ∧ str "--dll" = lit "--dll" := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact str_lit (by decide +kernel)

theorem dash (a : Str) : core.str.Str.starts_with core.str.pattern.PatternChar a '-' =
    ok (([45#u8] : List Std.U8).isPrefixOf a.val) := by
  have : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  simp only [core.str.Str.starts_with,core.str.pattern.width,this,List.find?_cons,List.find?_nil]
  cases ([45#u8] : List Std.U8).isPrefixOf a.val <;> rfl

/-- Go past a call with a known result. -/
theorem after_ok {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β} (e : m = ok x) (k : f x = r) :
    m >>= f = r := by subst e; exact (bind_ok _ _).trans k

theorem word_split {a : Str} {next : Option Str} {b : Bald σ} {e : Machine} (r : reaches a = true) {o v b'}
    (j : joined a = ok (some (o,v))) (h : Took o [v] b [] b') : taken a next b e = ok (packed 1#usize b' e) := by
  simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨r1,r2⟩,r3⟩,r4⟩,r5⟩ := r
  simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2,dash,r1,r2,r3,r4,r5,decide_false,
    Bool.false_eq_true,↓reduceIte,bind_ok,j]
  exact after_ok (plain_took (o := some v) (o' := none) h) rfl

theorem word_alone {a : Str} {next : Option Str} {b : Bald σ} {e : Machine} (r : reaches a = true) {b'}
    (j : joined a = ok none) (h : Took a next.toList b next.toList b') : taken a next b e = ok (packed 1#usize b' e) := by
  simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨r1,r2⟩,r3⟩,r4⟩,r5⟩ := r
  simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2,dash,r1,r2,r3,r4,r5,decide_false,
    Bool.false_eq_true,↓reduceIte,bind_ok,j,plain_took h]
  cases next <;> rfl

theorem word_value {a x : Str} {b : Bald σ} {e : Machine} (r : reaches a = true) {b'}
    (j : joined a = ok none) (h : Took a [x] b [] b') : taken a (some x) b e = ok (packed 2#usize b' e) := by
  simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨r1,r2⟩,r3⟩,r4⟩,r5⟩ := r
  simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2,dash,r1,r2,r3,r4,r5,decide_false,
    Bool.false_eq_true,↓reduceIte,bind_ok,j,plain_took (o := some x) (o' := none) h]
  rfl

/-- What follows this text. -/
def after (n : String) (a : Str) : Option Str :=
  if (lit n).val.isPrefixOf a.val then some (Str.dropBytes a (lit n).val.length) else none

theorem strip (n : String) (a : Str) :
    core.str.Str.strip_prefix core.str.pattern.PatternStr a (lit n) = ok (after n a) := by
  simp only [core.str.Str.strip_prefix,core.str.pattern.width,List.find?_cons,List.find?_nil,after]
  cases (lit n).val.isPrefixOf a.val <;> rfl

theorem starts_text (n : String) (a : Str) :
    core.str.Str.starts_with core.str.pattern.PatternStr a (lit n) = ok ((lit n).val.isPrefixOf a.val) := by
  simp only [core.str.Str.starts_with,core.str.pattern.width,List.find?_cons,List.find?_nil]
  cases (lit n).val.isPrefixOf a.val <;> rfl

/-- `joined` without the monad. -/
def parted (a : Str) : Option (Str × Str) :=
  match after "-L" a with
  | some v => if v.val.isEmpty then none else some (lit "-L",v)
  | none => match after "-l" a with
    | some v => if v.val.isEmpty || ["ibrary","to-O","arge-address-aware"].any (fun n => (lit n).val.isPrefixOf v.val)
        then none else some (lit "-l",v)
    | none => ["--output","--library","--library-path","--entry","--undefined"].findSome? fun n =>
      (after (n ++ "=") a).map (lit n,·)

theorem joined_eq (a : Str) : joined a = ok (parted a) := by
  have empty (v : Str) : core.str.Str.is_empty v = ok v.val.isEmpty := by
    simp [core.str.Str.is_empty]
  unfold joined parted
  have words : ∀ w ∈ ["-L","-l","--output=","--library=","--library-path=","--entry=","--undefined=","ibrary","to-O",
      "arge-address-aware","--output","--library","--library-path","--entry","--undefined"], str w = lit w := by
    simp only [List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> exact str_lit (by decide +kernel)
  simp only [List.forall_mem_cons] at words
  obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,_⟩ := words
  simp only [toStr_str,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,strip,bind_ok]
  cases after "-L" a with
  | some v => simp only [empty,bind_ok]; split <;> rfl
  | none =>
  simp only
  cases after "-l" a with
  | some v =>
    simp only [starts_text,empty,bind_ok,List.any_cons,List.any_nil]
    by_cases a1 : (lit "ibrary").val.isPrefixOf v.val = true <;> by_cases a2 : (lit "to-O").val.isPrefixOf v.val = true <;>
      by_cases a3 : (lit "arge-address-aware").val.isPrefixOf v.val = true <;> by_cases a4 : v.val.isEmpty = true <;>
      simp [a1,a2,a3,a4]
  | none =>
  simp only [List.findSome?_cons,List.findSome?_nil,show "--output" ++ "=" = "--output=" from rfl,
    show "--library" ++ "=" = "--library=" from rfl,show "--library-path" ++ "=" = "--library-path=" from rfl,
    show "--entry" ++ "=" = "--entry=" from rfl,show "--undefined" ++ "=" = "--undefined=" from rfl]
  cases after "--output=" a <;> cases after "--library=" a <;> cases after "--library-path=" a <;>
    cases after "--entry=" a <;> cases after "--undefined=" a <;> rfl

/-- No option in the tables has its value in the same word. -/
def whole (a : Str) : Bool := reaches a && (parted a).isNone

theorem whole_words : (∀ r ∈ scopes, whole (lit r.1) = true) ∧ (∀ r ∈ sections, whole (lit r.1) = true) ∧
    (∀ r ∈ removals, whole (lit r.1) = true) ∧ (∀ r ∈ kinds, whole (lit r.1) = true) ∧
    ∀ r ∈ operands, whole (lit r.1) = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [scopes,sections,removals,kinds,operands,List.forall_mem_cons] <;> decide +kernel

theorem of_whole {a : Str} (h : whole a = true) : reaches a = true ∧ joined a = ok none := by
  unfold whole at h
  rw [Bool.and_eq_true] at h
  exact ⟨h.1,by rw [joined_eq,Option.isNone_iff_eq_none.mp h.2]⟩

theorem word_machine {a x : Str} {b : Bald σ} {e : Machine} (ha : a = str "-m") (hx : x = str "elf_x86_64") :
    taken a (some x) b e = ok (packed 2#usize b (some .X86_64)) := by
  subst ha hx
  have r1 : lit "-m" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-m").val = true := by decide +kernel
  have r3 : lit "-m" ≠ lit "-z" := by decide +kernel
  simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2,dash,r1,r2,r3,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,bind_ok,core.cmp.impls.PartialEqShared.ne]
  simp [packed]

theorem word_keyword {a x : Str} {b : Bald σ} {e : Machine} (ha : a = str "-z") {w k z} (known : (w,k) ∈ keywords)
    (p : bald_args_z_switches.Switch.parse x false = ok (some k)) (s : bald_args_z_switches.Switch.set k.1 b.link.z k.2 = ok z) :
    taken a (some x) b e = ok (packed 2#usize {b with link := {b.link with z}} e) := by
  subst ha
  have r1 : lit "-z" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-z").val = true := by decide +kernel
  simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2,dash,r1,r2,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,bind_ok,p]
  simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at known
  obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ := known <;>
    exact after_ok s rfl

theorem word_file {a : Str} {next : Option Str} {b : Bald σ} {e : Machine} {i}
    (f : a = str "-" ∨ ([45#u8] : List Std.U8).isPrefixOf a.val = false)
    (p : bald_args_state.InputState.push_file (core.convert.IntoFrom alloc.borrow.CowStr.FromStr) b.input a = ok i) :
    taken a next b e = ok (packed 1#usize {b with input := i} e) := by
  by_cases d : a = str "-"
  · simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,d,decide_true,↓reduceIte,bind_ok]
    rw [← d]; exact after_ok p rfl
  · simp only [taken,word,core.str.traits.PartialEqStr.eq,toStr_str,d,dash,f.resolve_left d,decide_false,
      Bool.false_eq_true,↓reduceIte,bind_ok,p]
    rfl

/-! The text of a word and of its parts. -/

theorem text_of_bytes {a : Str} {w : String} (h : a.val.map (fun b => b.val.toUInt8) = w.toByteArray.data.toList) :
    Text a w := by
  unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from
  have key : (⟨(a.val.map fun b => b.val.toUInt8).toArray⟩ : ByteArray) = w.toByteArray := by
    apply ByteArray.ext
    simp [h]
  have valid : String.fromUTF8? w.toByteArray = some w := by
    simp only [String.fromUTF8?,w.isValidUTF8,↓reduceDIte]
    rfl
  rw [key]
  simp only [valid]

theorem text_lit {w : String} (small : w.toByteArray.size ≤ 64) : Text (lit w) w := by
  rw [← str_lit small]
  exact text_str (small.trans (by rw [U32.max_eq]; omega))

theorem known {a : Str} {w : String} (small : w.toByteArray.size ≤ 64) (t : Text a w) : a = lit w :=
  t.unique (text_lit small)

theorem byte {b c : Std.U8} (h : b.val.toUInt8 = c.val.toUInt8) : b = c := by
  have := congrArg UInt8.toNat h
  simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at this
  scalar_tac

/-- A word that starts with a short text, and the rest. -/
theorem split_text {a : Str} {w x : String} (small : w.toByteArray.size ≤ 64) (t : Text a (w ++ x)) :
    ∃ v, a.val = (lit w).val ++ v.val ∧ after w a = some v ∧ Text v x := by
  have b := t.bytes
  rw [String.toByteArray_append,ByteArray.data_append,Array.toList_append] at b
  obtain ⟨l,r,e,el,er⟩ := List.map_eq_append_iff.mp b.symm
  have el : l = (lit w).val := List.map_injective_iff.mpr (fun _ _ => byte) (el.trans (text_lit small).bytes)
  subst el
  have rest : (Str.dropBytes a (lit w).val.length).val = r := by
    rw [Str.dropBytes,Slice.from_val,e,List.drop_left]
  refine ⟨_,by rw [rest]; exact e,?_,text_of_bytes (by rw [rest]; exact er)⟩
  rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr ⟨r,e.symm⟩)]

/-- Neither is the start of the other. -/
def apart (n m : String) : Bool := !(lit n).val.isPrefixOf (lit m).val && !(lit m).val.isPrefixOf (lit n).val

theorem not_after {n m : String} {a : Str} {r} (h : apart n m = true) (e : a.val = (lit m).val ++ r) : after n a = none := by
  rw [after,ite_eq_right]
  intro k
  simp only [apart,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.isPrefixOf_iff_prefix] at h k
  exact (List.prefix_or_prefix_of_prefix k ⟨r,e.symm⟩).elim h.1 h.2

/-- A minus is the first byte only of a text that starts with one. -/
theorem minus {x : Str} {n : String} (t : Text x n) {rest} (e : x.val = 45#u8 :: rest) :
    n.toList.head? = some '-' := by
  replace t := t.bytes.symm
  rw [e] at t
  obtain ⟨cs,rfl⟩ : ∃ cs, n = String.ofList cs := ⟨n.toList,by simp⟩
  cases cs with
  | nil => simp at t
  | cons c cs =>
    simp [String.toByteArray_ofList,List.utf8Encode,String.utf8EncodeChar] at t ⊢
    have lead (a b : Nat) (big : 128 ≤ b) (small : a + b < 256) : (45 : UInt8) ≠ UInt8.ofNat a + UInt8.ofNat b := by
      intro same
      have := congrArg UInt8.toNat same
      simp [UInt8.toNat_add] at this
      omega
    apply Char.toNat_inj.mp
    split at t
    · have same := congrArg UInt8.toNat (List.cons.inj t).1
      simp at same
      change c.toNat = 45
      omega
    · split at t
      · exact absurd (List.cons.inj t).1 (lead _ 192 (by omega) (by omega))
      · split at t
        · exact absurd (List.cons.inj t).1 (lead _ 224 (by omega) (by omega))
        · exact absurd (List.cons.inj t).1 (lead _ 240 (by omega) (by omega))

theorem file_word {a : Str} {w : String} (t : Text a w) (f : isFile w = true) :
    a = str "-" ∨ ([45#u8] : List Std.U8).isPrefixOf a.val = false := by
  unfold isFile at f
  rw [Bool.or_eq_true] at f
  rcases f with f | f
  · right
    rw [Bool.eq_false_iff]
    intro p
    obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp p
    have head := minus t e.symm
    simp only [Bool.not_eq_true',String.startsWith_string_eq_false_iff] at f
    refine f ?_
    cases l : w.toList with
    | nil => rw [l] at head; cases head
    | cons c cs =>
      rw [l] at head
      cases head
      exact ⟨cs,rfl⟩
  · left
    simp only [beq_iff_eq] at f
    subst f
    rw [str_lit (by decide +kernel)]
    exact known (by decide +kernel) t

/-- An option and its value in one word. -/
theorem parted_long {a : Str} {w x : String} (m : w ∈ ["--undefined","--output","--entry","--library-path","--library"])
    (t : Text a (w ++ "=" ++ x)) : ∃ v, reaches a = true ∧ parted a = some (lit w,v) ∧ Text v x := by
  have small : ∀ w ∈ ["--undefined","--output","--entry","--library-path","--library"],
      (w ++ "=").toByteArray.size ≤ 64 := by decide +kernel
  obtain ⟨v,e,is,tv⟩ := split_text (small w m) t
  refine ⟨v,?_,?_,tv⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    have start : ∀ w ∈ ["--undefined=","--output=","--entry=","--library-path=","--library="],
        (lit w).val = 45#u8 :: (lit w).val.tail ∧ apart "-z" w = true ∧ apart "-m" w = true ∧ apart "--dll" w = true ∧
          1 ≤ (lit w).val.tail.length := by
      decide +kernel
    obtain ⟨s,z,mm,d,long⟩ := start (w ++ "=") (by rcases m with rfl | rfl | rfl | rfl | rfl <;> decide)
    have no {n} (ap : apart n (w ++ "=") = true) : a ≠ lit n := by
      rintro rfl
      have := not_after ap e
      rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _))] at this
      cases this
    have one : a ≠ lit "-" := by
      rintro rfl
      have := congrArg List.length e
      rw [List.length_append,show (lit "-").val.length = 1 by decide +kernel] at this
      rw [List.length_tail] at long
      omega
    have front : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [e,s]; rfl
    simp [reaches,one,no z,no mm,no d,front]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [String.reduceAppend] at e is
      unfold parted
      rw [not_after (n := "-L") (by decide +kernel) e,not_after (n := "-l") (by decide +kernel) e]
      simp only [List.findSome?_cons,String.reduceAppend]
      repeat first
        | rw [is]
        | rw [not_after (n := "--output=") (by decide +kernel) e]
        | rw [not_after (n := "--library=") (by decide +kernel) e]
        | rw [not_after (n := "--library-path=") (by decide +kernel) e]
        | rw [not_after (n := "--entry=") (by decide +kernel) e]
      simp

theorem parted_short {a : Str} {w x : String} (m : w ∈ ["-L","-l"]) (some_ : x ≠ "") (c : clash w x = false)
    (t : Text a (w ++ x)) : ∃ v, reaches a = true ∧ parted a = some (lit w,v) ∧ Text v x := by
  have small : ∀ w ∈ ["-L","-l"], w.toByteArray.size ≤ 64 := by decide +kernel
  obtain ⟨v,e,is,tv⟩ := split_text (small w m) t
  have full : v.val.isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro no
    have b := tv.bytes
    rw [List.isEmpty_iff.mp no] at b
    refine some_ (String.toByteArray_inj.mp (ByteArray.ext ?_))
    exact Array.toList_inj.mp (by simpa using b)
  refine ⟨v,?_,?_,tv⟩
  · have start : ∀ w ∈ ["-L","-l"],
        (lit w).val = 45#u8 :: (lit w).val.tail ∧ apart "-z" w = true ∧ apart "-m" w = true ∧ apart "--dll" w = true ∧
          (lit w).val.length = 2 := by decide +kernel
    obtain ⟨s,z,mm,d,long⟩ := start w m
    have no {n} (ap : apart n w = true) : a ≠ lit n := by
      rintro rfl
      have := not_after ap e
      rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _))] at this
      cases this
    have one : a ≠ lit "-" := by
      rintro rfl
      have := congrArg List.length e
      rw [List.length_append,show (lit "-").val.length = 1 by decide +kernel] at this
      omega
    have front : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [e,s]; rfl
    simp [reaches,one,no z,no mm,no d,front]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    unfold parted
    rcases m with rfl | rfl
    · simp only [is,full,Bool.false_eq_true,↓reduceIte]
    · rw [not_after (n := "-L") (by decide +kernel) e]
      have free : ∀ n ∈ ["ibrary","to-O","arge-address-aware"], (lit n).val.isPrefixOf v.val = false := by
        intro n known_
        have short : ∀ n ∈ ["ibrary","to-O","arge-address-aware"], n.toByteArray.size ≤ 64 := by decide +kernel
        simp only [clash,beq_self_eq_true,Bool.true_and,List.any_eq_false,Bool.not_eq_true] at c
        have := c n known_
        rw [Bool.eq_false_iff] at this ⊢
        intro p
        refine this (List.isPrefixOf_iff_prefix.mpr ?_)
        rw [tv.bytes,(text_lit (short n known_)).bytes]
        exact (List.isPrefixOf_iff_prefix.mp p).map _
      simp only [List.forall_mem_cons] at free
      simp [is,full,free.1,free.2.1,free.2.2.1]

/-! The loop. -/

theorem returned {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) : ∃ x, m = ok x ∧ p x := by
  cases m <;> simp_all

theorem word_at (line : Slice Str) (k : Std.Usize) :
    Words.Insts.Bald_args_plainWordsLine.word ⟨line⟩ k = ok (line.val.drop k.val).head? := by
  unfold Words.Insts.Bald_args_plainWordsLine.word
  by_cases h : k.val < line.val.length
  · obtain ⟨x,e⟩ : ∃ x, line.val[k.val]? = some x := ⟨_,List.getElem?_eq_getElem h⟩
    simp [Slice.len,Slice.index_usize,h,List.head?_drop]
  · simp [Slice.len,h,List.head?_drop]

/-- From this place on, Bald's loop reads all the words, and ends in the second state. -/
def Reads (args : List Str) (b : Bald σ) (e : Machine) (b' : Bald σ) (e' : Machine) : Prop :=
  ∀ (line : Slice Str) (k : Std.Usize), line.val.drop k.val = args → k.val ≤ line.val.length →
    ∃ n : Std.Usize, n.val = line.val.length ∧
      read_line_loop Words.Insts.Bald_args_plainWordsLine k ⟨line⟩ b.input b.stack b.common b.layout b.link b.dynamic
        b.macho e = ok (b'.input,b'.stack,b'.common,b'.layout,b'.link,b'.dynamic,b'.macho,e',n)

theorem reads_none {b : Bald σ} {e : Machine} : Reads [] b e b e := by
  intro line k at_ le
  refine ⟨k,by have := List.drop_eq_nil_iff.mp at_; omega,?_⟩
  rw [read_line_loop,loop.eq_def]
  simp only [read_line_loop.body,word_at,at_,List.head?_nil,bind_ok]

theorem reads_more {a : Str} {args : List Str} {b b1 b' : Bald σ} {e e1 e' : Machine} {n : Std.Usize}
    (one : taken a args.head? b e = ok (packed n b1 e1)) (pos : 0 < n.val) (room : n.val ≤ args.length + 1)
    (rest : Reads ((a::args).drop n.val) b1 e1 b' e') : Reads (a::args) b e b' e' := by
  intro line k at_ le
  have len : line.val.length = k.val + (args.length + 1) := by
    have := congrArg List.length at_
    simp only [List.length_drop,List.length_cons] at this
    omega
  have max := line.length_ineq
  have big : U32.max ≤ Usize.max := by scalar_tac
  obtain ⟨i,ie,iv⟩ : ∃ i, k + 1#usize = ok i ∧ i.val = k.val + 1 := by
    have h := Std.Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac)
    exact returned h
  obtain ⟨m,me,mv⟩ : ∃ m, k + n = ok m ∧ m.val = k.val + n.val := by
    have h := Std.Usize.add_spec (x := k) (y := n) (by scalar_tac)
    exact returned h
  obtain ⟨z,zv,run⟩ := rest line m (by rw [mv,← List.drop_drop,at_]) (by omega)
  refine ⟨z,zv,?_⟩
  rw [read_line_loop] at run ⊢
  rw [loop.eq_def]
  have next : (line.val.drop i.val).head? = args.head? := by rw [iv,← List.drop_drop,at_]; rfl
  have zero : n ≠ 0#usize := by scalar_tac
  have body : read_line_loop.body Words.Insts.Bald_args_plainWordsLine ⟨line⟩ k b.input b.stack b.common b.layout b.link
      b.dynamic b.macho e = ok (.cont (m,b1.input,b1.stack,b1.common,b1.layout,b1.link,b1.dynamic,b1.macho,e1)) := by
    unfold read_line_loop.body
    refine after_ok (word_at line k) ?_
    simp only [at_,List.head?_cons]
    refine after_ok ie ?_
    refine after_ok (word_at line i) ?_
    rw [next]
    refine after_ok one ?_
    exact (ite_eq_right zero).trans (after_ok me rfl)
  simp only [body,bind_ok]
  exact run

theorem reads_one {a : Str} {args : List Str} {b b1 b' : Bald σ} {e e1 e' : Machine}
    (one : taken a args.head? b e = ok (packed 1#usize b1 e1)) (rest : Reads args b1 e1 b' e') : Reads (a::args) b e b' e' :=
  reads_more one (by decide) (by simp) rest

theorem reads_two {a x : Str} {args : List Str} {b b1 b' : Bald σ} {e e1 e' : Machine}
    (one : taken a (some x) b e = ok (packed 2#usize b1 e1)) (rest : Reads args b1 e1 b' e') : Reads (a::x::args) b e b' e' :=
  reads_more one (by decide) (by simp) rest

theorem option_word {α : Type} {rows : List (String × α)} (small : ∀ r ∈ rows, r.1.toByteArray.size ≤ 64)
    (all : ∀ r ∈ rows, whole (lit r.1) = true) {w : String} {o : α} (m : (w,o) ∈ rows) {a : Str} (t : Text a w) :
    reaches a = true ∧ joined a = ok none := by
  rw [known (small _ m) t]
  exact of_whole (all _ m)

/-- Bald takes every covered line that the reference takes, and both then hold the same inputs and options.
`raw` is the line itself, and `words` has each value in a word of its own. -/
theorem runs {raw words : List String} (spelled : Spelled raw words) : ∀ {args : List Str} {s t : State} {b : Bald σ}
    {e : Machine}, List.Forall₂ Text args raw → parse s words = .ok t → Carries s b → Spare b words.length →
    ∃ b' e', Reads args b e b' e' ∧ Carries t b' ∧ t.groups = [] ∧ (e' = e ∨ e' = some .X86_64) := by
  obtain ⟨w1,w2,w3,w4,w5⟩ := whole_words
  obtain ⟨z1,z2,_,z4,z5⟩ := short_words
  have z3 : ∀ r ∈ kinds, r.1.toByteArray.size ≤ 64 := by simp only [kinds,List.forall_mem_cons]; decide +kernel
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have picks {a w} (h : Text a w) : pick scopes a = scopes.lookup w ∧ pick sections a = sections.lookup w ∧
      pick modes a = modes.lookup w ∧ pick operands a = operands.lookup w ∧
      pick removals a = removals.lookup w :=
    ⟨pick_text (fun r m => (short_words.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.2.2 r m).trans max) h⟩
  have apart {b : Bald σ} {s : State} (h : Inputs s b.input b.stack) (t : State) (inputs : t.job.inputs = s.job.inputs)
      (rest : t.groups = s.groups ∧ t.flags = s.flags ∧ t.saved = s.saved ∧ t.lib = s.lib) : Inputs t b.input b.stack := by
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := h
    obtain ⟨groups,flags,saved,lib⟩ := rest
    exact ⟨a1,flags ▸ a2,a3,saved ▸ a4,a5,lib ▸ a6,lib ▸ a7,by rw [groups,lib]; exact a8,
      by rw [inputs,groups,lib]; exact a9⟩
  have own {b : Bald σ} {s u : State} {w x : String} {o} {v : Str} {n : String} {k : Nat} (look : operands.lookup w = some o) (value : Text v x)
      (h : Carries s b) (r : Spare b (k+1+1)) (want : wanted o (noted s n) x = .ok u) :
      ∃ c, Took (lit w) [v] b [] c ∧ Carries u c ∧ Spare c k := by
    obtain ⟨p1,p2,p3,p5⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5⟩ := picks (text_lit (z4 _ (lookup_mem look)))
    exact took_value (ws := []) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1)
      (q2.trans p2) (q3.trans p3) (q5.trans p5) (q4.trans look) value want
  induction spelled with
  | nil =>
    rintro args s t b m ⟨⟩ e h r
    simp only [parse] at e
    split at e
    · exact (invalid_not e).elim
    · rename_i empty
      cases e
      exact ⟨b,m,reads_none,h,by simpa using empty,.inl rfl⟩
  | @file w _ _ file _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    rw [read_file _ file] at e
    obtain ⟨x,v,made,pushed,inputs,room⟩ := push_ok' h.inputs r.inputs true (.file text file)
    have same : Carries (s.add w) {b with input := {b.input with inputs := v}} := by
      refine ⟨inputs,h.elf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [State.add,addInput_eq]
      exacts [h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader]
    obtain ⟨b',m',run,rest⟩ := ih texts e same ⟨room,(r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced⟩
    refine ⟨b',m',reads_one (word_file (i := {b.input with inputs := v}) (file_word text file) ?_) run,rest⟩
    simp [bald_args_state.InputState.push_file,show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,made,pushed]
  | scope look _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_scope (lookup_mem look)
    rw [read] at e
    obtain ⟨u,change_,e⟩ := then_ok e
    have h := noted_carries h n
    obtain ⟨i,stack,eq,inputs,room,dirs⟩ := change h.inputs r.inputs change_
    obtain ⟨b',m',run,rest⟩ := ih texts e (changed_carries h change_ inputs dirs)
      ⟨room,by simp only [dirs]; exact (r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced⟩
    have o := option_word z1 w1 (lookup_mem look) text
    exact ⟨b',m',reads_one (word_alone o.1 o.2 (took_scope ((picks text).1.trans look) eq)) run,rest⟩
  | @kept w o _ _ look _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_section (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    have same : Carries (kept (noted s n) o) {b with layout := section_ b.layout o} := by
      rcases o with on | on | on | (_ | _ | _)
      · exact ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,rfl,h.header,h.finish,h.switches,h.loader⟩
      · exact ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,rfl,h.finish,h.switches,h.loader⟩
      · have f := h.finish
        refine ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,?_,h.switches,h.loader⟩
        simp only [kept,State.finishing,State.link,f]
        cases on <;> rfl
      all_goals exact ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader⟩
    obtain ⟨b',m',run,rest⟩ := ih texts e same ⟨less.inputs,less.dirs,less.forced⟩
    have o := option_word z2 w2 (lookup_mem look) text
    exact ⟨b',m',reads_one (word_alone o.1 o.2 (took_section ((picks text).1.trans (section_only (lookup_mem look)))
      ((picks text).2.1.trans look))) run,rest⟩
  | @removal w o _ _ look _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_removal (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    obtain ⟨p1,p2⟩ := removal_only (lookup_mem look)
    obtain ⟨q1,q2,_,_,q5⟩ := picks text
    obtain ⟨g,mode,_⟩ := h.kind
    obtain ⟨b',m',run,rest⟩ := ih texts e (removed_carries h o) ⟨less.inputs,less.dirs,less.forced⟩
    have o := option_word z5 w3 (lookup_mem look) text
    exact ⟨b',m',reads_one (word_alone o.1 o.2 (took_removal (q1.trans p1) (q2.trans p2) (q5.trans look) mode h.elf.1)) run,rest⟩
  | kind look _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_kind (lookup_mem look)
    rw [read] at e
    obtain ⟨p1,p2,p3,p5,p4,plain⟩ := kind_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5⟩ := picks text
    have no := q4.trans p3
    have later : Later _ := ⟨q1.trans p1,q2.trans p2,q5.trans p5,free_none no⟩
    obtain ⟨u,took,same,spare⟩ := took_mode (ws := _) (noted_carries h n) (r.less (Nat.le_succ _)) later
      (q3.trans p4) plain
    obtain ⟨b',m',run,rest⟩ := ih texts e same spare
    have o := option_word z3 w4 (lookup_mem look) text
    exact ⟨b',m',reads_one (word_alone o.1 o.2 took) run,rest⟩
  | value look _ ih =>
    rintro _ s t b m (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨p1,p2,p3,p5⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5⟩ := picks text
    obtain ⟨c,took,same,spare⟩ := took_value (ws := []) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1)
      (q2.trans p2) (q3.trans p3) (q5.trans p5) (q4.trans look) value want
    obtain ⟨b',m',run,rest⟩ := ih texts e same spare
    have o := option_word z4 w5 (lookup_mem look) text
    exact ⟨b',m',reads_two (word_value o.1 o.2 took) run,rest⟩
  | keyword row _ ih =>
    rintro _ s t b m (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_keyword row] at e
    have less := r.less (Nat.le_add_right _ 2)
    obtain ⟨z,set_,same,packs⟩ := set_switch row h.switches
    obtain ⟨b',m',run,rest⟩ := ih (b := {b with link := {b.link with z}}) texts e
      ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,⟨h.elf.1,h.elf.2.1,packs ▸ h.elf.2.2⟩,h.kind,h.output,h.entry,h.dirs,
        h.forced,h.gc,h.header,h.finish,same,told_loader h.loader⟩ ⟨less.inputs,less.dirs,less.forced⟩
    exact ⟨b',m',reads_two (word_keyword ((known (by decide +kernel) text).trans lits.2.1.symm) row (keyword_found value row) set_) run,rest⟩
  | machine _ ih =>
    rintro _ s t b m (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_machine] at e
    obtain ⟨b',m',run,rest⟩ := ih (b := b) texts e
      ⟨apart h.inputs _ rfl ⟨rfl,rfl,rfl,rfl⟩,h.elf,h.kind,h.output,h.entry,h.dirs,h.forced,h.gc,h.header,h.finish,h.switches,h.loader⟩
      (r.less (Nat.le_add_right _ 2))
    exact ⟨b',m',reads_two (word_machine ((known (by decide +kernel) text).trans lits.2.2.1.symm)
      ((known (by decide +kernel) value).trans (str_lit (by decide +kernel)).symm)) run,
      rest.1,rest.2.1,.inr (rest.2.2.elim id id)⟩
  | @long w o x _ _ look named _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨v,front,part,value⟩ := parted_long named text
    obtain ⟨c,took,same,spare⟩ := own look value h r want
    obtain ⟨b',m',run,rest⟩ := ih texts e same spare
    exact ⟨b',m',reads_one (word_split front ((joined_eq _).trans (congrArg ok part)) took) run,rest⟩
  | @short w o x _ _ look named some_ free _ _ ih =>
    rintro _ s t b m (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨v,front,part,value⟩ := parted_short named some_ free text
    obtain ⟨c,took,same,spare⟩ := own look value h r want
    obtain ⟨b',m',run,rest⟩ := ih texts e same spare
    exact ⟨b',m',reads_one (word_split front ((joined_eq _).trans (congrArg ok part)) took) run,rest⟩

/-- **`words::read`.** On a covered line that the reference accepts, Bald's own loop reads every word, so
that nothing is left for the general parser. -/
theorem read_all {raw words : List String} (spelled : Spelled raw words) {line : Slice Str} (texts : List.Forall₂ Text line.val raw)
    {s t : State} (accepted : parse s words = .ok t) {b : Bald σ} (h : Carries s b) (r : Spare b words.length) (e : Machine) :
    ∃ b' e' n, read line b.input b.stack b.common b.layout b.link b.dynamic b.macho e = ok (packed n b' e') ∧
      n.val = line.val.length ∧ Carries t b' ∧ t.groups = [] ∧ (e' = e ∨ e' = some .X86_64) := by
  obtain ⟨b',e',run,rest⟩ := runs spelled texts accepted h r (e := e)
  obtain ⟨n,all,eq⟩ := run line 0#usize rfl (Nat.zero_le _)
  exact ⟨b',e',n,by unfold bald_args_plain.words.read bald_args_plain.words.read_line; exact after_ok eq rfl,all,rest⟩

#print axioms joined_eq
#print axioms word_alone
#print axioms word_value
#print axioms word_split
#print axioms word_file
#print axioms word_keyword
#print axioms word_machine
#print axioms reads_more
#print axioms read_all
end CommandTaken
