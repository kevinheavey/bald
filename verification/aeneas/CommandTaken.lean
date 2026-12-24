import CommandSpelled
import CommandKeywords
import CommandNamed
import CliText
import Straight

/-! Bald's own loop over the words of a command line: what `bald_args_plain::words::read` does with the
words of a covered line. The general parser starts after the last word that it read. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandLine CommandRead CommandSpelled
open CommandSettings CommandNamed
open bald_args_plain.words
open bald_args_tables.choice (Choice)
namespace CommandTaken
-- Sums wrap in a build without overflow checks, so each build leaves one of two tactics unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- What `word` returns for a state. -/
def packed (n : Std.Usize) (b : Bald σ) :=
  (n,b.input,b.common,b.stack,b.layout,b.link,b.dynamic,b.macho,b.optimization)

abbrev reading (a : Str) (next : Option Str) (b : Bald σ) :=
  word a next b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization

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

theorem plain_took {a : Str} {o o' : Option Str} {b b' : Bald σ} (h : Took a o.toList b o'.toList b') :
    plain Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr a ⟨o⟩ b.input b.stack b.common b.layout b.link
      b.dynamic b.macho b.optimization =
        ok ((true,⟨o'⟩),b'.input,b'.common,b'.stack,b'.layout,b'.link,b'.dynamic,b'.macho,b'.optimization) := by
  obtain ⟨j,rest,e⟩ := h Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr _ (reads_value o)
  cases left_value rest
  unfold plain
  rw [show (⟨false,false⟩ : bald_args_plain.Grammar) = gnu from rfl,e]
  simp only [bind_ok]
  rfl

/-- The two sides of the first `=`. -/
def once (a : Str) : Option (Str × Str) :=
  (core.str.pattern.locate [[61#u8]] a.val).map fun (i,n) => (Str.takeBytes a i,Str.dropBytes a (i+n))

theorem once_eq (a : Str) : core.str.Str.split_once core.str.pattern.PatternChar a '=' = ok (once a) ∧
    (once a).map (fun p => (p.1.val,p.2.val)) = CliText.partition 61#u8 a.val := by
  have byte : core.str.pattern.character '=' = [61#u8] := by decide +kernel
  have e : core.str.Str.split_once core.str.pattern.PatternChar a '=' = ok (once a) := by
    simp only [core.str.Str.split_once,byte,once]
  obtain ⟨v,f,spec⟩ := CliText.split a '=' 61#u8 byte
  obtain rfl : once a = v := by simpa using e.symm.trans f
  exact ⟨e,spec⟩

/-- A table has the word if it is one of its literals. -/
theorem pick_lit {α : Type} {rows : List (String × α)} (small : ∀ r ∈ rows, r.1.toByteArray.size ≤ 64) (a : Str) :
    (pick rows a).isSome = rows.any (a = lit ·.1) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [pick,str_lit (small r List.mem_cons_self),List.any_cons,← ih fun q k => small q (List.mem_cons_of_mem _ k)]
    by_cases e : a = lit r.1 <;> simp [e]

/-- `choose` does not know the word, nor what comes before its first `=`. -/
def quiet (a : Str) : Bool := match once a with
  | some p => !choices.any (p.1 = lit ·.1) && !bases.any (p.1 = lit ·)
  | none => !separate.any (a = lit ·) && !bases.any (a = lit ·)

/-- `ask` does not know the word, nor what comes before its first `=`. -/
def calm (a : Str) : Bool := !requests.any (a = lit ·.1) && match once a with
  | some p => !askers.any (p.1 = lit ·)
  | none => !askers.any (a = lit ·)

theorem short_requests : ∀ r ∈ requests, r.1.toByteArray.size ≤ 64 := by decide +kernel

theorem no_asker {n v : Str} (h : (!askers.any (n = lit ·)) = true) (i : bald_args_state.InputState)
    (d : bald_args_state.ElfDynamicState) : bald_args_tables.request.valued n v i d = ok (false,d) := by
  simp only [askers,List.any_cons,List.any_nil,Bool.or_false,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
  simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,
    str_lit (w := "--version-script") (by decide +kernel),str_lit (w := "--dynamic-list") (by decide +kernel),
    str_lit (w := "--export-dynamic-symbol-list") (by decide +kernel),
    str_lit (w := "--export-dynamic-symbol") (by decide +kernel),str_lit (w := "--exclude-libs") (by decide +kernel),
    str_lit (w := "--format") (by decide +kernel),str_lit (w := "--oformat") (by decide +kernel),
    str_lit (w := "--defsym") (by decide +kernel),h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2,decide_false,Bool.false_eq_true,↓reduceIte]

theorem ask_none {a : Str} (q : calm a = true) (next : Option Str) (b : Bald σ) :
    ask a next b.input b.common b.layout b.link b.dynamic b.optimization =
      ok (0#usize,b.input,b.common,b.layout,b.link,b.dynamic,b.optimization) := by
  obtain ⟨l,lld⟩ : ∃ l, bald_args_output_mode.OutputMode.lld b.common.mode = ok l := by
    cases b.common.mode <;> exact ⟨_,rfl⟩
  obtain ⟨plain,q⟩ := Bool.and_eq_true_iff.mp q
  have none_ : pick requests a = none := by
    rw [← Option.not_isSome_iff_eq_none,pick_lit short_requests]
    simpa using plain
  unfold ask
  simp only [lld,bind_ok,parse_request,none_,(once_eq a).1]
  cases l
  case true => rfl
  cases o : once a with
  | some p =>
    obtain ⟨n,v⟩ := p
    rw [o] at q
    simp [no_asker q]
  | none =>
    rw [o] at q
    cases next with
    | none => simp
    | some v => simp [no_asker q]

theorem short_choices : ∀ r ∈ choices, r.1.toByteArray.size ≤ 64 ∧ ∀ v ∈ r.2, v.1.toByteArray.size ≤ 64 := by decide +kernel

theorem based_lit (a : Str) : (a = str "--image-base" ∨ a = str "-Ttext-segment") ↔ bases.any (a = lit ·) = true := by
  rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]
  simp [bases]

theorem unknown {n v : Str} (h : (!choices.any (n = lit ·.1) && !bases.any (n = lit ·)) = true) (b : Bald σ) :
    bald_args_tables.choice.set n v b.input b.common b.layout b.link = ok (false,b.input,b.common,b.layout,b.link) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨h,far⟩ := h
  have far : ¬(n = str "--image-base" ∨ n = str "-Ttext-segment") := by rw [based_lit,far]; exact Bool.false_ne_true
  have none_ : pick choices n = none := by
    rw [← Option.not_isSome_iff_eq_none,pick_lit fun r m => (short_choices r m).1]
    simpa using h
  have build : n ≠ str "--build-id" := by
    rw [str_lit (by decide +kernel)]
    simp only [choices,List.any_cons,List.any_nil,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
    exact h.2.2.2.2.1
  simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,build,decide_false,Bool.false_eq_true,
    parse_choice,far,↓reduceIte,none_,Option.bind_none,bind_ok]

theorem choose_none {a : Str} (q : quiet a = true) (next : Option Str) (b : Bald σ) :
    choose a next b.input b.common b.layout b.link = ok (0#usize,b.input,b.common,b.layout,b.link) := by
  unfold quiet at q
  unfold choose
  rw [(once_eq a).1]
  cases o : once a with
  | some p =>
    obtain ⟨n,v⟩ := p
    rw [o] at q
    simp [unknown q]
  | none =>
    rw [o] at q
    cases next with
    | none => simp
    | some v =>
      by_cases h1 : a = lit "--build-id"
      · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),h1]
      by_cases h2 : a = lit "--icf"
      · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--icf") (by decide +kernel),h2]
      simp only [Bool.and_eq_true] at q
      obtain ⟨q,far⟩ := q
      have q : (!choices.any (a = lit ·.1) && !bases.any (a = lit ·)) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨?_,far⟩
        simp only [separate,choices,List.any_cons,List.any_nil,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not] at q ⊢
        exact ⟨h2,q.1,q.2.1,q.2.2.1,h1,q.2.2.2.1,q.2.2.2.2.1,trivial⟩
      simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
        str_lit (w := "--icf") (by decide +kernel),h1,h2,unknown q]

theorem none_taken : ((0#usize : Std.Usize) > 0#usize) = False := by simp

/-- What follows this text. -/
def after (n : String) (a : Str) : Option Str :=
  if (lit n).val.isPrefixOf a.val then some (Str.dropBytes a (lit n).val.length) else none

theorem strip (n : String) (a : Str) :
    core.str.Str.strip_prefix core.str.pattern.PatternStr a (lit n) = ok (after n a) := by
  simp only [core.str.Str.strip_prefix,core.str.pattern.width,List.find?_cons,List.find?_nil,after]
  cases (lit n).val.isPrefixOf a.val <;> rfl

/-- The words that `word` reads before `joined`. -/
def own_words : List String := ["-z","-m","-O1","-O2","-O3","-plugin","--dll"]

/-- Only an empty -soname needs the other handlers. -/
def sonames : List String := ["-soname","--soname","-h"]

theorem loud_word {a : Str} (h : sonames.all (fun n => a ≠ lit n) = true) (next : Option Str) : empty_soname a next = ok false := by
  have w1 : str "-soname" = lit "-soname" := str_lit (by decide +kernel)
  have w2 : str "--soname" = lit "--soname" := str_lit (by decide +kernel)
  have w3 : str "-h" = lit "-h" := str_lit (by decide +kernel)
  simp only [sonames,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at h
  cases next with
  | none => rfl
  | some x =>
    simp only [empty_soname,core.str.traits.PartialEqStr.eq,toStr_str,w1,w2,w3,h.1,h.2.1,h.2.2,core.str.Str.is_empty,bind_ok,
      decide_false,Bool.false_eq_true,↓reduceIte,ite_self]

theorem loud_value {x : Str} (a : Str) (h : x.val ≠ []) : empty_soname a (some x) = ok false := by
  simp [empty_soname,core.str.Str.is_empty,h]

theorem full_value {o x} {v : Str} (f : full o x = true) (t : Text v x) {a : Str}
    (h : o ≠ .SharedName → sonames.all (fun n => a ≠ lit n) = true) : empty_soname a (some v) = ok false := by
  by_cases e : o = .SharedName
  · refine loud_value _ fun no => full_name f e ?_
    have b := t.bytes
    rw [no] at b
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (by simpa using b)))
  · exact loud_word (h e) _

/-- `word` gives such a word to `choose`. -/
def early (a : Str) : Bool :=
  a ≠ lit "-" && ([45#u8] : List Std.U8).isPrefixOf a.val && own_words.all (fun n => a ≠ lit n) && (after "-plugin-opt=" a).isNone

theorem lits : str "-" = lit "-" ∧ str "-z" = lit "-z" ∧ str "-m" = lit "-m" ∧ str "--dll" = lit "--dll" ∧
    str "-plugin" = lit "-plugin" ∧ str "-plugin-opt=" = lit "-plugin-opt=" := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> exact str_lit (by decide +kernel)

/-- `level` without the monad. -/
def graded (a : Str) : Option Std.U8 :=
  if a = lit "-O1" then some 1#u8 else if a = lit "-O2" then some 2#u8 else if a = lit "-O3" then some 3#u8 else none

theorem level_eq (a : Str) : level a = ok (graded a) := by
  have w1 : str "-O1" = lit "-O1" := str_lit (by decide +kernel)
  have w2 : str "-O2" = lit "-O2" := str_lit (by decide +kernel)
  have w3 : str "-O3" = lit "-O3" := str_lit (by decide +kernel)
  simp only [level,graded,core.str.traits.PartialEqStr.eq,toStr_str,w1,w2,w3,bind_ok,decide_eq_true_eq]
  split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]

theorem early_facts {a : Str} (r : early a = true) : a ≠ lit "-" ∧ ([45#u8] : List Std.U8).isPrefixOf a.val = true ∧
    a ≠ lit "-z" ∧ a ≠ lit "-m" ∧ graded a = none ∧ a ≠ lit "-plugin" ∧ after "-plugin-opt=" a = none ∧ a ≠ lit "--dll" := by
  simp only [early,own_words,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,Bool.and_true,
    Option.isNone_iff_eq_none] at r
  obtain ⟨⟨⟨r1,r2⟩,r3,r4,o1,o2,o3,r5,r7⟩,r6⟩ := r
  exact ⟨r1,r2,r3,r4,by simp [graded,o1,o2,o3],r5,r6,r7⟩

/-- `word` gives such a word to `joined`. -/
def reaches (a : Str) : Bool := early a && (quiet a && calm a)

theorem reaches_facts {a : Str} (r : reaches a = true) : early a = true ∧ quiet a = true ∧ calm a = true := by
  simpa [reaches] using r

theorem dash (a : Str) : core.str.Str.starts_with core.str.pattern.PatternChar a '-' =
    ok (([45#u8] : List Std.U8).isPrefixOf a.val) := by
  have : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  simp only [core.str.Str.starts_with,core.str.pattern.width,this,List.find?_cons,List.find?_nil]
  cases ([45#u8] : List Std.U8).isPrefixOf a.val <;> rfl

/-- Go past a call with a known result. -/
theorem after_ok {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β} (e : m = ok x) (k : f x = r) :
    m >>= f = r := by subst e; exact (bind_ok _ _).trans k

theorem word_split {a : Str} {next : Option Str} {b : Bald σ} (r : reaches a = true) {o v b'}
    (j : joined a = ok (some (o,v))) (loud : empty_soname o (some v) = ok false) (h : Took o [v] b [] b') : reading a next b = ok (packed 1#usize b') := by
  obtain ⟨r,q,q'⟩ := reaches_facts r
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  simp [reading,packed,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,level_eq,strip,r1,r2,r3,r4,r5,r6,r7,r8,
    choose_none q,ask_none q',j,loud,plain_took (o := some v) (o' := none) h]

theorem word_alone {a : Str} {next : Option Str} {b : Bald σ} (r : reaches a = true) {b'}
    (j : joined a = ok none) (loud : empty_soname a next = ok false) (h : Took a next.toList b next.toList b') : reading a next b = ok (packed 1#usize b') := by
  obtain ⟨r,q,q'⟩ := reaches_facts r
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  simp [reading,packed,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,level_eq,strip,r1,r2,r3,r4,r5,r6,r7,r8,
    choose_none q,ask_none q',j,loud,plain_took h]
  cases next <;> simp

theorem word_value {a x : Str} {b : Bald σ} (r : reaches a = true) {b'}
    (j : joined a = ok none) (loud : empty_soname a (some x) = ok false) (h : Took a [x] b [] b') : reading a (some x) b = ok (packed 2#usize b') := by
  obtain ⟨r,q,q'⟩ := reaches_facts r
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  simp [reading,packed,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,level_eq,strip,r1,r2,r3,r4,r5,r6,r7,r8,
    choose_none q,ask_none q',j,loud,plain_took (o := some x) (o' := none) h]

theorem starts_text (n : String) (a : Str) :
    core.str.Str.starts_with core.str.pattern.PatternStr a (lit n) = ok ((lit n).val.isPrefixOf a.val) := by
  simp only [core.str.Str.starts_with,core.str.pattern.width,List.find?_cons,List.find?_nil]
  cases (lit n).val.isPrefixOf a.val <;> rfl

theorem attached_lit (a : Str) : attached a = ok (CommandTables.attached.any fun n => a = lit n) := by
  have small : ∀ r ∈ CommandTables.attached.map (·,()), r.1.toByteArray.size ≤ 64 := by decide +kernel
  rw [attached_eq,pick_lit small,List.any_map]
  rfl

/-- `joined` without the monad. -/
def parted (a : Str) : Option (Str × Str) :=
  match after "-L" a with
  | some v => if v.val.isEmpty then none else some (lit "-L",v)
  | none => match after "-l" a with
    | some v => if v.val.isEmpty || ["ibrary","to-O","arge-address-aware"].any (fun n => (lit n).val.isPrefixOf v.val)
        then none else some (lit "-l",v)
    | none => match once a with
      | some p => if CommandTables.attached.any (fun n => p.1 = lit n) then some p else none
      | none => none

theorem joined_eq (a : Str) : joined a = ok (parted a) := by
  have empty (v : Str) : core.str.Str.is_empty v = ok v.val.isEmpty := by
    simp [core.str.Str.is_empty]
  unfold joined parted
  have words : ∀ w ∈ ["-L","-l","ibrary","to-O","arge-address-aware"], str w = lit w := by
    simp only [List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,?_,nofun⟩ <;> exact str_lit (by decide +kernel)
  simp only [List.forall_mem_cons] at words
  obtain ⟨w1,w2,w3,w4,w5,_⟩ := words
  simp only [toStr_str,w1,w2,w3,w4,w5,strip,bind_ok]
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
  simp only [(once_eq a).1,bind_ok]
  cases once a with
  | none => simp [core.option.Try.branch]
  | some p =>
    obtain ⟨n,v⟩ := p
    simp only [core.option.Try.branch,bind_ok,attached_lit]
    split <;> simp_all

/-- No option in the tables has its value in the same word. -/
def whole (a : Str) : Bool := reaches a && (parted a).isNone

theorem text_lit {w : String} (small : w.toByteArray.size ≤ 64) : Text (lit w) w := by
  rw [← str_lit small]
  exact text_str (small.trans (by rw [U32.max_eq]; omega))

theorem lit_eq {w n : String} (small : w.toByteArray.size ≤ 64) (small' : n.toByteArray.size ≤ 64) : lit w = lit n ↔ w = n := by
  refine ⟨fun e => ?_,congrArg lit⟩
  have b := (text_lit small).bytes
  rw [e,← (text_lit small').bytes] at b
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp b))

/-- `whole` of a word in the tables. Lean compares two texts much faster than their bytes. -/
def alone (w : String) : Bool := w.toByteArray.size ≤ 64 && early (lit w) && (once (lit w)).isNone && (parted (lit w)).isNone &&
  !(separate ++ bases ++ askers ++ requests.map (·.1)).contains w

theorem whole_of {w : String} (h : alone w = true) : whole (lit w) = true := by
  simp only [alone,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not,List.mem_append,not_or] at h
  obtain ⟨⟨⟨⟨small,first⟩,uncut⟩,none_⟩,⟨⟨n1,n2⟩,n3⟩,n4⟩ := h
  have short : ∀ n ∈ separate ++ bases ++ askers ++ requests.map (·.1), n.toByteArray.size ≤ 64 := by decide +kernel
  have no {l : List String} (far : w ∉ l) (part : ∀ n ∈ l, n.toByteArray.size ≤ 64) : l.any (lit w = lit ·) = false := by
    simp only [List.any_eq_false,decide_eq_true_eq]
    intro n m e
    exact far ((lit_eq small (part n m)).mp e ▸ m)
  simp only [List.forall_mem_append] at short
  obtain ⟨⟨⟨s1,s2⟩,s3⟩,s4⟩ := short
  have r := no n4 s4
  rw [List.any_map] at r
  simp only [whole,reaches,quiet,calm,first,uncut,none_,no n1 s1,no n2 s2,no n3 s3]
  simpa [Function.comp_def] using r

theorem whole_words : (∀ r ∈ scopes, whole (lit r.1) = true) ∧ (∀ r ∈ sections, whole (lit r.1) = true) ∧
    (∀ r ∈ removals, whole (lit r.1) = true) ∧ (∀ r ∈ kinds, whole (lit r.1) = true) ∧
    (∀ r ∈ operands, whole (lit r.1) = true) ∧ (∀ r ∈ settings, whole (lit r.1) = true) ∧
    ∀ r ∈ names, whole (lit r.1) = true := by
  have all {α : Type} {rows : List (String × α)} (h : rows.all (alone ·.1) = true) : ∀ r ∈ rows, whole (lit r.1) = true :=
    fun r m => whole_of (List.all_eq_true.mp h r m)
  refine ⟨all ?_,all ?_,all ?_,all ?_,all ?_,all ?_,all ?_⟩ <;> decide +kernel

theorem loud_of {w : String} (h : (w.toByteArray.size ≤ 64 && !sonames.contains w) = true) :
    sonames.all (fun n => lit w ≠ lit n) = true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
  have short : ∀ n ∈ sonames, n.toByteArray.size ≤ 64 := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact fun n m e => h.2 ((lit_eq h.1 (short n m)).mp e ▸ m)

theorem loud_words : (∀ r ∈ scopes, sonames.all (fun n => lit r.1 ≠ lit n) = true) ∧
    (∀ r ∈ sections, sonames.all (fun n => lit r.1 ≠ lit n) = true) ∧
    (∀ r ∈ removals, sonames.all (fun n => lit r.1 ≠ lit n) = true) ∧
    (∀ r ∈ kinds, sonames.all (fun n => lit r.1 ≠ lit n) = true) ∧
    (∀ r ∈ operands, sonames.all (fun n => lit r.1 ≠ lit n) = true) ∧
    (∀ r ∈ settings, sonames.all (fun n => lit r.1 ≠ lit n) = true) ∧
    ∀ r ∈ names, r.2 ≠ .SharedName → sonames.all (fun n => lit r.1 ≠ lit n) = true := by
  have named_ : names.all (fun r => (r.2 matches .SharedName) || (r.1.toByteArray.size ≤ 64 && !sonames.contains r.1)) = true := by
    decide +kernel
  have all {α : Type} {rows : List (String × α)} (h : rows.all (fun r => r.1.toByteArray.size ≤ 64 && !sonames.contains r.1) = true) :
      ∀ r ∈ rows, sonames.all (fun n => lit r.1 ≠ lit n) = true := fun r m => loud_of (List.all_eq_true.mp h r m)
  refine ⟨all ?_,all ?_,all ?_,all ?_,all ?_,all ?_,fun r m ne => ?_⟩
  rotate_right
  · rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp named_ r m with e | e
    · refine (ne ?_).elim
      revert e
      cases r.2 <;> simp
    · exact loud_of e
  all_goals decide +kernel

theorem of_whole {a : Str} (h : whole a = true) : reaches a = true ∧ joined a = ok none := by
  unfold whole at h
  rw [Bool.and_eq_true] at h
  exact ⟨h.1,by rw [joined_eq,Option.isNone_iff_eq_none.mp h.2]⟩

theorem word_machine {x : Str} {b : Bald σ} {common optimization}
    (made : bald_args_tables.machine.set x b.common b.optimization = ok (true,common,optimization)) :
    reading (lit "-m") (some x) b = ok (packed 2#usize {b with common, optimization}) := by
  have r1 : lit "-m" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-m").val = true := by decide +kernel
  have r3 : lit "-m" ≠ lit "-z" := by decide +kernel
  simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,dash,r1,r2,r3,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,bind_ok,made]
  rfl

theorem word_keyword {x : Str} {b : Bald σ} {link} (made : bald_args_tables.keyword.set x b.link = ok (true,link)) :
    reading (lit "-z") (some x) b = ok (packed 2#usize {b with link}) := by
  have r1 : lit "-z" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-z").val = true := by decide +kernel
  simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,dash,r1,r2,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,bind_ok,made]
  rfl

theorem word_level {w : String} (h : w ∈ levels) {next : Option Str} {b : Bald σ} :
    ∃ n, reading (lit w) next b = ok (packed 1#usize {b with macho := {b.macho with optimize := n}}) := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at h
  have facts : lit w ≠ lit "-" ∧ ([45#u8] : List Std.U8).isPrefixOf (lit w).val = true ∧ lit w ≠ lit "-z" ∧
      lit w ≠ lit "-m" ∧ (graded (lit w)).isSome = true := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨r1,r2,r3,r4,r5⟩ := facts
  obtain ⟨n,r5⟩ := Option.isSome_iff_exists.mp r5
  refine ⟨n,?_⟩
  simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,dash,level_eq,r1,r2,r3,r4,r5,
    decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
  rfl

/-- What `choose` does with a known value. -/
theorem word_choice {a : Str} {next : Option Str} {b : Bald σ} (r : early a = true) {n : Std.Usize} {input common layout link}
    (made : choose a next b.input b.common b.layout b.link = ok (n,input,common,layout,link)) (pos : n > 0#usize) :
    reading a next b = ok (packed n {b with input, common, layout, link}) := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  have some_ : ¬n.val = 0 := by scalar_tac
  simp [reading,packed,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,level_eq,strip,r1,r2,r3,r4,r5,r6,r7,r8,made,some_]

/-- The same for what `ask` does. -/
theorem word_ask {a : Str} {next : Option Str} {b : Bald σ} (r : early a = true) (q : quiet a = true) {n : Std.Usize} {input common layout link dynamic optimization}
    (made : ask a next b.input b.common b.layout b.link b.dynamic b.optimization = ok (n,input,common,layout,link,dynamic,optimization)) (pos : n > 0#usize) :
    reading a next b = ok (packed n {b with input, common, layout, link, dynamic, optimization}) := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  have some_ : ¬n.val = 0 := by scalar_tac
  simp [reading,packed,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,level_eq,strip,r1,r2,r3,r4,r5,r6,r7,r8,choose_none q,made,some_]

/-- The link options differ only in the plugins, and each list has at most one more. -/
def Plugged (l l' : bald_args_state.ElfLinkState) : Prop :=
  l' = {l with args := {l.args with
    plugin := l'.args.plugin, plugins := l'.args.plugins, plugin_opts := l'.args.plugin_opts}} ∧
    l'.args.plugins.val.length ≤ l.args.plugins.val.length + 1 ∧
    l'.args.plugin_opts.val.length ≤ l.args.plugin_opts.val.length + 1

theorem word_plugin {x : Str} {w : String} (t : Text x w) {b : Bald σ} {s : State} (h : Carries s b)
    (room : b.link.args.plugins.val.length + 1 ≤ U32.max) :
    ∃ l, reading (lit "-plugin") (some x) b = ok (packed 2#usize {b with link := l}) ∧ Plugged b.link l := by
  have r1 : lit "-plugin" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-plugin").val = true := by decide +kernel
  have r3 : lit "-plugin" ≠ lit "-z" := by decide +kernel
  have r4 : lit "-plugin" ≠ lit "-m" := by decide +kernel
  have r5 : graded (lit "-plugin") = none := by decide +kernel
  obtain ⟨l,made,same⟩ : ∃ l, bald_args_state.ElfLinkState.set_plugin b.link w false = ok l ∧ Plugged b.link l := by
    unfold bald_args_state.ElfLinkState.set_plugin
    simp only [Bool.false_eq_true,↓reduceIte,core.option.Option.replace,bind_ok]
    cases b.link.args.plugin with
    | none => exact ⟨_,rfl,rfl,Nat.le_succ _,Nat.le_succ _⟩
    | some old =>
      obtain ⟨v,pushed,val⟩ := push_ok b.link.args.plugins (old,b.link.args.plugin_opts) (by omega)
      exact ⟨_,after_ok (x := (b.link.args.plugin_opts,alloc.vec.Vec.new String))
        (by simp [core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default]) (after_ok pushed rfl),rfl,by simp [val],by simp⟩
  refine ⟨l,?_,same⟩
  simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.2.1,dash,level_eq,
    r1,r2,r3,r4,r5,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,bind_ok,lld_none h,core.convert.IntoFrom.into,
    show alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w from t,made]
  rfl

theorem word_file {a : Str} {next : Option Str} {b : Bald σ} {i}
    (f : a = str "-" ∨ ([45#u8] : List Std.U8).isPrefixOf a.val = false)
    (p : bald_args_state.InputState.push_file (core.convert.IntoFrom alloc.borrow.CowStr.FromStr) b.input a = ok i) :
    reading a next b = ok (packed 1#usize {b with input := i}) := by
  by_cases d : a = str "-"
  · simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,d,decide_true,↓reduceIte,bind_ok]
    rw [← d]; exact after_ok p rfl
  · simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,d,dash,f.resolve_left d,decide_false,
      Bool.false_eq_true,↓reduceIte,bind_ok,p]
    rfl

/-! The text of a word and of its parts. -/

theorem known {a : Str} {w : String} (small : w.toByteArray.size ≤ 64) (t : Text a w) : a = lit w :=
  t.unique (text_lit small)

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

theorem no_request {a : Str} {w : String} {r} (far : (requests.map (·.1)).all (apart · w) = true)
    (e : a.val = (lit w).val ++ r) : pick requests a = none := by
  rw [← Option.not_isSome_iff_eq_none,pick_lit short_requests,Bool.not_eq_true,List.any_eq_false]
  intro m k
  simp only [decide_eq_true_eq]
  rintro rfl
  have := not_after (List.all_eq_true.mp far m.1 (List.mem_map_of_mem k)) e
  rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _))] at this
  cases this

/-- The words that `choose` and `ask` know. -/
def strangers : List String := choices.map (·.1) ++ bases ++ askers ++ requests.map (·.1)

theorem quiet_of {w : String} {a : Str} {r} (all : strangers.all (apart · w) = true) (e : a.val = (lit w).val ++ r) :
    quiet a = true ∧ calm a = true := by
  have no {n : Str} {m : String} (row : m ∈ strangers) (front : n.val <+: a.val) : n ≠ lit m := by
    rintro rfl
    have := not_after (List.all_eq_true.mp all m row) e
    rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr front)] at this
    cases this
  have one {m} (h : m ∈ choices) : m.1 ∈ strangers := by simp only [strangers,List.mem_append,List.mem_map]; exact .inl (.inl (.inl ⟨m,h,rfl⟩))
  have two {m} (h : m ∈ bases) : m ∈ strangers := by simp only [strangers,List.mem_append]; exact .inl (.inl (.inr h))
  have three {m} (h : m ∈ askers) : m ∈ strangers := by simp only [strangers,List.mem_append]; exact .inl (.inr h)
  have four {m} (h : m ∈ requests) : m.1 ∈ strangers := by simp only [strangers,List.mem_append,List.mem_map]; exact .inr ⟨m,h,rfl⟩
  have rows : ∀ m ∈ separate, (choices.lookup m).isSome = true := by decide +kernel
  have five {m} (h : m ∈ separate) : m ∈ strangers := by
    obtain ⟨v,look⟩ := Option.isSome_iff_exists.mp (rows m h)
    exact one (lookup_mem look)
  have whole := List.prefix_refl a.val
  unfold quiet calm
  cases o : once a with
  | none =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
    exact ⟨⟨fun m k => no (five k) whole,fun m k => no (two k) whole⟩,fun m k => no (four k) whole,fun m k => no (three k) whole⟩
  | some p =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
    have cut := (once_eq a).2
    rw [o,CliText.partition] at cut
    split at cut
    · have front : p.1.val <+: a.val := (Prod.mk.inj (Option.some.inj cut)).1 ▸ List.takeWhile_prefix _
      exact ⟨⟨fun m k => no (one k) front,fun m k => no (two k) front⟩,fun m k => no (four k) whole,fun m k => no (three k) front⟩
    · cases cut

theorem word_hint {a : Str} {w : String} (t : Text a ("-plugin-opt=" ++ w)) {next : Option Str} {b : Bald σ}
    {s : State} (h : Carries s b) (room : b.link.args.plugin_opts.val.length + 1 ≤ U32.max) :
    ∃ l, reading a next b = ok (packed 1#usize {b with link := l}) ∧ Plugged b.link l := by
  obtain ⟨v,bytes,is,tv⟩ := split_text (by decide +kernel) t
  have start : (lit "-plugin-opt=").val = 45#u8 :: (lit "-plugin-opt=").val.tail ∧ (lit "-plugin").val.length = 7 ∧
      (lit "-plugin-opt=").val.length = 12 ∧ (lit "-").val.length = 1 ∧
      ["-z","-m","-O1","-O2","-O3"].all (apart · "-plugin-opt=") = true := by decide +kernel
  obtain ⟨front,seven,twelve,one,far⟩ := start
  have size := congrArg List.length bytes
  rw [List.length_append,twelve] at size
  have r1 : a ≠ lit "-" := by rintro rfl; omega
  have r6 : a ≠ lit "-plugin" := by rintro rfl; omega
  have no {n} (ap : apart n "-plugin-opt=" = true) : a ≠ lit n := by
    rintro rfl
    have := not_after ap bytes
    rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _))] at this
    cases this
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,Bool.and_true] at far
  obtain ⟨a1,a2,a3,a4,a5⟩ := far
  have r2 : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [bytes,front]; rfl
  have r5 : graded a = none := by simp [graded,no a3,no a4,no a5]
  obtain ⟨z,pushed,val⟩ := push_ok b.link.args.plugin_opts w (by omega)
  refine ⟨{b.link with args := {b.link.args with plugin_opts := z}},?_,rfl,Nat.le_succ _,by simp [val]⟩
  simp only [reading,word,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.2.1,lits.2.2.2.2.2,dash,
    level_eq,strip,is,r1,r2,no a1,no a2,r5,r6,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok,lld_none h,
    core.convert.IntoFrom.into,show alloc.string.String.Insts.CoreConvertFromShared0Str.from v = ok w from tv,pushed]
  rfl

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

/-- What the proofs below need to know about the name of a long option. -/
def fits (w : String) : Bool := (w ++ "=").toByteArray.size ≤ 64 && (lit (w ++ "=")).val = (lit w).val ++ [61#u8] &&
  (lit w).val.all (· != 61#u8) && (lit w).val = 45#u8 :: (lit w).val.tail &&
  (own_words ++ ["-plugin-opt=","-L","-l"]).all (apart · (w ++ "="))

/-- Bald splits an option and its value at the first `=`. -/
theorem long_word {a : Str} {w x : String} (fit : fits w = true) (t : Text a (w ++ "=" ++ x)) :
    ∃ v, early a = true ∧ once a = some (lit w,v) ∧ Text v x ∧ a.val = (lit (w ++ "=")).val ++ v.val := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨small,equals⟩,clean⟩,s⟩,far⟩ := fit
  obtain ⟨v,e,_,tv⟩ := split_text small t
  have no {n} (ap : apart n (w ++ "=") = true) : a ≠ lit n := by
    rintro rfl
    have := not_after ap e
    rw [after,ite_eq_left (List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _))] at this
    cases this
  simp only [own_words,List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,Bool.and_true] at far
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,_,_⟩ := far
  refine ⟨v,?_,?_,tv,e⟩
  · have one : a ≠ lit "-" := by
      rintro rfl
      have := congrArg List.length e
      rw [List.length_append,show (lit "-").val.length = 1 by decide +kernel,equals,s] at this
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega
    have front : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [e,equals,s]; rfl
    simp [early,own_words,one,no a1,no a2,no a3,no a4,no a5,no a6,no a7,not_after a8 e,front]
  · have cut := (once_eq a).2
    have before : ∀ c ∈ (lit w).val, (c != 61#u8) = true := List.all_eq_true.mp clean
    rw [CliText.partition,e,equals,List.append_assoc,ite_eq_left (by simp),List.takeWhile_append_of_pos before,
      List.dropWhile_append_of_pos before] at cut
    simp only [List.singleton_append,List.takeWhile_cons,List.dropWhile_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.append_nil,List.drop_succ_cons,List.drop_zero] at cut
    cases o : once a with
    | none => rw [o] at cut; cases cut
    | some p =>
      rw [o] at cut
      obtain ⟨p1,p2⟩ := Prod.mk.inj (Option.some.inj cut)
      obtain ⟨p,q⟩ := p
      obtain rfl : p = lit w := Slice.ext _ _ p1
      obtain rfl : q = v := Slice.ext _ _ p2
      rfl

/-- An option and its value in one word. -/
theorem parted_long {a : Str} {w x : String} (m : w ∈ CommandTables.attached)
    (t : Text a (w ++ "=" ++ x)) : ∃ v, reaches a = true ∧ parted a = some (lit w,v) ∧ Text v x := by
  have facts : ∀ w ∈ CommandTables.attached, fits w = true ∧
      strangers.all (apart · (w ++ "=")) = true ∧
      apart "-L" (w ++ "=") = true ∧ apart "-l" (w ++ "=") = true := by
    decide +kernel
  obtain ⟨fit,far,a1,a2⟩ := facts w m
  obtain ⟨v,first,cut,tv,e⟩ := long_word fit t
  refine ⟨v,by simp [reaches,first,quiet_of far e],?_,tv⟩
  unfold parted
  rw [not_after a1 e,not_after a2 e,cut]
  simp only [show (CommandTables.attached.any fun n => lit w = lit n) = true from List.any_eq_true.mpr ⟨w,m,by simp⟩,↓reduceIte]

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
        (lit w).val = 45#u8 :: (lit w).val.tail ∧ (own_words ++ ["-plugin-opt="]).all (apart · w) = true ∧
          (lit w).val.length = 2 := by decide +kernel
    obtain ⟨s,far,long⟩ := start w m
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
    simp only [own_words,List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,Bool.and_true] at far
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := far
    have others : ∀ w ∈ ["-L","-l"], strangers.all (apart · w) = true := by decide +kernel
    simp [reaches,quiet_of (others w m) e,early,own_words,one,no a1,no a2,no a3,no a4,no a5,no a6,no a7,not_after a8 e,front]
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

/-- `choice::set` for a row of the table. -/
theorem chosen_value {w x : String} {c : Choice} (h : choice w x = some c) {v : Str} (t : Text v x) {b : Bald σ} {input common layout link}
    (made : Choice.set c b.input b.common b.layout b.link = ok (input,common,layout,link)) :
    bald_args_tables.choice.set (lit w) v b.input b.common b.layout b.link = ok (true,input,common,layout,link) := by
  obtain ⟨_,rows,option,value⟩ := of_choice h
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have small := short_choices _ (lookup_mem option)
  have found : (pick choices (lit w)).bind (pick · v) = some c := by
    rw [pick_text (fun r m => (short_choices r m).1.trans max) (text_lit small.1),option]
    exact (pick_text (fun r m => (small.2 r m).trans max) t).trans value
  have far : ¬(lit w = str "--image-base" ∨ lit w = str "-Ttext-segment") := by
    have all : ∀ r ∈ choices, bases.any (lit r.1 = lit ·) = false := by decide +kernel
    rw [based_lit,all _ (lookup_mem option)]
    exact Bool.false_ne_true
  have plain : ∀ r ∈ choices, r.1 = "--build-id" → ∀ x ∈ r.2, x.1.toByteArray.data.toList.head? ≠ some 48 := by decide +kernel
  by_cases build : w = "--build-id"
  · have none_ := CommandIdentity.no_bytes t (plain _ (lookup_mem option) build _ (lookup_mem value))
    subst build
    simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      decide_true,none_,parse_choice,far,↓reduceIte,found,bind_ok,made]
    rfl
  have other : lit w ≠ str "--build-id" := by
    have all : ∀ r ∈ choices, r.1 ≠ "--build-id" → lit r.1 ≠ lit "--build-id" := by decide +kernel
    rw [str_lit (by decide +kernel)]
    exact all _ (lookup_mem option) build
  simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,other,decide_false,Bool.false_eq_true,
    parse_choice,far,↓reduceIte,found,bind_ok,made]
  rfl

/-- `choice::set` for an address. -/
theorem based_value {w x : String} {n : Nat} (h : w ∈ bases) (read : hexadecimal x = .ok n) {v : Str} (t : Text v x) (b : Bald σ) :
    ∃ base : Std.U64, base.val = n ∧ ∀ {input common layout link},
      Choice.set (.Base base) b.input b.common b.layout b.link = ok (input,common,layout,link) →
      bald_args_tables.choice.set (lit w) v b.input b.common b.layout b.link = ok (true,input,common,layout,link) := by
  obtain ⟨base,made,is⟩ := CommandNumbers.address_ok t read
  refine ⟨base,is,fun set => ?_⟩
  have near : lit w = str "--image-base" ∨ lit w = str "-Ttext-segment" := by
    rw [based_lit,List.any_eq_true]
    exact ⟨w,h,by simp⟩
  have other : lit w ≠ str "--build-id" := by
    have all : ∀ w ∈ bases, lit w ≠ lit "--build-id" := by decide +kernel
    rw [str_lit (by decide +kernel)]
    exact all w h
  simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,other,decide_false,Bool.false_eq_true,
    parse_choice,near,↓reduceIte,made,bind_ok,Option.map_some,set]
  rfl

/-! The loop. -/

theorem word_at (line : Slice Str) (k : Std.Usize) :
    Words.Insts.Bald_args_plainWordsLine.word ⟨line⟩ k = ok (line.val.drop k.val).head? := by
  unfold Words.Insts.Bald_args_plainWordsLine.word
  by_cases h : k.val < line.val.length
  · obtain ⟨x,e⟩ : ∃ x, line.val[k.val]? = some x := ⟨_,List.getElem?_eq_getElem h⟩
    simp [Slice.len,Slice.index_usize,h,List.head?_drop]
  · simp [Slice.len,h,List.head?_drop]

/-- From this place on, Bald's loop reads all the words, and ends in the second state. -/
def Reads (args : List Str) (b b' : Bald σ) : Prop :=
  ∀ (line : Slice Str) (k : Std.Usize), line.val.drop k.val = args → k.val ≤ line.val.length →
    ∃ n : Std.Usize, n.val = line.val.length ∧
      read_line_loop Words.Insts.Bald_args_plainWordsLine k ⟨line⟩ b.input b.stack b.common b.layout b.link b.dynamic
        b.macho b.optimization =
          ok (b'.input,b'.stack,b'.common,b'.layout,b'.link,b'.dynamic,b'.macho,b'.optimization,n)

theorem reads_none {b : Bald σ} : Reads [] b b := by
  intro line k at_ le
  refine ⟨k,by have := List.drop_eq_nil_iff.mp at_; omega,?_⟩
  rw [read_line_loop,loop.eq_def]
  simp only [read_line_loop.body,word_at,at_,List.head?_nil,bind_ok]

theorem reads_more {a : Str} {args : List Str} {b b1 b' : Bald σ} {n : Std.Usize}
    (one : reading a args.head? b = ok (packed n b1)) (pos : 0 < n.val) (room : n.val ≤ args.length + 1)
    (rest : Reads ((a::args).drop n.val) b1 b') : Reads (a::args) b b' := by
  intro line k at_ le
  have len : line.val.length = k.val + (args.length + 1) := by
    have := congrArg List.length at_
    simp only [List.length_drop,List.length_cons] at this
    omega
  have max := line.length_ineq
  have big : U32.max ≤ Usize.max := by scalar_tac
  obtain ⟨i,ie,iw,iv⟩ := Straight.plusSize k 1#usize (by scalar_tac)
  obtain ⟨m,me,mw,mv⟩ := Straight.plusSize k n (by scalar_tac)
  obtain ⟨z,zv,run⟩ := rest line m (by rw [mv,← List.drop_drop,at_]) (by omega)
  refine ⟨z,zv,?_⟩
  rw [read_line_loop] at run ⊢
  rw [loop.eq_def]
  have next : (line.val.drop i.val).head? = args.head? := by rw [iv,← List.drop_drop,at_]; rfl
  have zero : n ≠ 0#usize := by scalar_tac
  have body : read_line_loop.body Words.Insts.Bald_args_plainWordsLine ⟨line⟩ k b.input b.stack b.common b.layout b.link
      b.dynamic b.macho b.optimization =
        ok (.cont (m,b1.input,b1.stack,b1.common,b1.layout,b1.link,b1.dynamic,b1.macho,b1.optimization)) := by
    unfold read_line_loop.body
    refine after_ok (word_at line k) ?_
    simp only [at_,List.head?_cons]
    refine after_ok (x := i) (by first | exact ie | exact congrArg ok iw) ?_
    refine after_ok (word_at line i) ?_
    rw [next]
    refine after_ok one ?_
    exact (ite_eq_right zero).trans (after_ok (x := m) (by first | exact me | exact congrArg ok mw) rfl)
  simp only [body,bind_ok]
  exact run

theorem reads_one {a : Str} {args : List Str} {b b1 b' : Bald σ}
    (one : reading a args.head? b = ok (packed 1#usize b1)) (rest : Reads args b1 b') : Reads (a::args) b b' :=
  reads_more one (by decide) (by simp) rest

theorem reads_two {a x : Str} {args : List Str} {b b1 b' : Bald σ}
    (one : reading a (some x) b = ok (packed 2#usize b1)) (rest : Reads args b1 b') : Reads (a::x::args) b b' :=
  reads_more one (by decide) (by simp) rest

theorem plugged {s : State} {b : Bald σ} {l} (h : Carries s b) (p : Plugged b.link l) : Carries s {b with link := l} := by
  obtain ⟨whole_,_⟩ := p
  obtain ⟨cgo,args,ignored,severity,z,symver⟩ := l
  obtain rfl : z = b.link.z := congrArg (·.z) whole_
  obtain rfl : severity = b.link.unresolved_diagnostics := congrArg (·.unresolved_diagnostics) whole_
  have e := congrArg (·.args) whole_
  simp only at e
  have old := h.more
  refine carried% h h.switches ?_
  have root : args.sysroot = b.link.args.sysroot := congrArg (·.sysroot) e
  more old
  exacts [old.exports.trans (congrArg (·.export_dynamic) e).symm,old.unique.trans (congrArg (·.gnu_unique) e).symm,
    (congrArg (·.fortran_common) e).trans old.commons,root ▸ old.root,
    old.fini.trans (congrArg (·.fini.getD "_fini") e).symm,old.overlooked.trans (congrArg (·.ignore_unresolved.val) e).symm,
    old.orphans.trans (congrArg (placed ·.orphan_handling) e).symm]

theorem plugged_spare {b : Bald σ} {l} {k : Nat} (r : Spare b (k+1)) (p : Plugged b.link l) : Spare {b with link := l} k := by
  have less := r.less (Nat.le_succ k)
  have room := r.plugins
  obtain ⟨e,p1,p2⟩ := p
  replace e := congrArg (·.args) e
  exact ⟨less.inputs,less.dirs,less.forced,by simp only; omega,by
    have same : l.args.ignore_unresolved = b.link.args.ignore_unresolved := congrArg (·.ignore_unresolved) e
    have asked : l.args.target_options = b.link.args.target_options := congrArg (·.target_options) e
    simp only [lengths,same,asked]
    exact less.names⟩

theorem option_word {α : Type} {rows : List (String × α)} (small : ∀ r ∈ rows, r.1.toByteArray.size ≤ 64)
    (all : ∀ r ∈ rows, whole (lit r.1) = true) {w : String} {o : α} (m : (w,o) ∈ rows) {a : Str} (t : Text a w) :
    reaches a = true ∧ joined a = ok none := by
  rw [known (small _ m) t]
  exact of_whole (all _ m)

theorem loud_option {α : Type} {rows : List (String × α)} (small : ∀ r ∈ rows, r.1.toByteArray.size ≤ 64)
    (all : ∀ r ∈ rows, sonames.all (fun n => lit r.1 ≠ lit n) = true) {w : String} {o : α} (m : (w,o) ∈ rows) {a : Str}
    (t : Text a w) (next : Option Str) : empty_soname a next = ok false := by
  rw [known (small _ m) t]
  exact loud_word (all _ m) _

set_option maxHeartbeats 8000000 in
/-- Bald takes every covered line that the reference takes, and both then hold the same inputs and options.
`raw` is the line itself, and `words` has each value in a word of its own. -/
theorem runs {raw words : List String} (spelled : Spelled raw words) : ∀ {args : List Str} {s t : State} {b : Bald σ}
   , List.Forall₂ Text args raw → parse s words = .ok t → Carries s b → Spare b words.length →
    ∃ b', Reads args b b' ∧ Carries t b' ∧ t.groups = [] := by
  obtain ⟨w1,w2,w3,w4,w5,w6,w7⟩ := whole_words
  obtain ⟨v1,v2,v3,v4,v5,v6,v7⟩ := loud_words
  obtain ⟨z1,z2,_,z4,z5⟩ := short_words
  have z3 : ∀ r ∈ kinds, r.1.toByteArray.size ≤ 64 := by simp only [kinds,List.forall_mem_cons]; decide +kernel
  have z6 : ∀ r ∈ settings, r.1.toByteArray.size ≤ 64 := by simp only [settings,List.forall_mem_cons]; decide +kernel
  have z7 : ∀ r ∈ names, r.1.toByteArray.size ≤ 64 := by simp only [names,List.forall_mem_cons]; decide +kernel
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have picks {a w} (h : Text a w) : pick scopes a = scopes.lookup w ∧ pick sections a = sections.lookup w ∧
      pick modes a = modes.lookup w ∧ pick operands a = operands.lookup w ∧
      pick removals a = removals.lookup w ∧ pick settings a = settings.lookup w ∧ pick names a = names.lookup w :=
    ⟨pick_text (fun r m => (short_words.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.2.1 r m).trans max) h,
      pick_text (fun r m => (short_words.2.2.2.2 r m).trans max) h,
      pick_text (fun r m => (z6 r m).trans max) h,pick_text (fun r m => (z7 r m).trans max) h⟩
  have own {b : Bald σ} {s u : State} {w x : String} {o} {v : Str} {n : String} {k : Nat} (look : operands.lookup w = some o) (value : Text v x)
      (h : Carries s b) (r : Spare b (k+1+1)) (want : wanted o (noted s n) x = .ok u) :
      ∃ c, Took (lit w) [v] b [] c ∧ Carries u c ∧ Spare c k := by
    obtain ⟨p1,p2,p3,p5,p6,p7⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks (text_lit (z4 _ (lookup_mem look)))
    exact took_value (ws := []) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1) (q2.trans p2) (q3.trans p5) (q5.trans p3) (q6.trans p6) (q7.trans p7) (q4.trans look) value want
  have ownName {b : Bald σ} {s u : State} {w x : String} {o} {a v : Str} {n : String} {k : Nat} {ws : List Str}
      (look : names.lookup w = some o) (f : full o x = true) (text : Text a w) (value : Text v x) (h : Carries s b) (r : Spare b (k+1))
      (want : taken o (noted s n) x = .ok u) : ∃ c, Took a (v::ws) b ws c ∧ Carries u c ∧ Spare c k := by
    obtain ⟨p1,p2,p3,p4,p5⟩ := named_only (lookup_mem look)
    obtain ⟨q1,q2,_,q4,q5,q6,q7⟩ := picks text
    exact took_named (noted_carries h n) r (q1.trans p1) (q2.trans p2) (q5.trans p3) (free_none (q4.trans p4))
      (q6.trans p5) (q7.trans look) value (full_name f) want
  have fitting (w : String) (h : ∃ x c, choice w x = some c) : fits w = true := by
    obtain ⟨x,c,h⟩ := h
    obtain ⟨_,rows,option,_⟩ := of_choice h
    have all : ∀ r ∈ choices, fits r.1 = true := by decide +kernel
    exact all (w,rows) (lookup_mem option)
  induction spelled with
  | nil =>
    rintro args s t b ⟨⟩ e h r
    simp only [parse] at e
    split at e
    · exact (invalid_not e).elim
    · rename_i empty
      cases e
      exact ⟨b,reads_none,h,by simpa using empty⟩
  | @file w _ _ file _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    rw [read_file _ file] at e
    obtain ⟨x,v,made,pushed,inputs,room⟩ := push_ok' h.inputs r.inputs true (.file text file)
    have same : Carries (s.add w) {b with input := {b.input with inputs := v}} :=
      moved_carries h ⟨_,by rw [State.add,addInput_eq]; exact ⟨rfl,rfl,rfl⟩⟩ inputs rfl
    obtain ⟨b',run,rest⟩ := ih texts e same ⟨room,(r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced,(r.less (Nat.le_succ _)).plugins,
      (r.less (Nat.le_succ _)).names⟩
    refine ⟨b',reads_one (word_file (i := {b.input with inputs := v}) (file_word text file) ?_) run,rest⟩
    simp [bald_args_state.InputState.push_file,show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,made,pushed]
  | scope look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_scope (lookup_mem look)
    rw [read] at e
    obtain ⟨u,change_,e⟩ := then_ok e
    have h := noted_carries h n
    obtain ⟨i,stack,eq,inputs,room,dirs⟩ := change h.inputs r.inputs change_
    obtain ⟨b',run,rest⟩ := ih texts e (moved_carries h (changed_rest change_) inputs dirs)
      ⟨room,by simp only [dirs]; exact (r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced,(r.less (Nat.le_succ _)).plugins,
      (r.less (Nat.le_succ _)).names⟩
    have o := option_word z1 w1 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o.1 o.2 (loud_option z1 v1 (lookup_mem look) text _) (took_scope ((picks text).1.trans look) eq)) run,rest⟩
  | @kept w o _ _ look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_section (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    have same : Carries (kept (noted s n) o) {b with layout := section_ b.layout o} := by
      have old := h.more
      rcases o with on | on | on
      · exact Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
          h.inputs.matched,h.inputs.depth,h.inputs.items⟩ h.elf h.kind h.output h.entry h.dirs h.forced rfl h.header h.finish h.switches h.loader (kept% old)
      · exact Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
          h.inputs.matched,h.inputs.depth,h.inputs.items⟩ h.elf h.kind h.output h.entry h.dirs h.forced h.gc rfl h.finish h.switches h.loader (kept% old)
      · have f := h.finish
        refine Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
          h.inputs.matched,h.inputs.depth,h.inputs.items⟩ h.elf h.kind h.output h.entry h.dirs h.forced h.gc h.header ?_ h.switches h.loader (kept% old)
        simp only [kept,State.finishing,State.link,f]
        cases on <;> rfl
    obtain ⟨b',run,rest⟩ := ih texts e same ⟨less.inputs,less.dirs,less.forced,less.plugins,by cases o <;> exact less.names⟩
    have o := option_word z2 w2 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o.1 o.2 (loud_option z2 v2 (lookup_mem look) text _) (took_section ((picks text).1.trans (section_only (lookup_mem look)))
      ((picks text).2.1.trans look))) run,rest⟩
  | @removal w o _ _ look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_removal (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    obtain ⟨p1,p2⟩ := removal_only (lookup_mem look)
    obtain ⟨q1,q2,_,_,q5,_⟩ := picks text
    obtain ⟨g,mode,_⟩ := h.kind
    obtain ⟨b',run,rest⟩ := ih texts e (removed_carries h o) ⟨less.inputs,less.dirs,less.forced,by cases o <;> exact less.plugins,by cases o <;> exact less.names⟩
    have o := option_word z5 w3 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o.1 o.2 (loud_option z5 v3 (lookup_mem look) text _) (took_removal (q1.trans p1) (q2.trans p2) (q5.trans look) mode h.elf.1)) run,rest⟩
  | kind look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_kind (lookup_mem look)
    rw [read] at e
    obtain ⟨c,want,e⟩ := then_ok e
    obtain ⟨p1,p2,p5,p3,p6,p7,p4,plain⟩ := kind_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks text
    have no := q4.trans p3
    have later : Later _ := ⟨q1.trans p1,q2.trans p2,q5.trans p5,free_none no,q6.trans p6,q7.trans p7⟩
    obtain ⟨u,took,same,spare⟩ := took_mode (ws := _) (noted_carries h n) (r.less (Nat.le_succ _)) later
      (q3.trans p4) plain want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have o := option_word z3 w4 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o.1 o.2 (loud_option z3 v4 (lookup_mem look) text _) took) run,rest⟩
  | value look _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨p1,p2,p3,p5,p6,p7⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks text
    obtain ⟨c,took,same,spare⟩ := took_value (ws := []) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1) (q2.trans p2) (q3.trans p5) (q5.trans p3) (q6.trans p6) (q7.trans p7) (q4.trans look) value want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have o := option_word z4 w5 (lookup_mem look) text
    exact ⟨b',reads_two (word_value o.1 o.2 (loud_option z4 v5 (lookup_mem look) text _) took) run,rest⟩
  | @keyword w _ _ _ row _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_keyword row] at e
    have old := h.more
    obtain ⟨z,made,same,spare⟩ := CommandKeywords.set_keyword
      (s := (noted s "z").link fun j => {j with given := j.given ++ ["-z " ++ (cut w).1]}) row value
      (carried% h h.switches (kept% old)) (r.less (Nat.le_succ _))
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_two (known (by decide +kernel) text ▸ word_keyword (b := b) made) run,rest⟩
  | machine row _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_machine (lookup_mem row)] at e
    obtain ⟨common,optimization,made,same,room⟩ := set_machine (lookup_mem row) value (noted_carries h _)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_add_right _ 2)))
    exact ⟨b',reads_two (known (by decide +kernel) text ▸ word_machine made) run,rest⟩
  | setting look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_setting (lookup_mem look)
    rw [read] at e
    obtain ⟨p1,p2,p3,p4⟩ := setting_only (lookup_mem look)
    obtain ⟨q1,q2,_,q4,q5,q6,_⟩ := picks text
    obtain ⟨c,took,same,room⟩ := took_setting (noted_carries h n) (q1.trans p1) (q2.trans p2) (q5.trans p3)
      (free_none (q4.trans p4)) (q6.trans look)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    have o := option_word z6 w6 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o.1 o.2 (loud_option z6 v6 (lookup_mem look) text _) took) run,rest⟩
  | named look f _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨c,took,same,spare⟩ := ownName look f text value h (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have o := option_word z7 w7 (lookup_mem look) text
    exact ⟨b',reads_two (word_value o.1 o.2 (full_value f value fun ne => by rw [known (z7 _ (lookup_mem look)) text]; exact v7 _ (lookup_mem look) ne) took) run,rest⟩
  | level row _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    rw [read_level row] at e
    have small : ∀ w ∈ levels, w.toByteArray.size ≤ 64 := by decide +kernel
    obtain ⟨n,one⟩ := word_level row (next := _) (b := b)
    have less := r.less (Nat.le_succ _)
    obtain ⟨b',run,rest⟩ := ih (b := {b with macho := {b.macho with optimize := n}}) texts e
      (have old := h.more; carried% h h.switches (kept% old))
      ⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩
    exact ⟨b',reads_one (known (small _ row) text ▸ one) run,rest⟩
  | plugin _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    rw [read_plugin] at e
    obtain ⟨l,one,same⟩ := word_plugin value h (by have := r.plugins; simp only [List.length_cons] at this; omega)
    obtain ⟨b',run,rest⟩ := ih texts e (plugged (noted_carries h _) same) (plugged_spare (r.less (Nat.le_succ _)) same)
    exact ⟨b',reads_two (known (by decide +kernel) text ▸ one) run,rest⟩
  | hint _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    rw [read_hint] at e
    obtain ⟨l,one,same⟩ := word_hint text h (by have := r.plugins; simp only [List.length_cons] at this; omega)
    obtain ⟨b',run,rest⟩ := ih texts e (plugged (noted_carries h _) same) (plugged_spare r same)
    exact ⟨b',reads_one one run,rest⟩
  | @long w o x _ _ look named _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    have small : ∀ w ∈ ["--undefined","--output","--entry","--library-path","--library"], w ∈ CommandTables.attached := by
      decide +kernel
    obtain ⟨v,front,part,value⟩ := parted_long (small _ named) text
    obtain ⟨c,took,same,spare⟩ := own look value h r want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_one (word_split front ((joined_eq _).trans (congrArg ok part)) (loud_word (v5 _ (lookup_mem look)) _) took) run,rest⟩
  | @choice w x c _ _ look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_choice look
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨v,first,cut,value,_⟩ := long_word (fitting w ⟨x,c,look⟩) text
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice c (noted_carries h n) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    refine ⟨b',reads_one (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    rw [(once_eq _).1,cut]
    simp [chosen_value look value made]
  | request look _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := CommandRequests.read_request (lookup_mem look)
    rw [read] at e
    obtain ⟨input,common,layout,link,dynamic,optimization,made,same,room⟩ := CommandRequests.set_request _ (noted_carries h n) (r.less (Nat.le_add_right _ 0))
    obtain ⟨b',run,rest⟩ := ih texts e same room
    have facts : ∀ r ∈ requests, early (lit r.1) = true ∧ quiet (lit r.1) = true := by decide +kernel
    have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
    have picked := (pick_text (fun r m => (short_requests r m).trans max) text).trans look
    obtain rfl := known (short_requests _ (lookup_mem look)) text
    obtain ⟨first,q⟩ := facts _ (lookup_mem look)
    refine ⟨b',reads_one (word_ask first q ?_ (by simp)) run,rest⟩
    simp [ask,lld_none h,parse_request,picked,made]
  | @asked w x _ _ named fine _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := CommandRequests.read_asked named
    rw [(read _ _ _ fine).1] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨dynamic,made,same,room⟩ := CommandRequests.set_asked named value fine (noted_carries h n) (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same room
    have facts : ∀ w ∈ askers, early (lit w) = true ∧ quiet (lit w) = true ∧ once (lit w) = none ∧ w.toByteArray.size ≤ 64 ∧
        (!requests.any (lit w = lit ·.1)) = true := by decide +kernel
    obtain ⟨first,q,cut,small,plain⟩ := facts w named
    have none_ : pick requests (lit w) = none := by
      rw [← Option.not_isSome_iff_eq_none,pick_lit short_requests]
      simpa using plain
    rw [str_lit small] at made
    rw [known small text]
    refine ⟨b',reads_two (word_ask first q ?_ (by simp)) run,rest⟩
    unfold ask
    simp [lld_none h,parse_request,none_,(once_eq _).1,cut,made]
  | @equal w x _ _ named fine _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := CommandRequests.read_asked named
    rw [(read _ _ _ fine).1] at e
    obtain ⟨u,want,e⟩ := then_ok e
    have facts : ∀ w ∈ askers, fits w = true ∧ w.toByteArray.size ≤ 64 ∧ (requests.map (·.1)).all (apart · (w ++ "=")) = true ∧
        (!choices.any (lit w = lit ·.1) && !bases.any (lit w = lit ·)) = true := by decide +kernel
    obtain ⟨fit,small,far,q⟩ := facts w named
    obtain ⟨v,first,cut,value,front⟩ := long_word fit text
    obtain ⟨dynamic,made,same,room⟩ := CommandRequests.set_asked named value fine (noted_carries h n) (r.less (Nat.le_refl _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room.less (Nat.le_succ _))
    rw [str_lit small] at made
    have none_ := no_request far front
    refine ⟨b',reads_one (word_ask first (by rw [quiet,cut]; exact q) ?_ (by simp)) run,rest⟩
    unfold ask
    simp [lld_none h,parse_request,none_,(once_eq _).1,cut,made]
  | @identity x id _ _ read' _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    rw [CommandIdentity.read_identity _ _ _ read'] at e
    obtain ⟨v,first,cut,value,_⟩ := long_word (by decide +kernel) text
    obtain ⟨layout,made,same,room⟩ := CommandIdentity.set_identity value read' (noted_carries h "build-id")
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    rw [str_lit (by decide +kernel)] at made
    refine ⟨b',reads_one (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    rw [(once_eq _).1,cut]
    simp [made]
  | @base w x n' _ _ named read' _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_base named
    have from_ := noted_carries h n
    rw [(read _ _ _).2,based_gnu from_.more.flavor read'] at e
    have fit : ∀ w ∈ bases, fits w = true := by decide +kernel
    obtain ⟨v,first,cut,value,_⟩ := long_word (fit w named) text
    obtain ⟨base,is,chosen⟩ := based_value named read' value b
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice (.Base base) from_ rfl
    rw [is] at same
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    refine ⟨b',reads_one (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    rw [(once_eq _).1,cut]
    simp [chosen made]
  | @away w x n' _ _ named read' _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := read_base named
    have from_ := noted_carries h n
    rw [(read _ _ _).2,based_gnu from_.more.flavor read'] at e
    obtain ⟨base,is,chosen⟩ := based_value named read' value b
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice (.Base base) from_ rfl
    rw [is] at same
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    have facts : ∀ w ∈ bases, early (lit w) = true ∧ once (lit w) = none ∧ lit w ≠ lit "--build-id" ∧
        lit w ≠ lit "--icf" ∧ w.toByteArray.size ≤ 64 := by decide +kernel
    obtain ⟨first,cut,n1,n2,small⟩ := facts w named
    rw [known small text]
    refine ⟨b',reads_two (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    rw [(once_eq _).1,cut]
    simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--icf") (by decide +kernel),n1,n2,chosen made]
  | @divided w x c _ _ look apart_ _ ih =>
    rintro _ s t b (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r
    obtain ⟨n,read⟩ := read_choice look
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice c (noted_carries h n) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    have facts : ∀ w ∈ separate, early (lit w) = true ∧ once (lit w) = none ∧ lit w ≠ lit "--build-id" ∧
        lit w ≠ lit "--icf" ∧ w.toByteArray.size ≤ 64 := by decide +kernel
    obtain ⟨first,cut,n1,n2,small⟩ := facts w apart_
    rw [known small text]
    refine ⟨b',reads_two (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    rw [(once_eq _).1,cut]
    simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--icf") (by decide +kernel),n1,n2,chosen_value look value made]
  | @apart w o x _ _ look f known_ _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨v,front,part,value⟩ := parted_long known_ text
    obtain ⟨c,took,same,spare⟩ := ownName (ws := []) look f (text_lit (z7 _ (lookup_mem look))) value h
      (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_one (word_split front ((joined_eq _).trans (congrArg ok part)) (full_value f value (v7 _ (lookup_mem look))) took) run,rest⟩
  | @short w o x _ _ look named some_ free _ _ ih =>
    rintro _ s t b (_ | ⟨text,texts⟩) e h r
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨v,front,part,value⟩ := parted_short named some_ free text
    obtain ⟨c,took,same,spare⟩ := own look value h r want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_one (word_split front ((joined_eq _).trans (congrArg ok part)) (loud_word (v5 _ (lookup_mem look)) _) took) run,rest⟩

/-- **`words::read`.** On a covered line that the reference accepts, Bald's own loop reads every word, so
that nothing is left for the general parser. -/
theorem read_all {raw words : List String} (spelled : Spelled raw words) {line : Slice Str} (texts : List.Forall₂ Text line.val raw)
    {s t : State} (accepted : parse s words = .ok t) {b : Bald σ} (h : Carries s b) (r : Spare b words.length) :
    ∃ b' n, read line b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization = ok (packed n b') ∧
      n.val = line.val.length ∧ Carries t b' ∧ t.groups = [] := by
  obtain ⟨b',run,rest⟩ := runs spelled texts accepted h r
  obtain ⟨n,all,eq⟩ := run line 0#usize rfl (Nat.zero_le _)
  exact ⟨b',n,by unfold bald_args_plain.words.read bald_args_plain.words.read_line; exact after_ok eq rfl,all,rest⟩

#print axioms joined_eq
#print axioms choose_none
#print axioms word_choice
#print axioms word_alone
#print axioms word_value
#print axioms word_split
#print axioms word_file
#print axioms word_keyword
#print axioms word_machine
#print axioms level_eq
#print axioms word_level
#print axioms word_plugin
#print axioms word_hint
#print axioms reads_more
#print axioms read_all
end CommandTaken
