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

/-- What `listed` returns for a state. -/
def packed (n : Std.Usize) (b : Bald σ) :=
  (n,b.input,b.common,b.stack,b.layout,b.link,b.dynamic,b.macho,b.optimization)

abbrev reading (a : Str) (next : Option Str) (b : Bald σ) :=
  listed a next b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization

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

/-- `choose` does not know the word. -/
def quiet (a : Str) : Bool := !separate.any (a = lit ·) && !bases.any (a = lit ·)

/-- `ask` does not know the word. -/
def calm (a : Str) : Bool := !requests.any (a = lit ·.1) && !askers.any (a = lit ·)

theorem short_requests : ∀ r ∈ requests, r.1.toByteArray.size ≤ 64 := by decide +kernel

theorem no_asker {n v : Str} (h : (!askers.any (n = lit ·)) = true) (i : bald_args_state.InputState)
    (d : bald_args_state.ElfDynamicState) : bald_args_tables.request.valued n v i d = ok (false,d) := by
  simp only [askers,List.any_cons,List.any_nil,Bool.or_false,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
  simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,
    str_lit (w := "--version-script") (by decide +kernel),str_lit (w := "--dynamic-list") (by decide +kernel),
    str_lit (w := "--export-dynamic-symbol-list") (by decide +kernel),
    str_lit (w := "--export-dynamic-symbol") (by decide +kernel),str_lit (w := "--exclude-libs") (by decide +kernel),
    str_lit (w := "--format") (by decide +kernel),str_lit (w := "--oformat") (by decide +kernel),
    str_lit (w := "--defsym") (by decide +kernel),str_lit (w := "--gpsize") (by decide +kernel),
    str_lit (w := "--max-cache-size") (by decide +kernel),str_lit (w := "--hash-size") (by decide +kernel),
    str_lit (w := "--flto-partition") (by decide +kernel),h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2,decide_false,Bool.false_eq_true,↓reduceIte]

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
  simp only [lld,bind_ok,parse_request,none_]
  cases l
  case true => rfl
  cases next with
  | none => simp
  | some v => simp [no_asker q]

theorem short_choices : ∀ r ∈ choices, r.1.toByteArray.size ≤ 64 ∧ ∀ v ∈ r.2, v.1.toByteArray.size ≤ 64 := by decide +kernel

theorem not_placing {a : Str} (h : bases.any (a = lit ·) = false) : placing a = none := by
  simp only [bases,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
  simp only [placing,str_lit (w := "--image-base") (by decide +kernel),str_lit (w := "-Ttext-segment") (by decide +kernel),
    str_lit (w := "-Ttext") (by decide +kernel),str_lit (w := "-Tdata") (by decide +kernel),str_lit (w := "-Tbss") (by decide +kernel),
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,or_self,↓reduceIte]

theorem unknown {n v : Str} (h : (!choices.any (n = lit ·.1) && !bases.any (n = lit ·)) = true) (b : Bald σ) :
    bald_args_tables.choice.set n v b.input b.common b.layout b.link = ok (false,b.input,b.common,b.layout,b.link) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨h,far⟩ := h
  have far := not_placing far
  have none_ : pick choices n = none := by
    rw [← Option.not_isSome_iff_eq_none,pick_lit fun r m => (short_choices r m).1]
    simpa using h
  have build : n ≠ str "--build-id" := by
    rw [str_lit (by decide +kernel)]
    simp only [choices,List.any_cons,List.any_nil,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
    exact h.2.2.2.2.1
  have note : n ≠ str "--package-metadata" := by
    rw [str_lit (by decide +kernel)]
    simp only [choices,List.any_cons,List.any_nil,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
    exact h.2.2.2.2.2.2.2.2.2.2.1
  simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,build,note,decide_false,Bool.false_eq_true,
    parse_choice,far,↓reduceIte,none_,Option.bind_none,bind_ok]

theorem choose_none {a : Str} (q : quiet a = true) (next : Option Str) (b : Bald σ) :
    choose a next b.input b.common b.layout b.link = ok (0#usize,b.input,b.common,b.layout,b.link) := by
  unfold quiet at q
  unfold choose
  cases next with
  | none => simp
  | some v =>
    by_cases h1 : a = lit "--build-id"
    · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),h1]
    by_cases h2 : a = lit "--icf"
    · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--icf") (by decide +kernel),h2]
    by_cases h3 : a = lit "--sort-common"
    · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--sort-common") (by decide +kernel),h3]
    by_cases h4 : a = lit "--package-metadata"
    · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--package-metadata") (by decide +kernel),h4]
    by_cases h5 : a = lit "--demangle"
    · simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--demangle") (by decide +kernel),h5]
    simp only [Bool.and_eq_true] at q
    obtain ⟨q,far⟩ := q
    have q : (!choices.any (a = lit ·.1) && !bases.any (a = lit ·)) = true := by
      refine Bool.and_eq_true_iff.mpr ⟨?_,far⟩
      simp only [separate,choices,List.any_cons,List.any_nil,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not] at q ⊢
      exact ⟨h2,q.1,q.2.1,q.2.2.1,h1,q.2.2.2.1,q.2.2.2.2.1,h5,h3,q.2.2.2.2.2.1,h4,trivial⟩
    simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--icf") (by decide +kernel),str_lit (w := "--sort-common") (by decide +kernel),
      str_lit (w := "--package-metadata") (by decide +kernel),str_lit (w := "--demangle") (by decide +kernel),h1,h2,h3,h4,h5,unknown q]

theorem none_taken : ((0#usize : Std.Usize) > 0#usize) = False := by simp

/-- What follows this text. -/
def after (n : String) (a : Str) : Option Str :=
  if (lit n).val.isPrefixOf a.val then some (Str.dropBytes a (lit n).val.length) else none

theorem strip (n : String) (a : Str) :
    core.str.Str.strip_prefix core.str.pattern.PatternStr a (lit n) = ok (after n a) := by
  simp only [core.str.Str.strip_prefix,core.str.pattern.width,List.find?_cons,List.find?_nil,after]
  cases (lit n).val.isPrefixOf a.val <;> rfl

/-- The words that `listed` reads itself. -/
def own_words : List String := ["-z","-m","-plugin","--dll"]

/-- `word` gives such a word to `choose`. -/
def early (a : Str) : Bool :=
  a ≠ lit "-" && ([45#u8] : List Std.U8).isPrefixOf a.val && own_words.all (fun n => a ≠ lit n) && (after "-plugin-opt=" a).isNone && (after "-O" a).isNone

theorem lits : str "-" = lit "-" ∧ str "-z" = lit "-z" ∧ str "-m" = lit "-m" ∧ str "--dll" = lit "--dll" ∧
    str "-plugin" = lit "-plugin" ∧ str "-plugin-opt=" = lit "-plugin-opt=" := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> exact str_lit (by decide +kernel)

/-- Another word has no level. -/
theorem level_none {a : Str} (h : after "-O" a = none) : level a = ok none := by
  simp [level,toStr_str,str_lit (w := "-O") (by decide +kernel),strip,h,core.option.Try.branch,core.option.FromResidual.from_residual]

/-- The level of `-O`, where 3 is the highest. -/
theorem level_eq {a v : Str} {x : String} {n : Nat} (h : after "-O" a = some v) (t : Text v x) (read : numeral x = .ok n) :
    ∃ g : Std.U8, level a = ok (some g) ∧ g.val = min n 3 := by
  obtain ⟨u,made,rfl⟩ := CommandNumbers.number_ok t read
  simp only [level,toStr_str,str_lit (w := "-O") (by decide +kernel),strip,h,core.option.Try.branch,made,bind_ok]
  split
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩
  · rename_i z o t
    refine ⟨_,rfl,?_⟩
    have z : u.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
    have o : u.val ≠ 1 := fun e => o (UScalar.eq_of_val_eq e)
    have t : u.val ≠ 2 := fun e => t (UScalar.eq_of_val_eq e)
    change 3 = min u.val 3
    omega

theorem early_facts {a : Str} (r : early a = true) : a ≠ lit "-" ∧ ([45#u8] : List Std.U8).isPrefixOf a.val = true ∧
    a ≠ lit "-z" ∧ a ≠ lit "-m" ∧ level a = ok none ∧ a ≠ lit "-plugin" ∧ after "-plugin-opt=" a = none ∧ a ≠ lit "--dll" := by
  simp only [early,own_words,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,Bool.and_true,
    Option.isNone_iff_eq_none] at r
  obtain ⟨⟨⟨⟨r1,r2⟩,r3,r4,r5,r7⟩,r6⟩,o⟩ := r
  exact ⟨r1,r2,r3,r4,level_none o,r5,r6,r7⟩

/-- `listed` gives such a word to `plain`. -/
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

theorem word_alone {a : Str} {next : Option Str} {b : Bald σ} (r : reaches a = true) {b'} (h : Took a next.toList b next.toList b') : reading a next b = ok (packed 1#usize b') := by
  obtain ⟨r,q,q'⟩ := reaches_facts r
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  simp [reading,packed,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,strip,r1,r2,r3,r4,r5,r6,r7,r8,
    choose_none q,ask_none q',plain_took h]
  cases next <;> simp

theorem word_value {a x : Str} {b : Bald σ} (r : reaches a = true) {b'} (h : Took a [x] b [] b') : reading a (some x) b = ok (packed 2#usize b') := by
  obtain ⟨r,q,q'⟩ := reaches_facts r
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  simp [reading,packed,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,strip,r1,r2,r3,r4,r5,r6,r7,r8,
    choose_none q,ask_none q',plain_took (o := some x) (o' := none) h]

theorem starts_text (n : String) (a : Str) :
    core.str.Str.starts_with core.str.pattern.PatternStr a (lit n) = ok ((lit n).val.isPrefixOf a.val) := by
  simp only [core.str.Str.starts_with,core.str.pattern.width,List.find?_cons,List.find?_nil]
  cases (lit n).val.isPrefixOf a.val <;> rfl

theorem attached_lit (a : Str) : attached a = ok (CommandTables.attached.any fun n => a = lit n) := by
  have small : ∀ r ∈ CommandTables.attached.map (·,()), r.1.toByteArray.size ≤ 64 := by decide +kernel
  rw [attached_eq,pick_lit small,List.any_map]
  rfl


theorem text_lit {w : String} (small : w.toByteArray.size ≤ 64) : Text (lit w) w := by
  rw [← str_lit small]
  exact text_str (small.trans (by rw [U32.max_eq]; omega))

theorem lit_eq {w n : String} (small : w.toByteArray.size ≤ 64) (small' : n.toByteArray.size ≤ 64) : lit w = lit n ↔ w = n := by
  refine ⟨fun e => ?_,congrArg lit⟩
  have b := (text_lit small).bytes
  rw [e,← (text_lit small').bytes] at b
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp b))

/-- `reaches` for a word in the tables. Lean compares two texts much faster than their bytes. -/
def alone (w : String) : Bool := w.toByteArray.size ≤ 64 && early (lit w) &&
  !(separate ++ bases ++ askers ++ requests.map (·.1)).contains w

private theorem misses_lit {w : String} (small : w.toByteArray.size ≤ 64) {l : List String}
    (far : w ∉ l) (part : ∀ n ∈ l, n.toByteArray.size ≤ 64) : l.any (lit w = lit ·) = false := by
  simp only [List.any_eq_false,decide_eq_true_eq]
  intro n m e
  exact far ((lit_eq small (part n m)).mp e ▸ m)

private theorem quiet_of {w : String} (small : w.toByteArray.size ≤ 64) (far : w ∉ separate ++ bases) :
    quiet (lit w) = true := by
  simp only [List.mem_append,not_or] at far
  rw [quiet,misses_lit small far.1 (by decide +kernel),misses_lit small far.2 (by decide +kernel)]
  rfl

private theorem request_facts : ∀ r ∈ requests, early (lit r.1) = true ∧ quiet (lit r.1) = true := by
  have h : ∀ r ∈ requests, early (lit r.1) = true ∧ r.1 ∉ separate ++ bases := by decide +kernel
  exact fun r m => ⟨(h r m).1,quiet_of (short_requests r m) (h r m).2⟩

private theorem asker_facts : ∀ w ∈ askers, early (lit w) = true ∧ quiet (lit w) = true ∧ w.toByteArray.size ≤ 64 ∧
    (!requests.any (lit w = lit ·.1)) = true := by
  have h : ∀ w ∈ askers, early (lit w) = true ∧ w.toByteArray.size ≤ 64 ∧ w ∉ separate ++ bases ∧
      w ∉ requests.map (·.1) := by decide +kernel
  intro w m
  obtain ⟨first,small,far,free⟩ := h w m
  refine ⟨first,quiet_of small far,small,?_⟩
  have no := misses_lit small free (by simpa using short_requests)
  simpa [List.any_map,Function.comp_def] using no

theorem whole_of {w : String} (h : alone w = true) : reaches (lit w) = true := by
  simp only [alone,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem,
    decide_eq_false_iff_not,List.mem_append,not_or] at h
  obtain ⟨⟨small,first⟩,⟨⟨n1,n2⟩,n3⟩,n4⟩ := h
  have short : ∀ n ∈ separate ++ bases ++ askers ++ requests.map (·.1), n.toByteArray.size ≤ 64 := by decide +kernel
  simp only [List.forall_mem_append] at short
  obtain ⟨⟨⟨s1,s2⟩,s3⟩,s4⟩ := short
  have r := misses_lit small n4 s4
  rw [List.any_map] at r
  simp only [reaches,quiet,calm,first,misses_lit small n1 s1,misses_lit small n2 s2,misses_lit small n3 s3]
  simpa [Function.comp_def] using r

theorem whole_words : (∀ r ∈ scopes, reaches (lit r.1) = true) ∧ (∀ r ∈ sections, reaches (lit r.1) = true) ∧
    (∀ r ∈ removals, reaches (lit r.1) = true) ∧ (∀ r ∈ kinds, reaches (lit r.1) = true) ∧
    (∀ r ∈ operands, reaches (lit r.1) = true) ∧ (∀ r ∈ settings, reaches (lit r.1) = true) ∧
    ∀ r ∈ names, reaches (lit r.1) = true := by
  have all {α : Type} {rows : List (String × α)} (h : rows.all (alone ·.1) = true) : ∀ r ∈ rows, reaches (lit r.1) = true :=
    fun r m => whole_of (List.all_eq_true.mp h r m)
  refine ⟨all ?_,all ?_,all ?_,all ?_,all ?_,all ?_,all ?_⟩ <;> decide +kernel

theorem word_machine {x : Str} {b : Bald σ} {common optimization}
    (made : bald_args_tables.machine.set x b.common b.optimization = ok (true,common,optimization)) :
    reading (lit "-m") (some x) b = ok (packed 2#usize {b with common, optimization}) := by
  have r1 : lit "-m" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-m").val = true := by decide +kernel
  have r3 : lit "-m" ≠ lit "-z" := by decide +kernel
  simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,dash,r1,r2,r3,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,bind_ok,made]
  rfl

theorem word_keyword {x : Str} {b : Bald σ} {link} (made : bald_args_z_words.set x b.link = ok (true,link)) :
    reading (lit "-z") (some x) b = ok (packed 2#usize {b with link}) := by
  have r1 : lit "-z" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-z").val = true := by decide +kernel
  simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,dash,r1,r2,decide_false,decide_true,
    Bool.false_eq_true,↓reduceIte,bind_ok,made]
  rfl

/-- What `choose` does with a known value. -/
theorem word_choice {a : Str} {next : Option Str} {b : Bald σ} (r : early a = true) {n : Std.Usize} {input common layout link}
    (made : choose a next b.input b.common b.layout b.link = ok (n,input,common,layout,link)) (pos : n > 0#usize) :
    reading a next b = ok (packed n {b with input, common, layout, link}) := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  have some_ : ¬n.val = 0 := by scalar_tac
  simp [reading,packed,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,strip,r1,r2,r3,r4,r5,r6,r7,r8,made,some_]

/-- The same for what `ask` does. -/
theorem word_ask {a : Str} {next : Option Str} {b : Bald σ} (r : early a = true) (q : quiet a = true) {n : Std.Usize} {input common layout link dynamic optimization}
    (made : ask a next b.input b.common b.layout b.link b.dynamic b.optimization = ok (n,input,common,layout,link,dynamic,optimization)) (pos : n > 0#usize) :
    reading a next b = ok (packed n {b with input, common, layout, link, dynamic, optimization}) := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts r
  have some_ : ¬n.val = 0 := by scalar_tac
  simp [reading,packed,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,strip,r1,r2,r3,r4,r5,r6,r7,r8,choose_none q,made,some_]

/-- The link options differ only in the plugins, and each list has at most one more. -/
def Plugged (l l' : bald_args_state.ElfLinkState) : Prop :=
  l' = {l with args := {l.args with
    plugin := l'.args.plugin, plugins := l'.args.plugins, plugin_opts := l'.args.plugin_opts}} ∧
    l'.args.plugins.val.length ≤ l.args.plugins.val.length + 1 ∧
    l'.args.plugin_opts.val.length ≤ l.args.plugin_opts.val.length + 1

theorem set_plugin (w : String) (b : Bald σ) (room : b.link.args.plugins.val.length + 1 ≤ U32.max) :
    ∃ l, bald_args_state.ElfLinkState.set_plugin b.link w false = ok l ∧ Plugged b.link l := by
  unfold bald_args_state.ElfLinkState.set_plugin
  simp only [Bool.false_eq_true,↓reduceIte,core.option.Option.replace,bind_ok]
  cases b.link.args.plugin with
  | none => exact ⟨_,rfl,rfl,Nat.le_succ _,Nat.le_succ _⟩
  | some old =>
    obtain ⟨v,pushed,val⟩ := push_ok b.link.args.plugins (old,b.link.args.plugin_opts) (by omega)
    exact ⟨_,after_ok (x := (b.link.args.plugin_opts,alloc.vec.Vec.new String))
      (by simp [core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault.default]) (after_ok pushed rfl),rfl,by simp [val],by simp⟩

theorem word_plugin {x : Str} {w : String} (t : Text x w) {b : Bald σ} {s : State} (h : Carries s b)
    (room : b.link.args.plugins.val.length + 1 ≤ U32.max) :
    ∃ l, reading (lit "-plugin") (some x) b = ok (packed 2#usize {b with link := l}) ∧ Plugged b.link l := by
  have r1 : lit "-plugin" ≠ lit "-" := by decide +kernel
  have r2 : ([45#u8] : List Std.U8).isPrefixOf (lit "-plugin").val = true := by decide +kernel
  have r3 : lit "-plugin" ≠ lit "-z" := by decide +kernel
  have r4 : lit "-plugin" ≠ lit "-m" := by decide +kernel
  have r5 : level (lit "-plugin") = ok none := level_none (by decide +kernel)
  obtain ⟨l,made,same⟩ := set_plugin w b room
  refine ⟨l,?_,same⟩
  simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.2.1,dash,
    r1,r2,r3,r4,r5,decide_false,decide_true,Bool.false_eq_true,↓reduceIte,bind_ok,lld_none h,core.convert.IntoFrom.into,
    show alloc.string.String.Insts.CoreConvertFromShared0Str.from x = ok w from t,made]
  rfl

theorem word_file {a : Str} {next : Option Str} {b : Bald σ} {i}
    (f : a = str "-" ∨ ([45#u8] : List Std.U8).isPrefixOf a.val = false)
    (p : bald_args_state.InputState.push_file (core.convert.IntoFrom alloc.borrow.CowStr.FromStr) b.input a = ok i) :
    reading a next b = ok (packed 1#usize {b with input := i}) := by
  by_cases d : a = str "-"
  · simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,d,decide_true,↓reduceIte,bind_ok]
    rw [← d]; exact after_ok p rfl
  · simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,d,dash,f.resolve_left d,decide_false,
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

theorem word_level {a : Str} {x : String} {n : Nat} (text : Text a ("-O" ++ x)) (read : numeral x = .ok n) {next : Option Str} {b : Bald σ} :
    ∃ g : Std.U8, g.val = min n 3 ∧ reading a next b = ok (packed 1#usize {b with
      macho := {b.macho with optimize := g}, optimization := {b.optimization with args := {b.optimization.args with merge_sections := g != 0#u8}}}) := by
  obtain ⟨v,bytes,is,tv⟩ := split_text (by decide +kernel) text
  have no {n} (far : after "-O" (lit n) = none) : a ≠ lit n := by rintro rfl; rw [far] at is; cases is
  have r1 : a ≠ lit "-" := no (by decide +kernel)
  have r2 : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by
    rw [bytes,show (lit "-O").val = 45#u8 :: (lit "-O").val.tail by decide +kernel]; rfl
  have r3 : a ≠ lit "-z" := no (by decide +kernel)
  have r4 : a ≠ lit "-m" := no (by decide +kernel)
  obtain ⟨g,r5,small⟩ := level_eq is tv read
  refine ⟨g,small,?_⟩
  simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,dash,r1,r2,r3,r4,r5,
    decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
  rfl

/-- Neither is the start of the other. -/
def apart (n m : String) : Bool := !(lit n).val.isPrefixOf (lit m).val && !(lit m).val.isPrefixOf (lit n).val

theorem not_after {n m : String} {a : Str} {r} (h : apart n m = true) (e : a.val = (lit m).val ++ r) : after n a = none := by
  rw [after,ite_eq_right]
  intro k
  simp only [apart,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.isPrefixOf_iff_prefix] at h k
  exact (List.prefix_or_prefix_of_prefix k ⟨r,e.symm⟩).elim h.1 h.2

theorem word_hint {a : Str} {w : String} (t : Text a ("-plugin-opt=" ++ w)) {next : Option Str} {b : Bald σ}
    {s : State} (h : Carries s b) (room : b.link.args.plugin_opts.val.length + 1 ≤ U32.max) :
    ∃ l, reading a next b = ok (packed 1#usize {b with link := l}) ∧ Plugged b.link l := by
  obtain ⟨v,bytes,is,tv⟩ := split_text (by decide +kernel) t
  have start : (lit "-plugin-opt=").val = 45#u8 :: (lit "-plugin-opt=").val.tail ∧ (lit "-plugin").val.length = 7 ∧
      (lit "-plugin-opt=").val.length = 12 ∧ (lit "-").val.length = 1 ∧
      ["-z","-m","-O"].all (apart · "-plugin-opt=") = true := by decide +kernel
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
  obtain ⟨a1,a2,a3⟩ := far
  have r2 : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [bytes,front]; rfl
  have r5 : level a = ok none := level_none (not_after a3 bytes)
  obtain ⟨z,pushed,val⟩ := push_ok b.link.args.plugin_opts w (by omega)
  refine ⟨{b.link with args := {b.link.args with plugin_opts := z}},?_,rfl,Nat.le_succ _,by simp [val]⟩
  simp only [reading,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.2.1,lits.2.2.2.2.2,dash,
    strip,is,r1,r2,no a1,no a2,r5,r6,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok,lld_none h,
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
  own_words.all (fun n => !(lit (w ++ "=")).val.isPrefixOf (lit n).val) && ["-plugin-opt=","-L","-l","-O"].all (apart · (w ++ "="))

/-- Bald splits an option and its value at the first `=`. -/
theorem long_word {a : Str} {w x : String} (fit : fits w = true) (t : Text a (w ++ "=" ++ x)) :
    ∃ v, early a = true ∧ once a = some (lit w,v) ∧ Text v x ∧ a.val = (lit (w ++ "=")).val ++ v.val := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨small,equals⟩,clean⟩,s⟩,own⟩,far⟩ := fit
  obtain ⟨v,e,_,tv⟩ := split_text small t
  have no {n} (ap : (!(lit (w ++ "=")).val.isPrefixOf (lit n).val) = true) : a ≠ lit n := by
    rintro rfl
    rw [List.isPrefixOf_iff_prefix.mpr ⟨_,e.symm⟩] at ap
    cases ap
  simp only [own_words,List.all_cons,List.all_nil,Bool.and_eq_true,Bool.and_true] at own far
  obtain ⟨a1,a2,a3,a4⟩ := own
  obtain ⟨a5,_,_,a6⟩ := far
  refine ⟨v,?_,?_,tv,e⟩
  · have one : a ≠ lit "-" := by
      rintro rfl
      have := congrArg List.length e
      rw [List.length_append,show (lit "-").val.length = 1 by decide +kernel,equals,s] at this
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega
    have front : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [e,equals,s]; rfl
    simp [early,own_words,one,no a1,no a2,no a3,no a4,not_after a5 e,not_after a6 e,front]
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
  have far : placing (lit w) = none := by
    have all : ∀ r ∈ choices, bases.any (lit r.1 = lit ·) = false := by decide +kernel
    exact not_placing (all _ (lookup_mem option))
  have note : lit w ≠ str "--package-metadata" := by
    have all : ∀ r ∈ choices, r.2 ≠ [] → lit r.1 ≠ lit "--package-metadata" := by decide +kernel
    rw [str_lit (by decide +kernel)]
    refine all _ (lookup_mem option) ?_
    rintro rfl
    cases value
  have plain : ∀ r ∈ choices, r.1 = "--build-id" → ∀ x ∈ r.2, x.1.toByteArray.data.toList.head? ≠ some 48 := by decide +kernel
  by_cases build : w = "--build-id"
  · have none_ := CommandIdentity.no_bytes t (plain _ (lookup_mem option) build _ (lookup_mem value))
    subst build
    simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--package-metadata") (by decide +kernel),decide_true,none_,parse_choice,far,↓reduceIte,found,bind_ok,made,
      show ¬(lit "--build-id" = lit "--package-metadata") by decide +kernel,decide_false,Bool.false_eq_true]
    rfl
  have other : lit w ≠ str "--build-id" := by
    have all : ∀ r ∈ choices, r.1 ≠ "--build-id" → lit r.1 ≠ lit "--build-id" := by decide +kernel
    rw [str_lit (by decide +kernel)]
    exact all _ (lookup_mem option) build
  simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,other,note,decide_false,Bool.false_eq_true,
    parse_choice,far,↓reduceIte,found,bind_ok,made]
  rfl

/-- `choice::set` keeps the text of `--package-metadata`. -/
theorem set_package {v : Str} {x : String} (t : Text v x) {s u : State} {b : Bald σ} (h : Carries s b) (e : packaged s x = .ok u) :
    bald_args_tables.choice.set (lit "--package-metadata") v b.input b.common b.layout b.link =
        ok (true,b.input,b.common,{b.layout with args := {b.layout.args with package_metadata := some x}},b.link) ∧
      Carries u {b with layout := {b.layout with args := {b.layout.args with package_metadata := some x}}} := by
  have old := h.more
  have gnu : (s.job.options.flavor == some .lld) = false := by rw [old.flavor]; rfl
  constructor
  · have copied : alloc.string.String.Insts.CoreConvertFromShared0Str.from v = ok x := t
    simp [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--package-metadata") (by decide +kernel),lld_none h,copied,
      show lit "--package-metadata" ≠ lit "--build-id" by decide +kernel]
  · obtain ⟨package,read,rfl⟩ := packaged_ok e
    rw [gnu] at read
    have is : describing (some x) = package := by
      unfold describing
      simp only [Option.bind_some]
      split at read
      · rename_i empty
        cases read
        exact ite_eq_left empty
      · rename_i full_
        rw [ite_eq_right full_,read]
    exact settled% h (by simp only [State.described,State.finishing,State.link,h.finish,finishing,is]) h.loader (kept% old)

/-- `choice::set` for an address. -/
theorem based_value {w x : String} {n : Nat} (h : w ∈ bases) (read : hexadecimal x = .ok n) {v : Str} (t : Text v x) (b : Bald σ) :
    ∃ base : Std.U64, base.val = n ∧ ∀ {input common layout link},
      Choice.set (placement w base) b.input b.common b.layout b.link = ok (input,common,layout,link) →
      bald_args_tables.choice.set (lit w) v b.input b.common b.layout b.link = ok (true,input,common,layout,link) := by
  obtain ⟨base,made,is⟩ := CommandNumbers.address_ok t read
  refine ⟨base,is,fun set => ?_⟩
  have near : ∃ f, placing (lit w) = some f ∧ f base = placement w base := by
    have other : ∀ a ∈ ["--image-base","-Ttext-segment","-Ttext","-Tdata","-Tbss"], ∀ b ∈ ["--image-base","-Ttext-segment","-Ttext","-Tdata","-Tbss"],
        a ≠ b → lit a ≠ lit b := by decide +kernel
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,ne_eq,String.reduceEq,not_true_eq_false,
      not_false_eq_true,forall_const] at other
    simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [placing,str_lit (w := "--image-base") (by decide +kernel),str_lit (w := "-Ttext-segment") (by decide +kernel),
      str_lit (w := "-Ttext") (by decide +kernel),str_lit (w := "-Tdata") (by decide +kernel),str_lit (w := "-Tbss") (by decide +kernel)]
    obtain rfl | rfl | rfl | rfl | rfl := h <;> simp only [other,placement,String.reduceEq,↓reduceIte,true_or,or_true,or_self] <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨f,near,chosen⟩ := near
  have other : lit w ≠ str "--build-id" := by
    have all : ∀ w ∈ bases, lit w ≠ lit "--build-id" := by decide +kernel
    rw [str_lit (by decide +kernel)]
    exact all w h
  have note : lit w ≠ str "--package-metadata" := by
    have all : ∀ w ∈ bases, lit w ≠ lit "--package-metadata" := by decide +kernel
    rw [str_lit (by decide +kernel)]
    exact all w h
  simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,other,note,decide_false,Bool.false_eq_true,
    parse_choice,near,made,bind_ok,Option.map_some,chosen,set]
  rfl

/-! The loop. -/

theorem word_at (line : Slice Str) (k : Std.Usize) :
    Words.Insts.Bald_args_plainWordsLine.word ⟨line⟩ k = ok (line.val.drop k.val).head? := by
  unfold Words.Insts.Bald_args_plainWordsLine.word
  by_cases h : k.val < line.val.length
  · obtain ⟨x,e⟩ : ∃ x, line.val[k.val]? = some x := ⟨_,List.getElem?_eq_getElem h⟩
    simp [Slice.len,Slice.index_usize,h,List.head?_drop]
  · simp [Slice.len,h,List.head?_drop]

/-- `word` without the tables of the state. -/
abbrev stepping (a : Str) (next : Option Str) (b : Bald σ) :=
  word a next b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization

/-- `word` keeps what `listed` reads. -/
theorem word_listed {a : Str} {next : Option Str} {b b1 : Bald σ} {n : Std.Usize} (one : reading a next b = ok (packed n b1))
    (pos : 0 < n.val) : stepping a next b = ok (packed n b1) := by
  unfold stepping word
  exact after_ok one (ite_eq_left (show n > 0#usize by scalar_tac))

/-- Bald's loop can go through all the words, and ends in the second state. -/
inductive Reads : List Str → Bald σ → Bald σ → Prop
  | nil {b} : Reads [] b b
  | cons {a args b b1 b'} {n : Std.Usize} : stepping a args.head? b = ok (packed n b1) → 0 < n.val → n.val ≤ args.length + 1 →
      Reads ((a::args).drop n.val) b1 b' → Reads (a::args) b b'

theorem reads_loop {args : List Str} {b b' : Bald σ} (reads : Reads args b b') :
    ∀ (line : Slice Str) (k : Std.Usize), line.val.drop k.val = args → k.val ≤ line.val.length →
    ∃ n : Std.Usize, n.val = line.val.length ∧
      read_line_loop Words.Insts.Bald_args_plainWordsLine k ⟨line⟩ b.input b.stack b.common b.layout b.link b.dynamic
        b.macho b.optimization =
          ok (b'.input,b'.stack,b'.common,b'.layout,b'.link,b'.dynamic,b'.macho,b'.optimization,n) := by
  induction reads with
  | nil =>
    intro line k at_ le
    refine ⟨k,by have := List.drop_eq_nil_iff.mp at_; omega,?_⟩
    rw [read_line_loop,loop.eq_def]
    simp only [read_line_loop.body,word_at,at_,List.head?_nil,bind_ok]
  | @cons a args b b1 b' n one pos room _ rest =>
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

theorem reads_none {b : Bald σ} : Reads [] b b := .nil

theorem reads_more {a : Str} {args : List Str} {b b1 b' : Bald σ} {n : Std.Usize}
    (one : reading a args.head? b = ok (packed n b1)) (pos : 0 < n.val) (room : n.val ≤ args.length + 1)
    (rest : Reads ((a::args).drop n.val) b1 b') : Reads (a::args) b b' := .cons (word_listed one pos) pos room rest

/-! An option with its value in the same word. -/

theorem lookup_none {α : Type} {rows : List (String × α)} {w : String} (h : w ∉ rows.map (·.1)) : rows.lookup w = none := by
  rw [List.lookup_eq_none_iff]
  intro r m
  simpa using fun e : w = r.1 => h (e ▸ List.mem_map_of_mem m)

theorem text_lit_eq {a : Str} {w n : String} (t : Text a w) (small : n.toByteArray.size ≤ 64) (e : a = lit n) : w = n := by
  subst e
  have := t.symm.trans (text_lit small)
  simpa using this

theorem short_table : ∀ n ∈ tableWords, n.toByteArray.size ≤ 64 := by decide +kernel

/-- `listed` does not know a word that no table has. -/
theorem listed_none {a : Str} {w : String} (t : Text a w) (first : early a = true) (h : w ∉ tableWords)
    {next : Option Str} {b : Bald σ} {s : State} (c : Carries s b) : reading a next b = ok (packed 0#usize b) := by
  have no {l : List String} (sub : ∀ n ∈ l, n ∈ tableWords) : l.any (a = lit ·) = false := by
    simp only [List.any_eq_false,decide_eq_true_eq]
    intro n m e
    exact h (text_lit_eq t (short_table _ (sub n m)) e ▸ sub n m)
  have none_ {α : Type} {rows : List (String × α)} (sub : ∀ n ∈ rows.map (·.1), n ∈ tableWords) : pick rows a = none := by
    have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
    rw [pick_text (fun r m => (short_table _ (sub _ (List.mem_map_of_mem m))).trans max) t]
    exact lookup_none fun m => h (sub _ m)
  have rows : ∀ m ∈ separate, m ∈ choices.map (·.1) := by decide +kernel
  have q : quiet a = true := by
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true']
    exact ⟨no fun n m => by have := rows n m; simp only [tableWords,List.mem_append]; tauto,
      no fun n m => by simp only [tableWords,List.mem_append]; tauto⟩
  have q' : calm a = true := by
    simp only [calm,Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨?_,no fun n m => by simp only [tableWords,List.mem_append]; tauto⟩
    rw [← pick_lit short_requests,none_ fun n m => by simp only [tableWords,List.mem_append]; tauto]
    rfl
  have o : pick operands a = none := none_ fun n m => by simp only [tableWords,List.mem_append]; tauto
  have quiet_ := step_none c ⟨none_ fun n m => by simp only [tableWords,List.mem_append]; tauto,
      none_ fun n m => by simp only [tableWords,List.mem_append]; tauto,none_ fun n m => by simp only [tableWords,List.mem_append]; tauto,
      free_none o,none_ fun n m => by simp only [tableWords,List.mem_append]; tauto,
      none_ fun n m => by simp only [tableWords,List.mem_append]; tauto⟩
    (none_ fun n m => by simp only [tableWords,List.mem_append]; tauto) o
    Value.Insts.CoreIterTraitsIteratorIteratorSharedArgStr ⟨next⟩
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := early_facts first
  simp [reading,packed,listed,core.str.traits.PartialEqStr.eq,toStr_str,lits.1,lits.2.1,lits.2.2.1,lits.2.2.2.1,lits.2.2.2.2.1,
    lits.2.2.2.2.2,dash,strip,r1,r2,r3,r4,r5,r6,r7,r8,
    choose_none q,ask_none q',plain,show (⟨false,false⟩ : bald_args_plain.Grammar) = gnu from rfl,quiet_]

/-- A long name can start with this word, or another program knows it. -/
def completes (a : Str) : Bool := foreign.any (a = lit ·) || completions.any fun n => a.val.isPrefixOf (lit n).val

theorem starts_back (n : String) (a : Str) :
    core.str.Str.starts_with core.str.pattern.PatternStr (lit n) a = ok (a.val.isPrefixOf (lit n).val) := by
  simp only [core.str.Str.starts_with,core.str.pattern.width,List.find?_cons,List.find?_nil]
  cases a.val.isPrefixOf (lit n).val <;> rfl

theorem ite_or (p : Bool) (q : Bool) : (if p then ok true else ok q : Result Bool) = ok (p || q) := by cases p <;> rfl

theorem longer_eq (a : Str) : bald_args_plain.letters.longer a = ok (completes a) := by
  have w1 : ∀ n ∈ foreign, str n = lit n := fun n m => str_lit ((by decide +kernel : ∀ n ∈ foreign, n.toByteArray.size ≤ 64) n m)
  have w2 : ∀ n ∈ completions, str n = lit n := fun n m => str_lit ((by decide +kernel : ∀ n ∈ completions, n.toByteArray.size ≤ 64) n m)
  simp only [foreign,completions,List.forall_mem_cons] at w1 w2
  simp only [bald_args_plain.letters.longer,completes,foreign,completions,core.str.traits.PartialEqStr.eq,toStr_str,w1,w2,starts_back,bind_ok,
    List.any_cons,List.any_nil,Bool.or_false,ite_or]

/-- The word without a value after `=`. -/
def front (a : Str) : Str := match once a with
  | some p => p.1
  | none => a

theorem name_eq (a : Str) : bald_args_plain.letters.name a = ok (front a) := by
  unfold bald_args_plain.letters.name front
  rw [(once_eq a).1]
  rcases once a with _ | ⟨_,_⟩ <;> simp

/-- `=` is a byte of its own, and of no other character. -/
theorem equal_byte {c : Char} (h : c ≠ '=') : (61 : UInt8) ∉ String.utf8EncodeChar c := by
  intro m
  by_cases small : c.toNat ≤ 127
  · have e : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
      have : c.val.toNat ≤ 127 := small
      simp only [String.utf8EncodeChar,this,ite_true]
      rfl
    rw [e,List.mem_singleton] at m
    have := congrArg UInt8.toNat m
    simp at this
    exact h (Char.toNat_inj.mp (by change c.toNat = 61; omega))
  · have big : ¬ c.val.toNat ≤ 0x7f := small
    simp only [String.utf8EncodeChar,big,ite_false] at m
    split at m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m | m <;> have := congrArg UInt8.toNat m <;> simp only [UInt8.toNat_ofNat'] at this <;> simp at this <;> omega
    split at m <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    · rcases m with m | m | m <;> have := congrArg UInt8.toNat m <;> simp only [UInt8.toNat_ofNat'] at this <;> simp at this <;> omega
    · rcases m with m | m | m | m <;> have := congrArg UInt8.toNat m <;> simp only [UInt8.toNat_ofNat'] at this <;> simp at this <;> omega

theorem no_equal {w : String} (h : '=' ∉ w.toList) : (61 : UInt8) ∉ w.toByteArray.data.toList := by
  rw [← String.ofList_toList (s := w),CommandArchives.encoded_text,List.mem_flatMap]
  rintro ⟨c,m,b⟩
  exact equal_byte (fun e => h (e ▸ m)) b

/-- Bald and the reference cut a word at the same place. -/
theorem front_name {a : Str} {w : String} (t : Text a w) : Text (front a) (cut w).1 := by
  have spec := (once_eq a).2
  have back (x : Std.U8) : x.val.toUInt8 = 61 ↔ x = 61#u8 := ⟨fun e => byte (e.trans (by decide)),fun e => by rw [e]; decide⟩
  cases e : cut w with
  | mk n o =>
    have clean : '=' ∉ n.toList := by
      have : n.toList = w.toList.takeWhile (· != '=') := by
        unfold cut at e
        split at e <;> cases e <;> simp
      rw [this]
      intro m
      simpa using List.all_eq_true.mp List.all_takeWhile _ m
    cases o with
    | none =>
      obtain rfl : n = w := by
        unfold cut at e
        split at e
        · rename_i no
          cases e
          have whole := List.takeWhile_append_dropWhile (p := (· != '=')) (l := w.toList)
          rw [no,List.append_nil] at whole
          rw [whole,String.ofList_toList]
        · cases e
      have none_ : (61#u8 : Std.U8) ∉ a.val := fun m => no_equal clean (by
        have := List.mem_map_of_mem (f := fun b : Std.U8 => b.val.toUInt8) m
        rw [← t.bytes] at this
        exact this)
      rw [CliText.partition,ite_eq_right none_] at spec
      rw [front,Option.map_eq_none_iff.mp spec]
      exact t
    | some x =>
      have whole := t.bytes
      rw [of_cut e,String.toByteArray_append,String.toByteArray_append,ByteArray.data_append,ByteArray.data_append,
        Array.toList_append,Array.toList_append,show "=".toByteArray.data.toList = [61] by decide +kernel,List.append_assoc] at whole
      obtain ⟨l,r,is,el,er⟩ := List.map_eq_append_iff.mp whole.symm
      obtain ⟨d,r',rfl,ed,_⟩ := List.map_eq_cons_iff.mp er
      obtain rfl := (back d).mp ed
      have before : ∀ c ∈ l, (c != 61#u8) = true := fun c m => by
        simp only [bne_iff_ne,ne_eq]
        rintro rfl
        have := List.mem_map_of_mem (f := fun b : Std.U8 => b.val.toUInt8) m
        rw [el] at this
        exact no_equal clean this
      rw [is,CliText.partition,ite_eq_left (by simp),List.takeWhile_append_of_pos before] at spec
      cases found : once a with
      | none => rw [found] at spec; cases spec
      | some p =>
        rw [found] at spec
        have first := (Prod.mk.inj (Option.some.inj spec)).1
        have first : p.1.val = l := by simpa using first
        rw [front,found]
        exact text_of_bytes (by rw [first]; exact el)

/-- `completed` without the monad. -/
def completed (a : Str) : Option String :=
  if (lit "-e").val.isPrefixOf a.val then some "-e"
  else if (lit "-u").val.isPrefixOf a.val then some "-u"
  else if (lit "-o").val.isPrefixOf a.val then some "-o"
  else if (lit "-h").val.isPrefixOf a.val then some "-h"
  else if (lit "-f").val.isPrefixOf a.val then some "-f"
  else if (lit "-A").val.isPrefixOf a.val then some "-A"
  else if (lit "-b").val.isPrefixOf a.val then some "-b"
  else if (lit "-G").val.isPrefixOf a.val then some "-G"
  else none

theorem completed_eq (a : Str) : bald_args_plain.letters.completed a = ok ((completed a).map lit) := by
  have words : ∀ w ∈ opening, str w = lit w := fun n m => str_lit ((by decide +kernel : ∀ n ∈ opening, n.toByteArray.size ≤ 64) n m)
  simp only [opening,List.forall_mem_cons] at words
  obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,_⟩ := words
  simp only [bald_args_plain.letters.completed,completed,toStr_str,w1,w2,w3,w4,w5,w6,w7,w8,starts_text,bind_ok,
    apply_ite (Option.map lit),apply_ite ok,Option.map_some,Option.map_none]

/-- `short` without the monad. -/
def letter (a : Str) : Option String :=
  if a.val.length < 3 then none
  else if (lit "-L").val.isPrefixOf a.val then some "-L"
  else if (lit "-l").val.isPrefixOf a.val then
    if ["-library","-library-path","-large-address-aware"].any (front a = lit ·) then none else some "-l"
  else if (lit "-m").val.isPrefixOf a.val then some "-m"
  else if (lit "-z").val.isPrefixOf a.val then some "-z"
  else if (lit "-y").val.isPrefixOf a.val then some "-y"
  else if (lit "-P").val.isPrefixOf a.val then some "-P"
  else if (lit "-F").val.isPrefixOf a.val then some "-F"
  else if (lit "-R").val.isPrefixOf a.val then some "-R"
  else if (lit "-I").val.isPrefixOf a.val then some "-I"
  else match completed a with
    | some w => if completes (front a) then none else some w
    | none => none

theorem length_eq (a : Str) : core.str.Str.len a = ok (Slice.len a) ∧ ((Slice.len a < 3#usize) ↔ a.val.length < 3) := by
  refine ⟨rfl,?_⟩
  rw [UScalar.lt_equiv]
  simp [Slice.len]

theorem short_eq (a : Str) : bald_args_plain.letters.short a = ok ((letter a).map lit) := by
  have words : ∀ w ∈ ["-L","-l","-library","-library-path","-large-address-aware","-m","-z","-y","-P","-F","-R","-I"], str w = lit w :=
    fun n m => str_lit ((by decide +kernel : ∀ n ∈ ["-L","-l","-library","-library-path","-large-address-aware","-m","-z","-y","-P","-F","-R","-I"],
      n.toByteArray.size ≤ 64) n m)
  simp only [List.forall_mem_cons] at words
  obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,_⟩ := words
  simp only [bald_args_plain.letters.short,letter,(length_eq a).1,(length_eq a).2,toStr_str,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,starts_text,
    core.str.traits.PartialEqStr.eq,name_eq,completed_eq,longer_eq,bind_ok,
    List.any_cons,List.any_nil,Bool.or_false,ite_or,apply_ite (Option.map lit),apply_ite ok,Option.map_some,Option.map_none]
  cases completed a <;> cases completes (front a) <;>
    simp [core.option.Try.branch,core.option.FromResidual.from_residual]

/-- `halves` without the monad. -/
def split (a : Str) : Option (Str × Str) := match letter a with
  | some w => (after w a).map ((((pick doubles (lit w)).map str).getD (lit w)),·)
  | none => match once a with
    | some p => if p.1.val.length < 3 then none else some (((pick doubles p.1).map str).getD p.1,p.2)
    | none => none

theorem halves_eq (a : Str) : halves a = ok (split a) := by
  unfold halves split
  rw [short_eq]
  cases letter a with
  | some w =>
    simp only [Option.map_some,bind_ok,strip]
    cases after w a <;> cases d : pick doubles (lit w) <;>
      simp [core.option.Try.branch,core.option.FromResidual.from_residual,parse_double,d]
  | none =>
    simp only [Option.map_none,bind_ok,(once_eq a).1]
    cases once a with
    | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    | some p =>
      obtain ⟨n,v⟩ := p
      have size : core.str.Str.len n = ok (Slice.len n) := rfl
      by_cases less : n.val.length < 3
      · simp [core.option.Try.branch,size,less]
      · cases d : pick doubles n <;> simp [core.option.Try.branch,size,less,parse_double,d]

abbrev gluing (o v : Str) (b : Bald σ) := glued o v b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization

/-- What `glued` returns for a known option. -/
def stuck (b : Bald σ) := (true,b.input,b.common,b.stack,b.layout,b.link,b.dynamic,b.macho,b.optimization)

theorem glued_target {x : Str} {b : Bald σ} {common optimization}
    (made : bald_args_tables.machine.set x b.common b.optimization = ok (true,common,optimization)) :
    gluing (lit "-m") x b = ok (stuck {b with common, optimization}) := by
  simp only [gluing,glued,core.str.traits.PartialEqStr.eq,toStr_str,lits.2.2.1,decide_true,↓reduceIte,bind_ok,made]
  rfl

theorem glued_key {x : Str} {b : Bald σ} {link} (made : bald_args_z_words.set x b.link = ok (true,link)) :
    gluing (lit "-z") x b = ok (stuck {b with link}) := by
  have ne : lit "-z" ≠ lit "-m" := by decide +kernel
  simp only [gluing,glued,core.str.traits.PartialEqStr.eq,toStr_str,lits.2.1,lits.2.2.1,ne,decide_true,decide_false,Bool.false_eq_true,
    ↓reduceIte,bind_ok,made]
  rfl

theorem glued_choice {o v : Str} {b : Bald σ} (ne : o ≠ lit "-m" ∧ o ≠ lit "-z") {input common layout link}
    (made : bald_args_tables.choice.set o v b.input b.common b.layout b.link = ok (true,input,common,layout,link)) :
    gluing o v b = ok (stuck {b with input, common, layout, link}) := by
  simp only [gluing,glued,core.str.traits.PartialEqStr.eq,toStr_str,lits.2.1,lits.2.2.1,ne.1,ne.2,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok,made]
  rfl

theorem glued_asked {o v : Str} {b : Bald σ} {s : State} (h : Carries s b) (ne : o ≠ lit "-m" ∧ o ≠ lit "-z")
    (far : (!choices.any (o = lit ·.1) && !bases.any (o = lit ·)) = true) {dynamic}
    (made : bald_args_tables.request.valued o v b.input b.dynamic = ok (true,dynamic)) :
    gluing o v b = ok (stuck {b with dynamic}) := by
  simp [gluing,glued,stuck,core.str.traits.PartialEqStr.eq,toStr_str,lits.2.1,lits.2.2.1,ne.1,ne.2,
    unknown far,lld_none h,made]

theorem glued_plain {o v : Str} {b b' : Bald σ} {s : State} (h : Carries s b) (ne : o ≠ lit "-m" ∧ o ≠ lit "-z")
    (far : (!choices.any (o = lit ·.1) && !bases.any (o = lit ·)) = true) (calm_ : (!askers.any (o = lit ·)) = true)
    (known_ : (CommandTables.attached.any fun n => o = lit n) = true)
    (took : Took o [v] b [] b') : gluing o v b = ok (stuck b') := by
  simp [gluing,glued,stuck,core.str.traits.PartialEqStr.eq,toStr_str,lits.2.1,lits.2.2.1,ne.1,ne.2,
    unknown far,lld_none h,no_asker calm_,attached_lit,known_,plain_took (o := some v) (o' := none) took]

theorem glued_plugin {v : Str} {w : String} (t : Text v w) {b : Bald σ} {s : State} (h : Carries s b)
    (room : b.link.args.plugins.val.length + 1 ≤ U32.max) :
    ∃ l, gluing (lit "-plugin") v b = ok (stuck {b with link := l}) ∧ Plugged b.link l := by
  obtain ⟨n1,n2,far,calm_,no⟩ : lit "-plugin" ≠ lit "-m" ∧ lit "-plugin" ≠ lit "-z" ∧
      (!choices.any (lit "-plugin" = lit ·.1) && !bases.any (lit "-plugin" = lit ·)) = true ∧ (!askers.any (lit "-plugin" = lit ·)) = true ∧
      (CommandTables.attached.any fun n => lit "-plugin" = lit n) = false := by decide +kernel
  obtain ⟨l,made,same⟩ := set_plugin w b room
  refine ⟨l,?_,same⟩
  simp [gluing,glued,stuck,core.str.traits.PartialEqStr.eq,toStr_str,lits.2.1,lits.2.2.1,lits.2.2.2.2.1,n1,n2,
    unknown far,lld_none h,no_asker calm_,attached_lit,no,core.convert.IntoFrom.into,
    show alloc.string.String.Insts.CoreConvertFromShared0Str.from v = ok w from t,made]

/-- For a word with its value, `word` does what `glued` does. -/
def finished (r : Bool × bald_args_state.InputState × bald_args_state.CommonState × alloc.vec.Vec bald_args_state.SavedInputState ×
    bald_args_state.ElfLayoutState × bald_args_state.ElfLinkState × bald_args_state.ElfDynamicState × bald_args_macho.MachoArgs ×
    bald_args_state.OptimizationState) := (if r.1 then 1#usize else 0#usize,r.2)

theorem word_split {a : Str} {next : Option Str} {b : Bald σ} (free : reading a next b = ok (packed 0#usize b))
    (single : pick doubles a = none) {o v} (h : split a = some (o,v)) : stepping a next b = gluing o v b >>= fun r => ok (finished r) := by
  unfold stepping word
  refine after_ok free ?_
  change (if (0#usize : Std.Usize) > 0#usize then ok (packed 0#usize b) else _) = _
  split
  · rename_i more
    exact (none_taken.mp more).elim
  · refine after_ok (x := none) (by rw [parse_double,single,Option.map_none]) ?_
    refine after_ok (x := some (o,v)) (by rw [halves_eq,h]) ?_
    change (gluing o v b >>= fun r => _) = _
    congr 1
    funext ⟨t,i,c,k,l,m,d,n,z⟩
    cases t <;> rfl

theorem word_glued {a : Str} {next : Option Str} {b b' : Bald σ} (free : reading a next b = ok (packed 0#usize b))
    (single : pick doubles a = none) {o v} (h : split a = some (o,v)) (g : gluing o v b = ok (stuck b')) :
    stepping a next b = ok (packed 1#usize b') := (word_split free single h).trans (after_ok g rfl)

theorem plain_names : (∀ n ∈ tableWords, n.toList.contains '=' = false) ∧ ∀ r ∈ doubles, r.1.toList.contains '=' = false := by
  have plain {w : String} (h : (!w.toByteArray.data.toList.contains 61) = true) : w.toList.contains '=' = false := by
    simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at *
    intro e
    apply h
    rw [← String.ofList_toList (s := w),CommandArchives.encoded_text,List.mem_flatMap]
    exact ⟨'=',e,by decide +kernel⟩
  have a : tableWords.all (fun n => !n.toByteArray.data.toList.contains 61) = true := by decide +kernel
  have b : doubles.all (fun r => !r.1.toByteArray.data.toList.contains 61) = true := by decide +kernel
  exact ⟨fun _ m => plain (List.all_eq_true.mp a _ m),fun _ m => plain (List.all_eq_true.mp b _ m)⟩

theorem equal_free (w x : String) : (w ++ "=" ++ x) ∉ tableWords ∧ (w ++ "=" ++ x) ∉ doubles.map (·.1) := by
  have has : (w ++ "=" ++ x).toList.contains '=' = true := by simp
  refine ⟨fun m => ?_,fun m => ?_⟩
  · rw [plain_names.1 _ m] at has; cases has
  · obtain ⟨r,row,e⟩ := List.mem_map.mp m
    rw [← e,plain_names.2 _ row] at has; cases has

/-- Bald's table has these rows. -/
theorem in_table {d w : String} (row : dashes.lookup d = some w) : doubles.lookup d = some w := by
  exact List.IsPrefix.lookup_eq_some (List.prefix_append ..) row

theorem short_doubles : ∀ r ∈ doubles, r.1.toByteArray.size ≤ U32.max := by
  have : ∀ r ∈ doubles, r.1.toByteArray.size ≤ 64 := by decide +kernel
  exact fun r m => (this r m).trans (by rw [U32.max_eq]; omega)

theorem no_double {a : Str} {w : String} (t : Text a w) (h : w ∉ doubles.map (·.1)) : pick doubles a = none :=
  (pick_text short_doubles t).trans (lookup_none h)

/-- What the proofs need to know about a long name that has its value after `=`. -/
def pairing (w : String) : Bool := fits w && ["-m","-z","-y","-P","-F","-R","-I"].all (apart · (w ++ "=")) &&
  (opening.all (apart · (w ++ "=")) || completes (lit w)) && 3 ≤ (lit w).val.length

/-- The name that Bald's tables have for this one. -/
def tabled (w : String) : String := (doubles.lookup w).getD w

theorem glue_long {a : Str} {w x : String} (fit : pairing w = true) (small : w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64)
    (t : Text a (w ++ "=" ++ x)) {b : Bald σ} {s : State} (c : Carries s b) :
    (∀ next, reading a next b = ok (packed 0#usize b)) ∧ pick doubles a = none ∧ ∃ v, split a = some (lit (tabled w),v) ∧ Text v x := by
  simp only [pairing,Bool.and_eq_true,decide_eq_true_eq] at fit
  obtain ⟨⟨⟨fit,m⟩,opens⟩,long⟩ := fit
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at m
  obtain ⟨m,kz,ky,kP,kF,kR,kI⟩ := m
  obtain ⟨v,first,cutting,tv,e⟩ := long_word fit t
  obtain ⟨f1,f2⟩ := equal_free w x
  refine ⟨fun _ => listed_none t first f1 c,no_double t f2,v,?_,tv⟩
  obtain ⟨_,kL,kl,_⟩ : apart "-plugin-opt=" (w ++ "=") = true ∧ apart "-L" (w ++ "=") = true ∧ apart "-l" (w ++ "=") = true ∧ apart "-O" (w ++ "=") = true := by
    simpa [fits] using (Bool.and_eq_true_iff.mp fit).2
  have front {n : String} (ap : apart n (w ++ "=") = true) : (lit n).val.isPrefixOf a.val = false := by
    have := not_after ap e
    rw [after] at this
    split at this
    · cases this
    · rename_i no
      exact Bool.eq_false_iff.mpr no
  have none_ : letter a = none := by
    have named : CommandTaken.front a = lit w := by rw [CommandTaken.front,cutting]
    unfold letter
    simp only [front m,front kz,front ky,front kP,front kF,front kR,front kI,front kL,front kl,named,Bool.false_eq_true,↓reduceIte]
    rcases Bool.or_eq_true_iff.mp opens with opens | opens
    · simp only [opening,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at opens
      obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩ := opens
      simp only [completed,front o1,front o2,front o3,front o4,front o5,front o6,front o7,front o8,Bool.false_eq_true,↓reduceIte,ite_self]
    · simp only [opens,↓reduceIte]
      cases completed a <;> simp
  unfold split
  rw [none_,cutting]
  simp only [Nat.not_lt.mpr long,↓reduceIte,pick_text short_doubles (text_lit small.1),tabled]
  cases look : doubles.lookup w with
  | none => rfl
  | some d =>
    simp only [tabled,look,Option.getD_some] at small
    simp only [Option.map_some,Option.getD_some,str_lit small.2]

theorem prefix_bytes {l m : List Std.U8} : l <+: m ↔ (l.map fun b => b.val.toUInt8) <+: m.map fun b => b.val.toUInt8 := by
  refine ⟨fun h => h.map _,fun ⟨r,e⟩ => ?_⟩
  obtain ⟨x,y,rfl,ex,_⟩ := List.map_eq_append_iff.mp e.symm
  exact ⟨y,by rw [List.map_injective_iff.mpr (fun _ _ => byte) ex]⟩

theorem front_text {a b : Str} {n w : String} (t : Text a n) (t' : Text b w) : a.val.isPrefixOf b.val = starts n w := by
  rw [starts,Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,List.isPrefixOf_iff_prefix,prefix_bytes,t.bytes,t'.bytes]

theorem letter_words : (∀ n ∈ tableWords, glueing.any (starts · n) = true → n ∈ letterWords) ∧
    ∀ n ∈ doubles.map (·.1), glueing.any (starts · n) = true → n ∈ letterWords := by
  refine ⟨?_,?_⟩ <;> decide +kernel

/-- The name that `halves` gives a letter. -/
theorem named_double {w : String} (small : w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) :
    ((pick doubles (lit w)).map str).getD (lit w) = lit (tabled w) := by
  rw [pick_text short_doubles (text_lit small.1)]
  cases look : doubles.lookup w with
  | none => simp only [tabled,look]; rfl
  | some d =>
    simp only [tabled,look,Option.getD_some] at small ⊢
    simp only [Option.map_some,Option.getD_some,str_lit small.2]

theorem glue_short {a : Str} {w x : String} (m : w ∈ glueing) (some_ : x ≠ "") (c' : clash w x = false)
    (t : Text a (w ++ x)) {b : Bald σ} {s : State} (c : Carries s b) :
    (∀ next, reading a next b = ok (packed 0#usize b)) ∧ pick doubles a = none ∧ ∃ v, split a = some (lit (tabled w),v) ∧ Text v x := by
  have names_ : ∀ w ∈ glueing, w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64 := by decide +kernel
  have small : ∀ w ∈ glueing, w.toByteArray.size ≤ 64 ∧ (lit w).val = 45#u8 :: (lit w).val.tail ∧ (lit w).val.length = 2 ∧
      apart "-plugin-opt=" w = true ∧ apart "-O" w = true := by decide +kernel
  obtain ⟨small,s_,two,far,far'⟩ := small w m
  obtain ⟨v,e,is,tv⟩ := split_text small t
  have full : 0 < v.val.length := by
    rw [List.length_pos_iff]
    intro no
    have b := tv.bytes
    rw [no] at b
    exact some_ (String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (by simpa using b))))
  have size : ¬ a.val.length < 3 := by rw [e,List.length_append]; omega
  simp only [clash,Bool.or_eq_false_iff,List.contains_eq_mem,decide_eq_false_iff_not] at c'
  obtain ⟨⟨f0,l1⟩,l2⟩ := c'
  have begins : glueing.any (starts · (w ++ x)) = true := by
    refine List.any_eq_true.mpr ⟨w,m,?_⟩
    rw [← front_text (text_lit small) t]
    exact List.isPrefixOf_iff_prefix.mpr ⟨_,e.symm⟩
  have f1 : w ++ x ∉ tableWords := fun row => f0 (letter_words.1 _ row begins)
  have f2 : w ++ x ∉ doubles.map (·.1) := fun row => f0 (letter_words.2 _ row begins)
  have no {n} (row : n ∈ tableWords) : a ≠ lit n := fun e => f1 (text_lit_eq t (short_table _ row) e ▸ row)
  have first : early a = true := by
    have front : ([45#u8] : List Std.U8).isPrefixOf a.val = true := by rw [e,s_]; rfl
    have all : ∀ n ∈ own_words, a ≠ lit n := fun n m => no ((by decide +kernel : ∀ n ∈ own_words, n ∈ tableWords) n m)
    simpa [early,no (n := "-") (by decide +kernel),front,not_after far e,not_after far' e] using all
  refine ⟨fun _ => listed_none t first f1 c,no_double t f2,v,?_,tv⟩
  suffices known_ : letter a = some w by rw [split,known_]; simp only [is,Option.map_some,named_double (names_ w m)]
  have own : (lit w).val.isPrefixOf a.val = true := List.isPrefixOf_iff_prefix.mpr ⟨_,e.symm⟩
  have miss (n : String) (ap : apart n w = true) : (lit n).val.isPrefixOf a.val = false := by
    have := not_after ap e
    rw [after] at this
    split at this
    · cases this
    · rename_i no
      exact Bool.eq_false_iff.mpr no
  have named := front_name t
  have open_ : w ∈ opening → completes (front a) = false := by
    intro which
    simp only [Bool.and_eq_false_iff,Bool.or_eq_false_iff,decide_eq_false_iff_not] at l2
    obtain ⟨m1,m2⟩ := l2.resolve_left (not_not_intro which)
    have short1 : ∀ n ∈ foreign, n.toByteArray.size ≤ 64 := by decide +kernel
    have short2 : ∀ n ∈ completions, n.toByteArray.size ≤ 64 := by decide +kernel
    simp only [completes,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq] at m2 ⊢
    refine ⟨fun n row e => ?_,fun n row => by rw [front_text named (text_lit (short2 n row))]; exact m2 n row⟩
    rw [text_lit_eq named (short1 n row) e] at m1
    exact m1 row
  simp only [glueing,letters,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  unfold letter
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [size,own,↓reduceIte]
  · have none_ : (["-library","-library-path","-large-address-aware"].any (front a = lit ·)) = false := by
      have short_ : ∀ n ∈ ["-library","-library-path","-large-address-aware"], n.toByteArray.size ≤ 64 := by decide +kernel
      simp only [List.any_eq_false,decide_eq_true_eq]
      intro n row e
      have : (["-library","-library-path","-large-address-aware"].contains (cut ("-l" ++ x)).1) = false := by simpa using l1
      rw [text_lit_eq named (short_ n row) e] at this
      simp only [List.contains_eq_mem,decide_eq_false_iff_not] at this
      exact this row
    simp only [size,miss "-L" (by decide +kernel),own,none_,Bool.false_eq_true,↓reduceIte]
  all_goals first
    | have k := open_ (by decide +kernel)
      simp only [size,own,k,completed,miss "-L" (by decide +kernel),miss "-l" (by decide +kernel),miss "-m" (by decide +kernel),
        miss "-z" (by decide +kernel),miss "-y" (by decide +kernel),miss "-P" (by decide +kernel),miss "-F" (by decide +kernel),
        miss "-R" (by decide +kernel),miss "-I" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-e" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-u" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-o" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-h" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-f" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-A" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-b" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
    | simp only [size,miss "-L" (by decide +kernel),miss "-l" (by decide +kernel),miss "-m" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [own,↓reduceIte]
      try simp only [miss "-z" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-y" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-P" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-F" (by decide +kernel),Bool.false_eq_true,↓reduceIte]
      try simp only [miss "-R" (by decide +kernel),Bool.false_eq_true,↓reduceIte]

/-- The word `-melf_x86_64`. -/
theorem glue_target {a : Str} {w : String} {target} (row : targets.lookup w = some target) (t : Text a ("-m" ++ w))
    {b : Bald σ} {s : State} (c : Carries s b) :
    (∀ next, reading a next b = ok (packed 0#usize b)) ∧ pick doubles a = none ∧ ∃ v, split a = some (lit "-m",v) ∧ Text v w := by
  have all : ∀ w ∈ targets.map (·.1), ("-m" ++ w).toByteArray.size ≤ 64 ∧ w.toByteArray.size ≤ 64 ∧ early (lit ("-m" ++ w)) = true ∧
      ("-m" ++ w) ∉ tableWords ∧ ("-m" ++ w) ∉ doubles.map (·.1) ∧ letter (lit ("-m" ++ w)) = some "-m" ∧ after "-m" (lit ("-m" ++ w)) = some (lit w) := by decide +kernel
  obtain ⟨small,small',first,f1,f2,letter_,after_⟩ := all w (List.mem_map_of_mem (lookup_mem row))
  obtain rfl := known small t
  refine ⟨fun _ => listed_none t first f1 c,no_double t f2,lit w,?_,text_lit small'⟩
  have own : tabled "-m" = "-m" := by decide +kernel
  rw [split,letter_]
  simp only [after_,Option.map_some,named_double (w := "-m") (by decide +kernel),own]

-- Only compare names in the same bucket. A second dash separates most
-- alternative spellings from the long names they stand for.
private def secondDash (w : String) : Bool := w.toByteArray.data.toList[1]? == some 45

private theorem separated {xs ys : List String}
    (one : (xs.filter (!secondDash ·)).all (fun x => !(ys.filter (!secondDash ·)).contains x) = true)
    (two : (xs.filter secondDash).all (fun x => !(ys.filter secondDash).contains x) = true) :
    ∀ x ∈ xs, x ∉ ys := by
  have no {l r : List String} (h : l.all (fun x => !r.contains x) = true) {x} (m : x ∈ l) (n : x ∈ r) : False := by
    have := List.all_eq_true.mp h x m
    simp [n] at this
  intro x m n
  cases e : secondDash x
  · exact no one (List.mem_filter.mpr ⟨m,by simp [e]⟩) (List.mem_filter.mpr ⟨n,by simp [e]⟩)
  · exact no two (List.mem_filter.mpr ⟨m,e⟩) (List.mem_filter.mpr ⟨n,e⟩)

set_option maxHeartbeats 1000000 in
theorem double_facts : (∀ r ∈ doubles, early (lit r.1) = true) ∧ (∀ r ∈ doubles, r.1.toByteArray.size ≤ 64 ∧ r.2.toByteArray.size ≤ 64) ∧
    (∀ r ∈ doubles, doubles.lookup r.2 = none) ∧ (∀ r ∈ doubles, r.1 ∉ tableWords) ∧ (∀ r ∈ doubles, split (lit r.2) = none) ∧ ∀ r ∈ doubles, lit r.2 ≠ lit "--" := by
  have disjoint : ∀ w ∈ doubles.map (·.1), w ∉ tableWords := separated (by decide +kernel) (by decide +kernel)
  have once_ : ∀ w ∈ doubles.map (·.2), w ∉ doubles.map (·.1) := separated (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,fun _ m => lookup_none (once_ _ (List.mem_map_of_mem m)),
    fun _ m => disjoint _ (List.mem_map_of_mem m),?_,?_⟩ <;> decide +kernel

theorem word_double {d w : String} (row : doubles.lookup d = some w) {next : Option Str} {b : Bald σ} {s : State} (c : Carries s b)
    {b1 : Bald σ} {n : Std.Usize} (one : stepping (lit w) next b = ok (packed n b1)) :
    stepping (lit d) next b = ok (packed n b1) := by
  have m := lookup_mem row
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := double_facts
  have first := g1 _ m
  obtain ⟨small,small'⟩ := g2 _ m
  have once_ := g3 _ m
  have free := g4 _ m
  have whole_ := g5 _ m
  have other : lit w ≠ lit "--" := g6 _ m
  have p := (pick_text short_doubles (text_lit small)).trans row
  have p' := (pick_text short_doubles (text_lit small')).trans once_
  have left : stepping (lit d) next b = reading (lit w) next b := by
    unfold stepping word
    refine after_ok (listed_none (text_lit small) first free c) ?_
    change (if (0#usize : Std.Usize) > 0#usize then ok (packed 0#usize b) else _) = _
    split
    · rename_i more
      exact (none_taken.mp more).elim
    · exact after_ok (x := some (lit w)) (by rw [parse_double,p,Option.map_some,str_lit small']) rfl
  have right : stepping (lit w) next b = reading (lit w) next b := by
    unfold stepping word
    rw [parse_double,p',Option.map_none,halves_eq,whole_]
    refine Eq.trans ?_ (bind_pure (reading (lit w) next b))
    congr 1
    funext ⟨n,i,c,k,l,m,d,o,z⟩
    change (if n > 0#usize then ok (n,i,c,k,l,m,d,o,z) else _) = _
    split
    · rfl
    · rename_i no
      obtain rfl : n = 0#usize := by scalar_tac
      refine after_ok (x := none) rfl (after_ok (x := none) rfl ?_)
      simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--") (by decide +kernel),other]
      rfl
  exact left.trans (right.symm.trans one)

theorem reads_double {d w : String} (row : doubles.lookup d = some w) {args : List Str} {b b' : Bald σ} {s : State} (c : Carries s b)
    (reads : Reads (lit w::args) b b') : Reads (lit d::args) b b' := by
  cases reads with
  | @cons _ _ _ _ _ n one pos room rest =>
    refine .cons (word_double row c one) pos room ?_
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e] at rest ⊢
    exact rest

theorem reads_one {a : Str} {args : List Str} {b b1 b' : Bald σ}
    (one : reading a args.head? b = ok (packed 1#usize b1)) (rest : Reads args b1 b') : Reads (a::args) b b' :=
  reads_more one (by decide) (by simp) rest

theorem reads_glued {a : Str} {args : List Str} {b b1 b' : Bald σ}
    (one : stepping a args.head? b = ok (packed 1#usize b1)) (rest : Reads args b1 b') : Reads (a::args) b b' :=
  .cons one (by decide) (by simp) rest

theorem reads_two {a x : Str} {args : List Str} {b b1 b' : Bald σ}
    (one : reading a (some x) b = ok (packed 2#usize b1)) (rest : Reads args b1 b') : Reads (a::x::args) b b' :=
  reads_more one (by decide) (by simp) rest

theorem plugged {s : State} {b : Bald σ} {l} (h : Carries s b) (p : Plugged b.link l) : Carries s {b with link := l} := by
  obtain ⟨whole_,_⟩ := p
  obtain ⟨cgo,args,ignored,severity,z,symver,reports⟩ := l
  obtain rfl : reports = b.link.reports := congrArg (·.reports) whole_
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
    old.orphans.trans (congrArg (placed ·.orphan_handling) e).symm,
    old.visible.trans (congrArg (·.gc_keep_exported) e).symm,
    ⟨old.reports.1,(congrArg (·.gc_report) e).trans old.reports.2.1,old.reports.2.2⟩]

theorem plugged_spare {b : Bald σ} {l} {k m : Nat} (r : Spare b (k+1) m) (p : Plugged b.link l) : Spare {b with link := l} k m := by
  have less := r.less (Nat.le_succ k)
  have room := r.plugins
  obtain ⟨e,p1,p2⟩ := p
  have reports : l.reports = b.link.reports := congrArg (·.reports) e
  have passed : l.ignored_z = b.link.ignored_z := congrArg (·.ignored_z) e
  replace e := congrArg (·.args) e
  exact ⟨less.inputs,less.dirs,less.forced,by simp only; omega,by
    have same : l.args.ignore_unresolved = b.link.args.ignore_unresolved := congrArg (·.ignore_unresolved) e
    have asked : l.args.target_options = b.link.args.target_options := congrArg (·.target_options) e
    refine ⟨?_,less.names.2⟩
    simp only [lengths,same,asked,reports,passed]
    exact less.names.1⟩

theorem option_word {α : Type} {rows : List (String × α)} (small : ∀ r ∈ rows, r.1.toByteArray.size ≤ 64)
    (all : ∀ r ∈ rows, reaches (lit r.1) = true) {w : String} {o : α} (m : (w,o) ∈ rows) {a : Str} (t : Text a w) : reaches a = true := by
  rw [known (small _ m) t]
  exact all _ m

private theorem attached_facts {w : String} (row : w ∈ CommandTables.attached) :
    (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z") ∧ (!choices.any (lit w = lit ·.1) && !bases.any (lit w = lit ·)) = true ∧
    (!askers.any (lit w = lit ·)) = true ∧ (CommandTables.attached.any fun n => lit w = lit n) = true := by
  have all : ∀ n ∈ CommandTables.attached, n.toByteArray.size ≤ 64 ∧ n ≠ "-m" ∧ n ≠ "-z" ∧
      n ∉ choices.map (·.1) ∧ n ∉ bases ∧ n ∉ askers := by decide +kernel
  obtain ⟨small,m,z,free,base,ask⟩ := all w row
  have miss := misses_lit small free (by
    simp only [List.forall_mem_map]
    exact fun r h => (short_choices r h).1)
  rw [List.any_map] at miss
  refine ⟨⟨mt (lit_eq small (by decide +kernel)).mp m,mt (lit_eq small (by decide +kernel)).mp z⟩,?_,?_,?_⟩
  · simp only [Function.comp_def] at miss
    rw [miss,misses_lit small base (by decide +kernel)]
    rfl
  · rw [misses_lit small ask (by decide +kernel)]
    rfl
  · exact List.any_eq_true.mpr ⟨w,row,by simp⟩

/-- Facts about each long name that can have its value after `=`. -/
theorem glue_facts :
    (∀ w ∈ ["--undefined","--output","--entry","--library-path","--library","--dynamic-linker","-dynamic-linker"], pairing w = true ∧
      (w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) ∧ tabled w = w ∧ (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z") ∧
      (!choices.any (lit w = lit ·.1) && !bases.any (lit w = lit ·)) = true ∧ (!askers.any (lit w = lit ·)) = true ∧
      (CommandTables.attached.any fun n => lit w = lit n) = true) ∧
    (∀ r ∈ choices, pairing r.1 = true ∧ (r.1.toByteArray.size ≤ 64 ∧ (tabled r.1).toByteArray.size ≤ 64) ∧ tabled r.1 = r.1 ∧
      (lit r.1 ≠ lit "-m" ∧ lit r.1 ≠ lit "-z")) ∧
    (∀ w ∈ askers, pairing w = true ∧ (w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) ∧ tabled w = w ∧ (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z") ∧
      (!choices.any (lit w = lit ·.1) && !bases.any (lit w = lit ·)) = true) ∧
    (pairing "--build-id" = true ∧ ("--build-id".toByteArray.size ≤ 64 ∧ (tabled "--build-id").toByteArray.size ≤ 64) ∧
      tabled "--build-id" = "--build-id" ∧ (lit "--build-id" ≠ lit "-m" ∧ lit "--build-id" ≠ lit "-z")) ∧
    (∀ w ∈ bases, pairing w = true ∧ (w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) ∧ tabled w = w ∧ (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z")) ∧
    ∀ w ∈ joining, pairing w = true ∧ (w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) ∧ tabled w = w ∧ (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z") ∧
      (!choices.any (lit w = lit ·.1) && !bases.any (lit w = lit ·)) = true ∧ (!askers.any (lit w = lit ·)) = true ∧
      (CommandTables.attached.any fun n => lit w = lit n) = true := by
  have joined : ∀ w ∈ joining, pairing w = true ∧ (w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) ∧ tabled w = w ∧
      (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z") ∧ (!choices.any (lit w = lit ·.1) && !bases.any (lit w = lit ·)) = true ∧
      (!askers.any (lit w = lit ·)) = true ∧ (CommandTables.attached.any fun n => lit w = lit n) = true := by
    have h : ∀ w ∈ joining, pairing w = true ∧ w.toByteArray.size ≤ 64 ∧ tabled w = w := by decide +kernel
    intro w m
    obtain ⟨pair,small,same⟩ := h w m
    exact ⟨pair,⟨small,by rw [same]; exact small⟩,same,attached_facts (List.mem_append_left _ m)⟩
  have sub : ∀ w ∈ ["--undefined","--output","--entry","--library-path","--library","--dynamic-linker","-dynamic-linker"],
      w ∈ joining := by decide +kernel
  refine ⟨fun w m => joined w (sub w m),?_,?_,?_,?_,joined⟩ <;> decide +kernel

theorem pair_facts : ∀ r ∈ dashes, aliases.lookup r.1 = none → pairs r.2 = true → pairing r.1 = true ∧
    (r.1.toByteArray.size ≤ 64 ∧ (tabled r.1).toByteArray.size ≤ 64) ∧ pairing r.2 = true ∧
    (r.2.toByteArray.size ≤ 64 ∧ (tabled r.2).toByteArray.size ≤ 64) ∧ tabled r.1 = r.2 ∧ tabled r.2 = r.2 := by decide +kernel

theorem reads_alike {a a' : Str} {args : List Str} {b b' : Bald σ} (same : ∀ next, stepping a next b = stepping a' next b)
    (reads : Reads (a'::args) b b') : Reads (a::args) b b' := by
  cases reads with
  | @cons _ _ _ _ _ n one pos room rest =>
    refine .cons ((same _).trans one) pos room ?_
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e] at rest ⊢
    exact rest

/-- How many names of archives the words can hold: one for each word, and one more for each separator. -/
def weigh (words : List String) : Nat := (words.map fun w => 1 + CommandArchives.parting w).sum

theorem weigh_cons (w : String) (ws : List String) : weigh (w::ws) = 1 + CommandArchives.parting w + weigh ws := rfl

local macro "weighs" : tactic => `(tactic| (simp only [weigh_cons] at *; omega))

set_option maxHeartbeats 8000000 in
/-- Bald takes every covered line that the reference takes, and both then hold the same inputs and options.
`raw` is the line itself, and `words` has each value in a word of its own. -/
theorem runs {raw words : List String} (spelled : Spelled raw words) : ∀ {args : List Str} {s t : State} {b : Bald σ} {m : Nat},
    List.Forall₂ Text args raw → parse s words = .ok t → Carries s b → Spare b words.length m → (_ : weigh words ≤ m := by weighs) →
    ∃ b', Reads args b b' ∧ Carries t b' ∧ t.groups = [] := by
  obtain ⟨w1,w2,w3,w4,w5,w6,w7⟩ := whole_words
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
  have own {b : Bald σ} {s u : State} {w x : String} {o} {v : Str} {n : String} {k m : Nat} (look : operands.lookup w = some o) (value : Text v x)
      (h : Carries s b) (r : Spare b (k+1+1) m) (want : wanted o (noted s n) x = .ok u) :
      ∃ c, Took (lit w) [v] b [] c ∧ Carries u c ∧ Spare c k m := by
    obtain ⟨p1,p2,p3,p5,p6,p7⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks (text_lit (z4 _ (lookup_mem look)))
    exact took_value (ws := []) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1) (q2.trans p2) (q3.trans p5) (q5.trans p3) (q6.trans p6) (q7.trans p7) (q4.trans look) value want
  have ownName {b : Bald σ} {s u : State} {w x : String} {o} {a v : Str} {n : String} {k m : Nat} {ws : List Str}
      (look : names.lookup w = some o) (text : Text a w) (value : Text v x) (h : Carries s b) (r : Spare b (k+1) m)
      (want : taken o (noted s n) x = .ok u) : ∃ c, Took a (v::ws) b ws c ∧ Carries u c ∧ Spare c k m := by
    obtain ⟨p1,p2,p3,p4,p5⟩ := named_only (lookup_mem look)
    obtain ⟨q1,q2,_,q4,q5,q6,q7⟩ := picks text
    exact took_named (noted_carries h n) r (q1.trans p1) (q2.trans p2) (q5.trans p3) (free_none (q4.trans p4))
      (q6.trans p5) (q7.trans look) value want
  have run_path {s u : State} {b : Bald σ} {x : String} (h : Carries s b) (e : ran s x = .ok u) :
      ∃ s0 : State, Carries s0 b ∧ taken .RunPath (noted s0 "just-symbols") x = .ok u := by
    refine ⟨{s with separate := s.separate ++ [x]},?_,?_⟩
    · have old := h.more
      exact carried% h h.switches (kept% old)
    · have gnu : (s.job.options.flavor == some .lld) = false := by rw [h.more.flavor]; rfl
      unfold ran at e
      simp only [show ((noted s "just-symbols").loading fun l => {l with rpaths := l.rpaths ++ [x]}).job.options.flavor = s.job.options.flavor from rfl,
        gnu,Bool.false_eq_true,↓reduceIte] at e
      exact e
  have fitting (w : String) (h : ∃ x c, choice w x = some c) : pairing w = true ∧
      (w.toByteArray.size ≤ 64 ∧ (tabled w).toByteArray.size ≤ 64) ∧ tabled w = w ∧ (lit w ≠ lit "-m" ∧ lit w ≠ lit "-z") := by
    obtain ⟨x,c,h⟩ := h
    obtain ⟨_,rows,option,_⟩ := of_choice h
    exact glue_facts.2.1 (w,rows) (lookup_mem option)
  induction spelled with
  | nil =>
    rintro args s t b most ⟨⟩ e h r _
    simp only [parse] at e
    split at e
    · exact (invalid_not e).elim
    · rename_i empty
      cases e
      exact ⟨b,reads_none,h,by simpa using empty⟩
  | @file w _ _ file _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_file _ file] at e
    obtain ⟨x,v,made,pushed,inputs,room⟩ := push_ok' h.inputs r.inputs true (.file text file)
    have same : Carries (s.add w) {b with input := {b.input with inputs := v}} :=
      moved_carries h ⟨_,by rw [State.add,addInput_eq]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ inputs rfl
    obtain ⟨b',run,rest⟩ := ih texts e same ⟨room,(r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced,(r.less (Nat.le_succ _)).plugins,
      (r.less (Nat.le_succ _)).names⟩
    refine ⟨b',reads_one (word_file (i := {b.input with inputs := v}) (file_word text file) ?_) run,rest⟩
    simp [bald_args_state.InputState.push_file,show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,made,pushed]
  | scope look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_scope (lookup_mem look)
    rw [read] at e
    obtain ⟨u,change_,e⟩ := then_ok e
    have h := noted_carries h n
    obtain ⟨i,stack,eq,inputs,room,dirs⟩ := change h.inputs r.inputs change_
    obtain ⟨b',run,rest⟩ := ih texts e (moved_carries h (changed_rest change_) inputs dirs)
      ⟨room,by simp only [dirs]; exact (r.less (Nat.le_succ _)).dirs,(r.less (Nat.le_succ _)).forced,(r.less (Nat.le_succ _)).plugins,
      (r.less (Nat.le_succ _)).names⟩
    have o := option_word z1 w1 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o (took_scope ((picks text).1.trans look) eq)) run,rest⟩
  | @kept w o _ _ look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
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
    exact ⟨b',reads_one (word_alone o (took_section ((picks text).1.trans (section_only (lookup_mem look)))
      ((picks text).2.1.trans look))) run,rest⟩
  | @removal w o _ _ look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_removal (lookup_mem look)
    rw [read] at e
    have h := noted_carries h n
    have less := r.less (Nat.le_succ _)
    obtain ⟨p1,p2⟩ := removal_only (lookup_mem look)
    obtain ⟨q1,q2,_,_,q5,_⟩ := picks text
    obtain ⟨g,mode,_⟩ := h.kind
    obtain ⟨b',run,rest⟩ := ih texts e (removed_carries h o) ⟨less.inputs,less.dirs,less.forced,by cases o <;> exact less.plugins,by cases o <;> exact less.names⟩
    have o := option_word z5 w3 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o (took_removal (q1.trans p1) (q2.trans p2) (q5.trans look) mode h.elf.1)) run,rest⟩
  | kind look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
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
    exact ⟨b',reads_one (word_alone o took) run,rest⟩
  | value look _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨p1,p2,p3,p5,p6,p7⟩ := value_only (lookup_mem look)
    obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩ := picks text
    obtain ⟨c,took,same,spare⟩ := took_value (ws := []) (noted_carries h n) (r.less (Nat.le_succ _)) (q1.trans p1) (q2.trans p2) (q3.trans p5) (q5.trans p3) (q6.trans p6) (q7.trans p7) (q4.trans look) value want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have o := option_word z4 w5 (lookup_mem look) text
    exact ⟨b',reads_two (word_value o took) run,rest⟩
  | @keyword w _ _ _ row _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    rw [read_keyword row] at e
    obtain ⟨z,made,same,spare⟩ := CommandKeywords.set_keyword
      (s := (noted s "z").link fun j => {j with given := j.given ++ ["-z " ++ (cut w).1]}) row value
      (CommandLine.given_carries (noted_carries h _) _) (fun on is => CommandLine.stack_word (is ▸ row) _) (r.less (Nat.le_succ _))
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_two (known (by decide +kernel) text ▸ word_keyword (b := b) made) run,rest⟩
  | machine row _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    rw [read_machine (lookup_mem row)] at e
    obtain ⟨common,optimization,made,same,room⟩ := set_machine (lookup_mem row) value (noted_carries h _)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_add_right _ 2)))
    exact ⟨b',reads_two (known (by decide +kernel) text ▸ word_machine made) run,rest⟩
  | setting look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_setting (lookup_mem look)
    rw [read] at e
    obtain ⟨p1,p2,p3,p4⟩ := setting_only (lookup_mem look)
    obtain ⟨q1,q2,_,q4,q5,q6,_⟩ := picks text
    obtain ⟨c,took,same,room⟩ := took_setting (noted_carries h n) (q1.trans p1) (q2.trans p2) (q5.trans p3)
      (free_none (q4.trans p4)) (q6.trans look)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    have o := option_word z6 w6 (lookup_mem look) text
    exact ⟨b',reads_one (word_alone o took) run,rest⟩
  | named look _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨c,took,same,spare⟩ := ownName look text value h (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have o := option_word z7 w7 (lookup_mem look) text
    exact ⟨b',reads_two (word_value o took) run,rest⟩
  | level read _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_level read] at e
    obtain ⟨g,_,one⟩ := word_level text read (next := _) (b := b)
    have less := r.less (Nat.le_succ _)
    obtain ⟨b',run,rest⟩ := ih (b :=
      {b with macho := {b.macho with optimize := g}, optimization := {b.optimization with args := {b.optimization.args with merge_sections := g != 0#u8}}}) texts e
      (have old := h.more; carried% h h.switches (kept% old))
      ⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩
    exact ⟨b',reads_one one run,rest⟩
  | last =>
    rintro _ s t b most (_ | ⟨text,⟨⟩⟩) e h r fits
    simp only [parse] at e
    split at e
    · exact (invalid_not e).elim
    · rename_i empty
      cases e
      refine ⟨b,reads_glued ?_ reads_none,h,by simpa using empty⟩
      rw [known (by decide +kernel) text]
      have free : reading (lit "--") none b = ok (packed 0#usize b) :=
        listed_none (text_lit (by decide +kernel)) (by decide +kernel) (by decide +kernel) h
      have single : pick doubles (lit "--") = none := (pick_text short_doubles (text_lit (by decide +kernel))).trans (by decide +kernel)
      have whole : split (lit "--") = none := by decide +kernel
      have equal : str "--" = lit "--" := str_lit (by decide +kernel)
      unfold stepping word
      refine after_ok free ?_
      change (if (0#usize : Std.Usize) > 0#usize then ok (packed 0#usize b) else _) = _
      split
      · rename_i more
        exact (none_taken.mp more).elim
      · refine after_ok (x := none) (by rw [parse_double,single,Option.map_none]) ?_
        refine after_ok (x := none) (by rw [halves_eq,whole]) ?_
        simp [core.str.traits.PartialEqStr.eq,toStr_str,equal,packed]
  | @joint w d x _ ws row asks fine some_ free _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := CommandRequests.read_asked asks
    rw [(read _ _ _ fine).1] at e
    obtain ⟨_,want,e⟩ := then_ok e
    have facts : ∀ r ∈ aliases, r.1 ∈ glueing ∧ tabled r.1 = r.2 := by decide +kernel
    obtain ⟨m,own_⟩ := facts _ (lookup_mem row)
    obtain ⟨free,single,v,cutting,value⟩ := glue_short m some_ free text h
    rw [own_] at cutting
    obtain ⟨_,f2,_,ne,q⟩ := glue_facts.2.2.1 d asks
    obtain ⟨dynamic,made,same,room⟩ := CommandRequests.set_asked asks value fine (free := weigh ws) (noted_carries h n)
      ((r.less (Nat.le_refl _)).fewer (by weighs)) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room.less (Nat.le_succ _))
    rw [str_lit f2.1] at made
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_asked h ne q made)) run,rest⟩
  | plugin _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    rw [read_plugin] at e
    obtain ⟨l,one,same⟩ := word_plugin value h (by have := r.plugins; simp only [List.length_cons] at this; omega)
    obtain ⟨b',run,rest⟩ := ih texts e (plugged (noted_carries h _) same) (plugged_spare (r.less (Nat.le_succ _)) same)
    exact ⟨b',reads_two (known (by decide +kernel) text ▸ one) run,rest⟩
  | @plugged x _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_plugin] at e
    obtain ⟨f1,f2,f3⟩ : pairing "-plugin" = true ∧ ("-plugin".toByteArray.size ≤ 64 ∧ (tabled "-plugin").toByteArray.size ≤ 64) ∧
        tabled "-plugin" = "-plugin" := by decide +kernel
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨l,one,same⟩ := glued_plugin value h (by have := r.plugins; simp only [List.length_cons] at this; omega)
    obtain ⟨b',run,rest⟩ := ih texts e (plugged (noted_carries h _) same) (plugged_spare (r.less (Nat.le_succ _)) same)
    exact ⟨b',reads_glued (word_glued (free _) single cutting one) run,rest⟩
  | hint _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_hint] at e
    obtain ⟨l,one,same⟩ := word_hint text h (by have := r.plugins; simp only [List.length_cons] at this; omega)
    obtain ⟨b',run,rest⟩ := ih texts e (plugged (noted_carries h _) same) (plugged_spare r same)
    exact ⟨b',reads_one one run,rest⟩
  | @long w o x _ _ look named _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨free,single,v,cutting,value⟩ := glue_long (glue_facts.1 w named).1 (glue_facts.1 w named).2.1 text h
    rw [(glue_facts.1 w named).2.2.1] at cutting
    obtain ⟨c,took,same,spare⟩ := own look value h r want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    obtain ⟨k1,k2,k3,k4⟩ := (glue_facts.1 w named).2.2.2
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_plain h k1 k2 k3 k4 took)) run,rest⟩
  | @choice w x c _ _ look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_choice look
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨f1,f2,f3,ne⟩ := fitting w ⟨x,c,look⟩
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice c (noted_carries h n) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_choice ne (chosen_value (b := b) look value made))) run,rest⟩
  | request look _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := CommandRequests.read_request (lookup_mem look)
    rw [read] at e
    obtain ⟨_,want,e⟩ := then_ok e
    obtain rfl := CommandRequests.demanded_ok want
    obtain ⟨input,common,layout,link,dynamic,optimization,made,same,room⟩ := CommandRequests.set_request _ (noted_carries h n) (r.less (Nat.le_add_right _ 0))
    obtain ⟨b',run,rest⟩ := ih texts e same room
    have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
    have picked := (pick_text (fun r m => (short_requests r m).trans max) text).trans look
    obtain rfl := known (short_requests _ (lookup_mem look)) text
    obtain ⟨first,q⟩ := request_facts _ (lookup_mem look)
    refine ⟨b',reads_one (word_ask first q ?_ (by simp)) run,rest⟩
    simp [ask,lld_none h,parse_request,picked,made]
  | @asked w x _ ws named fine _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    obtain ⟨n,read⟩ := CommandRequests.read_asked named
    rw [(read _ _ _ fine).1] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨dynamic,made,same,room⟩ := CommandRequests.set_asked named value fine (free := weigh ws) (noted_carries h n)
      ((r.less (Nat.le_succ _)).fewer (by weighs)) want
    obtain ⟨b',run,rest⟩ := ih texts e same room
    obtain ⟨first,q,small,plain⟩ := asker_facts w named
    have none_ : pick requests (lit w) = none := by
      rw [← Option.not_isSome_iff_eq_none,pick_lit short_requests]
      simpa using plain
    rw [str_lit small] at made
    rw [known small text]
    refine ⟨b',reads_two (word_ask first q ?_ (by simp)) run,rest⟩
    unfold ask
    simp [lld_none h,parse_request,none_,made]
  | @equal w x _ ws named fine _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := CommandRequests.read_asked named
    rw [(read _ _ _ fine).1] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨f1,f2,f3,ne,q⟩ := glue_facts.2.2.1 w named
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨dynamic,made,same,room⟩ := CommandRequests.set_asked named value fine (free := weigh ws) (noted_carries h n)
      ((r.less (Nat.le_refl _)).fewer (by weighs)) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room.less (Nat.le_succ _))
    rw [str_lit f2.1] at made
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_asked h ne q made)) run,rest⟩
  | @identity x id _ _ read' _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [CommandIdentity.read_identity _ _ _ read'] at e
    obtain ⟨f1,f2,f3,ne⟩ := glue_facts.2.2.2.1
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨layout,made,same,room⟩ := CommandIdentity.set_identity value read' (noted_carries h "build-id")
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    rw [str_lit (by decide +kernel)] at made
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_choice ne made)) run,rest⟩
  | @base w x n' _ _ named read' _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_base named
    have from_ := noted_carries h n
    rw [(read _ _ _).2] at e
    obtain ⟨u,said,e⟩ := then_ok e
    obtain ⟨f1,f2,f3,ne⟩ := glue_facts.2.2.2.2.1 w named
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨base,is,chosen⟩ := based_value named read' value b
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice (placement w base) from_
      ((based_gnu named from_.more.flavor read' is).symm.trans said)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_choice ne (chosen made))) run,rest⟩
  | @away w x n' _ _ named read' _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    obtain ⟨n,read⟩ := read_base named
    have from_ := noted_carries h n
    rw [(read _ _ _).2] at e
    obtain ⟨u,said,e⟩ := then_ok e
    obtain ⟨base,is,chosen⟩ := based_value named read' value b
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice (placement w base) from_
      ((based_gnu named from_.more.flavor read' is).symm.trans said)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    have facts : ∀ w ∈ bases, early (lit w) = true ∧ lit w ≠ lit "--build-id" ∧
        lit w ≠ lit "--icf" ∧ lit w ≠ lit "--sort-common" ∧ lit w ≠ lit "--package-metadata" ∧ lit w ≠ lit "--demangle" ∧ w.toByteArray.size ≤ 64 := by decide +kernel
    obtain ⟨first,n1,n2,n3,n4,n5,small⟩ := facts w named
    rw [known small text]
    refine ⟨b',reads_two (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--icf") (by decide +kernel),str_lit (w := "--sort-common") (by decide +kernel),
      str_lit (w := "--package-metadata") (by decide +kernel),str_lit (w := "--demangle") (by decide +kernel),n1,n2,n3,n4,n5,chosen made]
  | @divided w x c _ _ look apart_ _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    obtain ⟨n,read⟩ := read_choice look
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨input,common,layout,link,made,same,room⟩ := set_choice c (noted_carries h n) want
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_succ _)))
    have facts : ∀ w ∈ separate, early (lit w) = true ∧ lit w ≠ lit "--build-id" ∧
        lit w ≠ lit "--icf" ∧ lit w ≠ lit "--sort-common" ∧ lit w ≠ lit "--package-metadata" ∧ lit w ≠ lit "--demangle" ∧ w.toByteArray.size ≤ 64 := by decide +kernel
    obtain ⟨first,n1,n2,n3,n4,n5,small⟩ := facts w apart_
    rw [known small text]
    refine ⟨b',reads_two (word_choice first ?_ (by simp)) run,rest⟩
    unfold choose
    simp [core.str.traits.PartialEqStr.eq,toStr_str,str_lit (w := "--build-id") (by decide +kernel),
      str_lit (w := "--icf") (by decide +kernel),str_lit (w := "--sort-common") (by decide +kernel),
      str_lit (w := "--package-metadata") (by decide +kernel),str_lit (w := "--demangle") (by decide +kernel),n1,n2,n3,n4,n5,chosen_value look value made]
  | @apart w o x _ _ look known_ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨f1,f2,f3,k1,k2,k3,k4⟩ := glue_facts.2.2.2.2.2 w known_
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨c,took,same,spare⟩ := ownName (ws := []) look (text_lit (z7 _ (lookup_mem look))) value h
      (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_plain h k1 k2 k3 k4 took)) run,rest⟩
  | @short w o x _ _ look named some_ free _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_value (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    have own_ : ∀ w ∈ letters, w ∈ glueing ∧ tabled w = w := by decide +kernel
    obtain ⟨free,single,v,cutting,value⟩ := glue_short (own_ w named).1 some_ free text h
    rw [(own_ w named).2] at cutting
    obtain ⟨c,took,same,spare⟩ := own look value h r want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    obtain ⟨k1,k2,k3,k4⟩ := attached_facts (w := w) (List.mem_append_right joining named)
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_plain h k1 k2 k3 k4 took)) run,rest⟩
  | @tight w o x _ _ named look some_ free _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    rw [read] at e
    obtain ⟨u,want,e⟩ := then_ok e
    have facts : ∀ w ∈ ["-y","-P","-F","-h","-f","-A"], w ∈ glueing ∧ tabled w = (aliases.lookup w).getD w := by decide +kernel
    obtain ⟨free,single,v,cutting,value⟩ := glue_short (facts w named).1 some_ free text h
    rw [(facts w named).2] at cutting
    obtain ⟨c,took,same,spare⟩ := ownName (ws := []) look (text_lit (z7 _ (lookup_mem look))) value h
      (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have attached_ : ∀ w ∈ ["-y","-P","-F","-h","-f","-A"], (aliases.lookup w).getD w ∈ CommandTables.attached := by decide +kernel
    obtain ⟨k1,k2,k3,k4⟩ := attached_facts (attached_ w named)
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_plain h k1 k2 k3 k4 took)) run,rest⟩
  | @key w _ _ _ row some_ free _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_keyword row] at e
    obtain ⟨free,single,v,cutting,value⟩ := glue_short (w := "-z") (by decide +kernel) some_ free text h
    obtain ⟨z,made,same,spare⟩ := CommandKeywords.set_keyword
      (s := (noted s "z").link fun j => {j with given := j.given ++ ["-z " ++ (cut w).1]}) row value
      (CommandLine.given_carries (noted_carries h _) _) (fun on is => CommandLine.stack_word (is ▸ row) _) (r.less (Nat.le_succ _))
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    rw [show tabled "-z" = "-z" by decide +kernel] at cutting
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_key made)) run,rest⟩
  | @folder x _ _ some_ free _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_runpath rfl] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨s0,h0,want⟩ := run_path h want
    have look : names.lookup "--rpath" = some .RunPath := rfl
    obtain ⟨_,_,_,k1,k2,k3,k4⟩ := glue_facts.2.2.2.2.2 "--rpath" (by decide +kernel)
    obtain ⟨free,single,v,cutting,value⟩ := glue_short (w := "-R") (by decide +kernel) some_ free text h
    rw [show tabled "-R" = "--rpath" by decide +kernel] at cutting
    obtain ⟨c,took,same,spare⟩ := ownName (ws := []) look (text_lit (z7 _ (lookup_mem look))) value h0
      (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_plain h0 k1 k2 k3 k4 took)) run,rest⟩
  | emulation row _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_machine (lookup_mem row)] at e
    obtain ⟨free,single,v,cutting,value⟩ := glue_target row text h
    obtain ⟨common,optimization,made,same,room⟩ := set_machine (lookup_mem row) value (noted_carries h _)
    obtain ⟨b',run,rest⟩ := ih texts e same (room _ (r.less (Nat.le_add_right _ 2)))
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_target made)) run,rest⟩
  | @package x _ _ _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_package] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨f1,f2,f3,ne⟩ : pairing "--package-metadata" = true ∧ ("--package-metadata".toByteArray.size ≤ 64 ∧
        (tabled "--package-metadata").toByteArray.size ≤ 64) ∧ tabled "--package-metadata" = "--package-metadata" ∧
        (lit "--package-metadata" ≠ lit "-m" ∧ lit "--package-metadata" ≠ lit "-z") := by decide +kernel
    obtain ⟨free,single,v,cutting,value⟩ := glue_long f1 f2 text h
    rw [f3] at cutting
    obtain ⟨made,same⟩ := set_package value (noted_carries h "package-metadata") want
    have less := r.less (Nat.le_succ _)
    obtain ⟨b',run,rest⟩ := ih texts e same ⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_choice ne made)) run,rest⟩
  | @runpath d x _ _ row _ ih =>
    rintro _ s t b most (_ | ⟨text,_ | ⟨value,texts⟩⟩) e h r fits
    rw [read_runpath rfl] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨s0,h0,want⟩ := run_path h want
    have look : names.lookup "--rpath" = some .RunPath := rfl
    have text' := text_lit (z7 _ (lookup_mem look))
    obtain ⟨c,took,same,spare⟩ := ownName look text' value h0 (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    have o := option_word z7 w7 (lookup_mem look) text'
    have small : ∀ r ∈ runpaths, r.1.toByteArray.size ≤ 64 := by decide +kernel
    have wide : doubles.lookup d = some "--rpath" := by
      have : ∀ r ∈ runpaths, doubles.lookup r.1 = some "--rpath" := by decide +kernel
      exact this _ (lookup_mem row)
    rw [known (small _ (lookup_mem row)) text]
    exact ⟨b',reads_double wide h (reads_two (word_value o took) run),rest⟩
  | @running d x _ _ named size _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    rw [read_runpath rfl] at e
    obtain ⟨u,want,e⟩ := then_ok e
    obtain ⟨s0,h0,want⟩ := run_path h want
    have look : names.lookup "--rpath" = some .RunPath := rfl
    obtain ⟨_,_,_,k1,k2,k3,k4⟩ := glue_facts.2.2.2.2.2 "--rpath" (by decide +kernel)
    have facts : ∀ d ∈ ["--just-symbols","-just-symbols"], pairing d = true ∧
        (d.toByteArray.size ≤ 64 ∧ (tabled d).toByteArray.size ≤ 64) ∧ tabled d = "--rpath" := by decide +kernel
    replace facts := facts d named
    obtain ⟨free,single,v,cutting,value⟩ := glue_long facts.1 facts.2.1 text h
    rw [facts.2.2] at cutting
    obtain ⟨c,took,same,spare⟩ := ownName (ws := []) look (text_lit (z7 _ (lookup_mem look))) value h0
      (r.less (Nat.le_succ _)) want
    obtain ⟨b',run,rest⟩ := ih texts e same spare
    exact ⟨b',reads_glued (word_glued (free _) single cutting (glued_plain h0 k1 k2 k3 k4 took)) run,rest⟩
  | @joined d w x _ _ row long pair size _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨p1,p2,p3,p4,p5,p6⟩ := pair_facts _ (lookup_mem row) long pair
    obtain ⟨free,single,v,cutting,value⟩ := glue_long p1 p2 text h
    have twin := text_str (w := w ++ "=" ++ x) (by rw [U32.max_eq]; omega)
    obtain ⟨b',run,rest⟩ := ih (.cons twin texts) e h r
    obtain ⟨free',single',v',cutting',value'⟩ := glue_long p3 p4 twin h
    rw [p5] at cutting
    rw [p6] at cutting'
    obtain rfl := value.unique value'
    exact ⟨b',reads_alike (fun next => by
      rw [word_split (free _) single cutting,word_split (free' _) single' cutting']) run,rest⟩
  | @dashed d w _ _ row _ _ ih =>
    rintro _ s t b most (_ | ⟨text,texts⟩) e h r fits
    obtain ⟨one,two⟩ := double_facts.2.1 _ (lookup_mem (in_table row))
    obtain ⟨b',run,rest⟩ := ih (.cons (text_lit two) texts) e h r
    rw [known one text]
    exact ⟨b',reads_double (in_table row) h run,rest⟩

/-- **`words::read`.** On a covered line that the reference accepts, Bald's own loop reads every word, so
that nothing is left for the general parser. -/
theorem read_all {raw words : List String} (spelled : Spelled raw words) {line : Slice Str} (texts : List.Forall₂ Text line.val raw)
    {s t : State} (accepted : parse s words = .ok t) {b : Bald σ} (h : Carries s b) {m : Nat} (r : Spare b words.length m)
    (fits : weigh words ≤ m) :
    ∃ b' n, read line b.input b.stack b.common b.layout b.link b.dynamic b.macho b.optimization = ok (packed n b') ∧
      n.val = line.val.length ∧ Carries t b' ∧ t.groups = [] := by
  obtain ⟨b',run,rest⟩ := runs spelled texts accepted h r fits
  obtain ⟨n,all,eq⟩ := reads_loop run line 0#usize rfl (Nat.zero_le _)
  exact ⟨b',n,by unfold bald_args_plain.words.read bald_args_plain.words.read_line; exact after_ok eq rfl,all,rest⟩

#print axioms short_eq
#print axioms halves_eq
#print axioms choose_none
#print axioms word_choice
#print axioms word_alone
#print axioms word_value
#print axioms word_split
#print axioms listed_none
#print axioms glue_long
#print axioms glue_short
#print axioms word_file
#print axioms word_keyword
#print axioms word_machine
#print axioms front_name
#print axioms completed_eq
#print axioms level_eq
#print axioms word_level
#print axioms word_plugin
#print axioms word_hint
#print axioms reads_loop
#print axioms word_double
#print axioms set_package
#print axioms read_all
end CommandTaken
