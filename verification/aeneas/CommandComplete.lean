import CommandFits
import CommandClaim
import CommandAsked
import CommandPlain
import LinkReferenceSystemOrigin

/-! Bald's word reader knows every command that the claims are about. So `ArgumentsClaim` holds without the condition `Handled`. -/
open LinkReference.Command CommandWords CommandTables CommandOptions CommandLine CommandRead CommandSettings CommandSpelled
open LinkReference.Equivalence (unshared plugins)
open CommandOptions (then_ok)
open CommandInputs (invalid_not)
namespace CommandComplete

/-! ## The whole command -/

/-- What one option does, after its name is noted. -/
theorem applied {s u : State} {n : String} {f : State → LinkObjects.ResultOf State} (ok : apply s n f = .ok u)
    (grow : ∀ {v}, f v = .ok u → Grows v u) :
    ∃ v, f v = .ok u ∧ v.job.options.flavor = s.job.options.flavor ∧ "--" ++ n ∈ u.job.given ∧ Grows s u :=
  have one : Grows s (s.link fun j => {j with given := j.given ++ ["--" ++ n]}) :=
    ⟨List.prefix_append _ _,List.prefix_rfl,List.prefix_rfl,rfl⟩
  ⟨_,ok,rfl,(grow ok).given.subset (by simp [State.link]),one.trans (grow ok)⟩

/-- The same if `--flavor` can be the option. It has to be absent in the end. -/
theorem applied_valued {s u : State} {n x : String} {f} (known : valued n = some f) (ok : apply s n (f · x) = .ok u)
    (fixed : "--flavor" ∉ u.job.given) :
    ∃ v, f v x = .ok u ∧ v.job.options.flavor = s.job.options.flavor ∧ "--" ++ n ∈ u.job.given ∧ Grows s u := by
  by_cases other : n = "flavor"
  · subst other
    cases known
    unfold apply at ok
    dsimp only at ok
    split at ok
    · cases ok
      exact (fixed (by simp [State.link,State.options])).elim
    · cases ok
      exact (fixed (by simp [State.link,State.options])).elim
    · exact (invalid_not ok).elim
  · exact applied ok fun e => valued_grows known other e

theorem read_grows {s u : State} {arg : String} {rest tail : List String} (h : Reads s arg rest u tail) (fixed : "--flavor" ∉ u.job.given) :
    Grows s u := by
  cases h with
  | joined _ _ _ known ok => exact (applied_valued known ok fixed).choose_spec.2.2.2
  | next _ _ _ known _ ok => exact (applied_valued known ok fixed).choose_spec.2.2.2
  | alone _ _ _ _ known ok => exact (applied ok fun e => nullary_grows known e).choose_spec.2.2.2
  | file _ => exact add_grows _ _
  | letter _ _ known ok => exact (applied ok fun e => nullary_grows known e).choose_spec.2.2.2
  | level _ _ => exact .refl _
  | glued _ _ _ _ _ _ known _ _ ok => exact (applied_valued known ok fixed).choose_spec.2.2.2
  | short _ _ _ _ _ _ known _ ok => exact (applied_valued known ok fixed).choose_spec.2.2.2

theorem read_shorter {s u : State} {arg : String} {rest tail : List String} (h : Reads s arg rest u tail) :
    tail.length ≤ rest.length ∧ ∀ w ∈ tail, w ∈ rest := by
  cases h <;> simp +contextual

theorem parse_grows {raw : List String} {s t : State} (h : parse s raw = .ok t) (fixed : "--flavor" ∉ t.job.given) : Grows s t := by
  generalize size : raw.length = k
  induction k using Nat.strongRecOn generalizing raw s with
  | ind k ih =>
  cases raw with
  | nil =>
    rw [parse] at h
    split at h
    · exact (invalid_not h).elim
    · cases h; exact .refl _
  | cons arg rest =>
    rcases reads_word h with ⟨_,_,rfl⟩ | ⟨u,tail,one,more⟩
    · exact .refl s
    · have after := ih tail.length (by have := (read_shorter one).1; simp only [List.length_cons] at size; omega) more rfl
      exact (read_grows one fun m => fixed (after.given.subset m)).trans after

theorem no_flavor {t : State} (h : Plain t) : "--flavor" ∉ t.job.given :=
  fun m => h.given _ m (by decide +kernel)

/-- An option with a value that the reference takes is in `kept`. -/
theorem kept_of {n : String} {f} (known : valued n = some f) (in_ : left n = false) : n ∈ kept ∨ n ∈ apart := by
  have row := List.all_eq_true.mp kept_table n (valued_named known)
  have no : n ≠ "script" := by rintro rfl; exact absurd in_ (by decide +kernel)
  simp only [in_,Bool.or_false,Bool.or_eq_true,beq_iff_eq,no,or_false] at row
  exact row.imp List.contains_iff_mem.mp List.contains_iff_mem.mp

theorem apart_of {n x : String} {f} (known : valued n = some f) {v u : State} (ok : f v x = .ok u) (gnu : v.job.options.flavor ≠ some .lld)
    (m : n ∈ apart) : n = "plugin-opt" := by
  simp only [apart,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · rfl
  · cases known
    exact (invalid_not ok).elim
  · cases known
    exact (invalid_not ok).elim
  · cases known
    dsimp only at ok
    split at ok
    · rename_i lld
      exact (gnu (by simpa using lld)).elim
    · exact (invalid_not ok).elim

/-- An option for GCC's plugin. -/
theorem of_hint {arg : String} {rest ws : List String} (gcc : plugins (arg::rest)) (front : arg.startsWith "-plugin-opt" = true ∨ arg.startsWith "--plugin-opt" = true)
    {raw : List String} (more : Spelled raw ws) : ∃ ws, Spelled (arg::raw) ws := by
  have build {c : String} (one : ("jobs=".toList.isPrefixOf c.toList) = false ∧ c.toList ≠ []) (sure : ∀ r, "jobs=".toList.isPrefixOf (c.toList ++ r) = false)
      (h : arg.startsWith ("-plugin-opt=" ++ c) = true) : ∃ ws, Spelled (arg::raw) ws := by
    obtain ⟨r,e,_⟩ := front_text h
    rw [e,String.append_assoc]
    exact ⟨_,.hint (by rw [String.toList_append]; exact sure _) more⟩
  rcases gcc arg (by simp) front with h | h
  · exact build (c := "-") (by decide) (fun r => by simp [show "jobs=".toList = ['j','o','b','s','='] from rfl,show "-".toList = ['-'] from rfl,List.isPrefixOf]) h
  · exact build (c := "/") (by decide) (fun r => by simp [show "jobs=".toList = ['j','o','b','s','='] from rfl,show "/".toList = ['/'] from rfl,List.isPrefixOf]) h

theorem valuing_sizes : (valuing.all fun n => decide (("--" ++ n).toByteArray.size ≤ 60 ∧ ("-" ++ n).toByteArray.size ≤ 60)) = true := by decide +kernel
theorem dashless : ((lone ++ valuing).all fun n => decide (n.toList.head? ≠ some '-')) = true := by decide +kernel

theorem front_plain {n : String} (m : n ∈ lone ∨ n ∈ valuing) : n.toList.head? ≠ some '-' :=
  of_decide_eq_true (List.all_eq_true.mp dashless n (List.mem_append.mpr m))

/-- An option with its value behind `=`. -/
theorem of_joined {s u : State} {arg raw n x : String} {f} {rest ws : List String} (long : longName arg = some raw) (parts : cut raw = (n,some x))
    (size : ¬ n.length < 2) (known : valued n = some f) (ok : apply s n (f · x) = .ok u) (h : Plain u) (gnu : s.job.options.flavor ≠ some .lld)
    (gcc : plugins (arg::rest)) (small : arg.toByteArray.size + 64 < 2^31) (more : Spelled rest ws) : ∃ ws, Spelled (arg::rest) ws := by
  obtain ⟨v,ran,same,given,_⟩ := applied_valued known ok (no_flavor h)
  have in_ := left_not h given
  have text := long_text long parts (front_plain (.inr (valued_named known)))
  have raw_ := of_cut parts
  rcases kept_of known in_ with m | m
  swap
  · obtain rfl := apart_of known ran (by rw [same]; exact gnu) m
    refine of_hint gcc ?_ more
    rcases text with rfl | ⟨_,rfl⟩
    · exact .inr (by rw [raw_,String.startsWith_string_iff]; simp only [String.toList_append]; exact ⟨_,rfl⟩)
    · exact .inl (by rw [raw_,String.startsWith_string_iff]; simp only [String.toList_append]; exact ⟨_,rfl⟩)
  have fits := fits_of known ran (by rw [same]; exact gnu) h in_
  have row := List.all_eq_true.mp joins_table n m
  simp only [size,decide_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at row
  have sizes := of_decide_eq_true (List.all_eq_true.mp valuing_sizes n (valued_named known))
  have few : x.toByteArray.size + 64 < 2^31 := by
    have : x.toByteArray.size ≤ arg.toByteArray.size := by
      rcases text with rfl | ⟨_,rfl⟩ <;> rw [raw_] <;> simp only [String.toByteArray_append,ByteArray.size_append] <;> omega
    omega
  rcases text with rfl | ⟨free,rfl⟩
  · rw [raw_,← String.append_assoc,← String.append_assoc]
    exact of_joins row.1 fits few sizes.1 more
  · rw [raw_,← String.append_assoc,← String.append_assoc]
    exact of_joins (row.2.resolve_left (by rw [free]; simp)) fits few sizes.2 more

/-- An option with its value in the next word. -/
theorem of_separate {s u : State} {arg raw n x : String} {f} {rest ws : List String} (long : longName arg = some raw) (parts : cut raw = (n,none))
    (size : ¬ n.length < 2) (known : valued n = some f) (must : optionalValue.contains n = false) (ok : apply s n (f · x) = .ok u) (h : Plain u)
    (gnu : s.job.options.flavor ≠ some .lld) (gcc : plugins (arg::x::rest)) (more : Spelled rest ws) : ∃ ws, Spelled (arg::x::rest) ws := by
  obtain ⟨v,ran,same,given,_⟩ := applied_valued known ok (no_flavor h)
  have in_ := left_not h given
  have text := long_text long parts (front_plain (.inr (valued_named known)))
  obtain rfl := whole_cut parts
  rcases kept_of known in_ with m | m
  swap
  · obtain rfl := apart_of known ran (by rw [same]; exact gnu) m
    have none_ := gcc arg (by simp)
    rcases text with rfl | ⟨_,rfl⟩
    · rcases none_ (.inr (by decide +kernel)) with bad | bad <;> exact absurd bad (by decide +kernel)
    · rcases none_ (.inl (by decide +kernel)) with bad | bad <;> exact absurd bad (by decide +kernel)
  have fits := fits_of known ran (by rw [same]; exact gnu) h in_
  have row := List.all_eq_true.mp next_table _ m
  simp only [size,must,decide_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at row
  rcases text with rfl | ⟨free,rfl⟩
  · exact of_next row.1 fits more
  · exact of_next (row.2.resolve_left (by rw [free]; simp)) fits more

theorem short_row {c : Char} {n : String} (h : short.lookup c = some n) : (c,n) ∈ short := by
  obtain ⟨_,_,e,_⟩ := List.lookup_eq_some_iff.mp h
  rw [e]; simp

/-- What the letters stand for. -/
theorem letter_rows : (short.all fun r => r.2 == "script" || r.2 == "z" || r.2 == "m" || next r.2 ("-" ++ String.singleton r.1)) = true := by decide +kernel

theorem short_kept : ∀ r ∈ short, r.2 = "script" ∨ (r.1 ≠ '-' ∧ r.1 ≠ '=') := by decide +kernel

theorem two_text {arg : String} {c : Char} (dash : isFile arg = false) (second : arg.toList[1]? = some c) :
    arg = "-" ++ String.singleton c ++ (arg.drop 2).toString := by
  simp only [isFile,Bool.or_eq_false_iff,Bool.not_eq_false'] at dash
  obtain ⟨r,e,_⟩ := front_text dash.1
  apply String.toList_inj.mp
  rw [e,String.toList_append,show "-".toList = ['-'] from rfl] at second
  rw [e]
  cases l : r.toList with
  | nil => simp [l] at second
  | cons d ds =>
    simp only [l,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at second
    subst second
    simp [String.toList_append,l,show "-".toList = ['-'] from rfl]

/-- A letter with its value in the next word. -/
theorem of_letter {s u : State} {arg n x : String} {c : Char} {f} {rest ws : List String} (dash : isFile arg = false) (second : arg.toList[1]? = some c)
    (look : short.lookup c = some n) (known : valued n = some f) (size : ¬ 2 < arg.length) (ok : apply s n (f · x) = .ok u) (h : Plain u)
    (gnu : s.job.options.flavor ≠ some .lld) (more : Spelled rest ws) : ∃ ws, Spelled (arg::x::rest) ws := by
  obtain ⟨v,ran,same,given,_⟩ := applied_valued known ok (no_flavor h)
  have in_ := left_not h given
  have m := short_row look
  have text := two_text dash second
  have rest_ : (arg.drop 2).toString = "" := by
    have := congrArg String.length text
    rw [String.length_append,String.length_append,String.length_singleton,show "-".length = 1 from rfl] at this
    apply String.toList_inj.mp
    have none_ : (arg.drop 2).toString.toList.length = 0 := by rw [String.length_toList]; omega
    rw [List.eq_nil_of_length_eq_zero none_]; rfl
  rw [rest_,String.append_empty] at text
  have row := List.all_eq_true.mp letter_rows _ m
  simp only [Bool.or_eq_true,beq_iff_eq] at row
  rcases row with ((rfl | rfl) | rfl) | row
  · exact absurd in_ (by decide +kernel)
  · have sole : ∀ r ∈ short, r.2 = "z" → r.1 = 'z' := by decide +kernel
    obtain rfl := sole _ m rfl
    subst text
    cases known
    obtain ⟨k,word⟩ := keyword_of ran (by rw [same]; exact gnu) h
    exact ⟨_,.keyword word more⟩
  · have sole : ∀ r ∈ short, r.2 = "m" → r.1 = 'm' := by decide +kernel
    obtain rfl := sole _ m rfl
    subst text
    cases known
    dsimp only at ran
    split at ran
    · rename_i machine row
      obtain ⟨target,found_⟩ := Option.isSome_iff_exists.mp (emulation_of _ (lookup_mem row))
      exact ⟨_,.machine found_ more⟩
    · exact (invalid_not ran).elim
  · rw [text]
    exact of_next row (fits_of known ran (by rw [same]; exact gnu) h in_) more

/-- A letter with its value in the same word. -/
theorem of_glued {s u : State} {arg n : String} {c : Char} {f} {rest ws : List String} (long : longName arg = none) (dash : isFile arg = false)
    (second : arg.toList[1]? = some c) (look : short.lookup c = some n) (known : valued n = some f) (size : 2 < arg.length)
    (whole_ : abbreviates arg = false) (ok : apply s n (f · (arg.drop 2).toString) = .ok u) (h : Plain u)
    (gnu : s.job.options.flavor ≠ some .lld) (more : Spelled rest ws) : ∃ ws, Spelled (arg::rest) ws := by
  obtain ⟨v,ran,same,given,_⟩ := applied_valued known ok (no_flavor h)
  have in_ := left_not h given
  have m := short_row look
  have text := two_text dash second
  clear ok
  generalize (arg.drop 2).toString = x at ran text
  have some_ : x ≠ "" := by
    rintro rfl
    have := congrArg String.length text
    rw [String.length_append,String.length_append,String.length_singleton,show "-".length = 1 from rfl,show "".length = 0 from rfl] at this
    omega
  have fits := fits_of known ran (by rw [same]; exact gnu) h in_
  rcases short_kept _ m with rfl | ⟨no,no'⟩
  · exact absurd in_ (by decide +kernel)
  have free : clash ("-" ++ String.singleton c) x = false := clear some_ no no' (by rw [← text]; simp only [sees,long,whole_,Option.isSome_none,Bool.or_self])
  subst text
  have operand {w} (e : "-" ++ String.singleton c = w) (a : (operands.lookup w).isSome = true) (b : w ∈ letters) :
      ∃ ws, Spelled (("-" ++ String.singleton c ++ x)::rest) ws := by
    obtain ⟨o,row⟩ := Option.isSome_iff_exists.mp a
    rw [e] at free long whole_ ⊢
    exact ⟨_,.short row b some_ free long whole_ more⟩
  have called {w} (e : "-" ++ String.singleton c = w) (a : (names.lookup ((aliases.lookup w).getD w)).isSome = true) (b : w ∈ ["-y","-P","-F","-h","-f","-A"]) :
      ∃ ws, Spelled (("-" ++ String.singleton c ++ x)::rest) ws := by
    obtain ⟨o,row⟩ := Option.isSome_iff_exists.mp a
    rw [e] at free long whole_ ⊢
    exact ⟨_,.tight b row some_ free long whole_ more⟩
  have joint {w d} (e : "-" ++ String.singleton c = w) (a : aliases.lookup w = some d) (b : d ∈ askers) (good : CommandRequests.fine d x) :
      ∃ ws, Spelled (("-" ++ String.singleton c ++ x)::rest) ws := by
    rw [e] at free long whole_ ⊢
    exact ⟨_,.joint a b good some_ free long whole_ more⟩
  simp only [short,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact operand (w := "-o") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact operand (w := "-e") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact operand (w := "-u") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact absurd in_ (by decide +kernel)
  · exact operand (w := "-L") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact operand (w := "-l") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · cases known
    obtain ⟨k,word⟩ := keyword_of ran (by rw [same]; exact gnu) h
    rw [show "-" ++ String.singleton 'z' = "-z" by decide +kernel] at free long whole_ ⊢
    exact ⟨_,.key word some_ free long whole_ more⟩
  · cases known
    dsimp only at ran
    split at ran
    · rename_i machine row
      obtain ⟨target,found_⟩ := Option.isSome_iff_exists.mp (emulation_of _ (lookup_mem row))
      exact ⟨_,.emulation found_ more⟩
    · exact (invalid_not ran).elim
  · exact called (w := "-h") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact operand (w := "-I") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [show "-" ++ String.singleton 'R' = "-R" by decide +kernel] at free long whole_ ⊢
    exact ⟨_,.folder some_ free long whole_ more⟩
  · exact called (w := "-f") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact called (w := "-F") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact called (w := "-P") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact called (w := "-A") (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact joint (w := "-b") (d := "--format") (by decide +kernel) (by decide +kernel) (by decide +kernel) (fits.asked (by decide +kernel))
  · exact joint (w := "-G") (d := "--gpsize") (by decide +kernel) (by decide +kernel) (by decide +kernel) (fits.asked (by decide +kernel))
  · exact called (w := "-y") (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- One word, with the next one if that is its value. -/
theorem step {s u : State} {arg : String} {rest tail ws : List String} (one : Reads s arg rest u tail) (h : Plain u) (gnu : s.job.options.flavor ≠ some .lld)
    (gcc : plugins (arg::rest)) (small : arg.toByteArray.size + 64 < 2^31) (more : Spelled tail ws) : ∃ ws, Spelled (arg::rest) ws := by
  cases one with
  | joined long parts size known ok => exact of_joined long parts size known ok h gnu gcc small more
  | next long parts size known must ok => exact of_separate long parts size known must ok h gnu gcc more
  | @alone raw n f _ _ long parts size bare known ok =>
    obtain ⟨v,ran,_,given,_⟩ := applied ok fun e => nullary_grows known e
    have m := nullary_named known
    have fold : n ≠ "icf" := by
      rintro rfl
      cases known
      exact (invalid_not ran).elim
    have text := long_text long parts (front_plain (.inl m))
    obtain rfl := whole_cut parts
    exact of_lone m size known fold bare (left_not h given) text more
  | file is => exact ⟨_,.file is more⟩
  | @letter n f _ _ long look known ok =>
    obtain ⟨_,_,_,given,_⟩ := applied ok fun e => nullary_grows known e
    have row := List.all_eq_true.mp letter_table _ (lookup_mem look)
    simp only [left_not h given,Bool.false_or] at row
    exact ⟨_,of_direct (direct_of row) more⟩
  | level front read =>
    obtain ⟨r,e,d⟩ := front_text front
    rw [show (arg.drop 2).toString = r from d] at read
    rw [e]
    exact ⟨_,.level read more⟩
  | glued long dash _ _ second look known size whole_ ok => exact of_glued long dash second look known size whole_ ok h gnu more
  | short _ dash _ _ second look known size ok => exact of_letter dash second look known size ok h gnu more

/-- **`Spelled` has every command that the reference reads and the claim is about.** -/
theorem complete {raw : List String} {s t : State} (ok : parse s raw = .ok t) (h : Plain t) (gnu : s.job.options.flavor ≠ some .lld)
    (gcc : plugins raw) (small : ∀ w ∈ raw, w.toByteArray.size + 64 < 2^31) : ∃ ws, Spelled raw ws := by
  generalize size : raw.length = k
  induction k using Nat.strongRecOn generalizing raw s with
  | ind k ih =>
  cases raw with
  | nil => exact ⟨_,.nil⟩
  | cons arg rest =>
    rcases reads_word ok with ⟨rfl,rfl,_⟩ | ⟨u,tail,one,more⟩
    · exact ⟨_,.last⟩
    · have after := parse_grows more (no_flavor h)
      have here := h.before after
      have before := read_grows one (no_flavor here)
      obtain ⟨fewer,sub⟩ := read_shorter one
      obtain ⟨ws,rest_⟩ := ih tail.length (by simp only [List.length_cons] at size; omega) more (by rw [before.flavor]; exact gnu)
        (fun w m => gcc w (List.mem_cons_of_mem _ (sub w m))) (fun w m => small w (List.mem_cons_of_mem _ (sub w m))) rfl
      exact step one here gnu gcc (small arg (by simp)) rest_

/-! ## The claim -/

open LinkReference LinkReference.Equivalence CoreLink SystemLink.Stages

/-- The state after the last word. `State.finish` only adds to it. -/
theorem parsed {files : Files} {args raw : List String} {s : State} (expanded : (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw)
    (accepted : (interpret args : Snapshot State).run files = .ok s) : ∃ t, parse defaults raw = .ok t ∧ t.finish = .ok s := by
  unfold interpret at accepted
  obtain ⟨raw',again,accepted⟩ := System.snap_ok.mp accepted
  cases expanded.symm.trans again
  obtain ⟨t,read,accepted⟩ := System.snap_ok.mp accepted
  obtain ⟨_,_,same⟩ := System.snap_ok.mp accepted
  cases same
  exact CoreLink.bind_ok.mp (System.lift_ok.mp read)

/-- **Every command that the reference reads is one of `Handled`**, unless it has an option in `unshared`, defines a name as another one, or
asks for compression with zstd. -/
theorem handled {files : Files} {args : List String} {s : State}
    (gcc : ∀ raw, (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw → plugins raw ∧ ∀ w ∈ raw, w.utf8ByteSize + 64 < 2^31)
    (accepted : (interpret args : Snapshot State).run files = .ok s) (given : ∀ o ∈ s.job.given, o ∉ unshared)
    (definitions : ∀ d ∈ s.job.loading.definitions, d.target = none) (zstd : "--compress-debug-sections=zstd" ∉ s.job.given) :
    CommandClaim.Handled files args := by
  intro raw expanded
  obtain ⟨t,read,ended⟩ := parsed expanded accepted
  obtain ⟨⟨more,more_⟩,same⟩ := CommandPlain.finish_kept ended
  have plain : Plain t := by
    rw [more_] at given zstd
    rw [same] at definitions
    exact ⟨fun o m => given o (List.mem_append_left _ m),definitions,fun m => zstd (List.mem_append_left _ m)⟩
  obtain ⟨hints,small⟩ := gcc raw expanded
  exact complete read plain (by decide) hints small

/-- What the static stages refuse. -/
theorem static_plain {files : Files} {j : Job} {p : Planned} (run : (j.freestanding : Snapshot Planned).run files = .ok p) {t}
    (image : p.image = .static (.image t)) : (∀ d ∈ j.loading.definitions, d.target = none) ∧ ∀ o ∈ j.given, o ∉ loaderSettings := by
  have direct : ∀ {q : Planned}, (System.plan j >>= fun (x,stage,notes) => pure ⟨.system x,stage,notes⟩ : Snapshot Planned).run files = .ok q →
      q.image ≠ .static (.image t) := fun h e => by
    obtain ⟨_,_,h⟩ := System.snap_ok.mp h
    cases h
    cases e
  unfold Job.freestanding at run
  split at run
  · obtain ⟨own,_,run⟩ := System.snap_ok.mp run
    split at run
    · exact (direct run image).elim
    obtain ⟨⟨u,stage,notes⟩,made,same⟩ := System.snap_ok.mp run
    cases same
    unfold StaticLink.prepare at made
    split at made
    · obtain ⟨⟨u,notes'⟩,joined,same⟩ := System.snap_ok.mp made
      cases same
      unfold StaticLink.join at joined
      obtain ⟨_,_,joined⟩ := System.snap_ok.mp joined
      obtain ⟨_,_,joined⟩ := System.snap_ok.mp joined
      obtain ⟨_,_,same⟩ := System.snap_ok.mp joined
      cases same
      cases image
    obtain ⟨q,planned,_⟩ := System.snap_ok.mp made
    unfold StaticLink.plan at planned
    obtain ⟨_,refused,planned⟩ := System.snap_ok.mp planned
    have refused := System.lift_ok.mp refused
    unfold Job.refuse at refused
    refine ⟨?_,?_⟩
    · cases found : j.loading.definitions.find? (·.target.isSome) with
      | none =>
        intro d m
        simpa using List.find?_eq_none.mp found d m
      | some d =>
        simp only [found] at planned
        obtain ⟨_,bad,_⟩ := System.snap_ok.mp planned
        cases bad
    · cases found : j.given.find? loaderSettings.contains with
      | none =>
        intro o m
        simpa using List.find?_eq_none.mp found o m
      | some o => simp only [found] at refused; cases refused
  all_goals exact (direct run image).elim

/-- **Bald's parser knows every command of `Asks`**, which was the last condition of `CommandClaim.claim`. -/
theorem all_handled {files : Files} {args : List String} {x : LinkReference.Equivalence.Demand} (sized : BaldStage.Sized files args) (asks : Asks files args x) :
    CommandClaim.Handled files args := by
  cases asks with
  | @intro raw s src script p r mode expanded gcc accepted given _ _ _ prepared static _ _ _ =>
  obtain ⟨definitions,refused⟩ := static_plain prepared static
  refine handled (fun raw' again => ?_) accepted given definitions fun m => refused _ m (by decide +kernel)
  cases expanded.symm.trans again
  exact ⟨gcc,(sized.command raw expanded).2.2⟩

/-- **`ArgumentsClaim` for Bald's parser.** What is assumed are the parts of the driver in `CommandClaim.Driver`. -/
theorem arguments_claim {σ ρ : Type} [bald_args.Foreign σ] [bald_output_apply_types.Foreign ρ] (d : CommandClaim.Driver σ) (s : BaldStage.Stages ρ)
    (shipped : s.arguments = CommandClaim.arguments d) : BaldStage.ArgumentsClaim s :=
  CommandClaim.whole d s shipped fun _ _ _ sized asks => all_handled sized asks

/-- The command defines no name as another one, and does not ask for compression with zstd. The claim about static programs does not need
this, because the Lean linker refuses both there. -/
def Simple (files : Files) (args : List String) : Prop :=
  ∀ j, Hands files args j → (∀ d ∈ j.loading.definitions, d.target = none) ∧ "--compress-debug-sections=zstd" ∉ j.given

/-- **`Settings.Claim` for Bald's parser**, for the commands of `Paged` and `Simple`. -/
theorem settings_claim {σ : Type} [bald_args.Foreign σ] (d : CommandClaim.Driver σ) :
    Settings.Claim (CommandAsked.read d) fun files args => BaldStage.Sized files args ∧ CommandAsked.Paged files args ∧ Simple files args := by
  refine CommandAsked.options_whole d fun files args j sized simple hands => ?_
  obtain ⟨definitions,zstd⟩ := simple j hands
  cases hands with
  | intro expanded gcc accepted given _ _ _ =>
  refine handled (fun raw again => ?_) accepted given definitions zstd
  cases expanded.symm.trans again
  exact ⟨gcc,(sized.command _ expanded).2.2⟩

#print axioms complete
#print axioms all_handled
#print axioms arguments_claim
#print axioms settings_claim
end CommandComplete
