import ShortExportProofs

/-! The Lean linker and the short description read version scripts alike, in GNU mode. -/
namespace Short
open LinkReference.Dynamic
open CoreLink (bind_ok)

/-! ## Words -/

/-- What the tokenizer keeps: words so far, the current one, whether it is in a line comment or another one, behind a slash or a star, in quotes, and behind an escape. -/
private abbrev Scan := List String × String × Bool × Bool × Bool × Bool × Bool × Bool

private def scan (c : Char) (s : Scan) : Except String (ForInStep Scan) :=
  let (result,token,line,block,slash,star,quoted,escaped) := s
  if line = true then pure (.yield (result,token,c != '\n',block,slash,star,quoted,escaped))
  else if block = true then pure (.yield (result,token,line,!(star && c == '/'),slash,c == '*',quoted,escaped))
  else if slash = true then do
    Relr.Elf.need (c == '*') "expected a version script comment"
    pure (.yield (result,token,line,true,false,false,quoted,escaped))
  else if escaped = true then pure (.yield (result,token.push c,line,block,slash,star,quoted,false))
  else if (c == '\\') = true then pure (.yield (result,token.push c,line,block,slash,star,quoted,true))
  else if (c == '\"') = true then do
    Relr.Elf.need (quoted || token.isEmpty) "unexpected quote in version pattern"
    if (!!quoted) = true then pure (.yield (token.push c :: result,"",line,block,slash,star,!quoted,escaped))
    else pure (.yield (result,token.push c,line,block,slash,star,!quoted,escaped))
  else if quoted = true then pure (.yield (result,token.push c,line,block,slash,star,quoted,escaped))
  else if (c.isWhitespace || "{}:;#/".toList.contains c) = true then
    let next := fun (result : List String) (token : String) =>
      if (c == '#') = true then pure (.yield (result,token,true,block,slash,star,quoted,escaped))
      else if (c == '/') = true then pure (.yield (result,token,line,block,true,star,quoted,escaped))
      else if (!c.isWhitespace) = true then pure (.yield (String.singleton c :: result,token,line,block,slash,star,quoted,escaped))
      else pure (.yield (result,token,line,block,slash,star,quoted,escaped))
    if (!token.isEmpty) = true then next (token :: result) "" else next result token
  else do
    Relr.Elf.need (c.isAlphanum || "_.$-*?[]!^".toList.contains c) "unsupported version script character"
    pure (.yield (result,token.push c,line,block,slash,star,quoted,escaped))

private def finish (s : Scan) : Except String (List String) := do
  Relr.Elf.need (!s.2.2.2.2.2.2.1 && !s.2.2.2.2.2.2.2) "unterminated quoted version pattern or escape"
  Relr.Elf.need (!s.2.2.2.1 && !s.2.2.2.2.1) "unterminated version script comment"
  if (!s.2.1.isEmpty) = true then pure (s.2.1 :: s.1).reverse else pure s.1.reverse

private theorem tokenize_scan (text : String) : VersionScript.tokenize text =
    (forIn text.toList (([],"",false,false,false,false,false,false) : Scan) scan >>= finish) := by
  rfl

/-- One turn of the loop. -/
private def run (cs : List Char) (s : Scan) : Except String (List String) := forIn cs s scan >>= finish

private theorem run_nil (s : Scan) : run [] s = finish s := rfl
private theorem run_cons {c : Char} {cs : List Char} {s t : Scan} (h : scan c s = .ok (.yield t)) : run (c :: cs) s = run cs t := by
  unfold run
  rw [List.forIn_cons,h]
  rfl
private theorem run_error {c : Char} {cs : List Char} {s : Scan} {e : String} (h : scan c s = .error e) : run (c :: cs) s = .error e := by
  unfold run
  rw [List.forIn_cons,h]
  rfl

/-- The words of `versionWords`, before they are strings. -/
def pieces (cs : List Char) : List (List Char) :=
  cs.foldr (fun c ws => if c.isWhitespace then [] :: ws else if "{}:;".toList.contains c then [] :: [c] :: ws else (c :: ws.headD []) :: ws.tail) [[]]

private theorem words_pieces (cs : List Char) : versionWords cs = ((pieces cs).filter (!·.isEmpty)).map String.ofList := rfl

/-- A letter of a word. -/
def Letter (c : Char) : Prop := c.isWhitespace = false ∧ "{}:;".toList.contains c = false

private theorem pieces_some : ∀ cs, pieces cs ≠ []
  | [] => by simp [pieces]
  | c :: cs => by
    show (if _ then _ else _) ≠ _
    split
    · simp
    · split <;> simp

private theorem pieces_letters : ∀ {w : List Char}, (∀ c ∈ w, Letter c) → ∀ cs, pieces (w ++ cs) = (w ++ (pieces cs).headD []) :: (pieces cs).tail
  | [], _, cs => by
    cases h : pieces cs with
    | nil => exact absurd h (pieces_some cs)
    | cons a l => simp [h]
  | c :: w, all, cs => by
    have here := all c (List.mem_cons_self ..)
    have rest := pieces_letters (fun d mem => all d (List.mem_cons_of_mem _ mem)) cs
    show (if _ then _ else _) = _
    rw [ite_eq_right (by simp [here.1]),ite_eq_right (by rw [here.2]; decide)]
    change (c :: (pieces (w ++ cs)).headD []) :: (pieces (w ++ cs)).tail = _
    rw [rest]
    rfl

/-- The words of a text that starts in the middle of one. -/
private theorem words_blank {w : List Char} (all : ∀ c ∈ w, Letter c) {c : Char} (blank : c.isWhitespace = true) (cs : List Char) :
    versionWords (w ++ c :: cs) = (if w = [] then [] else [String.ofList w]) ++ versionWords cs := by
  rw [words_pieces,words_pieces,pieces_letters all,show pieces (c :: cs) = [] :: pieces cs by show (if _ then _ else _) = _; rw [ite_eq_left blank]; rfl]
  cases w <;> simp

private theorem words_sign {w : List Char} (all : ∀ c ∈ w, Letter c) {c : Char} (blank : c.isWhitespace = false) (sign : "{}:;".toList.contains c = true) (cs : List Char) :
    versionWords (w ++ c :: cs) = (if w = [] then [] else [String.ofList w]) ++ String.singleton c :: versionWords cs := by
  rw [words_pieces,words_pieces,pieces_letters all,show pieces (c :: cs) = [] :: [c] :: pieces cs by
    show (if _ then _ else _) = _; rw [ite_eq_right (by simp [blank]),ite_eq_left sign]; rfl]
  have one : String.ofList [c] = String.singleton c := by apply String.toList_injective; simp
  cases w <;> simp [one]

private theorem words_end {w : List Char} (all : ∀ c ∈ w, Letter c) : versionWords w = if w = [] then [] else [String.ofList w] := by
  have := pieces_letters all []
  rw [List.append_nil] at this
  rw [words_pieces,this]
  cases w <;> simp [pieces]

/-- No quotes and escapes, which `readRules` refuses. -/
private def Plain (cs : List Char) : Prop := ∀ c ∈ cs, c ≠ '\"' ∧ c ≠ '\\'

private theorem uncommented_plain {c : Char} {cs : List Char} (slash : c ≠ '/') (hash : c ≠ '#') : uncommented (c :: cs) = c :: uncommented cs := by
  cases cs <;> simp [uncommented,slash,hash]

private theorem inside_skip {c : Char} {cs : List Char} (star : c ≠ '*') : uncommented.inside (c :: cs) = uncommented.inside cs := by
  cases cs <;> simp [uncommented.inside,star]

private theorem inside_star {c : Char} {cs : List Char} (slash : c ≠ '/') : uncommented.inside ('*' :: c :: cs) = uncommented.inside (c :: cs) := by
  simp [uncommented.inside,slash]

private theorem line_skip {c : Char} {cs : List Char} (stop : c ≠ '\n') : uncommented.line (c :: cs) = uncommented.line cs := by
  simp [uncommented.line,stop]

private theorem run_words : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    (∀ res tk star ts, (∀ c ∈ tk.toList, Letter c) → Plain (uncommented cs) → run cs (res,tk,false,false,false,star,false,false) = .ok ts →
      ts = res.reverse ++ versionWords (tk.toList ++ uncommented cs)) ∧
    (∀ res star ts, Plain (uncommented.line cs) → run cs (res,"",true,false,false,star,false,false) = .ok ts → ts = res.reverse ++ versionWords (uncommented.line cs)) ∧
    ∀ res star ts, Plain (uncommented.inside (if star = true then '*' :: cs else cs)) → run cs (res,"",false,true,false,star,false,false) = .ok ts →
      ts = res.reverse ++ versionWords (uncommented.inside (if star = true then '*' :: cs else cs))
  | n, [], _ => by
    refine ⟨fun res tk star ts letters _ ok => ?_,fun res star ts _ ok => ?_,fun res star ts _ ok => ?_⟩
    · rw [run_nil] at ok
      show ts = _ ++ versionWords (tk.toList ++ [])
      rw [List.append_nil,words_end letters]
      by_cases none_ : tk.toList = []
      · have : tk.isEmpty = true := by rw [String.isEmpty_iff]; exact String.toList_eq_nil_iff.mp none_
        simp only [finish,this,Relr.Elf.need] at ok
        cases ok
        simp [none_]
      · have : tk.isEmpty = false := by
          rw [Bool.eq_false_iff]; intro h; exact none_ (String.toList_eq_nil_iff.mpr (String.isEmpty_iff.mp h))
        simp only [finish,this,Relr.Elf.need] at ok
        cases ok
        simp [none_]
    · rw [run_nil] at ok; cases ok; simp [uncommented.line,versionWords]
    · rw [run_nil] at ok; cases ok
  | 0, _ :: _, le => absurd le (by simp)
  | n+1, c :: cs, le => by
    have le : cs.length ≤ n := by simpa using le
    obtain ⟨N,L,B⟩ := run_words n cs le
    refine ⟨fun res tk star ts letters plain ok => ?_,fun res star ts plain ok => ?_,fun res star ts plain ok => ?_⟩
    · -- The word so far ends here.
      have ended : ∀ {rest : List String}, (if tk.toList = [] then [] else [String.ofList tk.toList]) ++ rest = (if tk.isEmpty = true then [] else [tk]) ++ rest := by
        intro rest
        by_cases none_ : tk.toList = []
        · have : tk.isEmpty = true := by rw [String.isEmpty_iff]; exact String.toList_eq_nil_iff.mp none_
          simp [none_,this]
        · have : tk.isEmpty = false := by
            rw [Bool.eq_false_iff]; intro h; exact none_ (String.toList_eq_nil_iff.mpr (String.isEmpty_iff.mp h))
          simp [none_,this]
      by_cases hash : c = '#'
      · subst hash
        rw [run_cons (t := ((if tk.isEmpty = true then res else tk :: res),"",true,false,false,star,false,false)) (by
          cases e : tk.isEmpty
          · simp [scan,e]; rfl
          · have := String.isEmpty_iff.mp e; subst this; rfl)] at ok
        have eq : uncommented ('#' :: cs) = ' ' :: uncommented.line cs := by simp [uncommented]
        rw [eq] at plain ⊢
        rw [L _ _ _ (fun d mem => plain d (List.mem_cons_of_mem _ mem)) ok,words_blank letters (by decide),ended]
        cases tk.isEmpty <;> simp
      by_cases slash : c = '/'
      · subst slash
        rw [run_cons (t := ((if tk.isEmpty = true then res else tk :: res),"",false,false,true,star,false,false)) (by
          cases e : tk.isEmpty
          · simp [scan,e]; rfl
          · have := String.isEmpty_iff.mp e; subst this; rfl)] at ok
        cases cs with
        | nil => rw [run_nil] at ok; cases ok
        | cons d ds =>
          by_cases star_ : d = '*'
          · subst star_
            rw [run_cons (t := ((if tk.isEmpty = true then res else tk :: res),"",false,true,false,false,false,false)) rfl] at ok
            have eq : uncommented ('/' :: '*' :: ds) = ' ' :: uncommented.inside ds := by simp [uncommented]
            rw [eq] at plain ⊢
            rw [(run_words n ds (by simp at le; omega)).2.2 _ false _ (fun d mem => plain d (List.mem_cons_of_mem _ mem)) ok,words_blank letters (by decide),ended]
            cases tk.isEmpty <;> simp
          · rw [run_error (e := "expected a version script comment") (by simp [scan,Relr.Elf.need,star_]; rfl)] at ok
            cases ok
      rw [uncommented_plain slash hash] at plain ⊢
      obtain ⟨quote,escape⟩ := plain c (List.mem_cons_self ..)
      have plain : Plain (uncommented cs) := fun d mem => plain d (List.mem_cons_of_mem _ mem)
      by_cases blank : c.isWhitespace = true
      · rw [run_cons (t := ((if tk.isEmpty = true then res else tk :: res),"",false,false,false,star,false,false)) (by
          cases e : tk.isEmpty
          · simp [scan,e,quote,escape,blank,hash,slash]; rfl
          · have := String.isEmpty_iff.mp e; subst this; simp [scan,quote,escape,blank,hash,slash]; rfl)] at ok
        have := N _ "" _ _ (by simp) plain ok
        rw [this,words_blank letters blank,ended]
        cases tk.isEmpty <;> simp
      have blank : c.isWhitespace = false := by simpa using blank
      by_cases sign : "{}:;".toList.contains c = true
      · have within : "{}:;#/".toList.contains c = true := by simp at sign ⊢; rcases sign with h | h | h | h <;> simp [h]
        rw [run_cons (t := (String.singleton c :: (if tk.isEmpty = true then res else tk :: res),"",false,false,false,star,false,false)) (by
          cases e : tk.isEmpty
          · simp only [scan,e,quote,escape,blank,hash,slash,within,beq_iff_eq,Bool.false_eq_true,ite_false,Bool.or_true,ite_true,Bool.not_false]; rfl
          · have := String.isEmpty_iff.mp e; subst this
            simp only [scan,quote,escape,blank,hash,slash,within,beq_iff_eq,Bool.false_eq_true,ite_false,Bool.or_true,ite_true,Bool.not_false]; rfl)] at ok
        have := N _ "" _ _ (by simp) plain ok
        rw [this,words_sign letters blank sign,ended]
        cases tk.isEmpty <;> simp
      · have sign : "{}:;".toList.contains c = false := by simpa using sign
        have within : "{}:;#/".toList.contains c = false := by simp at sign ⊢; exact ⟨sign.1,sign.2.1,sign.2.2.1,sign.2.2.2,hash,slash⟩
        by_cases known : (c.isAlphanum || "_.$-*?[]!^".toList.contains c) = true
        · rw [run_cons (t := (res,tk.push c,false,false,false,star,false,false)) (by
            simp only [scan,quote,escape,blank,within,known,beq_iff_eq,Bool.false_eq_true,ite_false,Bool.or_false,Relr.Elf.need,ite_true]; rfl)] at ok
          have := N _ (tk.push c) _ _ (by
            intro d mem
            rw [String.toList_push,List.mem_append,List.mem_singleton] at mem
            rcases mem with mem | rfl
            · exact letters d mem
            · exact ⟨blank,sign⟩) plain ok
          rw [this,String.toList_push]
          simp
        · rw [run_error (e := "unsupported version script character") (by
            simp only [scan,quote,escape,blank,within,known,beq_iff_eq,Bool.false_eq_true,ite_false,Bool.or_false,Relr.Elf.need]; rfl)] at ok
          cases ok
    · rw [run_cons (t := (res,"",c != '\n',false,false,star,false,false)) rfl] at ok
      by_cases stop : c = '\n'
      · subst stop
        have eq : uncommented.line ('\n' :: cs) = uncommented cs := by simp [uncommented.line]
        rw [eq] at plain ⊢
        simpa using N _ "" _ _ (by simp) plain ok
      · rw [line_skip stop] at plain ⊢
        rw [show (c != '\n') = true by simp [stop]] at ok
        exact L _ _ _ plain ok
    · by_cases ends : star = true ∧ c = '/'
      · obtain ⟨rfl,rfl⟩ := ends
        rw [run_cons (t := (res,"",false,false,false,false,false,false)) rfl] at ok
        have eq : uncommented.inside ('*' :: '/' :: cs) = uncommented cs := by simp [uncommented.inside]
        simp only [ite_true,eq] at plain ⊢
        simpa using N _ "" _ _ (by simp) plain ok
      · have go : (star && c == '/') = false := by
          cases star
          · rfl
          · simp; exact fun h => ends ⟨rfl,h⟩
        rw [run_cons (t := (res,"",false,true,false,c == '*',false,false)) (by simp only [scan,go]; rfl)] at ok
        have same : uncommented.inside (if star = true then '*' :: c :: cs else c :: cs) = uncommented.inside (if (c == '*') = true then '*' :: cs else cs) := by
          have drop : uncommented.inside (if star = true then '*' :: c :: cs else c :: cs) = uncommented.inside (c :: cs) := by
            cases star
            · rfl
            · exact inside_star fun h => ends ⟨rfl,h⟩
          rw [drop]
          by_cases s : c = '*'
          · subst s; rfl
          · rw [ite_eq_right (by simpa using s)]; exact inside_skip s
        rw [same] at plain ⊢
        exact B _ _ _ plain ok

/-- Both read the same words from a script without quotes and escapes. -/
theorem same_words {text : String} {ts : List String} (ok : VersionScript.tokenize text = .ok ts) (plain : ∀ c ∈ uncommented text.toList, c ≠ '\"' ∧ c ≠ '\\') :
    ts = versionWords (uncommented text.toList) := by
  rw [tokenize_scan] at ok
  simpa using (run_words _ _ (Nat.le_refl _)).1 [] "" false ts (by simp) plain ok

end Short
