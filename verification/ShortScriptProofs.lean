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
  cases cs <;> simp [uncommented,slash]

private theorem inside_skip {c : Char} {cs : List Char} (star : c ≠ '*') : uncommented.inside (c :: cs) = uncommented.inside cs := by
  cases cs <;> simp [uncommented.inside,star]

private theorem inside_star {c : Char} {cs : List Char} (slash : c ≠ '/') : uncommented.inside ('*' :: c :: cs) = uncommented.inside (c :: cs) := by
  simp [uncommented.inside,slash]

private theorem line_skip {c : Char} {cs : List Char} (stop : c ≠ '\n') : uncommented.line (c :: cs) = uncommented.line cs := by
  simp [uncommented.line]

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

/-! ## Lines -/

/-- A word without a character that `readRules` refuses. -/
def PlainWord (w : String) : Prop := ∀ c ∈ w.toList, c ≠ '\"' ∧ c ≠ '[' ∧ c ≠ '\\' ∧ c.toNat < 128

private theorem ascii_same {w : String} (simple : PlainWord w) : LinkReference.Dynamic.ascii w = Short.ascii w := by
  show w.toByteArray.data.toList.map UInt8.toNat = w.toList.map Char.toNat
  rw [← String.utf8Encode_toList]
  have all : ∀ c ∈ w.toList, c.toNat < 128 := fun c mem => (simple c mem).2.2.2
  generalize w.toList = cs at all
  have one : ∀ c : Char, c.toNat < 128 → String.utf8EncodeChar c = [c.val.toUInt8] := fun c lt => String.utf8EncodeChar_eq_singleton (by
    have : c.val ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; have : c.val.toNat < 128 := lt; exact Nat.le_of_lt_succ this
    simp [Char.utf8Size,this])
  have flat : cs.flatMap String.utf8EncodeChar = cs.map fun c => c.val.toUInt8 := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons,one c (all c (List.mem_cons_self ..)),ih fun d mem => all d (List.mem_cons_of_mem _ mem)]; rfl
  unfold List.utf8Encode
  rw [flat]
  simp only [List.data_toByteArray,List.toList_toArray,List.map_map]
  apply List.map_congr_left
  intro c mem
  have := all c mem
  show c.val.toUInt8.toNat = c.val.toNat
  rw [UInt32.toNat_toUInt8]
  exact Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))

/-- A pattern as the Lean linker keeps it. -/
def atomOf (c : Nat) : Relr.Dynamic.Script.Glob.Atom := if c = 42 then .star else if c = 63 then .one else .literal (Char.ofNat c)
def patternOf (p : Name) : VersionPattern := if p.any (fun c => c == 42 || c == 63) then .glob (p.map atomOf) else .literal p
def ruleOf (r : Rule) : VersionRule := ⟨r.version,r.hides,patternOf r.pattern⟩

private theorem atoms_same : ∀ {cs : List Char} {k : Nat}, cs.length ≤ k → (∀ c ∈ cs, c ≠ '[' ∧ c ≠ '\\') →
    VersionPattern.atoms false k cs = .ok (cs.map fun c => if c = '*' then .star else if c = '?' then .one else .literal c)
  | [], 0, _, _ => rfl
  | [], _+1, _, _ => rfl
  | _ :: _, 0, le, _ => absurd le (by simp)
  | c :: cs, k+1, le, all => by
    have ih := atoms_same (cs := cs) (k := k) (by simpa using le) fun d mem => all d (List.mem_cons_of_mem _ mem)
    obtain ⟨set,escape⟩ := all c (List.mem_cons_self ..)
    by_cases star : c = '*'
    · subst star; simp only [VersionPattern.atoms,ih]; rfl
    by_cases one : c = '?'
    · subst one; simp only [VersionPattern.atoms,ih]; rfl
    rw [VersionPattern.atoms.eq_def]
    split <;> simp_all <;> rfl

private theorem char_nat (c : Char) : Char.ofNat c.toNat = c := Char.ofNat_toNat c

private theorem unescape_plain : ∀ {cs : List Char}, '\\' ∉ cs →
    VersionPattern.unescape cs = if cs.any (['*','?','['].contains ·) then none else some cs
  | [], _ => rfl
  | c :: cs, plain => by
    have ih := unescape_plain fun mem => plain (List.mem_cons_of_mem _ mem)
    have : c ≠ '\\' := fun eq => plain (eq ▸ List.mem_cons_self ..)
    rw [VersionPattern.unescape.eq_def]
    split
    · rename_i h; cases h
    · rename_i h; exact absurd (List.cons.inj h).1 this
    · rename_i h; exact absurd (List.cons.inj h).1 this
    · rename_i _ _ h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rw [List.any_cons,ih]
      cases (['*','?','['].contains c) <;> cases (cs.any (['*','?','['].contains ·)) <;> rfl

private theorem pattern_same {v : Name} {hidden : Bool} {w : String} {r : VersionRule} (simple : PlainWord w) (ok : VersionScript.pattern false v hidden w = .ok r) :
    r = ruleOf ⟨v,hidden,Short.ascii w⟩ := by
  unfold VersionScript.pattern at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  have quoted : w.startsWith "\"" = false := by
    rw [Bool.eq_false_iff]
    intro yes
    obtain ⟨rest,eq⟩ := String.startsWith_string_iff.mp yes
    have := simple '\"' (by rw [← eq]; simp)
    exact this.1 rfl
  simp only [quoted,Bool.false_eq_true,ite_false,ascii_same simple] at ok
  obtain ⟨p,parsed,ok⟩ := bind_ok.mp ok
  cases ok
  unfold ruleOf
  congr 1
  unfold VersionPattern.parse at parsed
  obtain ⟨_,_,parsed⟩ := bind_ok.mp parsed
  have chars : VersionPattern.chars (Short.ascii w) = w.toList := by
    unfold VersionPattern.chars Short.ascii
    rw [List.map_map,show Char.ofNat ∘ Char.toNat = id from funext char_nat,List.map_id]
  rw [chars] at parsed
  have wild : (w.toList.any fun c => ['*','?','['].contains c) = (Short.ascii w).any fun c => c == 42 || c == 63 := by
    unfold Short.ascii
    rw [List.any_map,Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    refine exists_congr fun c => and_congr_right fun mem => ?_
    have set := (simple c mem).2.1
    have inj : ∀ d : Char, c = d ↔ c.toNat = d.toNat := fun d => ⟨congrArg _,fun h => by rw [← char_nat c,h,char_nat]⟩
    simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,set,or_false,Function.comp,inj]
    rfl
  have escape : '\\' ∉ w.toList := fun mem => (simple _ mem).2.2.1 rfl
  have either : (w.toList.any fun c => ['*','?','[','\\'].contains c) = (Short.ascii w).any fun c => c == 42 || c == 63 := by
    rw [← wild,Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    refine exists_congr fun c => and_congr_right fun mem => ?_
    have : c ≠ '\\' := (simple c mem).2.2.1
    simp [this]
  dsimp only at parsed
  rw [either,unescape_plain escape,wild] at parsed
  unfold patternOf
  cases some_ : (Short.ascii w).any fun c => c == 42 || c == 63 with
  | false => rw [some_] at parsed; simp at parsed; cases parsed; rfl
  | true =>
    rw [some_] at parsed
    simp only [Bool.not_true,Bool.not_false,Bool.and_true,Bool.or_false,Bool.false_eq_true,ite_false,ite_true] at parsed ⊢
    obtain ⟨as,made,parsed⟩ := bind_ok.mp parsed
    cases parsed
    rw [atoms_same (Nat.le_refl _) fun c mem => ⟨(simple c mem).2.1,(simple c mem).2.2.1⟩] at made
    cases made
    congr 1
    unfold Short.ascii
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    have inj : ∀ d : Char, c = d ↔ c.toNat = d.toNat := fun d => ⟨congrArg _,fun h => by rw [← char_nat c,h,char_nat]⟩
    simp only [Function.comp,atomOf,char_nat,inj]
    rfl

private theorem rules_line {v : Name} {hidden : Bool} {pat : String} {rest : List String} (sem : pat ≠ ";") : rulesIn v hidden (pat :: ";" :: rest) =
    if ["extern",":","{"].contains pat then none else (rulesIn v hidden rest).map (⟨v,hidden,Short.ascii pat⟩ :: ·) := by
  have blank : rulesIn v hidden (";" :: rest) = rulesIn v hidden rest := by rw [rulesIn]
  rw [← blank,rulesIn.eq_def]
  split
  · rename_i h; cases h
  · rename_i h; simp at h
  · rename_i h; simp at h
  · rename_i h; simp only [List.cons.injEq] at h; exact absurd h.1 sem
  · rename_i h; simp only [List.cons.injEq] at h; obtain ⟨rfl,rfl⟩ := h; rfl

/-- Both read the same lines from a part. What is local comes last. -/
private theorem body_same (v : Name) : ∀ (n : Nat) (ws : List String) (hidden : Bool) (es : List VersionRule) (rs : List Rule), ws.length ≤ n → (∀ w ∈ ws, PlainWord w) →
    VersionScript.body false v hidden ws = .ok es → rulesIn v hidden ws = some rs →
    es = rs.map ruleOf ∧ (hidden = true → ∀ r ∈ rs, r.hides = true) ∧ rs.Pairwise fun p q => p.hides = true → q.hides = true := by
  intro n
  induction n with
  | zero =>
    intro ws hidden es rs le _ ok ok2
    have : ws = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    cases ok
    rw [rulesIn] at ok2; cases ok2
    simp
  | succ n ih =>
    intro ws hidden es rs le simple ok ok2
    rw [VersionScript.body.eq_def] at ok
    split at ok
    · cases ok
      rw [rulesIn] at ok2; cases ok2
      simp
    · rename_i rest
      rw [rulesIn] at ok2
      cases hidden with
      | true => simp at ok2
      | false =>
        simp only [Bool.false_eq_true,ite_false] at ok2
        exact ih rest false es rs (by simp at le; omega) (fun w mem => simple w (by simp [mem])) ok ok2
    · rename_i rest
      rw [rulesIn] at ok2
      obtain ⟨a,b,c⟩ := ih rest true es rs (by simp at le; omega) (fun w mem => simple w (by simp [mem])) ok ok2
      exact ⟨a,fun _ => b rfl,c⟩
    · rename_i pat rest
      obtain ⟨r,one,ok⟩ := bind_ok.mp ok
      obtain ⟨more,tail,ok⟩ := bind_ok.mp ok
      cases ok
      have sem : pat ≠ ";" := by
        intro h; subst h
        unfold VersionScript.pattern at one
        obtain ⟨_,no,_⟩ := bind_ok.mp one
        cases no
      have same := pattern_same (simple pat (List.mem_cons_self ..)) one
      have shape : rulesIn v hidden (pat :: ";" :: rest) = if ["extern",":","{"].contains pat then none else
          (rulesIn v hidden rest).map (⟨v,hidden,Short.ascii pat⟩ :: ·) := rules_line sem
      rw [shape] at ok2
      split at ok2
      · cases ok2
      · obtain ⟨rs2,tail2,rfl⟩ := Option.map_eq_some_iff.mp ok2
        obtain ⟨a,b,c⟩ := ih rest hidden more rs2 (by simp at le; omega) (fun w mem => simple w (by simp [mem])) tail tail2
        refine ⟨by rw [same,a]; rfl,fun h r mem => ?_,List.pairwise_cons.mpr ⟨fun q mem h => b h q mem,c⟩⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact h
        · exact b h r mem
    · rename_i pat
      obtain ⟨r,one,ok⟩ := bind_ok.mp ok
      cases ok
      have sem : pat ≠ ";" := by
        intro h; subst h
        unfold VersionScript.pattern at one
        obtain ⟨_,no,_⟩ := bind_ok.mp one
        cases no
      have same := pattern_same (simple pat (List.mem_cons_self ..)) one
      have shape : rulesIn v hidden [pat] = if ["extern",":","{"].contains pat then none else some [⟨v,hidden,Short.ascii pat⟩] := by
        rw [rulesIn.eq_def]
        split <;> simp_all [rulesIn]
      rw [shape] at ok2
      split at ok2
      · cases ok2
      · cases ok2
        exact ⟨by rw [same]; rfl,fun h r mem => by rw [List.mem_singleton.mp mem]; exact h,by simp⟩
    · cases ok

/-! ## Parts -/

private theorem linkage_same : ∀ (n : Nat) (ts us : List String), ts.length ≤ n → (∀ w ∈ ts, PlainWord w) → VersionScript.linkage ts = .ok us → us = ts := by
  intro n
  induction n with
  | zero =>
    intro ts us le _ ok
    have : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [VersionScript.linkage] at ok; cases ok; rfl
  | succ n ih =>
    intro ts us le simple ok
    rw [VersionScript.linkage.eq_def] at ok
    split at ok
    · cases ok; rfl
    · rename_i lang rest
      obtain ⟨_,c,_⟩ := bind_ok.mp ok
      have : (lang == "\"C\"") = true := by
        cases h : lang == "\"C\"" with
        | true => rfl
        | false => rw [h] at c; cases c
      have : lang = "\"C\"" := beq_iff_eq.mp this
      have := simple lang (by simp) '\"' (by rw [this]; decide)
      exact absurd rfl this.1
    · rename_i w ws _
      obtain ⟨vs,rest,ok⟩ := bind_ok.mp ok
      cases ok
      rw [ih ws vs (by simp at le; omega) (fun w mem => simple w (List.mem_cons_of_mem _ mem)) rest]

private theorem sorted_same : ∀ {rs : List Rule}, (rs.Pairwise fun p q => p.hides = true → q.hides = true) →
    (rs.map ruleOf).filter (not ∘ VersionRule.hidden) ++ (rs.map ruleOf).filter VersionRule.hidden = rs.map ruleOf
  | [], _ => rfl
  | r :: rs, sorted => by
    obtain ⟨last,sorted⟩ := List.pairwise_cons.mp sorted
    have ih := sorted_same sorted
    by_cases hides : r.hides = true
    · have all : ∀ q ∈ (r :: rs).map ruleOf, q.hidden = true := by
        intro q mem
        obtain ⟨p,mem,same⟩ := List.mem_map.mp mem
        rw [← same]
        rcases List.mem_cons.mp mem with first | mem
        · rw [first]; exact hides
        · exact last p mem hides
      rw [List.filter_eq_self.mpr all,List.filter_eq_nil_iff.mpr (fun q mem => by simp [all q mem])]
      rfl
    · have open_ : (ruleOf r).hidden = false := by simpa [ruleOf] using hides
      rw [List.map_cons,List.filter_cons,List.filter_cons]
      simp only [Function.comp,open_,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,List.cons_append]
      exact congrArg _ ih

private theorem pieces_mem : ∀ {cs w : List Char}, w ∈ pieces cs → ∀ c ∈ w, c ∈ cs
  | [], w, mem, c, there => by
    have : w = [] := by simpa [pieces] using mem
    rw [this] at there; cases there
  | d :: cs, w, mem, c, there => by
    have mem : w ∈ (if d.isWhitespace then [] :: pieces cs else if "{}:;".toList.contains d then [] :: [d] :: pieces cs else (d :: (pieces cs).headD []) :: (pieces cs).tail) := mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · cases there
      · exact List.mem_cons_of_mem _ (pieces_mem mem c there)
    · split at mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · cases there
        · rcases List.mem_cons.mp mem with rfl | mem
          · rw [List.mem_singleton.mp there]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (pieces_mem mem c there)
      · cases h : pieces cs with
        | nil => exact absurd h (pieces_some cs)
        | cons a l =>
          rw [h] at mem
          rcases List.mem_cons.mp mem with rfl | mem
          · rcases List.mem_cons.mp there with rfl | there
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (pieces_mem (by rw [h]; exact List.mem_cons_self ..) c there)
          · exact List.mem_cons_of_mem _ (pieces_mem (by rw [h]; exact List.mem_cons_of_mem _ mem) c there)

/-- What a part has behind its name. -/
private theorem part_same {v : Name} {rest tail after : List String} {es : List VersionRule} {fuel : Nat} {rs : List Rule} (simple : ∀ w ∈ rest, PlainWord w)
    (close : rest.drop (rest.takeWhile (· != "}")).length = "}" :: tail) (stop : tail.drop (tail.takeWhile (· != ";")).length = ";" :: after)
    (ok : VersionScript.body false v false (rest.takeWhile (· != "}")) = .ok es)
    (ok2 : (do
      let body := rest.takeWhile (· != "}")
      return (← rulesIn v false body) ++ (← rules fuel (((rest.drop body.length).dropWhile (· != ";")).drop 1))) = some rs) :
    ∃ here more, rs = here ++ more ∧ rules fuel after = some more ∧ (es.partition VersionRule.hidden).2 ++ (es.partition VersionRule.hidden).1 = here.map ruleOf := by
  have cut : ∀ l : List String, l.drop (l.takeWhile (· != ";")).length = l.dropWhile (· != ";") := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.takeWhile_cons,List.dropWhile_cons]
      split
      · simpa using ih
      · rfl
  dsimp only at ok2
  rw [close,List.dropWhile_cons,ite_eq_left (by decide : ("}" != ";") = true),← cut,stop] at ok2
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,List.drop_succ_cons,List.drop_zero] at ok2
  obtain ⟨here,first,more,second,rfl⟩ := ok2
  obtain ⟨rfl,_,sorted⟩ := body_same v _ _ _ _ _ (Nat.le_refl _) (fun w mem => simple w (List.takeWhile_subset _ mem)) ok first
  refine ⟨here,more,rfl,second,?_⟩
  rw [List.partition_eq_filter_filter]
  exact sorted_same sorted

/-- Both read the same rules from a version script. -/
theorem same_rules {text : String} {s : VersionScript} {rs : List Rule} (ok : VersionScript.parse text false = .ok s)
    (plain : ∀ c ∈ uncommented text.toList, c ≠ '\"' ∧ c ≠ '[' ∧ c ≠ '\\' ∧ c.toNat < 128)
    (ok2 : let ws := versionWords (uncommented text.toList); rules ws.length ws = some rs) : s.rules = rs.map ruleOf ∧ s.active = true ∧ s.lld = false := by
  unfold VersionScript.parse VersionScript.ofTokens at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at ok
  obtain ⟨ts,words,ok⟩ := bind_ok.mp ok
  have words := same_words words fun c mem => ⟨(plain c mem).1,(plain c mem).2.2.1⟩
  have simple : ∀ w ∈ ts, PlainWord w := by
    intro w mem c there
    rw [words,words_pieces] at mem
    obtain ⟨p,inner,rfl⟩ := List.mem_map.mp mem
    exact plain c (pieces_mem (List.mem_filter.mp inner).1 c (by simpa using there))
  obtain ⟨us,linked,ok'⟩ := bind_ok.mp ok
  clear ok
  have linked := linkage_same _ _ _ (Nat.le_refl _) simple linked
  subst linked
  dsimp only at ok2
  rw [← words] at ok2
  clear words
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok'
  obtain ⟨⟨last,nodes,rls,texts⟩,loop,ok⟩ := bind_ok.mp ok
  obtain ⟨_,done,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  have ok := Except.ok.inj ok
  subst ok
  refine ⟨?_,rfl,rfl⟩
  let I : Nat → (List String × List VersionNode × List (List VersionRule) × List (List VersionRule × List String)) → Prop := fun _ s => (∀ w ∈ s.1, PlainWord w) ∧
    ∃ here more fuel, rs = here ++ more ∧ rules fuel s.1 = some more ∧ s.2.2.1.reverse.flatten = here.map ruleOf
  have inv : I (us.count "}") (last,nodes,rls,texts) := by
    refine loop_ok (I := I) (stop := us.count "}") ?_ (us.count "}") 0 _ _ (Nat.zero_add _) ⟨simple,[],rs,us.length,rfl,ok2,rfl⟩ loop
    rintro i ⟨toks,ns,acc,seen⟩ res _ ⟨simple,here,more,fuel,rfl,left,kept⟩ ok
    dsimp only at simple left kept ok
    -- One part, whatever its name is.
    have step : ∀ {v : Name} {rest tail after : List String} {es : List VersionRule} {f : Nat} (ns' : List VersionNode) (seen' : List (List VersionRule × List String)), (∀ w ∈ rest, PlainWord w) →
        (do
          let body := rest.takeWhile (· != "}")
          return (← rulesIn v false body) ++ (← rules f (((rest.drop body.length).dropWhile (· != ";")).drop 1))) = some more →
        rest.drop (rest.takeWhile (· != "}")).length = "}" :: tail → tail.drop (tail.takeWhile (· != ";")).length = ";" :: after →
        VersionScript.body false v false (rest.takeWhile (· != "}")) = .ok es →
        I (i+1) (after,ns',((es.partition VersionRule.hidden).2 ++ (es.partition VersionRule.hidden).1) :: acc,seen') := by
      intro v rest tail after es f ns' seen' simple left close stop ok
      obtain ⟨now,later,rfl,left,same⟩ := part_same simple close stop ok left
      refine ⟨fun w mem => simple w ?_,here ++ now,later,f,by simp,left,?_⟩
      · refine List.drop_subset _ _ (by rw [close]; exact List.mem_cons_of_mem _ (List.drop_subset _ _ (by rw [stop]; exact List.mem_cons_of_mem _ mem)))
      · dsimp only
        rw [List.reverse_cons,List.flatten_append,kept,List.map_append]
        simp [← same]
    split at ok
    · rename_i rest
      cases fuel with
      | zero => simp [rules] at left
      | succ f =>
        rw [rules] at left
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨x,made,ok⟩ := bind_ok.mp ok
        cases made
        dsimp only at ok
        split at ok
        · rename_i tail close
          split at ok
          · rename_i after stop
            obtain ⟨_,_,ok⟩ := bind_ok.mp ok
            obtain ⟨es,lines,ok⟩ := bind_ok.mp ok
            obtain ⟨_,_,ok⟩ := bind_ok.mp ok
            cases ok
            exact ⟨_,rfl,step _ _ (fun w mem => simple w (List.mem_cons_of_mem _ mem)) left close stop lines⟩
          · cases ok
        · cases ok
    · rename_i name rest no
      cases fuel with
      | zero => simp [rules] at left
      | succ f =>
        rw [rules] at left
        rotate_left
        · exact no
        obtain ⟨_,_,ok⟩ := bind_ok.mp ok
        obtain ⟨x,made,ok⟩ := bind_ok.mp ok
        cases made
        dsimp only at ok
        have named := ascii_same (simple name (List.mem_cons_self ..))
        split at ok
        · rename_i tail close
          split at ok
          · rename_i after stop
            obtain ⟨_,_,ok⟩ := bind_ok.mp ok
            obtain ⟨es,lines,ok⟩ := bind_ok.mp ok
            rw [named] at lines
            have done : ∀ ns' seen', I (i+1) (after,ns',((es.partition VersionRule.hidden).2 ++ (es.partition VersionRule.hidden).1) :: acc,seen') := fun ns' seen' =>
              step ns' seen' (fun w mem => simple w (by simp [mem])) left close stop lines
            split at ok
            · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
              cases ok
              exact ⟨_,rfl,done _ _⟩
            · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
              obtain ⟨_,_,ok⟩ := bind_ok.mp ok
              obtain ⟨_,_,ok⟩ := bind_ok.mp ok
              cases ok
              exact ⟨_,rfl,done _ _⟩
          · cases ok
        · cases ok
    · cases ok
  obtain ⟨_,here,more,fuel,rfl,left,kept⟩ := inv
  have empty : last = [] := by
    cases last with
    | nil => rfl
    | cons a l => cases done
  subst empty
  have : more = [] := by cases fuel <;> (rw [rules] at left; exact (Option.some.inj left).symm)
  subst this
  simpa using kept

/-! ## The rule for a name -/

/-- A name without the two signs of patterns. No compiler makes others. -/
def PlainName (n : Name) : Prop := ∀ c ∈ n, c ≠ 42 ∧ c ≠ 63 ∧ c < 128

private theorem fits_star (p : Name) : ∀ n : Name, fits (42 :: p) n = true ↔ ∃ pre rest, n = pre ++ rest ∧ fits p rest = true
  | [] => by
    rw [fits]
    exact ⟨fun h => ⟨[],[],rfl,h⟩,fun ⟨pre,rest,same,h⟩ => by
      obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp same.symm; exact h⟩
  | c :: n => by
    rw [fits,Bool.or_eq_true,fits_star p n]
    constructor
    · rintro (h | ⟨pre,rest,rfl,h⟩)
      · exact ⟨[],_,rfl,h⟩
      · exact ⟨c :: pre,rest,rfl,h⟩
    · rintro ⟨pre,rest,same,h⟩
      cases pre with
      | nil => exact .inl (by rw [show c :: n = rest from same]; exact h)
      | cons d pre =>
        simp only [List.cons_append,List.cons.injEq] at same
        exact .inr ⟨pre,rest,same.2,h⟩

private theorem fits_other {q : Nat} (star : q ≠ 42) (p : Name) (c : Nat) (n : Name) : fits (q :: p) (c :: n) = ((q == 63 || q == c) && fits p n) := by
  rw [fits.eq_def]
  split <;> simp_all

private theorem fits_empty {q : Nat} (star : q ≠ 42) (p : Name) : fits (q :: p) [] = false := by
  rw [fits.eq_def]
  split <;> simp_all

private theorem small_char {a b : Nat} (ha : a < 128) (hb : b < 128) : Char.ofNat a = Char.ofNat b ↔ a = b := by
  constructor
  · intro h
    have all : ∀ a < 128, (Char.ofNat a).toNat = a := by decide
    have := congrArg Char.toNat h
    rwa [all a ha,all b hb] at this
  · rintro rfl; rfl

private theorem language_fits : ∀ (p n : Name), (∀ c ∈ p, c < 128) → (∀ c ∈ n, c < 128) →
    (Relr.Dynamic.Script.Glob.Language (p.map atomOf) (n.map Char.ofNat) ↔ fits p n = true)
  | [], [], _, _ => by simp [Relr.Dynamic.Script.Glob.Language,fits]
  | [], c :: n, _, _ => by simp [Relr.Dynamic.Script.Glob.Language,fits]
  | q :: p, n, hp, hn => by
    have hq := hp q (List.mem_cons_self ..)
    have tail := fun c mem => hp c (List.mem_cons_of_mem q mem)
    rw [List.map_cons,Relr.Dynamic.Script.Glob.Language]
    by_cases star : q = 42
    · subst star
      rw [ite_eq_left (by rfl),fits_star]
      constructor
      · rintro ⟨pre,rest,same,h⟩
        obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp same
        exact ⟨a,b,rfl,(language_fits p b tail fun c mem => hn c (List.mem_append_right _ mem)).mp h⟩
      · rintro ⟨pre,rest,rfl,h⟩
        exact ⟨_,_,List.map_append,(language_fits p rest tail fun c mem => hn c (List.mem_append_right _ mem)).mpr h⟩
    · have kind : atomOf q = if q = 63 then .one else .literal (Char.ofNat q) := by unfold atomOf; rw [ite_eq_right star]
      rw [ite_eq_right (by rw [kind]; split <;> simp)]
      cases n with
      | nil => rw [fits_empty star]; simp
      | cons c n =>
        have hc := hn c (List.mem_cons_self ..)
        have ih := language_fits p n tail fun d mem => hn d (List.mem_cons_of_mem _ mem)
        rw [fits_other star,Bool.and_eq_true,← ih,List.map_cons]
        constructor
        · rintro ⟨d,ds,same,ok,h⟩
          simp only [List.cons.injEq] at same
          obtain ⟨rfl,rfl⟩ := same
          refine ⟨?_,h⟩
          rw [kind] at ok
          split at ok
          · rename_i one; simp [one]
          · have : Char.ofNat q = Char.ofNat c := by simpa [Relr.Dynamic.Script.Glob.Atom.accepts] using ok
            simp [(small_char hq hc).mp this]
        · rintro ⟨ok,h⟩
          refine ⟨_,_,rfl,?_,h⟩
          rw [kind]
          split
          · rfl
          · rename_i one
            have : q = c := by simpa [one] using ok
            simp [Relr.Dynamic.Script.Glob.Atom.accepts,this]

/-- Without the two signs, a pattern only fits itself. -/
private theorem fits_plain : ∀ (p n : Name), (∀ c ∈ p, c ≠ 42 ∧ c ≠ 63) → (fits p n = true ↔ p = n)
  | [], [], _ => by simp [fits]
  | [], _ :: _, _ => by simp [fits]
  | q :: p, [], h => by rw [fits_empty (h q (List.mem_cons_self ..)).1]; simp
  | q :: p, c :: n, h => by
    obtain ⟨a,b⟩ := h q (List.mem_cons_self ..)
    rw [fits_other a,Bool.and_eq_true,fits_plain p n fun d mem => h d (List.mem_cons_of_mem _ mem)]
    simp [b]

private theorem rule_matches {r : Rule} (small : ∀ c ∈ r.pattern, c < 128) {n : Name} (plainly : PlainName n) : (ruleOf r).matchesName n = fits r.pattern n := by
  unfold VersionRule.matchesName ruleOf patternOf
  dsimp only
  split
  · rw [Bool.eq_iff_iff]
    unfold VersionPattern.test VersionPattern.testWith VersionPattern.chars
    dsimp only
    rw [Relr.Dynamic.Script.Glob.accept_iff]
    exact language_fits _ _ small fun c mem => (plainly c mem).2.2
  · rename_i plain
    rw [Bool.eq_iff_iff]
    unfold VersionPattern.test VersionPattern.testWith
    dsimp only
    rw [beq_iff_eq,fits_plain]
    intro c mem
    simp only [List.any_eq_true,Bool.or_eq_true,beq_iff_eq,not_exists,not_and,not_or] at plain
    exact plain c mem

private theorem rule_exact {r : Rule} {n : Name} (plainly : PlainName n) (fit : fits r.pattern n = true) : (ruleOf r).exact = (r.pattern == n) := by
  unfold VersionRule.exact ruleOf patternOf
  dsimp only
  split
  · rename_i p same
    split at same
    · cases same
    · rename_i plain
      cases same
      refine (beq_iff_eq.mpr ((fits_plain _ _ ?_).mp fit)).symm
      intro c mem
      simp only [List.any_eq_true,Bool.or_eq_true,beq_iff_eq,not_exists,not_and,not_or] at plain
      exact plain c mem
  · rename_i same
    split at same <;> cases same
  · rename_i as same
    split at same
    · rename_i signs
      symm
      rw [beq_eq_false_iff_ne]
      rintro rfl
      obtain ⟨c,mem,sign⟩ := List.any_eq_true.mp signs
      have := plainly c mem
      simp only [Bool.or_eq_true,beq_iff_eq] at sign
      omega
    · cases same
  · rename_i same
    split at same <;> cases same

private theorem rule_star {r : Rule} : (ruleOf r).star = (r.pattern == [42]) := by
  rw [VersionRule.star_eq (by unfold ruleOf patternOf; dsimp only; split <;> rfl)]
  unfold ruleOf patternOf
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  dsimp only
  constructor
  · intro h
    split at h
    · simp only [VersionPattern.glob.injEq] at h
      obtain ⟨c,rest,same,one,none_⟩ := List.map_eq_cons_iff.mp h
      rw [same,List.map_eq_nil_iff.mp none_]
      unfold atomOf at one
      split at one
      · rename_i e; rw [e]
      · split at one <;> cases one
    · cases h
  · intro h
    rw [h]
    rfl

private theorem last_same (rs : List Rule) : (((rs.map ruleOf).filter (!·.hidden)).getLast?.or (rs.map ruleOf).getLast?) = ((rs.filter (!·.hides)).getLast?.or rs.getLast?).map ruleOf := by
  rw [List.filter_map,List.getLast?_map,List.getLast?_map,Option.map_or]
  rfl

/-- Both choose the same rule. -/
theorem choose_same {rs : List Rule} (small : ∀ r ∈ rs, ∀ c ∈ r.pattern, c < 128) {n : Name} (plainly : PlainName n) :
    VersionScript.choose ((rs.map ruleOf).filter (·.matchesName n)) false = (ruleFor rs n).map ruleOf := by
  have kept : (rs.map ruleOf).filter (·.matchesName n) = (rs.filter (fits ·.pattern n)).map ruleOf := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun r mem => rule_matches (small r mem) plainly
  rw [kept]
  unfold ruleFor VersionScript.choose
  dsimp only
  have fit : ∀ r ∈ rs.filter (fits ·.pattern n), fits r.pattern n = true := fun r mem => (List.mem_filter.mp mem).2
  generalize rs.filter (fits ·.pattern n) = all at fit
  have exact_ : (all.map ruleOf).find? VersionRule.exact = (all.find? (·.pattern == n)).map ruleOf := by
    rw [List.find?_map]
    congr 1
    exact find_same fun r mem => rule_exact plainly (fit r mem)
  have part : ∀ s : Bool, (all.map ruleOf).filter (fun r => r.star == s) = (all.filter fun r => (r.pattern == [42]) == s).map ruleOf := by
    intro s
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun r _ => by simp only [Function.comp,rule_star]
  simp only [exact_,part,Bool.false_eq_true,ite_false,last_same]
  rw [← Option.map_or,← Option.map_or]
  congr 2
  have some_ : (all.filter fun r => (r.pattern == [42]) == false) = all.filter (·.pattern != [42]) := List.filter_congr fun r _ => by
    cases h : r.pattern == [42] <;> simp [bne,h]
  rw [some_]
  by_cases none_ : all.filter (·.pattern != [42]) = []
  · have : (all.filter fun r => (r.pattern == [42]) == true) = all := List.filter_eq_self.mpr fun r mem => by
      have := List.filter_eq_nil_iff.mp none_ r mem
      simpa using this
    rw [this]
  · obtain ⟨r,last⟩ : ∃ r, (all.filter (·.pattern != [42])).getLast? = some r := by
      cases h : (all.filter (·.pattern != [42])).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) none_
      | some r => exact ⟨r,rfl⟩
    rw [last]
    cases ((all.filter (·.pattern != [42])).filter (!·.hides)).getLast? <;> simp

private theorem lines_small (v : Name) : ∀ (n : Nat) (ws : List String) (hidden : Bool) (rs : List Rule), ws.length ≤ n → (∀ w ∈ ws, PlainWord w) → rulesIn v hidden ws = some rs →
    ∀ r ∈ rs, ∀ c ∈ r.pattern, c < 128 := by
  intro n
  induction n with
  | zero =>
    intro ws hidden rs le _ ok
    have : ws = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [rulesIn] at ok; cases ok
    simp
  | succ n ih =>
    intro ws hidden rs le simple ok
    rw [rulesIn.eq_def] at ok
    split at ok
    · cases ok; simp
    · split at ok
      · cases ok
      · exact ih _ _ _ (by simp at le; omega) (fun w mem => simple w (by simp [mem])) ok
    · exact ih _ _ _ (by simp at le; omega) (fun w mem => simple w (by simp [mem])) ok
    · exact ih _ _ _ (by simp at le; omega) (fun w mem => simple w (by simp [mem])) ok
    · split at ok
      · cases ok
      · obtain ⟨more,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
        intro r mem c there
        rcases List.mem_cons.mp mem with rfl | mem
        · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp there
          exact (simple _ (List.mem_cons_self ..) d mem).2.2.2
        · exact ih _ _ _ (by simp at le; omega) (fun w mem => simple w (by simp [mem])) tail r mem c there

private theorem rules_small : ∀ (fuel : Nat) (ws : List String) (rs : List Rule), (∀ w ∈ ws, PlainWord w) → rules fuel ws = some rs → ∀ r ∈ rs, ∀ c ∈ r.pattern, c < 128 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ws rs _ ok
    cases ws with
    | nil => rw [rules] at ok; cases ok; simp
    | cons w ws => simp [rules] at ok
  | succ f ih =>
    intro ws rs simple ok
    -- One part.
    have part : ∀ {v : Name} {rest : List String}, (∀ w ∈ rest, PlainWord w) → (do
        let body := rest.takeWhile (· != "}")
        return (← rulesIn v false body) ++ (← rules f (((rest.drop body.length).dropWhile (· != ";")).drop 1))) = some rs → ∀ r ∈ rs, ∀ c ∈ r.pattern, c < 128 := by
      intro v rest simple ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨a,first,b,second,rfl⟩ := ok
      intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact lines_small v _ _ _ _ (Nat.le_refl _) (fun w mem => simple w (List.takeWhile_subset _ mem)) first r mem
      · exact ih _ _ (fun w mem => simple w (List.drop_subset _ _ (List.dropWhile_subset _ (List.drop_subset _ _ mem)))) second r mem
    rw [rules.eq_def] at ok
    split at ok
    · cases ok; simp
    · rename_i no _; cases no
    · rename_i same _
      cases same
      dsimp only at ok
      split at ok
      · exact part (fun w mem => simple w (List.mem_cons_of_mem _ mem)) ok
      · exact part (fun w mem => simple w (by simp [mem])) ok
      · cases ok

/-- What `readRules` found in one script: its rules are those of the Lean linker, for a file of ASCII characters. -/
theorem script_rules {b : ByteArray} {text : String} {s : VersionScript} {rs : List Rule} (same : text.toList = (slice b 0 b.size).map Char.ofNat)
    (ok : VersionScript.parse text false = .ok s) (ok2 : readRules [b] = some rs) :
    s.rules = rs.map ruleOf ∧ s.active = true ∧ s.lld = false ∧ ∀ r ∈ rs, ∀ c ∈ r.pattern, c < 128 := by
  unfold readRules at ok2
  rw [List.mapM_cons,List.mapM_nil] at ok2
  simp only [← same,Option.bind_eq_bind,Option.pure_def,Option.bind_some,Option.map_eq_some_iff,Option.bind_eq_some_iff,Option.some.injEq] at ok2
  obtain ⟨_,⟨rs',one,rfl⟩,rfl⟩ := ok2
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  split at one
  · cases one
  · rename_i clean
    have plain : ∀ c ∈ uncommented text.toList, c ≠ '\"' ∧ c ≠ '[' ∧ c ≠ '\\' ∧ c.toNat < 128 := by
      intro c mem
      simp only [Bool.not_eq_true,List.any_eq_false,Bool.or_eq_true,not_or,decide_eq_true_eq] at clean
      obtain ⟨signs,small⟩ := clean c mem
      simp at signs
      exact ⟨signs.1,signs.2.1,signs.2.2.1,by omega⟩
    obtain ⟨a,b_,d⟩ := same_rules ok plain one
    refine ⟨a,b_,d,rules_small _ _ _ (fun w mem c there => ?_) one⟩
    rw [words_pieces] at mem
    obtain ⟨p,inner,rfl⟩ := List.mem_map.mp mem
    exact plain c (pieces_mem (List.mem_filter.mp inner).1 c (by simpa using there))

/-- The version that a script gives to a definition with a plain name, or that others can't find it. -/
theorem tagged_same {c : Request} {b : ByteArray} {text : String} {s : VersionScript} {rs : List Rule} (script : c.script = some b)
    (same : text.toList = (slice b 0 b.size).map Char.ofNat) (ok : VersionScript.parse text false = .ok s) (ok2 : readRules [b] = some rs)
    {n : Name} (plainly : PlainName n) (plain : 64 ∉ n) :
    tagged c n = match s.select n none with
      | none => some (none,false)
      | some r => if r.hidden = true then none else some (if r.version = [] then none else some (sysvHash r.version,r.version),false) := by
  obtain ⟨rules,_,lld,small⟩ := script_rules same ok ok2
  have split : splitName n = (n,none) := by
    have whole : n.takeWhile (· != 64) = n := by
      clear plainly
      induction n with
      | nil => rfl
      | cons c n ih =>
        simp only [List.mem_cons,not_or] at plain
        rw [List.takeWhile_cons,ite_eq_left (by simpa using Ne.symm plain.1),ih plain.2]
    unfold splitName
    dsimp only
    rw [whole,List.drop_length]
  unfold tagged VersionScript.select
  rw [VersionScript.about_eq,script,rules,lld,split]
  dsimp only [Option.toList]
  rw [ok2,choose_same small plainly]
  dsimp only [Option.getD]
  cases ruleFor rs n with
  | none => rfl
  | some r => rfl

end Short
