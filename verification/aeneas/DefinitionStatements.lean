import DefinitionTokens
import LiteralText

/-! **Bald cuts a definition file into the same statements as the Lean linker.** -/
open Aeneas Aeneas.Std Result bald_pe_definition
open ByteText (text)
open DefinitionLexes
open DefinitionTokens
open PeLink.Link.Definition (starts cut)
namespace DefinitionStatements
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

attribute [local implicit_reducible] Str

abbrev Seen := PeLink.Link.Definition.Token

private theorem back {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | _ => simp_all

/-! ### Keywords -/

theorem keyword_exact (t : Token) {k : Str} {w : String} (spelled : text (Slice.val k) = w) : is_keyword t k = ok (decide (view t = .word w false)) := by
  cases t with
  | Word s q =>
    cases q with
    | true =>
      simp [is_keyword,Token.word,core.option.Option.is_some_and,view,is_keyword.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared3BStrBoolBool,
        is_keyword.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared3BStrBoolBool.call_once]
    | false =>
      have same : (Slice.val (show Slice Std.U8 from s) = Slice.val k) ↔ text (show Slice Std.U8 from s).val = w := by
        rw [← spelled]; exact ⟨fun e => by rw [e],fun e => ByteText.text_inj e⟩
      simp only [is_keyword,Token.word,core.option.Option.is_some_and,view,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,bstr.bstr.BStr.Insts.CoreCmpPartialEqStr.eq,
        is_keyword.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared3BStrBoolBool,is_keyword.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared3BStrBoolBool.call_once,
        uncurry_apply_pair]
      congr 1
      refine Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (Iff.trans ?_ (decide_eq_true_iff).symm))
      exact same.trans ⟨fun e => by rw [e],fun e => by injection e⟩
  | Equal => simp [is_keyword,Token.word,core.option.Option.is_some_and,view]
  | EqualEqual => simp [is_keyword,Token.word,core.option.Option.is_some_and,view]
  | Comma => simp [is_keyword,Token.word,core.option.Option.is_some_and,view]

/-- Close a goal about the spelling of a literal. -/
local macro "spelled" : tactic => `(tactic| (rw [LiteralText.toStr_val]; decide +kernel))

/-- Whether these are exports. -/
def exports : statements.Block → Bool
  | .Exports => true
  | _ => false

private theorem known : (STATEMENTS.val.map fun k => text (Slice.val k)) = PeLink.Link.Definition.statements := by
  unfold STATEMENTS
  simp only [Array.make,List.map_cons,List.map_nil,LiteralText.toStr_val]
  decide +kernel

/-- **Both know the same words that begin a statement.** -/
theorem starts_exact (b : statements.Block) (t : Token) : statements.Block.starts_statement b t = ok (starts (exports b) (view t)) := by
  have any := core.slice.iter.IteratorSliceIter.any_eq statements.Block.starts_statement.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared3StrBool t
    (fun k => decide (view t = .word (text (Slice.val k)) false))
    (fun k => by
      show (do let b ← is_keyword t k; ok (b,t)) = _
      simp only [keyword_exact t rfl,bind_tc_ok]) (Array.to_slice STATEMENTS) 0
  have data := keyword_exact t (k := toStr "DATA") (w := "DATA") (by spelled)
  have all : (((Array.to_slice STATEMENTS).val.drop 0).any fun k => decide (view t = .word (text (Slice.val k)) false)) = starts false (view t) := by
    have : (((Array.to_slice STATEMENTS).val.drop 0).any fun k => decide (view t = .word (text (Slice.val k)) false)) =
        ((STATEMENTS.val.map fun k => text (Slice.val k)).any fun w => decide (view t = .word w false)) := by
      rw [List.any_map,List.drop_zero]
      have same : (Array.to_slice STATEMENTS).val = STATEMENTS.val := by simp
      rw [same]; first | rfl | congr
    rw [this,known]
    generalize view t = v
    cases v with
    | word w q =>
      cases q with
      | true => simp [starts]
      | false => simp [starts,List.any_eq,List.contains_eq_mem]
    | equal => simp [starts]
    | twice => simp [starts]
    | comma => simp [starts]
  rw [all] at any
  unfold statements.Block.starts_statement
  simp only [lift,core.slice.Slice.iter,any,data,bind_ok,bind_tc_ok,uncurry_apply_pair]
  have is : statements.Block.Insts.CoreCmpPartialEqBlock.eq b .Exports = ok (exports b) := by
    cases b <;> simp [statements.Block.Insts.CoreCmpPartialEqBlock.eq,exports,Discriminant.read_discriminant,statements.Block.read_discriminant]
  rw [is]
  cases b <;> simp only [exports,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true] <;> generalize view t = v <;> cases v with
  | word w q =>
    cases q with
    | true => simp [starts]
    | false => by_cases m : w ∈ PeLink.Link.Definition.statements <;> by_cases d : w = "DATA" <;> simp_all [starts]
  | equal => simp [starts]
  | twice => simp [starts]
  | comma => simp [starts]

/-- The kind of a statement: whether it is EXPORTS, and whether it is SECTIONS or SEGMENTS, which Bald gives lines of their own. -/
theorem opened_exact (t : Token) : ∃ b, statements.Block.opened_by t = ok b ∧ (b = .Exports ↔ view t = .word "EXPORTS" false) ∧
    (b = .Sections → view t = .word "SECTIONS" false ∨ view t = .word "SEGMENTS" false) := by
  unfold statements.Block.opened_by
  rw [keyword_exact t (w := "EXPORTS") (by spelled),bind_ok,keyword_exact t (w := "SECTIONS") (by spelled),bind_ok,keyword_exact t (w := "SEGMENTS") (by spelled),bind_ok,
    keyword_exact t (w := "IMPORTS") (by spelled),bind_ok,keyword_exact t (w := "EXCLUDE_SYMBOLS") (by spelled),bind_ok]
  simp only [decide_eq_true_eq]
  split
  · rename_i e; exact ⟨_,rfl,by simp [e],by simp⟩
  rename_i n1
  split
  · rename_i e; exact ⟨_,rfl,by simp [e],fun _ => .inl e⟩
  split
  · rename_i e; exact ⟨_,rfl,by simp [e],fun _ => .inr e⟩
  split
  · exact ⟨_,rfl,by simp [n1],by simp⟩
  split <;> exact ⟨_,rfl,by simp [n1],by simp⟩

/-! ### Statements -/

abbrev Row := Std.Usize × Token
abbrev seen (l : List Row) : List Seen := l.map (view ·.2)

/-- Without the empty ones: Bald adds none, and to the Lean linker they say nothing. -/
def some_ (l : List (List Seen)) : List (List Seen) := l.filter (!·.isEmpty)

/-- What Bald has so far, followed by what the Lean linker makes of the rest. -/
def joined (done : List (alloc.vec.Vec Row)) (now : List Row) (b : statements.Block) (rest : List Seen) : List (List Seen) :=
  some_ (done.map (fun v => seen v.val) ++ cut (exports b) (seen now) rest)

private theorem joined_more {done : List (alloc.vec.Vec Row)} {now : List Row} {b : statements.Block} {rest : List Seen} {t : Row} (no : starts (exports b) (view t.2) = false) :
    joined done now b (view t.2 :: rest) = joined done (now ++ [t]) b rest := by
  unfold joined
  rw [cut,ite_eq_right (by rw [no]; simp)]
  simp [seen]

private theorem joined_start {done done' : List (alloc.vec.Vec Row)} {now : List Row} {b b' : statements.Block} {rest : List Seen} {t : Row}
    (yes : starts (exports b) (view t.2) = true) (kind : exports b' = decide (view t.2 = .word "EXPORTS" false))
    (kept : (now = [] ∧ done' = done) ∨ ∃ v : alloc.vec.Vec Row, v.val = now ∧ done' = done ++ [v]) :
    joined done now b (view t.2 :: rest) = joined done' [t] b' rest := by
  unfold joined
  rw [cut,ite_eq_left yes,kind]
  have e : (view t.2 == PeLink.Link.Definition.Token.word "EXPORTS" false) = decide (view t.2 = .word "EXPORTS" false) := rfl
  rw [e]
  rcases kept with ⟨rfl,rfl⟩ | ⟨v,rfl,rfl⟩ <;> simp [some_,seen]

/-- A statement that Bald's reader treats in another way. LLD has none of the kind. -/
def Special (t : Seen) : Prop := t = .word "SECTIONS" false ∨ t = .word "SEGMENTS" false

abbrev Rows := alloc.vec.Vec Row
abbrev State := alloc.vec.Vec Rows × Rows × statements.Block

/-- From one state to another over these tokens. -/
def Took (s : State) (ts : List Seen) (s' : State) : Prop :=
  (∀ rest, joined s'.1.val s'.2.1.val s'.2.2 rest = joined s.1.val s.2.1.val s.2.2 (ts ++ rest)) ∧ (s'.2.2 = .Sections → s.2.2 = .Sections ∨ ∃ t ∈ ts, Special t)

theorem Took.trans {a b c : State} {x y : List Seen} (h : Took a x b) (k : Took b y c) : Took a (x ++ y) c := by
  refine ⟨fun rest => by rw [k.1,h.1,List.append_assoc],fun e => ?_⟩
  rcases k.2 e with e | ⟨t,m,s⟩
  · rcases h.2 e with e | ⟨t,m,s⟩
    · exact .inl e
    · exact .inr ⟨t,List.mem_append_left _ m,s⟩
  · exact .inr ⟨t,List.mem_append_right _ m,s⟩

/-- A loop over the tokens of a line. -/
private theorem over_tokens {body : alloc.vec.into_iter.IntoIter Row × State → Result (ControlFlow (alloc.vec.into_iter.IntoIter Row × State) State)}
    (one : ∀ (it : alloc.vec.into_iter.IntoIter Row) s, Post (fun r => match it.val with
      | [] => r = .done s
      | t::ts => ∃ it' s', r = .cont (it',s') ∧ it'.val = ts ∧ Took s [view t.2] s') (body (it,s))) :
    ∀ ts (it : alloc.vec.into_iter.IntoIter Row) s, it.val = ts → Post (Took s (seen ts)) (loop body (it,s)) := by
  intro ts
  induction ts with
  | nil =>
    intro it s e r run
    rw [loop.eq_1] at run
    obtain ⟨step,ran,run⟩ := back run
    have := one it s step ran
    rw [e] at this
    dsimp only at this
    subst this
    have : s = r := by simpa using run
    subst this
    exact ⟨fun rest => rfl,fun e => .inl e⟩
  | cons t ts ih =>
    intro it s e r run
    rw [loop.eq_1] at run
    obtain ⟨step,ran,run⟩ := back run
    have := one it s step ran
    rw [e] at this
    dsimp only at this
    obtain ⟨it',s',rfl,rest,took⟩ := this
    exact took.trans (ih it' s' rest r run)

private theorem pushed' {α : Type} {old new : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push old x = ok new) : new.val = old.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h
    rw [← h]; simp
  · simp at h

abbrev Reading := alloc.vec.Vec Rows × Rows × statements.Block × Slice Std.U8 × Std.Usize
abbrev Blocks := core.result.Result (alloc.vec.Vec Rows) anyhow.Error

/-- What one line does. -/
def Line : Reading → ControlFlow Reading Blocks → Prop
  | (done_,now,b,rest,_), out => if rest.val = [] then ∃ r, out = .done (.Ok r) ∧ some_ (r.val.map fun v => seen v.val) = some_ (done_.val.map (fun v => seen v.val) ++ [seen now.val])
    else match out with
      | .done (.Err _) => True
      | .done (.Ok _) => False
      | .cont (done',now',b',rest',_) => rest'.val.length < rest.val.length ∧ ∃ ts, (∀ us, Lexes (chars rest'.val) us → Lexes (chars rest.val) (ts ++ us)) ∧
          (b ≠ .Sections → Took (done_,now,b) ts (done',now',b'))

/-- What the whole file gives from some state on. -/
def Whole (done_ : alloc.vec.Vec Rows) (now : Rows) (b : statements.Block) (rest : List Std.U8) : Blocks → Prop
  | .Ok r => ∃ ts, Lexes (chars rest) ts ∧ (b ≠ .Sections → (∀ t ∈ ts, ¬ Special t) → some_ (r.val.map fun v => seen v.val) = joined done_.val now.val b ts)
  | .Err _ => True

private theorem over_lines {body : Reading → Result (ControlFlow Reading Blocks)} (one : ∀ s, Post (Line s) (body s)) :
    ∀ size done_ now b (rest : Slice Std.U8) n, rest.val.length = size → Post (Whole done_ now b rest.val) (loop body (done_,now,b,rest,n)) := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
    intro done_ now b rest n eq r run
    rw [loop.eq_1] at run
    obtain ⟨step,ran,run⟩ := back run
    have line := one _ step ran
    unfold Line at line
    dsimp only at line
    by_cases last : rest.val = []
    · rw [ite_eq_left last] at line
      obtain ⟨x,rfl,same⟩ := line
      have : core.result.Result.Ok x = r := by simpa using run
      subst this
      refine ⟨[],by rw [last]; exact Lexes.nil,fun _ _ => ?_⟩
      rw [same]; unfold joined; rw [cut]
    · rw [ite_eq_right last] at line
      match step, line with
      | .done (.Err e), _ =>
        have : core.result.Result.Err e = r := by simpa using run
        subst this; trivial
      | .cont (done',now',b',rest',n'), ⟨fewer,ts,reads,took⟩ =>
        have whole := ih _ (by omega) done' now' b' rest' n' rfl r run
        match r, whole with
        | .Err _, _ => trivial
        | .Ok r, ⟨us,later,same⟩ =>
          refine ⟨ts ++ us,reads us later,fun ns plain => ?_⟩
          have took := took ns
          have ns' : b' ≠ .Sections := fun e => by
            rcases took.2 e with e | ⟨t,m,sp⟩
            · exact ns e
            · exact plain t (List.mem_append_left _ m) sp
          rw [same ns' (fun t m => plain t (List.mem_append_right _ m)),took.1]

theorem Post.through {α β : Type} {good : β → Prop} (R : α → Prop) {m : Result α} {f : α → Result β} (h : Post R m) (next : ∀ x, R x → Post good (f x)) :
    Post good (m >>= f) := Post.run fun x ran => next x (h x ran)

private theorem next_token (it : alloc.vec.into_iter.IntoIter Row) :
    match it.val with
    | [] => ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it')
    | t::ts => ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some t,it') ∧ it'.val = ts := by
  have y := core.iter.traits.iterator.Iterator.Yields.ofVec (T := Row) it
  cases h : it.val with
  | nil => rw [h] at y; cases y with | nil stop => exact ⟨_,stop⟩
  | cons t ts =>
    rw [h] at y
    cases y with
    | cons step rest => exact ⟨_,step,(core.iter.traits.iterator.Iterator.Yields.ofVec (T := Row) _).unique rest⟩

private theorem empty_exact (v : Rows) : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
  simp [alloc.vec.Vec.is_empty]

/-- The loop over the lines of a file, and what one round of it does. -/
private theorem lines_exact (source : Str) : ∃ body, (∀ l, statements.read source l false = loop body (alloc.vec.Vec.new Rows,alloc.vec.Vec.new Row,.Other,l,1#usize)) ∧
    ∀ s, Post (Line s) (body s) := by
  refine ⟨_,fun l => by unfold statements.read; open_loops; rfl,fun s => ?_⟩
  obtain ⟨done_,now,b,rest,n⟩ := s
  open_round
  by_cases last : rest.val = []
  · have none_ : core.slice.Slice.is_empty rest = ok true := by simp [core.slice.Slice.is_empty,Slice.len,Slice.length,last]
    simp only [none_,ite_true,empty_exact,bind_ok,bind_tc_ok]
    by_cases e : now.val = []
    · simp only [e,decide_true,ite_true]
      refine Post.done ?_
      unfold Line; dsimp only; rw [ite_eq_left last]
      exact ⟨_,rfl,by simp [some_,e]⟩
    · simp only [e,decide_false,Bool.false_eq_true,ite_false]
      refine Post.run fun all ran => Post.done ?_
      unfold Line; dsimp only; rw [ite_eq_left last]
      exact ⟨_,rfl,by rw [pushed' ran]; simp⟩
  have more : core.slice.Slice.is_empty rest = ok false := by
    cases h : rest.val with
    | nil => exact absurd h last
    | cons _ _ => simp [core.slice.Slice.is_empty,Slice.len,Slice.length,h]
  simp only [more,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  refine Post.run fun x ran => ?_
  cases x with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_ok,bind_tc_ok]
    refine Post.done ?_
    unfold Line; dsimp only; rw [ite_eq_right last]; trivial
  | Ok x =>
    obtain ⟨tokens,e,n'⟩ := x
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry_apply_pair]
    obtain ⟨pos,le,reads⟩ := line_exact last ran
    obtain ⟨rest',cut_,rv⟩ := Stub.tail rest e le
    refine Post.after (· = rest') ⟨_,cut_,rfl⟩ fun x same => ?_
    rw [show x = rest' from same]
    clear same x
    rw [← rv] at reads
    -- What is left to show about the state.
    have line {s : State} (took : b ≠ .Sections → Took (done_,now,b) (seen tokens.val) s) : Line (done_,now,b,rest,n) (.cont (s.1,s.2.1,s.2.2,rest',n')) := by
      unfold Line; dsimp only; rw [ite_eq_right last]
      exact ⟨by rw [rv,List.length_drop]; omega,_,reads,took⟩
    simp only [empty_exact,bind_ok,bind_tc_ok]
    by_cases none_ : tokens.val = []
    · simp only [none_,decide_true,ite_true]
      exact Post.done (line (s := (done_,now,b)) fun _ => ⟨fun _ => by rw [none_]; rfl,fun e => .inl e⟩)
    simp only [none_,decide_false,Bool.false_eq_true,ite_false]
    by_cases sections : b = .Sections
    · exact Post.any fun _ => Post.any fun _ => Post.any fun _ => Post.any fun s => Post.done (line (s := s) fun ns => absurd sections ns)
    have no : statements.Block.Insts.CoreCmpPartialEqBlock.eq b .Sections = ok false := by
      cases b <;> simp_all [statements.Block.Insts.CoreCmpPartialEqBlock.eq,Discriminant.read_discriminant,statements.Block.read_discriminant]
    simp only [no,Bool.false_eq_true,ite_false,alloc.vec.IntoIteratorVec.into_iter,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Post.after (· = tokens) ⟨_,rfl,rfl⟩ fun x same => ?_
    rw [show x = tokens from same]
    refine Post.through (Took (done_,now,b) (seen tokens.val)) ?_ fun s took => ?_
    rotate_left
    · obtain ⟨_,_,_⟩ := s
      exact Post.done (line fun _ => took)
    open_loops
    refine over_tokens (fun it s => ?_) tokens.val tokens (done_,now,b) rfl
    obtain ⟨done_,now,b⟩ := s
    have next := next_token it
    open_round
    cases h : it.val with
    | nil =>
      rw [h] at next
      obtain ⟨it',next⟩ := next
      simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
      exact Post.done rfl
    | cons t ts =>
      rw [h] at next
      obtain ⟨it',next,rest_⟩ := next
      obtain ⟨m,t⟩ := t
      simp only [next,starts_exact,bind_ok,bind_tc_ok,uncurry_apply_pair]
      cases st : starts (exports b) (view t) with
      | false =>
        simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,uncurry_apply_pair]
        refine Post.run fun now' ran => Post.done ⟨it',(done_,now',b),rfl,rest_,fun rest => ?_,fun e => .inl e⟩
        dsimp only
        rw [pushed' ran]
        exact (joined_more st).symm
      | true =>
        obtain ⟨b',opened,kind,sp⟩ := opened_exact t
        have kind' : exports b' = decide (view t = .word "EXPORTS" false) := by
          cases b' <;> simp_all [exports]
        -- The statement before goes to the others, unless it is empty.
        have finish {done' : alloc.vec.Vec Rows} {empty now' : Rows} (none_ : empty.val = []) (kept : (now.val = [] ∧ done'.val = done_.val) ∨ ∃ v : Rows, v.val = now.val ∧ done'.val = done_.val ++ [v])
            (ran : alloc.vec.Vec.push empty (m,t) = ok now') : Took (done_,now,b) [view t] (done',now',b') := by
          refine ⟨fun rest => ?_,fun e => .inr ⟨view t,by simp,sp e⟩⟩
          dsimp only
          rw [pushed' ran,none_,List.nil_append]
          exact (joined_start (t := (m,t)) st kind' kept).symm
        simp only [ite_true,empty_exact,opened,bind_ok,bind_tc_ok]
        by_cases e : now.val = []
        · simp only [e,decide_true,ite_true,bind_ok,bind_tc_ok,uncurry_apply_pair]
          exact Post.run fun now' ran => Post.done ⟨it',(done_,now',b'),rfl,rest_,finish e (.inl ⟨e,rfl⟩) ran⟩
        · simp only [e,decide_false,Bool.false_eq_true,ite_false,core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,bind_tc_ok,
            uncurry_apply_pair]
          refine Post.run fun x ran => ?_
          obtain ⟨a,b1,c,d⟩ := x
          obtain ⟨y,r1,same⟩ := back ran
          obtain ⟨z,r2,cut_⟩ := back r1
          have cut_ : (z,alloc.vec.Vec.new Row) = y := by simpa using cut_
          subst cut_
          have same : (z,alloc.vec.Vec.new Row,b',it') = (a,b1,c,d) := by simpa using same
          cases same
          exact Post.run fun now' put => Post.done ⟨_,(_,now',_),rfl,rest_,finish (by simp) (.inr ⟨now,rfl,pushed' r2⟩) put⟩

/-- **Bald and the Lean linker cut a file into the same statements**, unless it has one of those that LLD doesn't know. -/
theorem statements_exact (source : Str) (l : Slice Std.U8) :
    Post (fun r => match r with
      | .Ok blocks => ∃ ts, Lexes (chars l.val) ts ∧ ((∀ t ∈ ts, ¬ Special t) → some_ (blocks.val.map fun v => seen v.val) = some_ (cut false [] ts))
      | .Err _ => True) (statements.read source l false) := by
  obtain ⟨body,opened,one⟩ := lines_exact source
  rw [opened]
  intro r run
  have := over_lines one _ (alloc.vec.Vec.new Rows) (alloc.vec.Vec.new Row) .Other l 1#usize rfl r run
  match r, this with
  | .Err _, _ => trivial
  | .Ok r, ⟨ts,reads,same⟩ => exact ⟨ts,reads,fun plain => (same (by simp) plain).trans (by simp [joined,exports,seen])⟩

#print axioms statements_exact

end DefinitionStatements
