import LinkReferenceScriptSource
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Tauto

/-! The words of a library script, as a relation between a text and its
words. The reference's lexer finds these words. -/
open Relr.Dynamic
namespace ScriptSplit
open private closeComment closeQuote from DynScriptParse

def space (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'
def named (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '/' || c == '+' || c == '-'

/-- What can stand after a name. -/
def Apart (cs : List Char) : Prop := ∀ c, cs.head? = some c → space c = true ∨ c = '(' ∨ c = ')'

/-- A comment without its first two characters. -/
def Closed (body : List Char) : Prop := ∀ cs, closeComment (body ++ cs) = some body.length

/-- A text and the words that it splits into. -/
inductive Split : List Char → List (List Char) → Prop
  | nil : Split [] []
  | space {c cs ws} : space c = true → Split cs ws → Split (c::cs) ws
  | paren {c cs ws} : c = '(' ∨ c = ')' → Split cs ws → Split (c::cs) ([c]::ws)
  | comment {body cs ws} : Closed body → Split cs ws → Split ('/'::'*'::(body ++ cs)) ws
  | word {n cs ws} : n ≠ [] → (∀ c ∈ n, named c = true) → Apart cs → Split cs ws → Split (n ++ cs) (n::ws)

/-! ## The chunks of the reference -/

def separator (p : Script.Piece) : Bool :=
  !p.1 || ["{","}","(",")",";",","].contains (String.ofList p.2)

def step (s : Array Script.Words × Script.Words) (p : Script.Piece) : Array Script.Words × Script.Words :=
  if separator p then
    let out := if s.2.isEmpty then s.1 else s.1.push s.2.reverse
    (if p.1 then out.push [String.ofList p.2] else out,[])
  else (s.1,String.ofList p.2::s.2)

def finish (s : Array Script.Words × Script.Words) : Array Script.Words :=
  if s.2.isEmpty then s.1 else s.1.push s.2.reverse

theorem chunks_eq (ps : List Script.Piece) : Script.chunks ps = finish (ps.foldl step (#[],[])) := by
  have h : ∀ (s : Array Script.Words × Script.Words),
      forIn (m := Id) ps s (fun p r => pure (ForInStep.yield (step r p))) = pure (ps.foldl step s) := by
    intro s
    simp
  unfold Script.chunks
  rw [show (fun (x : Script.Piece) (s : Array Script.Words × Script.Words) =>
      (pure (ForInStep.yield (step s x)) : Id _)) = _ from rfl] at h
  specialize h (#[],[])
  simp only [Id.run]
  refine Eq.trans (b := (do let s ← forIn (m := Id) ps (#[],[]) (fun p r => pure (ForInStep.yield (step r p))); pure (finish s) : Id _)) ?_ ?_
  · refine congr (congrArg _ (congrArg _ (funext fun p => funext fun s => ?_))) (funext fun s => ?_)
    · obtain ⟨keep,cs⟩ := p
      obtain ⟨out,pending⟩ := s
      by_cases sep : (!keep || ["{","}","(",")",";",","].contains (String.ofList cs)) = true
      · simp only [step,separator,sep,ite_true]
        cases pending <;> cases keep <;> rfl
      · simp only [step,separator,sep]
        rfl
    · obtain ⟨out,pending⟩ := s
      cases pending <;> rfl
  · rw [h]
    rfl

/-! ## One piece -/

theorem lex_piece {k n : Nat} {c : Char} {cs : List Char} {keep : Bool} (w : Script.width c cs = some (keep,n)) :
    Script.lex (k+1) (c::cs) = (Script.lex k (cs.drop n)).map ((keep,c::cs.take n) :: ·) := by
  simp only [Script.lex,w]
  change (Script.lex k (cs.drop n)).bind _ = _
  cases Script.lex k (cs.drop n) <;> rfl

theorem space_eq (c : Char) : c.isWhitespace = space c := by
  rw [Bool.eq_iff_iff]
  simp only [Char.isWhitespace,space,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  tauto

theorem width_space {c : Char} {cs : List Char} (h : space c = true) :
    Script.width c cs = some (false,(cs.takeWhile Char.isWhitespace).length) := by
  have q : (c == '"') = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; revert h; decide
  simp [Script.width,q,space_eq,h]

/-- No operator starts with these characters. -/
theorem quiet {c x : Char} (h : c = '(' ∨ c = ')' ∨ (c = '/' ∨ c = '+' ∨ c = '-') ∧ x ≠ '=') :
    ((Script.operator (String.ofList [c,x])).isSome || Script.assignmentToken (String.ofList [c,x])) = false := by
  have ops : Script.operator (String.ofList [c,x]) = none := by
    simp only [Script.operator,String.toList_ofList,List.map_cons,List.map_nil]
    rcases h with rfl | rfl | ⟨rfl | rfl | rfl,_⟩ <;>
      simp [Script.firstPair,Script.pairs,List.isPrefixOf]
  have none_ : Script.assignmentToken (String.ofList [c,x]) = false := by
    unfold Script.assignmentToken
    rw [Bool.eq_false_iff]
    intro yes
    have m := List.contains_iff_mem.mp yes
    have m : [c,x] ∈ ["=","+=","-=","*=","/=","&=","|=","^=","<<=",">>="].map String.toList :=
      List.mem_map.mpr ⟨_,m,by simp⟩
    have e : ["=","+=","-=","*=","/=","&=","|=","^=","<<=",">>="].map String.toList =
        [['='],['+','='],['-','='],['*','='],['/','='],['&','='],['|','='],['^','='],['<','<','='],['>','>','=']] := by
      decide +kernel
    rw [e] at m
    simp only [List.mem_cons,List.cons.injEq,List.not_mem_nil,or_false,and_true] at m
    rcases h with rfl | rfl | ⟨rfl | rfl | rfl,h⟩ <;> simp_all
  rw [ops,none_]
  rfl

theorem width_paren {c : Char} {cs : List Char} (h : c = '(' ∨ c = ')') : Script.width c cs = some (true,0) := by
  have q : (c == '"') = false ∧ c.isWhitespace = false ∧ (c == '#') = false ∧ (c == '/') = false ∧
      Script.ident c = false ∧ (c == '<') = false ∧ (c == '>') = false := by
    rcases h with rfl | rfl <;> decide +kernel
  obtain ⟨a,b,d,e,f,g,i⟩ := q
  cases cs with
  | nil => simp [Script.width,a,b,d,e,f,g,i]
  | cons x xs =>
    have z := quiet (c := c) (x := x) (by tauto)
    simp only [Script.width,a,b,d,e,f,g,i,z,Bool.false_and,Bool.false_eq_true,Bool.or_self,ite_false]
    rfl

theorem width_comment {cs body : List Char} (h : Closed body) :
    Script.width '/' ('*'::(body ++ cs)) = some (false,1+body.length) := by
  simp [Script.width,h cs]

/-- A part of a name. Its characters are kept. -/
theorem width_name {c : Char} {n cs : List Char} (h : named c = true) (all : ∀ d ∈ n, named d = true) (apart : Apart cs) :
    ∃ i, i ≤ n.length ∧ Script.width c (n ++ cs) = some (true,i) := by
  have q : (c == '"') = false ∧ c.isWhitespace = false ∧ (c == '#') = false ∧ (c == '<') = false ∧ (c == '>') = false := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [beq_eq_false_iff_ne]; rintro rfl; revert h; decide +kernel
    · rw [Bool.eq_false_iff,space_eq]
      intro s
      simp only [space,Bool.or_eq_true,beq_iff_eq] at s
      rcases s with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide +kernel
    all_goals rw [beq_eq_false_iff_ne]; rintro rfl; revert h; decide +kernel
  obtain ⟨a,b,d,g,i⟩ := q
  have next : ∀ x, (n ++ cs).head? = some x → named x = true ∨ space x = true ∨ x = '(' ∨ x = ')' := by
    intro x e
    cases n with
    | nil => exact .inr (apart x e)
    | cons y n => cases e; exact .inl (all _ (by simp))
  have star : ((n ++ cs).head? == some '*') = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have := next _ e
    revert this
    decide +kernel
  by_cases w : Script.ident c = true
  · refine ⟨((n ++ cs).takeWhile Script.ident).length,?_,?_⟩
    · have none_ : cs.takeWhile Script.ident = [] := by
        cases cs with
        | nil => rfl
        | cons x cs =>
          have : Script.ident x = false := by
            rcases apart x rfl with s | rfl | rfl
            · simp only [space,Bool.or_eq_true,beq_iff_eq] at s
              rcases s with ((rfl | rfl) | rfl) | rfl <;> decide +kernel
            · decide +kernel
            · decide +kernel
          simp [this]
      rw [List.takeWhile_append]
      split
      · simp [none_]
      · exact (List.takeWhile_sublist _).length_le
    · simp only [Script.width,a,b,d,star,w,Bool.and_false,Bool.false_eq_true,ite_false,ite_true]
      rfl
  · have c' : c = '/' ∨ c = '+' ∨ c = '-' := by
      simp only [Script.ident,named,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,not_or] at h w
      tauto
    refine ⟨0,Nat.zero_le _,?_⟩
    simp only [Bool.not_eq_true] at w
    cases e : n ++ cs with
    | nil => simp [Script.width,a,b,d,w,g,i]
    | cons x xs =>
      have ne : x ≠ '=' := by
        rintro rfl
        have := next '=' (by simp [e])
        revert this
        decide +kernel
      rw [e] at star
      have z := quiet (c := c) (x := x) (.inr (.inr ⟨c',ne⟩))
      simp only [Script.width,a,b,d,star,w,g,i,z,Bool.and_false,Bool.false_eq_true,Bool.or_self,ite_false]
      rfl

/-! ## The whole text -/

theorem keeps {c : Char} {cs : List Char} (h : named c = true) : separator (true,c::cs) = false := by
  simp only [separator,Bool.not_true,Bool.false_or]
  rw [Bool.eq_false_iff]
  intro yes
  have m : c::cs ∈ ["{","}","(",")",";",","].map String.toList :=
    List.mem_map.mpr ⟨_,List.contains_iff_mem.mp yes,by simp⟩
  have e : ["{","}","(",")",";",","].map String.toList = [['{'],['}'],['('],[')'],[';'],[',']] := by decide +kernel
  rw [e] at m
  simp only [List.mem_cons,List.cons.injEq,List.not_mem_nil,or_false] at m
  rcases m with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> revert h <;> decide +kernel

theorem lex_name {cs : List Char} (apart : Apart cs) (n : List Char) (all : ∀ d ∈ n, named d = true) (k : Nat)
    (room : (n ++ cs).length ≤ k) : ∃ ps : List Script.Piece, ∃ j, cs.length ≤ j ∧
      Script.lex k (n ++ cs) = (Script.lex j cs).map (ps ++ ·) ∧ (∀ p ∈ ps, separator p = false) ∧
      ps.flatMap Prod.snd = n := by
  induction hl : n.length using Nat.strongRecOn generalizing n k with
  | _ l ih =>
  cases n with
  | nil => exact ⟨[],k,by simpa using room,by simp,by simp,rfl⟩
  | cons c n =>
    obtain ⟨i,le,w⟩ := width_name (n := n) (all c (by simp)) (fun d m => all d (by simp [m])) apart
    simp only [List.cons_append,List.length_cons,List.length_append] at room hl
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨ps,j,big,run,keep,whole⟩ := ih (n.drop i).length (by simp; omega) (n.drop i)
      (fun d m => all d (by simp [List.mem_of_mem_drop m])) k (by simp; omega) rfl
    refine ⟨(true,c::n.take i)::ps,j,big,?_,?_,?_⟩
    · rw [List.cons_append,lex_piece w,List.drop_append_of_le_length le,List.take_append_of_le_length le,run]
      simp [Function.comp_def]
    · intro p m
      rcases List.mem_cons.mp m with rfl | m
      · exact keeps (all c (by simp))
      · exact keep p m
    · simp [whole]

theorem fold_name (ps : List Script.Piece) (keep : ∀ p ∈ ps, separator p = false) (out : Array Script.Words) (pending : Script.Words) :
    ps.foldl step (out,pending) = (out,(ps.map fun p => String.ofList p.2).reverse ++ pending) := by
  induction ps generalizing pending with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,show step (out,pending) p = (out,String.ofList p.2::pending) by simp [step,keep p (by simp)],
      ih fun q m => keep q (by simp [m])]
    simp

/-- What the finished chunks spell. -/
def spelled (s : Array Script.Words × Script.Words) : List (List Char) :=
  (finish s).toList.map fun ws => ws.flatMap String.toList

theorem fold_flush {p : Script.Piece} (h : separator p = true) (ps : List Script.Piece) (s : Array Script.Words × Script.Words) :
    ps.foldl step (step s p) = ps.foldl step (step (finish s,[]) p) := by
  congr 1
  simp only [step,h,ite_true,finish]
  cases s.2 <;> rfl

theorem trim {cs : List Char} {ws : List (List Char)} (h : Split cs ws) : Split (cs.drop (cs.takeWhile Char.isWhitespace).length) ws := by
  induction h with
  | nil => exact .nil
  | space s h ih => simpa [space_eq,s] using ih
  | @paren c cs ws p h =>
    have : c.isWhitespace = false := by rcases p with rfl | rfl <;> decide
    simpa [this] using Split.paren p h
  | comment b h =>
    have : ('/').isWhitespace = false := by decide
    simpa [this] using Split.comment b h
  | @word n cs ws some_ all apart h =>
    cases n with
    | nil => exact (some_ rfl).elim
    | cons c n =>
      have : c.isWhitespace = false := by
        rw [Bool.eq_false_iff,space_eq]
        intro s
        have t := all c (by simp)
        simp only [space,Bool.or_eq_true,beq_iff_eq] at s
        rcases s with ((rfl | rfl) | rfl) | rfl <;> revert t <;> decide +kernel
      simpa [this] using Split.word some_ all apart h

theorem lexed {cs : List Char} {ws : List (List Char)} (h : Split cs ws) (k : Nat) (room : cs.length ≤ k) :
    ∃ ps, Script.lex k cs = some ps ∧ ∀ s : Array Script.Words × Script.Words, (s.2 = [] ∨ Apart cs) →
      spelled (ps.foldl step s) = spelled s ++ ws := by
  induction hl : cs.length using Nat.strongRecOn generalizing cs ws k with
  | _ l ih =>
  have flushed : ∀ (keep : Bool) (p cs' : List Char) (ws' : List (List Char)) (k' : Nat), Split cs' ws' → cs'.length < l →
      cs'.length ≤ k' → separator (keep,p) = true → ∃ ps, Script.lex k' cs' = some ps ∧ ∀ s : Array Script.Words × Script.Words,
        spelled (((keep,p)::ps).foldl step s) = spelled s ++ (if keep then [p] else []) ++ ws' := by
    intro keep p cs' ws' k' h' less room' sep
    obtain ⟨ps,run,out⟩ := ih _ less h' k' room' rfl
    refine ⟨ps,run,fun s => ?_⟩
    rw [List.foldl_cons,fold_flush sep,out _ (.inl (by simp [step,sep]))]
    congr 1
    cases keep <;> simp [step,sep,spelled,finish]
  cases h with
  | nil => exact ⟨[],by cases k <;> rfl,fun s _ => by simp⟩
  | @space c cs ws s h =>
    simp only [List.length_cons] at room hl
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨ps,run,out⟩ := flushed false (c::cs.take (cs.takeWhile Char.isWhitespace).length) _ ws k (trim h)
      (by simp; omega) (by simp; omega) rfl
    exact ⟨_,by rw [lex_piece (width_space s),run]; rfl,fun t _ => by simpa using out t⟩
  | @paren c cs ws p h =>
    simp only [List.length_cons] at room hl
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨ps,run,out⟩ := flushed true [c] cs ws k h (by omega) (by omega) (by rcases p with rfl | rfl <;> decide +kernel)
    exact ⟨_,by rw [lex_piece (width_paren p)]; simp only [List.drop_zero,List.take_zero,run]; rfl,fun t _ => by simpa using out t⟩
  | @comment body cs ws b h =>
    simp only [List.length_cons,List.length_append] at room hl
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨ps,run,out⟩ := flushed false ('/'::'*'::body) cs ws k h (by omega) (by omega) rfl
    refine ⟨_,by rw [lex_piece (width_comment b),Nat.add_comm 1]; simp only [List.drop_succ_cons,List.take_succ_cons,List.drop_left,List.take_left,run]; rfl,fun t _ => by simpa using out t⟩
  | @word n cs ws some_ all apart h =>
    obtain ⟨ps,j,big,run,keep,whole⟩ := lex_name apart n all k room
    have pos : 0 < n.length := List.length_pos_iff.mpr some_
    obtain ⟨qs,run',out⟩ := ih cs.length (by simp only [List.length_append] at hl; omega) h j big rfl
    refine ⟨ps ++ qs,by rw [run,run']; rfl,fun s ok => ?_⟩
    have empty : s.2 = [] := by
      rcases ok with e | bad
      · exact e
      · exfalso
        cases n with
        | nil => exact some_ rfl
        | cons c n =>
          have t := all c (by simp)
          rcases bad c rfl with s | rfl | rfl
          · simp only [space,Bool.or_eq_true,beq_iff_eq] at s
            rcases s with ((rfl | rfl) | rfl) | rfl <;> revert t <;> decide +kernel
          · revert t; decide +kernel
          · revert t; decide +kernel
    obtain ⟨o,p⟩ := s
    cases empty
    rw [List.foldl_append,fold_name ps keep,out _ (.inr apart),List.append_nil]
    have ne : (ps.map fun p => String.ofList p.2) ≠ [] := by
      intro e
      rw [List.map_eq_nil_iff.mp e] at whole
      exact some_ whole.symm
    have name : ((ps.map fun p => String.ofList p.2)).flatMap String.toList = n := by
      rw [← whole]
      simp [List.flatMap_map]
    simp only [spelled,finish,List.isEmpty_reverse,List.reverse_reverse]
    rw [ite_eq_right (by simpa [List.isEmpty_iff] using ne)]
    simp [name]

/-- The reference finds the same words. -/
theorem words_split {src : String} {ws : List (List Char)} (h : Split src.toList ws) :
    LinkReference.ScriptSource.words src = some (ws.map String.ofList) := by
  obtain ⟨ps,run,out⟩ := lexed h src.length (Nat.le_of_eq String.length_toList)
  unfold LinkReference.ScriptSource.words
  rw [run]
  change some _ = _
  congr 1
  rw [chunks_eq]
  have e := congrArg (List.map String.ofList) (out (#[],[]) (.inl rfl))
  rw [show spelled (#[],[]) = [] from rfl,List.nil_append] at e
  rw [← e,spelled,List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [Function.comp_apply,← String.toList_inj]
  simp [List.flatMap_def]

#print axioms words_split
end ScriptSplit
