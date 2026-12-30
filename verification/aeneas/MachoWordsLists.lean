import MachoWordsLines
import MachoWordsRest

/-! Options that name a file with a list of symbols. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_args_macho_words
open RustText SymbolLines
open bald_args_state bald_args_common bald_args_macho bald_args_macho_settings.lists
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

theorem empty_ok (s : Slice Std.U8) : core.slice.Slice.is_empty s = ok s.val.isEmpty := by
  cases h : s.val <;> simp [core.slice.Slice.is_empty,h]

/-- Each round of a loop over the lines: the name on the first one, and the rest. -/
theorem round (text : Slice Std.U8) (i : Std.Usize) (h : i.val < text.val.length) : ∃ n next, name_at text i = ok (n,next) ∧
    n.val = name_ (text.val.drop i.val) ∧ text.val.drop next.val = (text.val.drop i.val).drop ((line (text.val.drop i.val)).length+1) ∧
      text.val.length - next.val < text.val.length - i.val ∧ text.val.drop i.val ≠ [] := by
  obtain ⟨n,next,e,e1,e2⟩ := name_at_ok text i h
  refine ⟨n,next,e,e1,?_,by omega,fun k => by have := List.drop_eq_nil_iff.mp k; omega⟩
  rw [List.drop_drop,e2]
  by_cases k : i.val + (line (text.val.drop i.val)).length + 1 ≤ text.val.length
  · rw [Nat.min_eq_left k,Nat.add_assoc]
  · rw [Nat.min_eq_right (by omega),List.drop_length,List.drop_eq_nil_of_le (by omega)]

/-- The patterns of a file. -/
theorem patterns_loop (text : Slice Std.U8) : ∀ (n : Nat) (i : Std.Usize) (ps : alloc.vec.Vec (bald_symbol_pattern.bytes.BytePattern (σ := σ))) {q}, text.val.length - i.val ≤ n →
    add_patterns_loop (some ps) text i = ok q →
    (q.1 = .Ok () ∧ ∃ ns more qs, Found (text.val.drop i.val) ns ∧ q.2 = some qs ∧ qs.val = ps.val ++ more ∧
      List.Forall₂ (fun p n => ∃ v : alloc.vec.Vec Std.U8, v.val = n ∧ bald_symbol_pattern.bytes.BytePattern.parse v = ok (.Ok p)) more ns) ∨ ∃ e, q.1 = .Err e := by
  intro n
  induction n with
  | zero =>
    intro i ps q h run
    have out : ¬ i < Slice.len text := by show ¬ i.val < (Slice.len text).val; simp [Slice.len]; omega
    unfold add_patterns_loop at run
    rw [LoopRounds.last (y := (.Ok (),some ps)) (by simp only [add_patterns_loop.body,out,↓reduceIte])] at run
    rw [← given run]
    exact .inl ⟨rfl,[],[],ps,by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil,rfl,by simp,.nil⟩
  | succ n step =>
    intro i ps q h run
    by_cases inside : i.val < text.val.length
    · have h' : i < Slice.len text := by show i.val < (Slice.len text).val; simp [Slice.len]; omega
      obtain ⟨m,next,e,e1,e2,e3,e4⟩ := round text i inside
      unfold add_patterns_loop at run
      rw [loop.eq_1] at run
      peel run with b be
      simp only [add_patterns_loop.body,h',↓reduceIte,e,empty_ok,bind_ok,bind_tc_ok] at be
      change (if m.val.isEmpty = true then ok (cont (some ps,next)) else _) = ok b at be
      by_cases none_ : m.val = []
      · simp only [none_,List.isEmpty_nil,↓reduceIte] at be
        rw [← given be] at run
        rcases step next ps (by omega) run with ⟨r,ns,more,qs,f,r1,r2,r3⟩ | r
        · rw [e2] at f
          exact .inl ⟨r,ns,more,qs,.skip e4 (e1 ▸ none_) f,r1,r2,r3⟩
        · exact .inr r
      · have some_ : m.val.isEmpty = false := by simpa using none_
        simp only [some_,Bool.false_eq_true,↓reduceIte] at be
        peel be with a ae
        obtain ⟨a1,a2⟩ := a
        rcases add_ok ae with ⟨x,p,qs',⟨v,v1,v2⟩,x1,x2⟩ | ⟨x,x1⟩
        · simp only at x x1
          subst x x1
          simp [core.result.Result.Insts.CoreOpsTry.branch] at be
          subst be
          rcases step next qs' (by omega) run with ⟨r,ns,more,qs,f,r1,r2,r3⟩ | r
          · rw [e2] at f
            refine .inl ⟨r,_,p::more,qs,.take e4 (e1 ▸ none_) f,r1,?_,.cons ⟨v,v1.trans e1,v2⟩ r3⟩
            rw [r2,x2]; simp
          · exact .inr r
        · simp only at x1
          subst x1
          simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at be
          subst be
          simp at run
          exact .inr ⟨_,by rw [← run]⟩
    · exact step i ps (by omega) run

/-- The same for the whole file. -/
theorem patterns_ok {ps : Option (alloc.vec.Vec (bald_symbol_pattern.bytes.BytePattern (σ := σ)))} {text : Slice Std.U8} {q} (run : add_patterns ps text = ok q) :
    (q.1 = .Ok () ∧ ∃ ns more qs, Found text.val ns ∧ q.2 = some qs ∧ qs.val = ps.elim [] (·.val) ++ more ∧
      List.Forall₂ (fun p n => ∃ v : alloc.vec.Vec Std.U8, v.val = n ∧ bald_symbol_pattern.bytes.BytePattern.parse v = ok (.Ok p)) more ns) ∨ ∃ e, q.1 = .Err e := by
  unfold add_patterns at run
  peel run with w we
  obtain ⟨w,back⟩ := w
  have : back w = some w ∧ w.val = ps.elim [] (·.val) := by
    cases ps with
    | none =>
      simp [core.option.Option.get_or_insert_default,alloc.vec.Vec.Insts.CoreDefaultDefault] at we
      peel we with n0 ne
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (given we)
      exact ⟨rfl,by rw [← given ne]; rfl⟩
    | some ps =>
      simp [core.option.Option.get_or_insert_default] at we
      obtain ⟨rfl,rfl⟩ := we
      exact ⟨rfl,rfl⟩
  change add_patterns_loop (back w) text 0#usize = ok q at run
  rw [this.1] at run
  have := this.2
  rcases patterns_loop text _ 0#usize w (Nat.le_refl _) run with ⟨r,ns,more,qs,f,r1,r2,r3⟩ | r
  · exact .inl ⟨r,ns,more,qs,f,r1,by rw [r2,this],r3⟩
  · exact .inr r

theorem split_ {α β : Type} {R : α → β → Prop} : ∀ {ls bs : List α} {xs : List β}, List.Forall₂ R (ls ++ bs) xs → ∃ ys zs, xs = ys ++ zs ∧ List.Forall₂ R ls ys ∧ List.Forall₂ R bs zs
  | [], _, xs, h => ⟨[],xs,rfl,.nil,h⟩
  | _::_, _, _, .cons r h => by
    obtain ⟨ys,zs,e,h1,h2⟩ := split_ h
    exact ⟨_::ys,zs,by rw [e]; rfl,.cons r h1,h2⟩

/-- The last of some files. -/
theorem last_text {files texts : List String} {x : String} (t : List.Forall₂ (Content (σ := σ)) (files ++ [x]) texts) {b : Str} (u : Text b x)
    {v : alloc.vec.Vec Std.U8} (c : contents (σ := σ) b = ok (.Ok v)) : ∃ ts y, texts = ts ++ [y] ∧ List.Forall₂ (Content (σ := σ)) files ts ∧ v.val = bytes y := by
  obtain ⟨ts,ys,rfl,t1,l⟩ := split_ t
  cases l with
  | cons one l =>
    cases l
    obtain ⟨a,v',u',c',e⟩ := one
    have same : a = b := Slice.ext _ _ ((text_iff.mp u').trans (text_iff.mp u).symm)
    subst same
    cases given (c.symm.trans c')
    exact ⟨ts,_,rfl,t1,e⟩

theorem held {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

/-- One more file for the patterns. -/
theorem listed_ok {ps : Option (alloc.vec.Vec (bald_symbol_pattern.bytes.BytePattern (σ := σ)))} {ws files : List String} (h : Patterns ps ws files) {b : Str} {x : String} (u : Text b x)
    {v : alloc.vec.Vec Std.U8} (c : contents (σ := σ) b = ok (.Ok v)) {q} (run : add_patterns ps (alloc.vec.Vec.deref v) = ok q) :
    q.1 = .Ok () ∧ Patterns q.2 ws (files ++ [x]) ∨ ∃ e, q.1 = .Err e := by
  rcases patterns_ok run with ⟨r,ns,more,qs,f,r1,r2,r3⟩ | r
  · refine .inl ⟨r,?_⟩
    rw [r1]
    refine ⟨by simp,fun texts t => ?_⟩
    obtain ⟨ts,y,rfl,t,e⟩ := last_text t u c
    have e : (alloc.vec.Vec.deref v).val = enc y.toList := by rw [enc_toList,held]; exact e
    rw [e] at f
    have ns_ := found_names _ (Nat.le_refl _) f
    have new : List.Forall₂ Pattern_ more (MachoLink.Options.patterns y) := by
      subst ns_
      refine List.forall₂_map_right_iff.mpr ((List.forall₂_map_right_iff.mp r3).imp ?_)
      rintro p n ⟨v,v1,v2⟩
      exact ⟨String.ofList n,v,v1,v2,rfl⟩
    cases ps with
    | none =>
      obtain ⟨rfl,rfl⟩ := h
      cases t
      exact ⟨MachoLink.Options.patterns y,by simp,by rw [r2]; exact new⟩
    | some ps =>
      obtain ⟨all,perm,each⟩ := h.2 ts t
      refine ⟨all ++ MachoLink.Options.patterns y,?_,by rw [r2]; exact List.rel_append each new⟩
      simpa [List.append_assoc] using perm.append_right (MachoLink.Options.patterns y)
  · exact .inr r

theorem name_ok {b : Slice Std.U8} {r} (run : bald_args_macho_settings.lists.name b = ok r) : (∃ s, r = .Ok s ∧ b.val = bytes s) ∨ ∃ e, r = .Err e := by
  unfold bald_args_macho_settings.lists.name at run
  peel run with u e
  cases u with
  | Ok w =>
    left
    simp only at run
    peel run with s o
    rw [← given run]
    refine ⟨s,rfl,?_⟩
    have same : b = w := by
      unfold core.str.converts.from_utf8 at e
      have e := given e
      split at e
      · cases e; rfl
      · cases e
    rw [same]; exact text_iff.mp o
  | Err z =>
    right
    simp only at run
    peel run with a1 _h1
    peel run with a2 _h2
    peel run with a3 _h3
    peel run with a4 _h4
    peel run with a5 _h5
    peel run with a6 _h6
    exact ⟨_,(given run).symm⟩

/-- The aliases of a file. -/
theorem aliases_loop (text : Slice Std.U8) : ∀ (n : Nat) (i : Std.Usize) (ps : alloc.vec.Vec (String × String)) {q}, text.val.length - i.val ≤ n →
    add_aliases_loop ps text i = ok q →
    (q.1 = .Ok () ∧ ∃ ns more, Found (text.val.drop i.val) ns ∧ q.2.val = ps.val ++ more ∧
      List.Forall₂ (fun (p : String × String) n => pair_ n = some (bytes p.1,bytes p.2)) more ns) ∨ ∃ e, q.1 = .Err e := by
  intro n
  induction n with
  | zero =>
    intro i ps q h run
    have out : ¬ i < Slice.len text := by show ¬ i.val < (Slice.len text).val; simp [Slice.len]; omega
    unfold add_aliases_loop at run
    rw [LoopRounds.last (y := (.Ok (),ps)) (by simp only [add_aliases_loop.body,out,↓reduceIte])] at run
    rw [← given run]
    exact .inl ⟨rfl,[],[],by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil,by simp,.nil⟩
  | succ n step =>
    intro i ps q h run
    by_cases inside : i.val < text.val.length
    · have h' : i < Slice.len text := by show i.val < (Slice.len text).val; simp [Slice.len]; omega
      obtain ⟨m,next,e,e1,e2,e3,e4⟩ := round text i inside
      unfold add_aliases_loop at run
      rw [loop.eq_1] at run
      peel run with b be
      simp only [add_aliases_loop.body,h',↓reduceIte,e,empty_ok,bind_ok,bind_tc_ok] at be
      change (if m.val.isEmpty = true then ok (cont (ps,next)) else _) = ok b at be
      by_cases none_ : m.val = []
      · simp only [none_,List.isEmpty_nil,↓reduceIte] at be
        rw [← given be] at run
        rcases step next ps (by omega) run with ⟨r,ns,more,f,r2,r3⟩ | r
        · rw [e2] at f
          exact .inl ⟨r,ns,more,.skip e4 (e1 ▸ none_) f,r2,r3⟩
        · exact .inr r
      · have some_ : m.val.isEmpty = false := by simpa using none_
        obtain ⟨o,o1,o2⟩ := pair_ok m
        simp only [some_,Bool.false_eq_true,↓reduceIte,o1,bind_ok,bind_tc_ok] at be
        cases o with
        | none =>
          simp only at be
          peel be with a1 _h1
          peel be with a2 _h2
          peel be with a3 _h3
          peel be with a4 _h4
          peel be with a5 _h5
          peel be with a6 _h6
          rw [← given be] at run
          exact .inr ⟨_,by rw [← given run]⟩
        | some p =>
          obtain ⟨x,y⟩ := p
          simp only at be
          peel be with r1 n1
          rcases name_ok n1 with ⟨s1,rfl,b1⟩ | ⟨z,rfl⟩
          · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at be
            peel be with r2 n2
            rcases name_ok n2 with ⟨s2,rfl,b2⟩ | ⟨z,rfl⟩
            · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at be
              peel be with v p
              rw [← given be] at run
              rcases step next v (by omega) run with ⟨r,ns,more,f,r2,r3⟩ | r
              · rw [e2] at f
                refine .inl ⟨r,_,(s1,s2)::more,.take e4 (e1 ▸ none_) f,?_,.cons ?_ r3⟩
                · rw [r2,pushed p]; simp
                · rw [← e1,← o2]; simp [b1,b2]
              · exact .inr r
            · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at be
              subst be
              simp at run
              exact .inr ⟨_,by rw [← run]⟩
          · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at be
            subst be
            simp at run
            exact .inr ⟨_,by rw [← run]⟩
    · exact step i ps (by omega) run

theorem mapped_ok {α β : Type} {f : α → CoreLink.Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by cases h; exact .nil
  | x::xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y,e,h⟩ := reads h
    obtain ⟨zs,e',h⟩ := reads h
    cases h
    exact .cons e (mapped_ok e')

theorem mapped_back {α β : Type} {f : α → CoreLink.Result β} : ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun x y => f x = .ok y) xs ys → xs.mapM f = .ok ys
  | [], _, .nil => rfl
  | x::xs, _, .cons e h => by rw [List.mapM_cons,e,mapped_back h]; rfl

/-- What both find on the same lines. -/
theorem same_pairs {g : List Char → String} : ∀ {lines : List (List Char)} {more : List (String × String)} {l : List (String × String)},
    List.Forall₂ (fun (p : String × String) n => pair_ n = some (bytes p.1,bytes p.2)) more (lines.map enc) →
    List.Forall₂ (fun line q => (match MachoLink.Options.pairOn line with
      | some (target,other) => .ok (CoreLink.named (String.ofList target),CoreLink.named (String.ofList other))
      | none => .error (g line) : CoreLink.Result (String × String)) = .ok q) lines l →
    (more.map fun p => (CoreLink.named p.1,CoreLink.named p.2)) = l
  | [], _, _, .nil, .nil => rfl
  | line::lines, _, _, .cons a h, .cons b k => by
    rw [pair_enc] at a
    cases e : MachoLink.Options.pairOn line with
    | none => rw [e] at b; cases b
    | some p =>
      rw [e] at a b
      cases b
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at a
      rw [List.map_cons,same_pairs h k,← bytes_inj a.1,← bytes_inj a.2]

/-- One more file for the aliases. -/
theorem paired_ok {o : MachoLink.Options} {ps : alloc.vec.Vec (String × String)}
    (h : ∀ texts lists, List.Forall₂ (Content (σ := σ)) o.aliasFiles texts → texts.mapM MachoLink.Options.aliasList = .ok lists →
      (ps.val.map fun p => (CoreLink.named p.1,CoreLink.named p.2)).Perm (o.aliases ++ lists.flatten)) {b : Str} {x : String} (u : Text b x)
    {v : alloc.vec.Vec Std.U8} (c : contents (σ := σ) b = ok (.Ok v)) {q} (run : add_aliases ps (alloc.vec.Vec.deref v) = ok q) :
    q.1 = .Ok () ∧ (∀ texts lists, List.Forall₂ (Content (σ := σ)) (o.aliasFiles ++ [x]) texts → texts.mapM MachoLink.Options.aliasList = .ok lists →
      (q.2.val.map fun p => (CoreLink.named p.1,CoreLink.named p.2)).Perm (o.aliases ++ lists.flatten)) ∨ ∃ e, q.1 = .Err e := by
  unfold add_aliases at run
  rcases aliases_loop _ _ _ _ (Nat.le_refl _) run with ⟨r,ns,more,f,r2,r3⟩ | r
  · refine .inl ⟨r,fun texts lists t k => ?_⟩
    obtain ⟨ts,y,rfl,t,e⟩ := last_text t u c
    obtain ⟨ls,l,rfl,k1,k2⟩ := split_ (mapped_ok k)
    cases k2 with
    | cons one k2 =>
      cases k2
      have e : (alloc.vec.Vec.deref v).val = enc y.toList := by rw [enc_toList,held]; exact e
      rw [show (0#usize : Std.Usize).val = 0 from rfl,List.drop_zero,e] at f
      have ns_ := found_names _ (Nat.le_refl _) f
      subst ns_
      have new := same_pairs r3 (mapped_ok one)
      rw [r2,List.map_append,new]
      simpa [List.append_assoc] using (h ts ls t (mapped_back k1)).append_right _
  · exact .inr r

theorem read_ok {c : CommonState (σ := σ)} {option file : Str} {k : Std.U32} {q} (run : bald_args_macho_settings.lists.read c option file k = ok q) :
    (∃ v, q.1 = .Ok v ∧ contents (σ := σ) file = ok (.Ok v) ∧ ∃ fs h, q.2 = { c with args := { c.args with aux_files := fs }, aux_hash := h }) ∨ ∃ e, q.1 = .Err e := by
  unfold bald_args_macho_settings.lists.read at run
  peel run with r e
  cases r with
  | Ok v =>
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run
    peel run with p _h1
    peel run with fs _h2
    peel run with i _h3
    peel run with j _h4
    peel run with l _h5
    rw [← given run]
    exact .inl ⟨v,rfl,e,fs,l,rfl⟩
  | Err z =>
    simp only [core.result.Result.map_err] at run
    peel run with a e1
    peel e1 with b _h
    rw [← given e1] at run
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at run
    exact .inr ⟨_,by rw [← run]⟩

variable {I : Type} [Ends I] (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

open Lean Parser.Tactic in
/-- Run `lists::take` up to the names in the file. -/
macro "list_run" "[" xs:simpLemma,* "]" : tactic => `(tactic| (
  word_is $(mkIdent `t)
  obtain ⟨$(mkIdent `q),$(mkIdent `e),$(mkIdent `yes),$(mkIdent `no)⟩ :=
    ran_lists $(mkIdent `it) $(mkIdent `i) $(mkIdent `d) $(mkIdent `s) $(mkIdent `t) (option (by decide +kernel)) (by decide) (by decide) (by decide)
      (optimize_skips $(mkIdent `t) (String.append_empty).symm (by decide +kernel) (by decide +kernel) _ _) $(mkIdent `run)
  unfold bald_args_macho_settings.lists.take at $(mkIdent `e):ident
  simp [↓eq_bind,↓branch_ok,↓branch_err,LiteralText.toStr_inj,taken $(mkIdent `it) $(mkIdent `i) $(mkIdent `n),$xs,*] at $(mkIdent `e):ident
  peel $(mkIdent `e) with $(mkIdent `y) $(mkIdent `ye)
  obtain ⟨$(mkIdent `y1),$(mkIdent `y2)⟩ := $(mkIdent `y)
  rcases read_ok $(mkIdent `ye) with ⟨$(mkIdent `v),$(mkIdent `r1),$(mkIdent `held_),$(mkIdent `fs),$(mkIdent `hash),$(mkIdent `r2)⟩ | ⟨$(mkIdent `z),$(mkIdent `r1)⟩
  case inr =>
    dsimp only at $(mkIdent `r1):ident
    subst $(mkIdent `r1):ident
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at $(mkIdent `e):ident
    exact .inr ⟨_,$(mkIdent `no) _ (by rw [← $(mkIdent `e)])⟩
  dsimp only at $(mkIdent `r1):ident $(mkIdent `r2):ident
  subst $(mkIdent `r1):ident $(mkIdent `r2):ident
  simp [core.result.Result.Insts.CoreOpsTry.branch,$xs,*] at $(mkIdent `e):ident))

theorem list_word {m0 : MachoArgs (σ := σ)} {o o' : MachoLink.Options} (M : Means m0 s o) {w x : String} {f : MachoLink.Options → String → CoreLink.Result MachoLink.Options}
    (k : (w,f) ∈ MachoLink.Options.values) (into : w ∈ listNames) (v : f o x = .ok o') {a : Str} (t : Text a w) {ws : List String} (c : Sees it i (x::ws)) {r : Out σ I}
    (run : s.on it a i d = ok r) : Reads it m0 o' ws r := by
  obtain ⟨b,j,n,u,c⟩ := c
  simp only [listNames,List.mem_cons,List.not_mem_nil,or_false] at into
  rcases into with rfl | rfl | rfl | rfl <;>
    simp only [MachoLink.Options.values,List.mem_cons,Prod.mk.injEq,String.reduceEq,false_and,false_or,or_false,true_and,List.not_mem_nil] at k <;> subst k <;> cases v
  · list_run [M.exported.2]
    peel e with z ze
    obtain ⟨z1,z2⟩ := z
    rcases listed_ok M.exported.1 u held_ ze with ⟨rfl,ps⟩ | ⟨e',rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with exported := ⟨ps,rfl⟩ },c⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
  · list_run []
    peel e with z ze
    obtain ⟨z1,z2⟩ := z
    rcases listed_ok M.unexported u held_ ze with ⟨rfl,ps⟩ | ⟨e',rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with unexported := ps },c⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
  · list_run []
    peel e with z ze
    obtain ⟨z1,z2⟩ := z
    rcases listed_ok M.reexported u held_ ze with ⟨rfl,ps⟩ | ⟨e',rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with reexported := ps },c⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
  · list_run []
    peel e with z ze
    obtain ⟨z1,z2⟩ := z
    rcases paired_ok M.aliases u held_ ze with ⟨rfl,ps⟩ | ⟨e',rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with aliases := ps },c⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
#print axioms list_word
end bald_args_macho_words
