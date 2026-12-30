import DirectiveTokens
import PeLinkOptions

/-! **Bald reads the options in a `.drectve` text that the Lean linker reads there.** -/
open Aeneas Aeneas.Std Result bald_coff_directives
open DirectiveWords (blank scan text chars)
open DirectiveRuns
open DirectiveTokens (held)
namespace DirectiveReads
set_option linter.unusedSimpArgs false

/-- What an option is without its slash or dash: a name, and what follows the first colon. -/
private def parted (l : List Std.U8) : List Std.U8 × Option (List Std.U8) :=
  let n := l.findIdx fun b => b.val == 58
  (l.take n,if n < l.length then some (l.drop (n+1)) else none)

private theorem stops_same {key : Std.U8 → Bool} {l : List Std.U8} {n : Nat} (h : Stops key l n) : n = l.findIdx key := by
  have g := stops_find key l
  have a := h.le
  have b := g.le
  rcases Nat.lt_trichotomy n (l.findIdx key) with lt | same | gt
  · have in_ : n < l.length := by omega
    have := h.at_ l[n] (by rw [List.head?_drop]; exact List.getElem?_eq_getElem in_)
    rw [g.before l[n] (List.mem_take_iff_getElem.mpr ⟨n,by omega,rfl⟩)] at this; simp at this
  · exact same
  · have in_ : l.findIdx key < l.length := by omega
    have := g.at_ l[l.findIdx key] (by rw [List.head?_drop]; exact List.getElem?_eq_getElem in_)
    rw [h.before l[l.findIdx key] (List.mem_take_iff_getElem.mpr ⟨_,by omega,rfl⟩)] at this; simp at this

private theorem code (b : Std.U8) (c : Char) : (Char.ofNat b.val = c) ↔ b.val = c.toNat := by
  have low : b.val < 256 := by scalar_tac
  have valid : Nat.isValidChar b.val := .inl (by omega)
  have is : (Char.ofNat b.val).toNat = b.val := by unfold Char.ofNat; rw [dite_eq_left valid]; rfl
  constructor
  · rintro rfl; exact is.symm
  · intro h; rw [h]; exact Char.ofNat_toNat c

/-- The Lean linker parts the text at the same place. -/
private theorem parted_span (l : List Std.U8) : (chars l).span (· != ':') = (chars (parted l).1,match (parted l).2 with | none => [] | some v => ':' :: chars v) := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction l with
  | nil => simp [parted,chars]
  | cons b l ih =>
    have colon : (Char.ofNat b.val == ':') = (b.val == 58) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact code b ':'
    by_cases h : b.val = 58
    · have : Char.ofNat b.val = ':' := (code b ':').mpr h
      simp [parted,chars,List.findIdx_cons,h]
    · have no : Char.ofNat b.val ≠ ':' := fun e => h ((code b ':').mp e)
      have ne : (Char.ofNat b.val != ':') = true := by simpa using no
      simp only [Prod.mk.injEq] at ih
      simp only [chars,List.map_cons,List.takeWhile_cons,List.dropWhile_cons,ne,ite_true,Prod.mk.injEq]
      have step_ : parted (b::l) = (b :: (parted l).1,(parted l).2) := by
        simp [parted,List.findIdx_cons,h]
      rw [step_]
      exact ⟨congrArg _ ih.1,ih.2⟩

/-- An option as Bald keeps it, in the words of the Lean linker. -/
def view (name_ : List Std.U8) (value : Option (List Std.U8)) : String × Option String := ((text name_).toLower,value.map text)

private theorem splits {b : Std.U8} (l : List Std.U8) (h : b.val = 47 ∨ b.val = 45) : PeLink.Link.splitOption (text (b::l)) = view (parted l).1 (parted l).2 := by
  have mark : (Char.ofNat b.val == '/' || Char.ofNat b.val == '-') = true := by
    simp only [Bool.or_eq_true,beq_iff_eq,code]; exact h
  unfold PeLink.Link.splitOption text
  rw [String.toList_ofList]
  simp only [chars,List.map_cons,mark,ite_true]
  have := parted_span l
  unfold chars at this
  rw [this]
  unfold view text chars
  cases (parted l).2 <;> rfl

private theorem bare {b : Std.U8} (l : List Std.U8) (h : ¬ (b.val = 47 ∨ b.val = 45)) : PeLink.Link.splitOption (text (b::l)) = view [] (some (b::l)) := by
  have mark : (Char.ofNat b.val == '/' || Char.ofNat b.val == '-') = false := by
    rw [Bool.eq_false_iff]; intro e; simp only [Bool.or_eq_true,beq_iff_eq,code] at e; exact h e
  unfold PeLink.Link.splitOption text
  rw [String.toList_ofList]
  simp only [chars,List.map_cons,mark,Bool.false_eq_true,ite_false]
  simp [view,text,chars,String.toLower]

private theorem stripped (t : Slice Std.U8) (k : Std.U8) : ∃ o, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) core.cmp.PartialEqU8 t (Array.make 1#usize [k]) = ok o ∧
    ((∃ r, o = some r ∧ t.val = k :: r.val) ∨ o = none ∧ t.val.head? ≠ some k) := by
  have run := core.slice.Slice.strip_prefix_u8 (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) t (Array.make 1#usize [k]) (Array.to_slice (Array.make 1#usize [k])) rfl
  refine ⟨_,run,?_⟩
  cases h : t.val with
  | nil => right; simp [Slice.length]
  | cons b l =>
    by_cases e : b = k
    · left; subst e; simp [Slice.length,Slice.cutAt,h]
    · right; simp [Slice.length,e]

/-- An option without quotation marks. -/
private theorem split_exact (t : Slice Std.U8) (b : Std.U8) (l : List Std.U8) (is : t.val = b :: l) :
    ∃ o, split t = ok o ∧ match o with
      | none => ¬ (b.val = 47 ∨ b.val = 45)
      | some (n,v) => (b.val = 47 ∨ b.val = 45) ∧ n.val = (parted l).1 ∧ v.map (·.val) = (parted l).2 := by
  have cut : ∀ r : Slice Std.U8, r.val = l → ∃ o it, core.slice.iter.IteratorSliceIter.position split.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ⟨r,0⟩ () = ok (o,it) ∧
      ((∃ k z a c, o = some k ∧ core.slice.index.SliceIndexRangeToUsizeSlice.index {«end» := k} r = ok a ∧ k + 1#usize = ok z ∧ Usize.wrapping_add k 1#usize = z ∧
          core.slice.index.SliceIndexRangeFromUsizeSlice.index {start := z} r = ok c ∧ a.val = (parted l).1 ∧ some c.val = (parted l).2) ∨
        o = none ∧ r.val = (parted l).1 ∧ none = (parted l).2) := by
    intro r rl
    have top := r.property
    obtain ⟨o,it,run,found⟩ := search split.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () (fun b => b.val == 58) (fun x => by
      show ok (decide (x = 58#u8),()) = _
      congr 2
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq,beq_iff_eq]
      exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩) r
    refine ⟨o,it,run,?_⟩
    rcases found with ⟨k,rfl,stops,lt⟩ | ⟨rfl,stops⟩
    · have at_ := stops_same stops
      obtain ⟨s,c1,sv⟩ := Stub.head r k (by omega)
      obtain ⟨z,p1,p2,zv⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at zv
      obtain ⟨s1,c2,sv1⟩ := Stub.tail r z (by omega)
      refine .inl ⟨k,z,s,s1,rfl,c1,p1,p2,c2,?_,?_⟩
      · simp only [parted]; rw [sv,at_,rl]
      · rw [at_] at lt
        rw [rl] at lt at_
        simp only [parted,lt,ite_true]; rw [sv1,zv,at_,rl]
    · have at_ := stops_same stops
      rw [rl] at at_
      refine .inr ⟨rfl,?_,?_⟩
      · simp only [parted]; rw [← at_,List.take_length,rl]
      · simp only [parted]; rw [← at_]; simp
  unfold split
  obtain ⟨o1,s1,is1⟩ := stripped t 47#u8
  obtain ⟨o2,s2,is2⟩ := stripped t 45#u8
  rcases is1 with ⟨r,rfl,ts⟩ | ⟨rfl,no1⟩
  · rw [is] at ts; simp only [List.cons.injEq] at ts
    have mark : b.val = 47 ∨ b.val = 45 := .inl (by rw [ts.1]; rfl)
    obtain ⟨o,it,run,⟨k,z,a,c,rfl,c1,p1,p2,c2,av,cv⟩ | ⟨rfl,av,cv⟩⟩ := cut r ts.2.symm
    · refine ⟨some (a,some c),?_,mark,av,cv⟩
      simp only [s1,core.option.Option.or_else,core.option.Try.branch,core.slice.Slice.iter,run,uncurry_apply_pair,core.slice.index.Slice.index,c1,c2,p1,p2,lift,bind_ok,bind_tc_ok]
    · refine ⟨some (r,none),?_,mark,av,cv⟩
      simp only [s1,core.option.Option.or_else,core.option.Try.branch,core.slice.Slice.iter,run,uncurry_apply_pair,lift,bind_ok,bind_tc_ok]
  · rcases is2 with ⟨r,rfl,ts⟩ | ⟨rfl,no2⟩
    · rw [is] at ts; simp only [List.cons.injEq] at ts
      have mark : b.val = 47 ∨ b.val = 45 := .inr (by rw [ts.1]; rfl)
      obtain ⟨o,it,run,⟨k,z,a,c,rfl,c1,p1,p2,c2,av,cv⟩ | ⟨rfl,av,cv⟩⟩ := cut r ts.2.symm
      · refine ⟨some (a,some c),?_,mark,av,cv⟩
        simp only [s1,core.option.Option.or_else,split.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once,s2,core.option.Try.branch,core.slice.Slice.iter,run,uncurry_apply_pair,core.slice.index.Slice.index,c1,c2,p1,p2,lift,bind_ok,bind_tc_ok]
      · refine ⟨some (r,none),?_,mark,av,cv⟩
        simp only [s1,core.option.Option.or_else,split.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once,s2,core.option.Try.branch,core.slice.Slice.iter,run,uncurry_apply_pair,lift,bind_ok,bind_tc_ok]
    · refine ⟨none,?_,?_⟩
      · simp only [s1,core.option.Option.or_else,split.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8.call_once,s2,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
      · rw [is] at no1 no2
        rintro (h | h)
        · exact no1 (by rw [List.head?_cons]; exact congrArg some (UScalar.eq_of_val_eq h))
        · exact no2 (by rw [List.head?_cons]; exact congrArg some (UScalar.eq_of_val_eq h))

/-- The words that the Lean linker finds from a place on. -/
def words (t : Slice Std.U8) (i : Nat) : List String := (scan false none [] (t.val.drop i)).filter (· != "")

private theorem nameless : held (.Borrowed (Array.to_slice (Std.Array.empty Std.U8))) = [] := by simp [held,Std.Array.empty]

private theorem rounds (t : Slice Std.U8) : ∀ (n : Nat) (i : Std.Usize), t.val.length - i.val = n → i.val ≤ t.val.length →
    ∃ o e, Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop i t = ok (o,e) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧
      match o with
      | none => words t i.val = []
      | some x => i.val < e.val ∧ ∃ w, words t i.val = w :: words t e.val ∧ PeLink.Link.splitOption w = view (held x.name) (x.value.map held) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i left le
  have top := t.property
  have goes : ∀ j : Std.Usize, Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body t i = ok (.cont j) → i.val < j.val → j.val ≤ t.val.length → words t i.val = words t j.val →
      ∃ o e, Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop i t = ok (o,e) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧
        match o with
        | none => words t i.val = []
        | some x => i.val < e.val ∧ ∃ w, words t i.val = w :: words t e.val ∧ PeLink.Link.splitOption w = view (held x.name) (x.value.map held) := by
    intro j round lt le' same
    obtain ⟨o,e,run,a,b,all⟩ := ih (t.val.length-j.val) (by omega) j rfl le'
    refine ⟨o,e,?_,by omega,b,?_⟩
    · rw [← run]; unfold Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop; exact LoopRounds.more round
    · rw [same]; cases o with
      | none => exact all
      | some x => exact ⟨by omega,all.2⟩
  by_cases more : i.val < t.val.length
  · have in_ : i < t.len := by rw [UScalar.lt_equiv]; simpa using more
    have ne : i ≠ t.len := fun h => by rw [h] at more; simp at more
    obtain ⟨b,read,is⟩ := Straight.result (Slice.index_usize_spec t i more)
    have cons : t.val.drop i.val = b :: t.val.drop (i.val+1) := by rw [is]; exact List.drop_eq_getElem_cons more
    cases bl : blank b with
    | true =>
      obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at jv
      refine goes j ?_ (by omega) (by omega) ?_
      · simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,read,separator_exact,bl,lift,p1,p2,bind_ok,bind_tc_ok]
      · unfold words; rw [cons,DirectiveWords.scan_blank _ _ _ bl,jv]
    | false =>
      obtain ⟨e,c,run,lt,le',same⟩ := DirectiveTokens.token_exact t i b _ cons bl
      have same : words t i.val = (if text (held c) = "" then [] else [text (held c)]) ++ words t e.val := by
        unfold words
        rw [same,DirectiveWords.scan_done,List.reverse_singleton,List.filter_append]
        congr 1
        by_cases h : text (held c) = "" <;> simp [h]
      have empty : text (held c) = "" ↔ held c = [] := by simp [text,chars]
      obtain ⟨s,view_,sv⟩ : ∃ s : Slice Std.U8, alloc.borrow.Cow.deref (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) c = ok s ∧ s.val = held c := by
        cases c with
        | Borrowed s => exact ⟨s,rfl,rfl⟩
        | Owned v => exact ⟨v.deref,rfl,Slice.from_val _ _⟩
      cases h : held c with
      | nil =>
        refine goes e ?_ lt le' (by rw [same,ite_eq_left (empty.mpr h)]; rfl)
        have none_ : core.slice.Slice.is_empty s = ok true := by rw [h] at sv; simp [core.slice.Slice.is_empty,sv]
        simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,ite_false,ne,read,separator_exact,bl,Bool.false_eq_true,run,uncurry_apply_pair,view_,none_,bind_ok,bind_tc_ok]
      | cons x l =>
        have some_ : core.slice.Slice.is_empty s = ok false := by rw [h] at sv; simp [core.slice.Slice.is_empty,sv]
        rw [ite_eq_right (by rw [empty,h]; simp),h] at same
        have start : Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop i t = Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop i t := rfl
        unfold Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop
        have finish : ∀ d : Directive, Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body t i = ok (.done (some d,e)) → PeLink.Link.splitOption (text (x::l)) = view (held d.name) (d.value.map held) →
            ∃ o e, loop (fun s => Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body t s) i = ok (o,e) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧
              match o with
              | none => words t i.val = []
              | some x => i.val < e.val ∧ ∃ w, words t i.val = w :: words t e.val ∧ PeLink.Link.splitOption w = view (held x.name) (x.value.map held) :=
          fun d last reads => ⟨some d,e,LoopRounds.last last,by omega,le',lt,_,same,reads⟩
        cases c with
        | Borrowed p =>
          have pv : p.val = x::l := h
          obtain ⟨o,cut,all⟩ := split_exact p x l pv
          cases o with
          | none =>
            refine finish ⟨.Borrowed (Array.to_slice (Std.Array.empty Std.U8)),some (.Borrowed p),i,e⟩ ?_ (by rw [bare l all,nameless,Option.map_some,h])
            simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,ite_false,ne,read,separator_exact,bl,Bool.false_eq_true,run,uncurry_apply_pair,view_,some_,cut,lift,bind_ok,bind_tc_ok]
          | some q =>
            obtain ⟨n,v⟩ := q
            obtain ⟨mark,nv,vv⟩ := all
            refine finish ⟨.Borrowed n,v.map .Borrowed,i,e⟩ ?_ (by rw [splits l mark,← nv,← vv]; cases v <;> rfl)
            simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,ite_false,ne,read,separator_exact,bl,Bool.false_eq_true,run,uncurry_apply_pair,view_,some_,cut,lift,bind_ok,bind_tc_ok]
            cases v <;> simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleSharedABCow.call_once,alloc.borrow.Cow.Borrowed.constructor]
        | Owned p =>
          have pv : (alloc.vec.Vec.deref p).val = x::l := (Slice.from_val _ _).trans h
          obtain ⟨o,cut,all⟩ := split_exact _ x l pv
          cases o with
          | none =>
            refine finish ⟨.Borrowed (Array.to_slice (Std.Array.empty Std.U8)),some (.Owned p),i,e⟩ ?_ (by rw [bare l all,nameless,Option.map_some,h])
            simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,ite_false,ne,read,separator_exact,bl,Bool.false_eq_true,run,uncurry_apply_pair,view_,some_,cut,lift,bind_ok,bind_tc_ok]
          | some q =>
            obtain ⟨n,v⟩ := q
            obtain ⟨mark,nv,vv⟩ := all
            have copy : ∀ s : Slice Std.U8, ∃ w, alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok w ∧ w.val = s.val := fun s => by
              obtain ⟨w,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
              exact ⟨w,run,by rw [is]; rfl⟩
            obtain ⟨n',n1,n2⟩ := copy n
            cases v with
            | none =>
              refine finish ⟨.Owned n',none,i,e⟩ ?_ (by rw [splits l mark,← nv,← vv]; simp only [held,n2]; rfl)
              simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,ite_false,ne,read,separator_exact,bl,Bool.false_eq_true,run,uncurry_apply_pair,view_,some_,cut,n1,core.option.Option.map,lift,bind_ok,bind_tc_ok]
            | some v =>
              obtain ⟨v',v1,v2⟩ := copy v
              refine finish ⟨.Owned n',some (.Owned v'),i,e⟩ ?_ (by rw [splits l mark,← nv,← vv]; simp only [held,n2,Option.map_some,v2])
              simp only [Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body,in_,ite_true,ite_false,ne,read,separator_exact,bl,Bool.false_eq_true,run,uncurry_apply_pair,view_,some_,cut,n1,v1,core.option.Option.map,
                IteratorDirectivesDirective.next.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Cow2SliceU8VecU8.call_once,lift,bind_ok,bind_tc_ok]
  · have out : ¬ i < t.len := by rw [UScalar.lt_equiv]; simpa using more
    have all : i = t.len := UScalar.eq_of_val_eq (by simp only [Slice.len_val,Slice.length]; omega)
    refine ⟨none,i,?_,le_refl _,le,?_⟩
    · unfold Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop
      refine LoopRounds.last ?_
      unfold Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next_loop.body
      rw [ite_eq_right out,ite_eq_left all]
    · unfold words; rw [List.drop_eq_nil_of_le (by omega)]; rfl

/-- Bald's iterator after some of the text. -/
inductive Lists : Directives → List Directive → Prop
  | done {d e} : Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next d = ok (none,e) → Lists d []
  | more {d e x xs} : Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next d = ok (some x,e) → Lists e xs → Lists d (x::xs)

/-- **The options that Bald lists from a text are the words that the Lean linker splits it into, each with the same name and value.** LLD skips
empty words, and so do both. -/
theorem options_exact (t : Slice Std.U8) : ∃ d xs, directives t = ok d ∧ Lists d xs ∧
    ((CoreLink.Command.splitWindows (text t.val)).filter (· != "")).map PeLink.Link.splitOption = xs.map fun x => view (held x.name) (x.value.map held) := by
  have all : ∀ (n : Nat) (i : Std.Usize), t.val.length - i.val = n → i.val ≤ t.val.length → ∃ xs, Lists ⟨t,i⟩ xs ∧
      (words t i.val).map PeLink.Link.splitOption = xs.map fun x => view (held x.name) (x.value.map held) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i left le
    obtain ⟨o,e,run,a,b,said⟩ := rounds t _ i rfl le
    have next : Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next ⟨t,i⟩ = ok (o,⟨t,e⟩) := by
      unfold Directives.Insts.CoreIterTraitsIteratorIteratorDirective.next
      simp only [run,uncurry_apply_pair,bind_ok,bind_tc_ok]
    cases o with
    | none => exact ⟨[],.done next,by rw [said]; rfl⟩
    | some x =>
      obtain ⟨lt,w,first,reads⟩ := said
      obtain ⟨xs,lists,rest⟩ := ih (t.val.length-e.val) (by omega) e rfl b
      exact ⟨x::xs,.more next lists,by rw [first,List.map_cons,List.map_cons,reads,rest]⟩
  obtain ⟨xs,lists,same⟩ := all _ 0#usize rfl (by simp)
  refine ⟨_,xs,rfl,lists,?_⟩
  rw [← same]
  unfold words scan CoreLink.Command.splitWindows text
  rw [String.toList_ofList]; rfl
#print axioms options_exact

end DirectiveReads
