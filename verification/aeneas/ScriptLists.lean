import ScriptWords

/-! The lists of files that Bald reads from the words of a library script. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_script ScriptSplit ScriptWords
set_option linter.unusedSimpArgs false
namespace ScriptLists

abbrev Spelling := List Char

/-- A word that can only name a file or, after `-l`, a library. -/
def Names (n : Spelling) : Prop := (∃ c rest, n = '-'::'l'::c::rest) ∨
  ∃ c rest, n = c::rest ∧ (c = '/' ∨ c = '.' ∨ c = '_' ∨ c.isLower = true)

/-- The words between the parentheses, and the names in them. The flag tells whether AS_NEEDED is open. -/
inductive Body : Bool → List Spelling → List (Spelling × Bool) → Prop
  | nil : Body false [] []
  | file {b n ws ns} : Names n → Body b ws ns → Body b (n::ws) ((n,b)::ns)
  | «open» {ws ns} : Body true ws ns → Body false ("AS_NEEDED".toList::['(']::ws) ns
  | close {ws ns} : Body false ws ns → Body true ([')']::ws) ns

def command (group : Bool) : Spelling := if group then "GROUP".toList else "INPUT".toList

/-- The commands of a script: whether it is GROUP, and its files. -/
inductive Commands : List Spelling → List (Bool × List (Spelling × Bool)) → Prop
  | nil : Commands [] []
  | cons {g body ns rest cs} : Body false body ns → ns ≠ [] → Commands rest cs →
      Commands (command g::['(']::(body ++ [')']::rest)) ((g,ns)::cs)

/-- Bald's list: the groups have numbers from one. -/
def number : Nat → List (Bool × List (Spelling × Bool)) → List (Spelling × Bool × Nat)
  | _,[] => []
  | k,(true,ns)::cs => ns.map (fun n => (n.1,n.2,k+1)) ++ number (k+1) cs
  | k,(false,ns)::cs => ns.map (fun n => (n.1,n.2,0)) ++ number k cs

def groups (cs : List (Bool × List (Spelling × Bool))) : Nat := (cs.filter Prod.fst).length

theorem number_append (k : Nat) (a b : List (Bool × List (Spelling × Bool))) :
    number k (a ++ b) = number k a ++ number (k + groups a) b := by
  induction a generalizing k with
  | nil => rfl
  | cons c a ih =>
    obtain ⟨g,ns⟩ := c
    cases g with
    | false => simp [number,ih,groups]
    | true => simp [number,ih,groups]; congr 1; omega

def view (text : Slice Std.U8) (e : Entry) : Spelling × Bool × Nat := (spell text e.name,e.as_needed,e.group.val)

/-! ## One word -/

theorem chr_injective : Function.Injective chr := by
  intro a b h
  have back : ∀ b : Std.U8, (chr b).toNat = b.val := by apply all_bytes; decide +kernel
  exact UScalar.eq_of_val_eq (by rw [← back a,← back b,h])

theorem is_run (text : Slice Std.U8) (ws : Slice Word) (inside : ∀ w ∈ ws.val, Inside text w) (i : Std.Usize) (lit : Slice Std.U8) :
    bald_library_script.is text ws i lit = ok (decide ((ws.val.map (spell text))[i.val]? = some (lit.val.map chr))) := by
  unfold bald_library_script.is
  by_cases more : i.val < ws.val.length
  · have c : i < Slice.len ws := by simpa using more
    obtain ⟨w,run,e⟩ := Straight.result (Slice.index_usize_spec ws i more)
    have good := inside w (by rw [e]; exact List.getElem_mem more)
    obtain ⟨s,cut,s_is⟩ : ∃ s : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text
        { start := w.start, «end» := w.end } = ok s ∧ s.val = (text.val.drop w.start.val).take (w.end.val - w.start.val) := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
      rw [ite_eq_left ⟨by have := good.1; scalar_tac,good.2⟩]
      exact ⟨_,rfl,by simp [List.slice]⟩
    simp only [c,ite_true,run,bind_ok,cut,core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff,List.getElem?_map,List.getElem?_eq_getElem more,← e]
    have s : spell text w = s.val.map chr := by
      rw [s_is]; simp [spell,chars]
    simp only [Option.map_some,Option.some.injEq]
    rw [s,(List.map_injective_iff.mpr chr_injective).eq_iff,
      (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
  · have c : ¬ i < Slice.len ws := by simpa using more
    simp only [c,ite_false]
    rw [List.getElem?_eq_none (by simpa using more)]
    rfl

theorem is_literal {text : Slice Std.U8} {ws : Slice Word} (inside : ∀ w ∈ ws.val, Inside text w) (i : Std.Usize) {n : Std.Usize}
    (lit : Std.Array Std.U8 n) (word : Spelling) (same : lit.val.map chr = word) :
    bald_library_script.is text ws i (Array.to_slice lit) = ok (decide ((ws.val.map (spell text))[i.val]? = some word)) := by
  rw [is_run text ws inside i,← same]
  simp

theorem name_word (text : Slice Std.U8) (w : Word) (good : Inside text w) :
    ∃ r, is_name text w = ok r ∧ (r = true → Names (spell text w)) := by
  obtain ⟨lt,le⟩ := good
  obtain ⟨b,read,_,d⟩ := byte text w.start (by omega)
  have first : spell text w = chr b :: ((chars text).drop (w.start.val+1)).take (w.end.val - (w.start.val+1)) := by
    unfold spell
    rw [d,show w.end.val - w.start.val = (w.end.val - (w.start.val+1)) + 1 by omega,List.take_succ_cons]
  unfold is_name
  simp only [read,bind_ok]
  by_cases dash : b = 45#u8
  · obtain ⟨n,sub,sub_wrap,n_is⟩ := Straight.minusSize w.end w.start (by omega)
    simp only [dash,ite_true,sub,sub_wrap,lift,bind_ok]
    by_cases long : n > 2#usize
    · have long' : 2 < n.val := by simpa using long
      obtain ⟨q,add,wrap,q_is⟩ := after w.start 1#usize text (by simp; omega)
      have q_is : q.val = w.start.val + 1 := by simpa using q_is
      obtain ⟨b',read',_,d'⟩ := byte text q (by omega)
      simp only [long,ite_true,add,wrap,lift,bind_ok,read']
      refine ⟨_,rfl,fun yes => .inl ?_⟩
      have l : b' = 108#u8 := by simpa using yes
      have more : q.val + 1 < (chars text).length := by rw [length_chars]; omega
      refine ⟨(chars text)[q.val+1],((chars text).drop (q.val+1+1)).take (w.end.val - (q.val+1+1)),?_⟩
      rw [first,← q_is,d',show w.end.val - q.val = (w.end.val - (q.val+1+1)) + 1 + 1 by omega,List.take_succ_cons,
        List.drop_eq_getElem_cons more,List.take_succ_cons,dash,l]
      rfl
    · simp only [long,ite_false]
      exact ⟨_,rfl,by simp⟩
  · simp only [dash,ite_false]
    rw [first]
    by_cases slash : b = 47#u8
    · exact ⟨true,by simp only [slash,ite_true],fun _ => .inr ⟨_,_,rfl,.inl ((slash_eq b).mp slash)⟩⟩
    by_cases dot : b = 46#u8
    · refine ⟨true,by simp [dot],fun _ => .inr ⟨_,_,rfl,.inr (.inl ?_)⟩⟩
      subst dot; decide +kernel
    by_cases under : b = 95#u8
    · refine ⟨true,by simp [under],fun _ => .inr ⟨_,_,rfl,.inr (.inr (.inl ?_))⟩⟩
      subst under; decide +kernel
    exact ⟨_,by simp only [slash,dot,under,ite_false]; exact lower_run b,fun yes => .inr ⟨_,_,rfl,.inr (.inr (.inr yes))⟩⟩

/-! ## One list -/

variable {text : Slice Std.U8} {ws : Slice Word}

/-- The words from here on. -/
def from_ (text : Slice Std.U8) (ws : Slice Word) (i : Nat) : List Spelling := (ws.val.map (spell text)).drop i

theorem at_word {i : Nat} {w : Spelling} (h : (ws.val.map (spell text))[i]? = some w) :
    i < ws.val.length ∧ from_ text ws i = w :: from_ text ws (i+1) := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨by simpa using lt,?_⟩
  unfold from_
  rw [List.drop_eq_getElem_cons lt,e]

theorem next_word (i k : Std.Usize) (h : i.val + k.val ≤ ws.val.length) : ∃ q, i + k = ok q ∧ Std.Usize.wrapping_add i k = q ∧
    q.val = i.val + k.val := by
  obtain ⟨q,add,wrap,q_is⟩ := Straight.plusSize i k (by have : ws.val.length ≤ Std.Usize.max := ws.property; omega)
  exact ⟨q,add,wrap,q_is⟩

/-- What the loop over a list has read. -/
structure Reading (text : Slice Std.U8) (ws : Slice Word) (group : Std.U32) (start : Nat) (before entries : List Entry) (at_ : Nat)
    (needed empty : Bool) : Prop where
  le : at_ ≤ ws.val.length
  low : start ≤ at_
  few : entries.length ≤ at_
  read : ∃ pre ns, from_ text ws start = pre ++ from_ text ws at_ ∧
    entries.map (view text) = before.map (view text) ++ ns.map (fun n => (n.1,n.2,group.val)) ∧
    (∀ body more, Body needed body more → Body false (pre ++ body) (ns ++ more)) ∧ (empty = false → ns ≠ [])

/-- What a whole list has added. -/
def Added (text : Slice Std.U8) (ws : Slice Word) (group : Std.U32) (start : Nat) (before entries : List Entry) (e : Nat) : Prop :=
  e ≤ ws.val.length ∧ start < e ∧ entries.length ≤ e ∧ ∃ body ns, from_ text ws start = body ++ [')'] :: from_ text ws e ∧
    Body false body ns ∧ ns ≠ [] ∧ entries.map (view text) = before.map (view text) ++ ns.map (fun n => (n.1,n.2,group.val))

theorem list_loop_run (inside : ∀ w ∈ ws.val, Inside text w) (group : Std.U32) (before : alloc.vec.Vec Entry) (start : Std.Usize)
    (le : start.val ≤ ws.val.length) (few : before.val.length ≤ start.val) :
    list_loop text ws group before start false true ⦃ r => ∀ e, r.1 = some e → Added text ws group start.val before.val r.2.val e.val ⦄ := by
  unfold list_loop
  apply loop.spec_decr_nat (fun p => ws.val.length - p.2.1.val)
    (fun p => Reading text ws group start.val before.val p.1.val p.2.1.val p.2.2.1 p.2.2.2)
  · rintro ⟨entries,p,needed,empty⟩ ⟨le,low,few,pre,ns,whole,views,grammar,some_⟩
    dsimp only at le low few whole views grammar some_ ⊢
    unfold list_loop.body
    by_cases more : p.val < ws.val.length
    · have c : p < Slice.len ws := by simpa using more
      obtain ⟨q,add,wrap,q_is⟩ := next_word (ws := ws) p 1#usize (by simpa using more)
      have q_is : q.val = p.val + 1 := by simpa using q_is
      simp only [c,ite_true,lift,bind_ok,is_literal inside p (Std.Array.make 1#usize [41#u8]) [')'] (by decide +kernel),
        is_literal inside p (Std.Array.make 9#usize [65#u8,83#u8,95#u8,78#u8,69#u8,69#u8,68#u8,69#u8,68#u8]) "AS_NEEDED".toList (by decide +kernel)]
      by_cases close : (ws.val.map (spell text))[p.val]? = some [')']
      · obtain ⟨_,here⟩ := at_word close
        simp only [close,decide_true,ite_true]
        cases empty with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true,ite_false,add,wrap,lift,bind_ok]
          cases needed with
          | true =>
            simp only [ite_true,WP.spec_ok]
            refine ⟨⟨by omega,by omega,by omega,pre ++ [[')']],ns,?_,views,fun body more b => ?_,some_⟩,by omega⟩
            · rw [whole,here,q_is]; simp
            · simpa using grammar _ _ (Body.close b)
          | false =>
            simp only [Bool.false_eq_true,ite_false,WP.spec_ok]
            intro e h
            cases h
            refine ⟨by omega,by omega,by omega,pre,ns,?_,by simpa using grammar [] [] .nil,some_ rfl,views⟩
            rw [whole,here,q_is]
      · simp only [close,decide_false,Bool.false_eq_true,ite_false]
        by_cases scope : (ws.val.map (spell text))[p.val]? = some "AS_NEEDED".toList
        · obtain ⟨_,here⟩ := at_word scope
          simp only [scope,decide_true,ite_true]
          cases needed with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true,ite_false,add,wrap,lift,bind_ok,is_literal inside q (Std.Array.make 1#usize [40#u8]) ['('] (by decide +kernel)]
            by_cases paren : (ws.val.map (spell text))[q.val]? = some ['(']
            · obtain ⟨lt,here'⟩ := at_word paren
              obtain ⟨q2,add2,wrap2,q2_is⟩ := next_word (ws := ws) p 2#usize (by simp; omega)
              have q2_is : q2.val = p.val + 2 := by simpa using q2_is
              simp only [paren,decide_true,ite_true,add2,wrap2,lift,bind_ok,WP.spec_ok]
              refine ⟨⟨by omega,by omega,by omega,pre ++ ["AS_NEEDED".toList,['(']],ns,?_,views,fun body more b => ?_,by simp⟩,by omega⟩
              · rw [whole,here,← q_is,here',q_is,q2_is]; simp
              · simpa using grammar _ _ (Body.open b)
            · simp only [paren,decide_false,Bool.false_eq_true,ite_false,WP.spec_ok]
              intro e h; cases h
        · obtain ⟨w,run,e⟩ := Straight.result (Slice.index_usize_spec ws p more)
          have good := inside w (by rw [e]; exact List.getElem_mem more)
          obtain ⟨r,ran,names⟩ := name_word text w good
          simp only [scope,decide_false,Bool.false_eq_true,ite_false,run,bind_ok,ran]
          cases r with
          | false => simp
          | true =>
            obtain ⟨entries',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec entries ({ «name» := w, as_needed := needed, group := group } : Entry)
              (by have : ws.val.length ≤ Std.Usize.max := ws.property; omega))
            obtain ⟨_,here⟩ := at_word (text := text) (ws := ws) (i := p.val) (w := spell text w) (by simp [e,more])
            simp only [ite_true,push,add,wrap,lift,bind_ok,WP.spec_ok]
            refine ⟨⟨by omega,by omega,by rw [is]; simp; omega,pre ++ [spell text w],ns ++ [(spell text w,needed)],?_,?_,fun body more b => ?_,by simp⟩,by omega⟩
            · rw [whole,here,q_is]; simp
            · rw [is]; simp [views,view]
            · simpa using grammar _ _ (Body.file (names rfl) b)
    · have c : ¬ p < Slice.len ws := by simpa using more
      simp [c]
  · exact ⟨le,Nat.le_refl _,few,[],[],by simp,by simp,fun _ _ b => by simpa using b,by simp⟩

theorem list_run (inside : ∀ w ∈ ws.val, Inside text w) (group : Std.U32) (before : alloc.vec.Vec Entry) (start : Std.Usize)
    (few : before.val.length ≤ start.val) : ∃ r, list text ws start group before = ok r ∧ ∀ e, r.1 = some e →
      e.val ≤ ws.val.length ∧ start.val < e.val ∧ r.2.val.length ≤ e.val ∧ ∃ body ns,
        from_ text ws start.val = ['('] :: (body ++ [')'] :: from_ text ws e.val) ∧ Body false body ns ∧ ns ≠ [] ∧
          r.2.val.map (view text) = before.val.map (view text) ++ ns.map (fun n => (n.1,n.2,group.val)) := by
  unfold list
  simp only [lift,bind_ok,is_literal inside start (Std.Array.make 1#usize [40#u8]) ['('] (by decide +kernel)]
  by_cases paren : (ws.val.map (spell text))[start.val]? = some ['(']
  · obtain ⟨lt,here⟩ := at_word paren
    obtain ⟨q,add,wrap,q_is⟩ := next_word (ws := ws) start 1#usize (by simpa using lt)
    have q_is : q.val = start.val + 1 := by simpa using q_is
    obtain ⟨r,run,out⟩ := Straight.result (list_loop_run inside group before q (by omega) (by omega))
    simp only [paren,decide_true,ite_true,add,wrap,lift,bind_ok]
    refine ⟨r,run,fun e is => ?_⟩
    obtain ⟨le,lt',few',body,ns,whole,grammar,some_,views⟩ := out e is
    exact ⟨le,by omega,few',body,ns,by rw [here,← q_is,whole],grammar,some_,views⟩
  · simp only [paren,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,by intro e h; cases h⟩

/-! ## All lists -/

/-- What the loop over the commands has read. -/
structure Lists (text : Slice Std.U8) (ws : Slice Word) (start : Nat) (at_ : Nat) (entries : List Entry) (count : Nat) : Prop where
  le : at_ ≤ ws.val.length
  few : entries.length ≤ at_
  low : count ≤ at_
  read : ∃ pre cs, from_ text ws start = pre ++ from_ text ws at_ ∧ (∀ rest more, Commands rest more → Commands (pre ++ rest) (cs ++ more)) ∧
    entries.map (view text) = number 0 cs ∧ count = groups cs

theorem lists_run (inside : ∀ w ∈ ws.val, Inside text w) (start : Std.Usize) (le : start.val ≤ ws.val.length)
    (short : ws.val.length ≤ 65536) : ∃ r, lists text ws start = ok r ∧ ∀ entries, r = some entries →
      ∃ cs, Commands (from_ text ws start.val) cs ∧ entries.val.map (view text) = number 0 cs := by
  apply Straight.result
  unfold lists lists_loop
  apply loop.spec_decr_nat (fun p => ws.val.length - p.1.val) (fun p => Lists text ws start.val p.1.val p.2.1.val p.2.2.val)
  · rintro ⟨p,entries,count⟩ ⟨le,few,low,pre,cs,whole,grammar,views,count_is⟩
    dsimp only at le few low whole grammar views count_is ⊢
    unfold lists_loop.body
    by_cases more : p.val < ws.val.length
    · have c : p < Slice.len ws := by simpa using more
      obtain ⟨q,add,wrap,q_is⟩ := next_word (ws := ws) p 1#usize (by simpa using more)
      have q_is : q.val = p.val + 1 := by simpa using q_is
      simp only [c,ite_true,lift,bind_ok,is_literal inside p (Std.Array.make 5#usize [71#u8,82#u8,79#u8,85#u8,80#u8]) (command true) (by decide +kernel),
        is_literal inside p (Std.Array.make 5#usize [73#u8,78#u8,80#u8,85#u8,84#u8]) (command false) (by decide +kernel)]
      -- What one more command adds.
      have one (g : Bool) (k count' : Std.U32) (k_is : k.val = if g then count.val+1 else 0) (count'_is : count'.val = count.val + if g then 1 else 0)
          (here : (ws.val.map (spell text))[p.val]? = some (command g)) : ∃ r, list text ws q k entries = ok r ∧ ∀ e, r.1 = some e →
            Lists text ws start.val e.val r.2.val count'.val ∧ ws.val.length - e.val < ws.val.length - p.val := by
        obtain ⟨r,run,out⟩ := list_run inside k entries q (by omega)
        refine ⟨r,run,fun e is => ?_⟩
        obtain ⟨le',lt,few',body,ns,whole',b,some_,views'⟩ := out e is
        obtain ⟨_,first⟩ := at_word here
        refine ⟨⟨le',few',by cases g <;> simp at count'_is <;> omega,pre ++ command g :: ['('] :: (body ++ [[')']]),cs ++ [(g,ns)],?_,fun rest more' h => ?_,?_,?_⟩,by omega⟩
        · rw [whole,first,← q_is,whole']; simp
        · have := grammar _ _ (Commands.cons (g := g) b some_ h)
          simpa using this
        · rw [views',views,number_append,← count_is,k_is]
          cases g <;> simp [number]
        · rw [count'_is,count_is]
          cases g <;> simp [groups]
      by_cases grouped : (ws.val.map (spell text))[p.val]? = some (command true)
      · obtain ⟨n,inc,inc_wrap,n_is⟩ := Straight.plus32 count 1#u32 (by simp; scalar_tac)
        have n_is : n.val = count.val + 1 := by simpa using n_is
        obtain ⟨⟨o,entries'⟩,run,out⟩ := one true n n (by simpa using n_is) (by simpa using n_is) grouped
        simp only [grouped,decide_true,ite_true,inc,inc_wrap,bind_ok,add,wrap,lift,run]
        cases o with
        | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
        | some e =>
          simp only [uncurry,core.option.Try.branch,bind_ok,WP.spec_ok]
          exact out e rfl
      · by_cases plain : (ws.val.map (spell text))[p.val]? = some (command false)
        · obtain ⟨⟨o,entries'⟩,run,out⟩ := one false 0#u32 count (by simp) (by simp) plain
          simp only [grouped,decide_false,Bool.false_eq_true,ite_false]
          simp only [plain,decide_true,ite_true,bind_ok,add,wrap,lift,run]
          cases o with
          | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
          | some e =>
            simp only [uncurry,core.option.Try.branch,bind_ok,WP.spec_ok]
            exact out e rfl
        · simp only [grouped,plain,decide_false,Bool.false_eq_true,ite_false,WP.spec_ok]
          intro e h; cases h
    · have c : ¬ p < Slice.len ws := by simpa using more
      simp only [c,ite_false,WP.spec_ok]
      intro e h
      cases h
      refine ⟨cs,?_,views⟩
      have nothing : from_ text ws p.val = [] := List.drop_eq_nil_of_le (by simpa using more)
      have := grammar [] [] .nil
      rw [whole,nothing]
      simpa using this
  · exact ⟨le,by simp,by simp,[],[],by simp,fun _ _ h => by simpa using h,by simp [number],by simp [groups]⟩

def format : List Spelling := ["OUTPUT_FORMAT".toList,['('],"elf64-x86-64".toList,[')']]

theorem format_run (inside : ∀ w ∈ ws.val, Inside text w) : ∃ f, is_format text ws = ok f ∧
    (f = true → 4 ≤ ws.val.length ∧ from_ text ws 0 = format ++ from_ text ws 4) := by
  unfold is_format
  simp only [FORMAT,lift,bind_ok,is_literal inside 0#usize (Std.Array.make 13#usize [79#u8,85#u8,84#u8,80#u8,85#u8,84#u8,95#u8,70#u8,79#u8,82#u8,77#u8,65#u8,84#u8])
      "OUTPUT_FORMAT".toList (by decide +kernel),
    is_literal inside 1#usize (Std.Array.make 1#usize [40#u8]) ['('] (by decide +kernel),
    is_literal inside 2#usize (Std.Array.make 12#usize [101#u8,108#u8,102#u8,54#u8,52#u8,45#u8,120#u8,56#u8,54#u8,45#u8,54#u8,52#u8])
      "elf64-x86-64".toList (by decide +kernel),
    is_literal inside 3#usize (Std.Array.make 1#usize [41#u8]) [')'] (by decide +kernel)]
  have step {i : Std.Usize} {word : Spelling} {r : Bool} {next : Result Bool} {p : Prop}
      (hit : (ws.val.map (spell text))[i.val]? = some word → ∃ f, next = ok f ∧ (f = true → p)) :
      ∃ f, (if decide ((ws.val.map (spell text))[i.val]? = some word) = true then next else ok false) = ok f ∧ (f = true → p) := by
    by_cases h : (ws.val.map (spell text))[i.val]? = some word
    · simpa only [h,decide_true,ite_true] using hit h
    · exact ⟨false,by simp only [h,decide_false,Bool.false_eq_true,ite_false],by simp⟩
  refine step (r := true) fun a => step (r := true) fun b => step (r := true) fun c => ⟨_,rfl,fun d => ?_⟩
  obtain ⟨_,a⟩ := at_word a
  obtain ⟨_,b⟩ := at_word b
  obtain ⟨_,c⟩ := at_word c
  obtain ⟨l,d⟩ := at_word (of_decide_eq_true d)
  refine ⟨l,?_⟩
  have a : from_ text ws 0 = _ :: from_ text ws 1 := a
  have b : from_ text ws 1 = _ :: from_ text ws 2 := b
  have c : from_ text ws 2 = _ :: from_ text ws 3 := c
  have d : from_ text ws 3 = _ :: from_ text ws 4 := d
  rw [a,b,c,d]
  rfl

/-- **Bald's reader of library scripts.** It always returns. Bald's words are those of `Split`, and its files those of the commands. -/
theorem read_run (text : Slice Std.U8) : ∃ r, bald_library_script.read text = ok r ∧ ∀ f entries, r = some (f,entries) →
    Ascii text text.val.length ∧ text.val.length ≤ 65536 ∧ ∃ rest cs, Split (chars text) ((if f then format else []) ++ rest) ∧ Commands rest cs ∧
      entries.val.map (view text) = number 0 cs ∧ entries.val ≠ [] := by
  unfold bald_library_script.read
  by_cases long : Slice.len text > LONGEST
  · exact ⟨none,by simp only [long,ite_true],by intro f e h; cases h⟩
  simp only [long,ite_false]
  have short : text.val.length ≤ 65536 := by
    rw [LONGEST] at long
    simpa using long
  obtain ⟨r,run,out⟩ := words_run text
  simp only [run,bind_ok]
  cases r with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by intro f e h; cases h⟩
  | some ws =>
    obtain ⟨split,inside,small,few⟩ := out ws rfl
    have inside : ∀ w ∈ (alloc.vec.Vec.deref ws).val, Inside text w := by simpa [alloc.vec.Vec.deref] using inside
    have few : (alloc.vec.Vec.deref ws).val.length ≤ text.val.length := by simpa [alloc.vec.Vec.deref] using few
    have split : Split (chars text) (from_ text (alloc.vec.Vec.deref ws) 0) := by simpa [from_,alloc.vec.Vec.deref] using split
    obtain ⟨f,format_is,first⟩ := format_run inside
    simp only [core.option.Try.branch,bind_ok,format_is]
    obtain ⟨start,start_is,le,whole⟩ : ∃ start : Std.Usize, (if f then (ok 4#usize : Result Std.Usize) else ok 0#usize) = ok start ∧
        start.val ≤ (alloc.vec.Vec.deref ws).val.length ∧
        from_ text (alloc.vec.Vec.deref ws) 0 = (if f then format else []) ++ from_ text (alloc.vec.Vec.deref ws) start.val := by
      cases f with
      | true => exact ⟨4#usize,rfl,(first rfl).1,(first rfl).2⟩
      | false => exact ⟨0#usize,rfl,Nat.zero_le _,rfl⟩
    obtain ⟨r,ran,out⟩ := lists_run inside start le (by omega)
    simp only [start_is,bind_ok,ran]
    cases r with
    | none => exact ⟨none,by simp [core.option.FromResidual.from_residual],by intro f e h; cases h⟩
    | some entries =>
      obtain ⟨cs,commands,views⟩ := out entries rfl
      simp only [alloc.vec.Vec.is_empty,bind_ok]
      by_cases none_ : entries.val.length = 0
      · exact ⟨none,by simp [none_],by intro f e h; cases h⟩
      · refine ⟨some (f,entries),by simp [none_],fun g es h => ?_⟩
        cases h
        exact ⟨small,short,_,cs,whole ▸ split,commands,views,by simpa using none_⟩

#print axioms read_run
end ScriptLists
