import ScriptWords

/-! Bald's reader of library scripts reads the commands that the reference reads. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_script ScriptWords
open LinkReference.LibraryScript (Token Name Command spell isFile formatName named marks word)
set_option linter.unusedSimpArgs false
namespace ScriptLists

/-! ## Words and tokens -/

/-- The bytes of a token. -/
def code : Token → List UInt8
  | .mark b => [b]
  | .plain bs => bs
  | .quoted bs => 34 :: (bs ++ [34])

/-- The tokens that a script can have. -/
def fine : Token → Bool
  | .mark b => marks b
  | .plain bs => bs.all named
  | .quoted _ => true

theorem mark_apart (b : UInt8) (h : marks b = true) : named b = false ∧ b ≠ 34 := by
  have : ∀ b : Fin 256, marks (UInt8.ofFin b) = true → named (UInt8.ofFin b) = false ∧ UInt8.ofFin b ≠ 34 := by decide +kernel
  exact this b.toFin h

theorem code_injective {a b : Token} (fa : fine a = true) (fb : fine b = true) (h : code a = code b) : a = b := by
  have quote : named 34 = false := by decide
  cases a <;> cases b <;> simp only [code,fine] at h fa fb
  · rw [List.cons.inj h |>.1]
  · subst h; simp [(mark_apart _ fa).1] at fb
  · exact absurd (List.cons.inj h).1 (mark_apart _ fa).2
  · subst h; simp [(mark_apart _ fb).1] at fa
  · rw [h]
  · subst h; simp [quote] at fa
  · exact absurd (List.cons.inj h).1.symm (mark_apart _ fb).2
  · subst h; simp [quote] at fb
  · rw [List.append_cancel_right (List.cons.inj h).2]

variable {text : Slice Std.U8} {ws : Slice Word} {ts : List Token}

theorem _root_.ScriptWords.Is.code {w : Word} {t : Token} (h : Is text w t) : fine t = true ∧ bytes text w = code t := by
  have := h.same
  cases t with
  | mark => exact this
  | plain => exact ⟨this.1,this.2.1⟩
  | quoted => exact ⟨rfl,this⟩

theorem raw_length (l : List Std.U8) : (raw l).length = l.length := List.length_map _

theorem _root_.ScriptWords.Is.length {w : Word} {t : Token} (h : Is text w t) : w.end.val - w.start.val = (code t).length := by
  rw [← h.code.2,bytes,raw_length]
  have := h.le
  simp; omega

/-- The word at a position. -/
theorem at_word (each : List.Forall₂ (Is text) ws.val ts) {i : Std.Usize} {t : Token} {rest : List Token} (here : ts.drop i.val = t :: rest) :
    ∃ w, i.val < ws.val.length ∧ Slice.index_usize ws i = ok w ∧ Is text w t ∧ ts.drop (i.val+1) = rest := by
  have lt : i.val < ts.length := by
    by_contra ge
    rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
  have lt' : i.val < ws.val.length := by rw [each.length_eq]; exact lt
  obtain ⟨w,run,e⟩ := Straight.result (Slice.index_usize_spec ws i lt')
  rw [List.drop_eq_getElem_cons lt] at here
  obtain ⟨rfl,rfl⟩ := List.cons.inj here
  exact ⟨w,lt',run,by rw [e]; exact each.get lt' lt,rfl⟩

theorem is_run (each : List.Forall₂ (Is text) ws.val ts) (i : Std.Usize) (lit : Slice Std.U8) (t : Token) (good : fine t = true)
    (same : raw lit.val = code t) : bald_library_script.is text ws i lit = ok (decide (ts[i.val]? = some t)) := by
  unfold bald_library_script.is
  by_cases more : i.val < ws.val.length
  · have c : i < Slice.len ws := by simpa using more
    have lt : i.val < ts.length := by rw [← each.length_eq]; exact more
    obtain ⟨w,_,run,is_,_⟩ := at_word each (List.drop_eq_getElem_cons lt)
    obtain ⟨s,cut,s_is⟩ : ∃ s : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text
        { start := w.start, «end» := w.end } = ok s ∧ s.val = (text.val.drop w.start.val).take (w.end.val - w.start.val) := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
      rw [ite_eq_left ⟨by have := is_.lt; scalar_tac,is_.le⟩]
      exact ⟨_,rfl,by simp [List.slice]⟩
    simp only [c,ite_true,run,bind_ok,cut,core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff,List.getElem?_eq_getElem lt,Option.some.injEq,
      (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
    have s' : raw s.val = code ts[i.val] := by rw [s_is]; exact is_.code.2
    constructor
    · intro e
      exact code_injective is_.code.1 good (by rw [← s',e,same])
    · intro e
      exact raw_injective (by rw [s',e,same])
  · have c : ¬ i < Slice.len ws := by simpa using more
    simp only [c,ite_false]
    rw [List.getElem?_eq_none (by rw [← each.length_eq]; omega)]
    rfl

theorem is_literal (each : List.Forall₂ (Is text) ws.val ts) (i : Std.Usize) {n : Std.Usize} (lit : Std.Array Std.U8 n) (t : Token)
    (good : fine t = true) (same : raw lit.val = code t) :
    bald_library_script.is text ws i (Array.to_slice lit) = ok (decide (ts[i.val]? = some t)) :=
  is_run each i _ t good (by simpa using same)

theorem next_word (i k : Std.Usize) (h : i.val + k.val ≤ ws.val.length) : ∃ q, i + k = ok q ∧ Std.Usize.wrapping_add i k = q ∧
    q.val = i.val + k.val :=
  Straight.plusSize i k (by have := ws.property; scalar_tac)

/-! ## One name -/

/-- The name in a word. -/
def content : Token → List UInt8
  | .mark b => [b]
  | .plain bs => bs
  | .quoted bs => bs

/-- Whether a word is in quotes. -/
def quotes : Token → Bool
  | .quoted _ => true
  | _ => false

theorem first_byte {w : Word} {t : Token} (h : Is text w t) : ∃ b, Slice.index_usize text w.start = ok b ∧ (code t).head? = some (u b) := by
  obtain ⟨b,read,_,d⟩ := byte text w.start (by have := h.lt; have := h.le; omega)
  refine ⟨b,read,?_⟩
  have lt := h.lt
  rw [← h.code.2,bytes,show w.end.val - w.start.val = (w.end.val - w.start.val - 1) + 1 by omega]
  have : raw ((text.val.drop w.start.val).take (w.end.val - w.start.val - 1 + 1)) = (raw (text.val.drop w.start.val)).take (w.end.val - w.start.val - 1 + 1) :=
    List.map_take
  rw [this,d,List.take_succ_cons]
  rfl

/-- Which words begin with a quote. -/
theorem quote_first {t : Token} {b : Std.U8} (good : fine t = true) (h : (code t).head? = some (u b)) : (b = 34#u8) = (quotes t = true) := by
  have quote : named 34 = false := by decide
  rw [lit b 34#u8,show u 34#u8 = 34 from rfl]
  apply propext
  cases t with
  | mark c =>
    have : c = u b := by simpa [code] using h
    subst this
    simpa [quotes] using (mark_apart _ good).2
  | plain bs =>
    cases bs with
    | nil => cases h
    | cons c bs =>
      have : c = u b := by simpa [code] using h
      subst this
      simp only [quotes,Bool.false_eq_true,iff_false]
      intro e
      simp [fine,e,quote] at good
  | quoted bs =>
    have : 34 = u b := by simpa [code] using h
    simpa [quotes] using this.symm

theorem inside_run {w : Word} {t : Token} (h : Is text w t) : ∃ n, inside text w = ok n ∧ bytes text n = content t ∧
    n.start.val ≤ n.end.val ∧ n.end.val ≤ text.val.length := by
  obtain ⟨b,read,first⟩ := first_byte h
  have quote := quote_first h.code.1 first
  have lt := h.lt
  have le := h.le
  have long := h.length
  unfold inside
  simp only [read,bind_ok,quote]
  cases t with
  | mark c => exact ⟨w,by simp [quotes],h.code.2,by omega,le⟩
  | plain bs => exact ⟨w,by simp [quotes],h.code.2,by omega,le⟩
  | quoted bs =>
    simp only [code,List.length_cons,List.length_append,List.length_nil] at long
    obtain ⟨p,add,wrap,pv⟩ := after w.start 1#usize text (by simp; omega)
    obtain ⟨q,sub,sub_wrap,qv⟩ := Straight.minusSize w.end 1#usize (by simp; omega)
    have pv : p.val = w.start.val + 1 := by simpa using pv
    have qv : q.val = w.end.val - 1 := by simpa using qv
    refine ⟨⟨p,q⟩,by simp only [quotes,ite_true,add,wrap,sub,sub_wrap,lift,bind_ok],?_,by simp only [pv,qv]; omega,by simp only [qv]; omega⟩
    have all := h.code.2
    simp only [code] at all
    obtain ⟨b',_,_,d⟩ := byte text w.start (by omega)
    have cut (i n : Nat) : raw ((text.val.drop i).take n) = (raw (text.val.drop i)).take n := List.map_take
    unfold bytes at all ⊢
    rw [cut,d,show w.end.val - w.start.val = (bs.length + 1) + 1 by omega,List.take_succ_cons] at all
    simp only [cut,pv,qv,show w.end.val - 1 - (w.start.val+1) = bs.length by omega]
    have tail := (List.cons.inj all).2
    have := congrArg (List.take bs.length) tail
    rw [List.take_take,List.take_left,Nat.min_eq_left (Nat.le_succ _)] at this
    exact this

theorem empty_run {n : Word} {bs : List UInt8} (h : bytes text n = bs) (le : n.start.val ≤ n.end.val) (short : n.end.val ≤ text.val.length) :
    (n.start = n.end) = (bs = []) := by
  have : bs.length = n.end.val - n.start.val := by
    rw [← h,bytes,raw_length]; simp; omega
  apply propext
  rw [← List.length_eq_zero_iff,this]
  constructor
  · intro e; rw [e]; omega
  · intro e; exact UScalar.eq_of_val_eq (by omega)

theorem file_run {w : Word} {bs : List UInt8} (h : Is text w (.plain bs)) : is_file text w = ok (isFile bs) := by
  obtain ⟨b,read,first⟩ := first_byte h
  have long := h.length
  have lt := h.lt
  have le := h.le
  have all := h.code.2
  simp only [code] at first long all
  unfold is_file
  simp only [read,bind_ok]
  cases bs with
  | nil => cases first
  | cons c bs =>
  have e : c = u b := by simpa using first
  subst e
  by_cases dash : b = 45#u8
  · obtain ⟨n,sub,sub_wrap,nv⟩ := Straight.minusSize w.end w.start (by omega)
    have d : u b = 45 := (lit b 45#u8).mp dash
    simp only [dash,ite_true,sub,sub_wrap,lift,bind_ok]
    simp only [← dash,d]
    by_cases many : n > 2#usize
    · have many' : 2 < n.val := by simpa using many
      obtain ⟨q,add,wrap,qv⟩ := after w.start 1#usize text (by simp; omega)
      have qv : q.val = w.start.val + 1 := by simpa using qv
      obtain ⟨b',read',_,d'⟩ := byte text q (by omega)
      simp only [many,ite_true,add,wrap,lift,bind_ok,read']
      obtain ⟨_,_,_,d0⟩ := byte text w.start (by omega)
      have cut (i n : Nat) : raw ((text.val.drop i).take n) = (raw (text.val.drop i)).take n := List.map_take
      simp only [List.length_cons] at long
      rw [bytes,cut,d0,← qv,d',show w.end.val - w.start.val = (bs.length - 1) + 1 + 1 by omega,List.take_succ_cons,List.take_succ_cons] at all
      cases bs with
      | nil => simp at long; omega
      | cons c1 bs =>
      cases bs with
      | nil => simp at long; omega
      | cons c2 bs =>
      obtain ⟨_,all⟩ := List.cons.inj all
      obtain ⟨rfl,_⟩ := List.cons.inj all
      congr 1
      rw [Bool.eq_iff_iff,decide_eq_true_iff,lit b' 108#u8]
      by_cases l : u b' = 108
      · simp [isFile,l]; rfl
      · have l' : ¬ u b' = u 108#u8 := l
        simp [isFile,l,l']
        decide
    · have many' : ¬ 2 < n.val := by simpa using many
      simp only [many,ite_false]
      congr 1
      simp only [List.length_cons] at long
      rcases bs with _ | ⟨c1,_ | ⟨c2,bs⟩⟩
      · decide
      · simp [isFile]; decide
      · simp at long; omega
  · have d : u b ≠ 45 := fun h => dash ((lit b 45#u8).mpr h)
    have rest : isFile (u b :: bs) = (LinkReference.LibraryScript.letter (u b) || u b == 95 || u b == 46 || u b == 47 || u b == 36 || u b == 126 || u b == 61) := by
      rw [isFile]
      intro _ _ h; exact fun _ => d h
    rw [rest]
    simp only [dash,ite_false,letter_run,bind_ok,ite_ok]
    clear * -
    every_byte b

/-! ## One list -/

/-- The text of a word, if it lies in the text of the script and is UTF-8. -/
def textOf (text : Slice Std.U8) (w : Word) : Option String :=
  if w.start.val ≤ w.end.val ∧ w.end.val ≤ text.val.length then spell (bytes text w) else none

theorem textOf_eq {w : Word} (le : w.start.val ≤ w.end.val) (short : w.end.val ≤ text.val.length) : textOf text w = spell (bytes text w) :=
  ite_eq_left ⟨le,short⟩

/-- What a script says, with its words as far as they are text. -/
inductive Shown where
  | group
  | file (n : Option Name) (grouped : Bool)
  | format (others : Option (Option String × Option String))
  | arch
  | target
  | dir (path : Option String)
  | «include» (path : Option String)

/-- What Bald has for a part of a script. -/
def view (text : Slice Std.U8) : Item → Shown
  | .Group => .group
  | .File e => .file ((textOf text e.name).map (⟨·,e.quoted,e.as_needed⟩)) e.grouped
  | .Format o => .format (o.map fun (b,l) => (textOf text b,textOf text l))
  | .Arch => .arch
  | .Target => .target
  | .Dir w => .dir (textOf text w)
  | .Include w => .include (textOf text w)

/-- What Bald has to have for the names of a list. -/
def numbered (grouped : Bool) (ns : List Name) : List Shown := ns.map fun n => .file (some n) grouped

theorem add_run (items : alloc.vec.Vec Item) (e : Item) (i : Std.Usize) (few : items.val.length ≤ i.val) (lt : i.val < ws.val.length) :
    ∃ es, alloc.vec.Vec.push items e = ok es ∧ es.val = items.val ++ [e] :=
  Straight.result (alloc.vec.Vec.push_spec items e (by have := ws.property; scalar_tac))

theorem list_loop_run (each : List.Forall₂ (Is text) ws.val ts) (group : Bool) (k : Nat) (entries : alloc.vec.Vec Item) (p : Std.Usize)
    (needed want : Bool) (few : entries.val.length ≤ p.val) (le : p.val ≤ ws.val.length) (size : ts.length ≤ p.val + k) {ns : List Name}
    {r : List Token} (reads : LinkReference.LibraryScript.list needed want (ts.drop p.val) = some (ns,r)) :
    ∃ e es, list_loop text ws group entries p needed want = ok (some e,es) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length ∧
      es.val.length ≤ e.val ∧ es.val.map (view text) = entries.val.map (view text) ++ numbered group ns := by
  induction k generalizing entries p needed want ns with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)] at reads
    simp [LinkReference.LibraryScript.list] at reads
  | succ k ih =>
  -- One step of the loop.
  have go (entries' : alloc.vec.Vec Item) (q : Std.Usize) (needed' want' : Bool) (ns' : List Name) (fresh : List Name)
      (few' : entries'.val.length ≤ q.val) (le' : q.val ≤ ws.val.length) (lt : p.val < q.val)
      (reads' : LinkReference.LibraryScript.list needed' want' (ts.drop q.val) = some (ns',r))
      (views : entries'.val.map (view text) = entries.val.map (view text) ++ numbered group fresh) (all : ns = fresh ++ ns')
      (one : list_loop.body text ws group entries p needed want = ok (cont (entries',q,needed',want'))) :
      ∃ e es, list_loop text ws group entries p needed want = ok (some e,es) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length ∧
        es.val.length ≤ e.val ∧ es.val.map (view text) = entries.val.map (view text) ++ numbered group ns := by
    obtain ⟨e,es,run,rest,lo,hi,few',views'⟩ := ih entries' q needed' want' few' le' (by omega) reads'
    refine ⟨e,es,?_,rest,by omega,hi,few',by rw [views',views,all]; simp [numbered]⟩
    unfold list_loop at run ⊢
    rw [loop.eq_def]
    simp only [one,Std.bind_ok]
    exact run
  have close := is_literal each p (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
  have comma := is_literal each p (Std.Array.make 1#usize [44#u8]) (.mark 44) (by decide) (by decide +kernel)
  have scope := is_literal each p (Std.Array.make 9#usize [65#u8,83#u8,95#u8,78#u8,69#u8,69#u8,68#u8,69#u8,68#u8]) (word "AS_NEEDED")
    (by decide +kernel) (by decide +kernel)
  cases split_ : ts.drop p.val with
  | nil => rw [split_] at reads; simp [LinkReference.LibraryScript.list] at reads
  | cons t rest =>
  obtain ⟨w,lt,index,is_,next⟩ := at_word each split_
  have here : ts[p.val]? = some t := by rw [← List.head?_drop,split_]; rfl
  have c : p < Slice.len ws := by simpa using lt
  obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
  have qv : q.val = p.val + 1 := by simpa using qv
  rw [← qv] at next
  rw [here] at close comma scope
  rw [split_] at reads
  -- A name.
  have named_ (w' : List UInt8) (quoted : Bool) (is_name : content t = w' ∧ quotes t = quoted) (no : ∀ b, t ≠ .mark b) (other : t ≠ word "AS_NEEDED")
      (file : quoted = false → isFile w' = true) (filled : w' ≠ []) (s : String) (spelled : spell w' = some s) (ns' : List Name)
      (reads' : LinkReference.LibraryScript.list needed false rest = some (ns',r)) (all : ns = ⟨s,quoted,needed⟩ :: ns') :
      ∃ e es, list_loop text ws group entries p needed want = ok (some e,es) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length ∧
        es.val.length ≤ e.val ∧ es.val.map (view text) = entries.val.map (view text) ++ numbered group ns := by
    obtain ⟨n,inside_is,text_is,nle,nlen⟩ := inside_run is_
    obtain ⟨b,first,head⟩ := first_byte is_
    have quote := quote_first is_.code.1 head
    rw [is_name.1] at text_is
    have some_ : (n.start = n.end) = False := by rw [empty_run text_is nle nlen]; exact eq_false filled
    obtain ⟨es,push,es_is⟩ := add_run (ws := ws) entries (.File { «name» := n, quoted := quoted, as_needed := needed, grouped := group }) p few lt
    refine go es q needed false ns' [⟨s,quoted,needed⟩] (by rw [es_is]; simp; omega) (by omega) (by omega) (by rw [next]; exact reads')
      (by rw [es_is]; simp [view,textOf_eq nle nlen,text_is,spelled,numbered]) all ?_
    have closed : (some t = some (Token.mark 41)) = False := eq_false fun h => no _ (Option.some.inj h)
    have commas : (some t = some (Token.mark 44)) = False := eq_false fun h => no _ (Option.some.inj h)
    have opens : (some t = some (word "AS_NEEDED")) = False := eq_false fun h => other (Option.some.inj h)
    unfold list_loop.body
    simp only [c,ite_true,lift,bind_ok,close,comma,scope,closed,commas,opens,decide_false,Bool.false_eq_true,ite_false,index,inside_is,first,some_]
    rw [is_name.2] at quote
    cases quoted with
    | true =>
      have quote : b = 34#u8 := by rw [quote]
      simp only [quote,ite_true,decide_true,push,bind_ok,add,wrap]
    | false =>
      have quote : (b = 34#u8) = False := by rw [quote]; simp
      have plain : t = .plain w' := by
        cases t with
        | mark b => exact (no b rfl).elim
        | plain bs => rw [← is_name.1]; rfl
        | quoted bs => cases is_name.2
      subst plain
      simp only [quote,decide_false,ite_false,file_run is_,file rfl,ite_true,push,bind_ok,add,wrap]
  rw [LinkReference.LibraryScript.list.eq_def] at reads
  split at reads
  · rename_i e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    simp only [decide_true] at close
    cases want with
    | true => simp at reads
    | false =>
    simp only [Bool.false_eq_true,ite_false] at reads
    cases needed with
    | true =>
      refine go entries q false false ns [] (by omega) (by omega) (by omega) (by rw [next]; simpa using reads) (by simp [numbered]) rfl ?_
      unfold list_loop.body
      simp only [c,ite_true,lift,bind_ok,close,Bool.false_eq_true,ite_false,add,wrap]
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at reads
      obtain ⟨rfl,rfl⟩ := reads
      refine ⟨q,entries,?_,next,by omega,by omega,by omega,by simp [numbered]⟩
      unfold list_loop
      rw [loop.eq_def]
      simp only [list_loop.body,c,ite_true,lift,bind_ok,close,Bool.false_eq_true,ite_false,add,wrap,Std.bind_ok]
  · rename_i e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    cases want with
    | true => simp at reads
    | false =>
    simp only [Bool.false_eq_true,ite_false] at reads
    refine go entries q needed true ns [] (by omega) (by omega) (by omega) (by rw [next]; exact reads) (by simp [numbered]) rfl ?_
    have closed : (some (Token.mark 44) = some (Token.mark 41)) = False := by simp
    unfold list_loop.body
    simp only [c,ite_true,lift,bind_ok,close,closed,comma,decide_true,decide_false,Bool.false_eq_true,ite_false,add,wrap]
  · rename_i w' ts' e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at reads
    obtain ⟨s,spelled,⟨ns',r'⟩,reads',last⟩ := reads
    by_cases none_ : w' = []
    · simp [none_] at last
    have none_' : w'.isEmpty = false := by simpa using none_
    simp only [none_',Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at last
    obtain ⟨all,rfl⟩ := last
    exact named_ w' true ⟨rfl,rfl⟩ (by simp) (by simp [word]) (by simp) none_ s spelled ns' reads' all.symm
  · rename_i w' ts' e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    split at reads
    · rename_i opens
      have opens : Token.plain w' = word "AS_NEEDED" := by simpa using opens
      have closed : (some (Token.plain w') = some (Token.mark 41)) = False := by simp
      have commas : (some (Token.plain w') = some (Token.mark 44)) = False := by simp
      split at reads
      · rename_i ts'
        cases needed with
        | true => simp at reads
        | false =>
        simp only [Bool.false_eq_true,ite_false] at reads
        obtain ⟨_,lt2,_,_,next2⟩ := at_word each next
        have there : ts[q.val]? = some (.mark 40) := by rw [← List.head?_drop,next]; rfl
        have «open» := is_literal each q (Std.Array.make 1#usize [40#u8]) (.mark 40) (by decide) (by decide +kernel)
        rw [there] at «open»
        obtain ⟨q2,add2,wrap2,qv2⟩ := next_word (ws := ws) p 2#usize (by simp; omega)
        have qv2 : q2.val = p.val + 2 := by simpa using qv2
        refine go entries q2 true true ns [] (by omega) (by omega) (by omega) (by rw [show q2.val = q.val + 1 by omega,next2]; exact reads)
          (by simp [numbered]) rfl ?_
        unfold list_loop.body
        simp only [closed,decide_false] at close
        simp only [commas,decide_false] at comma
        simp only [opens,decide_true] at scope
        simp only [c,ite_true,lift,bind_ok,close,comma,scope,decide_true,Bool.false_eq_true,ite_false,add,wrap,
          «open»,add2,wrap2]
      · cases reads
    · rename_i other
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at reads
      obtain ⟨s,spelled,⟨ns',r'⟩,reads',last⟩ := reads
      by_cases file : isFile w' = true
      swap
      · simp [file] at last
      simp only [file,ite_true,Option.some.injEq,Prod.mk.injEq] at last
      obtain ⟨all,rfl⟩ := last
      exact named_ w' false ⟨rfl,rfl⟩ (by simp) (by simpa using other) (fun _ => file) (by rintro rfl; cases file) s spelled ns' reads' all.symm
  · cases reads

/-- **One list.** -/
theorem list_run (each : List.Forall₂ (Is text) ws.val ts) (group : Bool) (entries : alloc.vec.Vec Item) (p : Std.Usize)
    (few : entries.val.length ≤ p.val) {ns : List Name} {rest r : List Token} (here : ts.drop p.val = .mark 40 :: rest)
    (reads : LinkReference.LibraryScript.list false true rest = some (ns,r)) :
    ∃ e es, list text ws p group entries = ok (some e,es) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length ∧
      es.val.length ≤ e.val ∧ es.val.map (view text) = entries.val.map (view text) ++ numbered group ns := by
  obtain ⟨_,lt,_,_,next⟩ := at_word each here
  obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
  have qv : q.val = p.val + 1 := by simpa using qv
  rw [← qv] at next
  have «open» := is_literal each p (Std.Array.make 1#usize [40#u8]) (.mark 40) (by decide) (by decide +kernel)
  rw [show ts[p.val]? = some (.mark 40) by rw [← List.head?_drop,here]; rfl] at «open»
  obtain ⟨e,es,run,rest,lo,hi,few',views⟩ := list_loop_run each group ts.length entries q false true (by omega) (by omega) (by omega)
    (by rw [next]; exact reads)
  refine ⟨e,es,?_,rest,by omega,hi,few',views⟩
  unfold list
  simp only [lift,bind_ok,«open»,decide_true,ite_true,add,wrap,run]

/-! ## The names of the formats -/

theorem takeWhile_all (bs rest : List UInt8) (all : bs.all named = true) (stop : rest.head?.all (!named ·) = true) :
    (bs ++ rest).takeWhile named = bs := by
  induction bs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      have : named b = false := by simpa using stop
      simp [List.takeWhile_cons,this]
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at all
    simp [List.takeWhile_cons,all.1,ih all.2]

theorem format_name_run (each : List.Forall₂ (Is text) ws.val ts) {p : Std.Usize} {t : Token} {rest : List Token} (here : ts.drop p.val = t :: rest)
    {s : String} (reads : formatName t = some s) : ∃ n, format_name text ws p = ok (some n) ∧ spell (bytes text n) = some s ∧
      n.start.val ≤ n.end.val ∧ n.end.val ≤ text.val.length := by
  obtain ⟨w,lt,index,is_,_⟩ := at_word each here
  obtain ⟨n,inside_is,text_is,nle,nlen⟩ := inside_run is_
  -- The byte behind the name does not belong to it.
  obtain ⟨filled,all,spelled,stop⟩ : content t ≠ [] ∧ (content t).all named = true ∧ spell (content t) = some s ∧
      (raw (text.val.drop n.end.val)).head?.all (!named ·) = true := by
    cases t with
    | mark b => cases reads
    | plain bs =>
      by_cases bad : (bs.isEmpty || !bs.all named) = true
      · simp [formatName,bad] at reads
      simp only [formatName,bad,Bool.false_eq_true,ite_false] at reads
      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_true,Bool.not_eq_false,List.isEmpty_eq_false_iff] at bad
      refine ⟨bad.1,bad.2,reads,?_⟩
      obtain ⟨b,first,head⟩ := first_byte is_
      have quote := quote_first is_.code.1 head
      unfold inside at inside_is
      simp only [first,bind_ok,quote,quotes,Bool.false_eq_true,ite_false,Result.ok.injEq] at inside_is
      subst inside_is
      exact is_.same.2.2
    | quoted bs =>
      by_cases bad : (bs.isEmpty || !bs.all named) = true
      · simp [formatName,bad] at reads
      simp only [formatName,bad,Bool.false_eq_true,ite_false] at reads
      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_true,Bool.not_eq_false,List.isEmpty_eq_false_iff] at bad
      refine ⟨bad.1,bad.2,reads,?_⟩
      obtain ⟨b,first,head⟩ := first_byte is_
      have quote := quote_first is_.code.1 head
      have long := is_.length
      have lt := is_.lt
      have le := is_.le
      obtain ⟨x,add,wrap,xv⟩ := after w.start 1#usize text (by simp; omega)
      obtain ⟨q,sub,sub_wrap,qv⟩ := Straight.minusSize w.end 1#usize (by simp; omega)
      have qv : q.val = w.end.val - 1 := by simpa using qv
      unfold inside at inside_is
      simp only [first,bind_ok,quote,quotes,ite_true,add,wrap,sub,sub_wrap,lift,Result.ok.injEq] at inside_is
      subst inside_is
      obtain ⟨c,_,c_is,d⟩ := byte text q (by omega)
      have last : u c = 34 := by
        have whole := is_.code.2
        have cut (i n : Nat) : raw ((text.val.drop i).take n) = (raw (text.val.drop i)).take n := List.map_take
        have := congrArg (·[bs.length+1]?) whole
        simp only [code,List.length_cons,List.length_append,List.length_nil] at this long
        rw [bytes,cut,List.getElem?_take_of_lt (by omega),raw,List.getElem?_map,List.getElem?_drop,
          show w.start.val + (bs.length+1) = q.val by omega,List.getElem?_eq_getElem (by omega),c_is] at this
        simpa using this
      rw [d,last]
      rfl
  have some_ : n.start.val < n.end.val := by
    have : (n.start = n.end) ≠ True := by rw [empty_run text_is nle nlen]; simpa using filled
    by_contra ge
    exact this (eq_true (UScalar.eq_of_val_eq (by omega)))
  obtain ⟨e,run,lo,hi,_,word⟩ := name_end_run text n.start (by omega)
  have same : e = n.end := by
    have split_ : raw (text.val.drop n.start.val) = content t ++ raw (text.val.drop n.end.val) := by
      have := List.take_append_drop (n.end.val - n.start.val) (text.val.drop n.start.val)
      rw [List.drop_drop,show n.start.val + (n.end.val - n.start.val) = n.end.val by omega] at this
      rw [← text_is,bytes]
      unfold raw
      rw [← List.map_append,this]
    rw [split_,takeWhile_all _ _ all stop,← text_is,bytes] at word
    have := congrArg List.length word
    simp only [raw_length,List.length_take,List.length_drop] at this
    exact UScalar.eq_of_val_eq (by omega)
  refine ⟨n,?_,by rw [text_is]; exact spelled,nle,nlen⟩
  unfold format_name
  have c : ¬ p ≥ Slice.len ws := by simpa using lt
  have c' : n.start < n.end := by simpa using some_
  simp only [c,ite_false,index,inside_is,bind_ok,c',ite_true,run,same]

theorem next_name_run (each : List.Forall₂ (Is text) ws.val ts) {p : Std.Usize} {t : Token} {rest : List Token} (here : ts.drop p.val = .mark 44 :: t :: rest)
    {s : String} (reads : formatName t = some s) : ∃ n, next_name text ws p = ok (some n) ∧ textOf text n = some s := by
  obtain ⟨_,lt,_,_,next⟩ := at_word each here
  obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
  have qv : q.val = p.val + 1 := by simpa using qv
  rw [← qv] at next
  obtain ⟨n,run,spelled,nle,nlen⟩ := format_name_run each next reads
  have comma := is_literal each p (Std.Array.make 1#usize [44#u8]) (.mark 44) (by decide) (by decide +kernel)
  rw [show ts[p.val]? = some (.mark 44) by rw [← List.head?_drop,here]; rfl] at comma
  refine ⟨n,?_,(textOf_eq nle nlen).trans spelled⟩
  unfold next_name
  simp only [lift,bind_ok,comma,decide_true,ite_true,add,wrap,run]

/-! ## The commands -/

def x86 : String := "elf64-x86-64"

def x64 : String := "i386:x86-64"

/-- The commands of a script for x86-64 that the reference takes. -/
def known : Command → Bool
  | .format (n :: _) | .target n => n == x86
  | .format [] => false
  | .arch n => n == x64
  | .assert holds _ => holds
  | .files _ _ | .dir _ | .include _ => true

/-- The names of a format for big and little endian. -/
def others : List String → Option (Option String × Option String)
  | [_,b,l] => some (some b,some l)
  | _ => none

/-- What Bald has to have for a command. -/
def saying : Command → List Shown
  | .files g ns => (if g then [.group] else []) ++ numbered g ns
  | .format ns => [.format (others ns)]
  | .arch _ => [.arch]
  | .target _ => [.target]
  | .dir p => [.dir (some p)]
  | .include p => [.include (some p)]
  | .assert _ _ => []

theorem spell_bytes {bs : List UInt8} {s : String} (h : spell bs = some s) : bs = s.toByteArray.data.toList := by
  unfold spell String.fromUTF8? at h
  split at h
  · have e : (⟨bs.toArray⟩ : ByteArray) = s.toByteArray := by rw [← Option.some.inj h]; rfl
    exact congrArg (fun b : ByteArray => b.data.toList) e
  · cases h

theorem spell_x86 {bs : List UInt8} (h : spell bs = some x86) : bs = raw FORMAT.val := by
  rw [spell_bytes h,FORMAT]
  decide +kernel

theorem spell_x64 {bs : List UInt8} (h : spell bs = some x64) : bs = raw ARCH.val := by
  rw [spell_bytes h,ARCH]
  decide +kernel

/-- The names of one format. -/
theorem format_run (each : List.Forall₂ (Is text) ws.val ts) {p : Std.Usize} {rest r : List Token} {ns : List String}
    (here : ts.drop p.val = .mark 40 :: rest) (reads : LinkReference.LibraryScript.command (word "OUTPUT_FORMAT" :: .mark 40 :: rest) = some (.format ns,r))
    (first : known (.format ns) = true) :
    ∃ o e, format text ws p = ok (some (o,e)) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length ∧
      (o.map fun (b,l) => (textOf text b,textOf text l)) = others ns := by
  have a1 : (word "OUTPUT_FORMAT" == word "INPUT") = false := by decide +kernel
  have a2 : (word "OUTPUT_FORMAT" == word "GROUP") = false := by decide +kernel
  have a3 : (word "OUTPUT_FORMAT" == word "ASSERT") = false := by decide +kernel
  -- The opening parenthesis and the first name are in both forms.
  have start (a b : Token) (rest' : List Token) (n : String) (e : rest = a :: b :: rest') (named_ : formatName a = some n) (is_x86 : n = x86)
      : ∃ q m s i1, p + 1#usize = ok q ∧ Std.Usize.wrapping_add p 1#usize = q ∧ format_name text ws q = ok (some m) ∧
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text { start := m.start, «end» := m.end } = ok s ∧
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s FORMAT = ok false ∧
        p + 2#usize = ok i1 ∧ Std.Usize.wrapping_add p 2#usize = i1 ∧ i1.val = p.val + 2 ∧ ts.drop i1.val = b :: rest' := by
    subst e
    obtain ⟨_,lt,_,_,next⟩ := at_word each here
    obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
    have qv : q.val = p.val + 1 := by simpa using qv
    rw [← qv] at next
    obtain ⟨_,lt',_,_,next'⟩ := at_word each next
    obtain ⟨m,run,spelled,nle,nlen⟩ := format_name_run each next named_
    obtain ⟨i1,add2,wrap2,i1v⟩ := next_word (ws := ws) p 2#usize (by simp; omega)
    have i1v : i1.val = p.val + 2 := by simpa using i1v
    obtain ⟨s,cut,s_is⟩ : ∃ s : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text
        { start := m.start, «end» := m.end } = ok s ∧ s.val = (text.val.drop m.start.val).take (m.end.val - m.start.val) := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
      rw [ite_eq_left ⟨by scalar_tac,nlen⟩]
      exact ⟨_,rfl,by simp [List.slice]⟩
    have same : s.val = FORMAT.val := raw_injective (by rw [s_is]; exact spell_x86 (by rw [← is_x86]; exact spelled))
    have equal : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s FORMAT = ok false := by
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Slice.Insts.CoreCmpPartialEqSlice,core.slice.cmp.PartialEqSlice.eq_u8,same]
    exact ⟨q,m,s,i1,add,wrap,run,cut,equal,add2,wrap2,i1v,by rw [i1v,← next',qv]⟩
  have «open» := is_literal each p (Std.Array.make 1#usize [40#u8]) (.mark 40) (by decide) (by decide +kernel)
  rw [show ts[p.val]? = some (.mark 40) by rw [← List.head?_drop,here]; rfl] at «open»
  -- The words behind.
  have further {i : Std.Usize} {t : Token} {rest' : List Token} (h : ts.drop i.val = t :: rest') : i.val < ws.val.length ∧ ts.drop (i.val+1) = rest' := by
    obtain ⟨_,lt,_,_,next⟩ := at_word each h
    exact ⟨lt,next⟩
  simp only [LinkReference.LibraryScript.command,a1,a2,a3,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true] at reads
  split at reads
  · rename_i a ts'
    simp only [Option.map_eq_some_iff,Prod.mk.injEq,Command.format.injEq] at reads
    obtain ⟨n,named_,rfl,rfl⟩ := reads
    obtain ⟨q,m,s,i1,add,wrap,run,cut,equal,add2,wrap2,i1v,next⟩ := start a _ _ n rfl named_ (by simpa [known] using first)
    obtain ⟨lt,next'⟩ := further next
    obtain ⟨e,add3,wrap3,ev⟩ := next_word (ws := ws) p 3#usize (by simp; omega)
    have ev : e.val = p.val + 3 := by simpa using ev
    have close := is_literal each i1 (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
    rw [show ts[i1.val]? = some (.mark 41) by rw [← List.head?_drop,next]; rfl] at close
    refine ⟨none,e,?_,by rw [ev,← next',i1v],by omega,by omega,rfl⟩
    unfold format
    simp only [lift,bind_ok,«open»,decide_true,ite_true,add,wrap,run,core.option.Try.branch,cut,equal,Bool.false_eq_true,ite_false,add2,wrap2,close,
      add3,wrap3]
  · simp at reads
  · rename_i a b c ts'
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Command.format.injEq] at reads
    obtain ⟨n,named_,x,b_is,y,c_is,rfl,rfl⟩ := reads
    obtain ⟨q,m,s,i1,add,wrap,run,cut,equal,add2,wrap2,i1v,next⟩ := start a _ _ n rfl named_ (by simpa [known] using first)
    obtain ⟨big,big_run,big_is⟩ := next_name_run each next b_is
    obtain ⟨_,n3⟩ := further next
    obtain ⟨i2,add3,wrap3,i2v⟩ := next_word (ws := ws) i1 1#usize (by simp; omega)
    have i2v : i2.val = i1.val + 1 := by simpa using i2v
    rw [← i2v] at n3
    obtain ⟨lt3,n4⟩ := further n3
    obtain ⟨i4,add4,wrap4,i4v⟩ := next_word (ws := ws) p 4#usize (by simp; omega)
    have i4v : i4.val = p.val + 4 := by simpa using i4v
    rw [show i2.val + 1 = i4.val by omega] at n4
    obtain ⟨little,little_run,little_is⟩ := next_name_run each n4 c_is
    obtain ⟨lt4,n5⟩ := further n4
    obtain ⟨i5,add5,wrap5,i5v⟩ := next_word (ws := ws) p 5#usize (by simp; omega)
    have i5v : i5.val = p.val + 5 := by simpa using i5v
    rw [show i4.val + 1 = i5.val by omega] at n5
    obtain ⟨lt5,n6⟩ := further n5
    obtain ⟨i6,add6,wrap6,i6v⟩ := next_word (ws := ws) p 6#usize (by simp; omega)
    have i6v : i6.val = p.val + 6 := by simpa using i6v
    rw [show i5.val + 1 = i6.val by omega] at n6
    obtain ⟨lt6,n7⟩ := further n6
    obtain ⟨e,add7,wrap7,ev⟩ := next_word (ws := ws) p 7#usize (by simp; omega)
    have ev : e.val = p.val + 7 := by simpa using ev
    have comma := is_literal each i1 (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
    rw [show ts[i1.val]? = some (.mark 44) by rw [← List.head?_drop,next]; rfl,show decide (some (Token.mark 44) = some (Token.mark 41)) = false by decide] at comma
    have close := is_literal each i6 (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
    rw [show ts[i6.val]? = some (.mark 41) by rw [← List.head?_drop,n6]; rfl] at close
    refine ⟨some (big,little),e,?_,by rw [ev,← n7,i6v],by omega,by omega,by simp [others,big_is,little_is]⟩
    unfold format
    simp only [lift,bind_ok,«open»,decide_true,ite_true,add,wrap,run,core.option.Try.branch,cut,equal,Bool.false_eq_true,ite_false,add2,wrap2,comma,
      big_run,add4,wrap4,little_run,add6,wrap6,close,add7,wrap7]
  · cases reads



/-! ## The other commands -/

/-- The words of each command. -/
inductive Shape : List Token → Command → List Token → Prop
  | files {g ns rest r} : LinkReference.LibraryScript.list false true rest = some (ns,r) →
      Shape (word (if g then "GROUP" else "INPUT") :: .mark 40 :: rest) (.files g ns) r
  | format {ns rest r} : LinkReference.LibraryScript.command (word "OUTPUT_FORMAT" :: .mark 40 :: rest) = some (.format ns,r) →
      Shape (word "OUTPUT_FORMAT" :: .mark 40 :: rest) (.format ns) r
  | arch {a n r} : LinkReference.LibraryScript.value a = some n → Shape (word "OUTPUT_ARCH" :: .mark 40 :: a :: .mark 41 :: r) (.arch n) r
  | target {a n r} : LinkReference.LibraryScript.value a = some n → Shape (word "TARGET" :: .mark 40 :: a :: .mark 41 :: r) (.target n) r
  | dir {a n r} : LinkReference.LibraryScript.path a = some n → Shape (word "SEARCH_DIR" :: .mark 40 :: a :: .mark 41 :: r) (.dir n) r
  | assertion {a h m s r} : LinkReference.LibraryScript.nonzero a = some h →
      Shape (word "ASSERT" :: .mark 40 :: a :: .mark 44 :: .quoted m :: .mark 41 :: r) (.assert h s) r
  | «include» {a n r} : LinkReference.LibraryScript.path a = some n → Shape (word "INCLUDE" :: a :: r) (.include n) r

theorem shape {ts r : List Token} {c : Command} (h : LinkReference.LibraryScript.command ts = some (c,r)) : Shape ts c r := by
  have whole := h
  unfold LinkReference.LibraryScript.command at h
  split at h
  · split at h
    · rename_i e
      obtain ⟨⟨ns,r'⟩,h',e'⟩ := Option.map_eq_some_iff.mp h
      cases e'
      rw [beq_iff_eq.mp e]
      exact .files (g := false) h'
    split at h
    · rename_i e
      obtain ⟨⟨ns,r'⟩,h',e'⟩ := Option.map_eq_some_iff.mp h
      cases e'
      rw [beq_iff_eq.mp e]
      exact .files (g := true) h'
    split at h
    · split at h
      · rename_i e
        obtain ⟨n,h',e'⟩ := Option.map_eq_some_iff.mp h
        cases e'
        rw [beq_iff_eq.mp e] at whole ⊢
        exact .format whole
      split at h
      · rename_i e
        obtain ⟨n,h',e'⟩ := Option.map_eq_some_iff.mp h
        cases e'
        rw [beq_iff_eq.mp e]
        exact .arch h'
      split at h
      · rename_i e
        obtain ⟨n,h',e'⟩ := Option.map_eq_some_iff.mp h
        cases e'
        rw [beq_iff_eq.mp e]
        exact .target h'
      split at h
      · rename_i e
        obtain ⟨n,h',e'⟩ := Option.map_eq_some_iff.mp h
        cases e'
        rw [beq_iff_eq.mp e]
        exact .dir h'
      · cases h
    · split at h
      · rename_i e
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨v,h,s,_,rfl,rfl⟩ := h
        rw [beq_iff_eq.mp e]
        exact .assertion h
      · cases h
    · split at h
      · rename_i e
        rw [beq_iff_eq.mp e] at whole ⊢
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := h
        exact .format whole
      · cases h
    · cases h
  · split at h
    · rename_i e
      obtain ⟨n,h',e'⟩ := Option.map_eq_some_iff.mp h
      cases e'
      rw [beq_iff_eq.mp e]
      exact .include h'
    · cases h
  · cases h

/-- The word itself, if it has no quotes. -/
theorem inside_plain {w : Word} {bs : List UInt8} (h : Is text w (.plain bs)) : inside text w = ok w := by
  obtain ⟨b,first,head⟩ := first_byte h
  have quote := quote_first h.code.1 head
  unfold inside
  simp only [first,bind_ok,quote,quotes,Bool.false_eq_true,ite_false]

theorem name_run (each : List.Forall₂ (Is text) ws.val ts) {p : Std.Usize} {a : Token} {r : List Token}
    (here : ts.drop p.val = .mark 40 :: a :: .mark 41 :: r) {n : String} (reads : LinkReference.LibraryScript.value a = some n) (lit : Slice Std.U8)
    (same : ∀ bs, spell bs = some n → bs = raw lit.val) :
    ∃ e, name_in_parens text ws p lit = ok (some e) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length := by
  obtain ⟨_,lt,_,_,next⟩ := at_word each here
  obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
  have qv : q.val = p.val + 1 := by simpa using qv
  rw [← qv] at next
  obtain ⟨w,lt1,index,is_,next1⟩ := at_word each next
  obtain ⟨q2,add2,wrap2,qv2⟩ := next_word (ws := ws) p 2#usize (by simp; omega)
  have qv2 : q2.val = p.val + 2 := by simpa using qv2
  rw [show q.val + 1 = q2.val by omega] at next1
  obtain ⟨_,lt2,_,_,next2⟩ := at_word each next1
  obtain ⟨e,add3,wrap3,ev⟩ := next_word (ws := ws) p 3#usize (by simp; omega)
  have ev : e.val = p.val + 3 := by simpa using ev
  rw [show q2.val + 1 = e.val by omega] at next2
  obtain ⟨m,inside_is,text_is,nle,nlen⟩ := inside_run is_
  have content_is : content a = raw lit.val := by
    cases a with
    | mark => cases reads
    | plain => exact same _ reads
    | quoted => exact same _ reads
  obtain ⟨s,cut,s_is⟩ : ∃ s : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text
      { start := m.start, «end» := m.end } = ok s ∧ s.val = (text.val.drop m.start.val).take (m.end.val - m.start.val) := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
    rw [ite_eq_left ⟨by scalar_tac,nlen⟩]
    exact ⟨_,rfl,by simp [List.slice]⟩
  have equal : s.val = lit.val := raw_injective (by rw [s_is,← content_is,← text_is]; rfl)
  have «open» := is_literal each p (Std.Array.make 1#usize [40#u8]) (.mark 40) (by decide) (by decide +kernel)
  rw [show ts[p.val]? = some (.mark 40) by rw [← List.head?_drop,here]; rfl] at «open»
  have close := is_literal each q2 (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
  rw [show ts[q2.val]? = some (.mark 41) by rw [← List.head?_drop,next1]; rfl] at close
  have c : ¬ q ≥ Slice.len ws := by simpa using lt1
  refine ⟨e,?_,next2,by omega,by omega⟩
  unfold name_in_parens
  simp only [lift,bind_ok,«open»,decide_true,ite_true,add,wrap,c,ite_false,index,inside_is,cut,core.slice.cmp.PartialEqSlice.eq_u8,equal,
    beq_self_eq_true,add2,wrap2,close,add3,wrap3]

theorem path_run (each : List.Forall₂ (Is text) ws.val ts) {p : Std.Usize} {a : Token} {r : List Token} (here : ts.drop p.val = a :: r)
    {n : String} (reads : LinkReference.LibraryScript.path a = some n) : ∃ w, path_at text ws p = ok (some w) ∧ textOf text w = some n := by
  obtain ⟨w,lt,index,is_,_⟩ := at_word each here
  have c : ¬ p ≥ Slice.len ws := by simpa using lt
  obtain ⟨b,first,head⟩ := first_byte is_
  have quote := quote_first is_.code.1 head
  unfold path_at
  cases a with
  | mark => cases reads
  | quoted bs =>
    by_cases empty : bs = []
    · simp [LinkReference.LibraryScript.path,empty] at reads
    have empty' : bs.isEmpty = false := by simpa using empty
    simp only [LinkReference.LibraryScript.path,empty',Bool.false_eq_true,ite_false] at reads
    obtain ⟨m,inside_is,text_is,nle,nlen⟩ := inside_run is_
    have some_ : (m.start = m.end) = False := by rw [empty_run text_is nle nlen]; exact eq_false empty
    have quote : b = 34#u8 := by rw [quote]; rfl
    exact ⟨m,by simp only [c,ite_false,index,inside_is,bind_ok,some_,first,quote,ite_true],by rw [textOf_eq nle nlen,text_is]; exact reads⟩
  | plain bs =>
    simp only [LinkReference.LibraryScript.path] at reads
    split at reads
    swap
    · cases reads
    rename_i good
    rw [Bool.and_eq_true] at good
    have bare : (b = 34#u8) = False := by rw [quote]; simp [quotes]
    have text_is : bytes text w = bs := is_.code.2
    have some_ : (w.start = w.end) = False := eq_false fun e => by have := is_.lt; rw [e] at this; omega
    obtain ⟨c0,rest,rfl⟩ : ∃ c rest, bs = c :: rest := by
      cases bs with
      | nil => cases good.1
      | cons c rest => exact ⟨c,rest,rfl⟩
    have e : c0 = u b := by simpa [code] using head
    subst e
    have odd : u b ≠ 45 ∧ u b ≠ 61 ∧ u b ≠ 36 := by simpa using good.2
    have n1 : (b != 45#u8) = true := by rw [lit_ne]; exact bne_iff_ne.mpr odd.1
    have n2 : (b != 61#u8) = true := by rw [lit_ne]; exact bne_iff_ne.mpr odd.2.1
    have n3 : (b != 36#u8) = true := by rw [lit_ne]; exact bne_iff_ne.mpr odd.2.2
    exact ⟨w,by simp only [c,ite_false,index,inside_plain is_,bind_ok,some_,first,bare,n1,n2,n3,ite_true,file_run is_,good.1],
      by rw [textOf_eq (by have := is_.lt; omega) is_.le,text_is]; exact reads⟩

theorem digits_run (e : Std.Usize) (le : e.val ≤ text.val.length) (k : Nat) (i : Std.Usize) (size : e.val ≤ i.val + k)
    (all : ∀ j (h : j < text.val.length), i.val ≤ j → j < e.val → LinkReference.LibraryScript.digit (u text.val[j]) = true) :
    is_positive_loop text e i = ok true := by
  induction k generalizing i with
  | zero =>
    have c : ¬ i < e := by simp; omega
    unfold is_positive_loop
    rw [loop.eq_def]
    simp only [is_positive_loop.body,c,ite_false,Std.bind_ok]
  | succ k ih =>
    unfold is_positive_loop
    rw [loop.eq_def]
    by_cases c : i < e
    swap
    · simp only [is_positive_loop.body,c,ite_false,Std.bind_ok]
    have lt : i.val < e.val := by simpa using c
    obtain ⟨b,read,b_is,_⟩ := byte text i (by omega)
    obtain ⟨q,add,wrap,qv⟩ := after i 1#usize text (by simp; omega)
    have qv : q.val = i.val + 1 := by simpa using qv
    have good : LinkReference.LibraryScript.digit (u b) = true := by
      have := all i.val (by omega) (by omega) lt
      rwa [b_is] at this
    have again := ih q (by omega) fun j h lo hi => all j h (by omega) hi
    unfold is_positive_loop at again
    have one : is_positive_loop.body text e i = ok (cont q) := by
      simp only [is_positive_loop.body,c,ite_true,read,bind_ok,digit_run,good,lift,add,wrap]
    simp only [one,Std.bind_ok]
    exact again

theorem positive_run {w : Word} {a : Token} (h : Is text w a) (reads : LinkReference.LibraryScript.nonzero a = some true) : is_positive text w = ok true := by
  cases a with
  | mark => cases reads
  | quoted => cases reads
  | plain bs =>
  simp only [LinkReference.LibraryScript.nonzero] at reads
  split at reads
  · cases reads
  split at reads
  swap
  · cases reads
  rename_i good
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq] at good
  obtain ⟨⟨all,few⟩,start⟩ := good
  obtain ⟨b,first,head⟩ := first_byte h
  have lt := h.lt
  have le := h.le
  have long := h.length
  simp only [code] at head long
  have n0 : (b = 48#u8) = False := eq_false fun e => start (by
    cases bs with
    | nil => cases head
    | cons c bs =>
      have : c = u b := by simpa using head
      rw [List.headD_cons,this]
      exact (lit b 48#u8).mp e)
  obtain ⟨n,sub,sub_wrap,nv⟩ := Straight.minusSize w.end w.start (by omega)
  have short : ¬ n > 19#usize := by simp; omega
  unfold is_positive
  simp only [first,bind_ok,n0,ite_false,sub,sub_wrap,lift,short]
  refine digits_run w.end le (w.end.val - w.start.val) w.start (by omega) fun j hj lo hi => ?_
  have whole : bytes text w = bs := h.code.2
  have at_ : bs[j - w.start.val]? = some (u text.val[j]) := by
    rw [← whole,bytes,raw,List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop,show w.start.val + (j - w.start.val) = j by omega,
      List.getElem?_eq_getElem hj]
    rfl
  exact List.all_eq_true.mp all _ (List.mem_of_getElem? at_)

theorem assertion_run (each : List.Forall₂ (Is text) ws.val ts) {p : Std.Usize} {a : Token} {m : List UInt8} {r : List Token}
    (here : ts.drop p.val = .mark 40 :: a :: .mark 44 :: .quoted m :: .mark 41 :: r) (reads : LinkReference.LibraryScript.nonzero a = some true) :
    ∃ e, assertion text ws p = ok (some e) ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length := by
  obtain ⟨_,lt,_,_,next⟩ := at_word each here
  obtain ⟨q1,add1,wrap1,v1⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
  have v1 : q1.val = p.val + 1 := by simpa using v1
  rw [← v1] at next
  obtain ⟨w,lt1,index,is_,next⟩ := at_word each next
  obtain ⟨q2,add2,wrap2,v2⟩ := next_word (ws := ws) p 2#usize (by simp; omega)
  have v2 : q2.val = p.val + 2 := by simpa using v2
  rw [show q1.val + 1 = q2.val by omega] at next
  have t2 : ts[q2.val]? = some (.mark 44) := by rw [← List.head?_drop,next]; rfl
  obtain ⟨_,lt2,_,_,next⟩ := at_word each next
  obtain ⟨q3,add3,wrap3,v3⟩ := next_word (ws := ws) p 3#usize (by simp; omega)
  have v3 : q3.val = p.val + 3 := by simpa using v3
  rw [show q2.val + 1 = q3.val by omega] at next
  obtain ⟨w3,lt3,index3,is3,next⟩ := at_word each next
  obtain ⟨q4,add4,wrap4,v4⟩ := next_word (ws := ws) p 4#usize (by simp; omega)
  have v4 : q4.val = p.val + 4 := by simpa using v4
  rw [show q3.val + 1 = q4.val by omega] at next
  have t4 : ts[q4.val]? = some (.mark 41) := by rw [← List.head?_drop,next]; rfl
  obtain ⟨_,lt4,_,_,next⟩ := at_word each next
  obtain ⟨e,add5,wrap5,v5⟩ := next_word (ws := ws) p 5#usize (by simp; omega)
  have v5 : e.val = p.val + 5 := by simpa using v5
  rw [show q4.val + 1 = e.val by omega] at next
  obtain ⟨b,first,head⟩ := first_byte is3
  have quote : b = 34#u8 := by rw [quote_first is3.code.1 head]; rfl
  have «open» := is_literal each p (Std.Array.make 1#usize [40#u8]) (.mark 40) (by decide) (by decide +kernel)
  rw [show ts[p.val]? = some (.mark 40) by rw [← List.head?_drop,here]; rfl] at «open»
  have comma := is_literal each q2 (Std.Array.make 1#usize [44#u8]) (.mark 44) (by decide) (by decide +kernel)
  have close := is_literal each q4 (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
  rw [t2] at comma
  rw [t4] at close
  have c : q3 < Slice.len ws := by simpa using lt3
  refine ⟨e,?_,next,by omega,by omega⟩
  unfold assertion
  simp only [lift,bind_ok,«open»,decide_true,ite_true,add1,wrap1,add2,wrap2,add3,wrap3,c,index,positive_run is_ reads,comma,index3,first,quote,
    add4,wrap4,close,add5,wrap5]

/-- **The commands without a list.** -/
theorem other_run (each : List.Forall₂ (Is text) ws.val ts) (items : alloc.vec.Vec Item) (p : Std.Usize) (few : items.val.length ≤ p.val)
    {c : Command} {r : List Token} (h : Shape (ts.drop p.val) c r) (good : known c = true) (no : ∀ g ns, c ≠ .files g ns) :
    ∃ e items', other text ws p items = ok (some e,items') ∧ ts.drop e.val = r ∧ p.val < e.val ∧ e.val ≤ ws.val.length ∧
      items'.val.length ≤ e.val ∧ items'.val.map (view text) = items.val.map (view text) ++ saying c := by
  have o1 := is_literal each p (Std.Array.make 13#usize [79#u8,85#u8,84#u8,80#u8,85#u8,84#u8,95#u8,70#u8,79#u8,82#u8,77#u8,65#u8,84#u8])
    (word "OUTPUT_FORMAT") (by decide +kernel) (by decide +kernel)
  have o2 := is_literal each p (Std.Array.make 11#usize [79#u8,85#u8,84#u8,80#u8,85#u8,84#u8,95#u8,65#u8,82#u8,67#u8,72#u8])
    (word "OUTPUT_ARCH") (by decide +kernel) (by decide +kernel)
  have o3 := is_literal each p (Std.Array.make 6#usize [84#u8,65#u8,82#u8,71#u8,69#u8,84#u8]) (word "TARGET") (by decide +kernel) (by decide +kernel)
  have o4 := is_literal each p (Std.Array.make 10#usize [83#u8,69#u8,65#u8,82#u8,67#u8,72#u8,95#u8,68#u8,73#u8,82#u8])
    (word "SEARCH_DIR") (by decide +kernel) (by decide +kernel)
  have o5 := is_literal each p (Std.Array.make 7#usize [73#u8,78#u8,67#u8,76#u8,85#u8,68#u8,69#u8]) (word "INCLUDE") (by decide +kernel) (by decide +kernel)
  have o6 := is_literal each p (Std.Array.make 6#usize [65#u8,83#u8,83#u8,69#u8,82#u8,84#u8]) (word "ASSERT") (by decide +kernel) (by decide +kernel)
  -- The word behind the name of the command.
  have start {t : Token} {rest : List Token} (split_ : ts.drop p.val = t :: rest) : ts[p.val]? = some t ∧ p.val < ws.val.length ∧
      ∃ q, p + 1#usize = ok q ∧ Std.Usize.wrapping_add p 1#usize = q ∧ q.val = p.val + 1 ∧ ts.drop q.val = rest := by
    obtain ⟨_,lt,_,_,next⟩ := at_word each split_
    obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
    have qv : q.val = p.val + 1 := by simpa using qv
    exact ⟨by rw [← List.head?_drop,split_]; rfl,lt,q,add,wrap,qv,by rw [qv]; exact next⟩
  generalize split_ : ts.drop p.val = all at h
  cases h with
  | files => exact (no _ _ rfl).elim
  | format reads =>
    obtain ⟨here,lt,q,add,wrap,qv,next⟩ := start split_
    obtain ⟨o,e,ran,rest_,lo,hi,names⟩ := format_run each next reads good
    obtain ⟨es,push,es_is⟩ := add_run (ws := ws) items (.Format o) p few lt
    refine ⟨e,es,?_,rest_,by omega,hi,by rw [es_is]; simp; omega,by rw [es_is]; simp [view,saying,names]⟩
    rw [here] at o1
    unfold other
    simp only [lift,bind_ok,o1,decide_true,ite_true,add,wrap,ran,core.option.Try.branch,uncurry,push]
  | @arch a n r reads =>
    have same : n = x64 := by simpa [known] using good
    obtain ⟨here,lt,q,add,wrap,qv,next⟩ := start split_
    obtain ⟨e,ran,rest_,lo,hi⟩ := name_run each next reads ARCH fun bs h => spell_x64 (by rw [h,same])
    obtain ⟨es,push,es_is⟩ := add_run (ws := ws) items .Arch p few lt
    refine ⟨e,es,?_,rest_,by omega,hi,by rw [es_is]; simp; omega,by rw [es_is]; simp [view,saying]⟩
    rw [here] at o1 o2
    rw [show decide (some (word "OUTPUT_ARCH") = some (word "OUTPUT_FORMAT")) = false by decide +kernel] at o1
    unfold other
    simp only [lift,bind_ok,o1,o2,decide_true,Bool.false_eq_true,ite_false,ite_true,add,wrap,ran,core.option.Try.branch,push]
  | @target a n r reads =>
    have same : n = x86 := by simpa [known] using good
    obtain ⟨here,lt,q,add,wrap,qv,next⟩ := start split_
    obtain ⟨e,ran,rest_,lo,hi⟩ := name_run each next reads FORMAT fun bs h => spell_x86 (by rw [h,same])
    obtain ⟨es,push,es_is⟩ := add_run (ws := ws) items .Target p few lt
    refine ⟨e,es,?_,rest_,by omega,hi,by rw [es_is]; simp; omega,by rw [es_is]; simp [view,saying]⟩
    rw [here] at o1 o2 o3
    rw [show decide (some (word "TARGET") = some (word "OUTPUT_FORMAT")) = false by decide +kernel] at o1
    rw [show decide (some (word "TARGET") = some (word "OUTPUT_ARCH")) = false by decide +kernel] at o2
    unfold other
    simp only [lift,bind_ok,o1,o2,o3,decide_true,Bool.false_eq_true,ite_false,ite_true,add,wrap,ran,core.option.Try.branch,push]
  | dir reads =>
    obtain ⟨here,lt,q,add,wrap,qv,next⟩ := start split_
    obtain ⟨_,lt1,_,_,next1⟩ := at_word each next
    obtain ⟨q1,add1,wrap1,v1⟩ := next_word (ws := ws) q 1#usize (by simp; omega)
    have v1 : q1.val = q.val + 1 := by simpa using v1
    rw [← v1] at next1
    obtain ⟨w,ran,spelled⟩ := path_run each next1 reads
    obtain ⟨_,lt2,_,_,next2⟩ := at_word each next1
    obtain ⟨q2,add2,wrap2,v2⟩ := next_word (ws := ws) q 2#usize (by simp; omega)
    have v2 : q2.val = q.val + 2 := by simpa using v2
    rw [show q1.val + 1 = q2.val by omega] at next2
    obtain ⟨_,lt3,_,_,next3⟩ := at_word each next2
    obtain ⟨e,add3,wrap3,v3⟩ := next_word (ws := ws) q 3#usize (by simp; omega)
    have v3 : e.val = q.val + 3 := by simpa using v3
    rw [show q2.val + 1 = e.val by omega] at next3
    have «open» := is_literal each q (Std.Array.make 1#usize [40#u8]) (.mark 40) (by decide) (by decide +kernel)
    rw [show ts[q.val]? = some (.mark 40) by rw [← List.head?_drop,next]; rfl] at «open»
    have close := is_literal each q2 (Std.Array.make 1#usize [41#u8]) (.mark 41) (by decide) (by decide +kernel)
    rw [show ts[q2.val]? = some (.mark 41) by rw [← List.head?_drop,next2]; rfl] at close
    have whole : path_in_parens text ws q = ok (some (w,e)) := by
      unfold path_in_parens
      simp only [lift,bind_ok,«open»,decide_true,ite_true,add1,wrap1,ran,core.option.Try.branch,add2,wrap2,close,add3,wrap3]
    obtain ⟨es,push,es_is⟩ := add_run (ws := ws) items (.Dir w) p few lt
    refine ⟨e,es,?_,next3,by omega,by omega,by rw [es_is]; simp; omega,by rw [es_is]; simp [view,saying,spelled]⟩
    rw [here] at o1 o2 o3 o4
    rw [show decide (some (word "SEARCH_DIR") = some (word "OUTPUT_FORMAT")) = false by decide +kernel] at o1
    rw [show decide (some (word "SEARCH_DIR") = some (word "OUTPUT_ARCH")) = false by decide +kernel] at o2
    rw [show decide (some (word "SEARCH_DIR") = some (word "TARGET")) = false by decide +kernel] at o3
    unfold other
    simp only [lift,bind_ok,o1,o2,o3,o4,decide_true,Bool.false_eq_true,ite_false,ite_true,add,wrap,whole,core.option.Try.branch,uncurry,push]
  | «include» reads =>
    obtain ⟨here,lt,q,add,wrap,qv,next⟩ := start split_
    obtain ⟨w,ran,spelled⟩ := path_run each next reads
    obtain ⟨_,lt1,_,_,next1⟩ := at_word each next
    obtain ⟨e,add2,wrap2,v2⟩ := next_word (ws := ws) p 2#usize (by simp; omega)
    have v2 : e.val = p.val + 2 := by simpa using v2
    rw [show q.val + 1 = e.val by omega] at next1
    obtain ⟨es,push,es_is⟩ := add_run (ws := ws) items (.Include w) p few lt
    refine ⟨e,es,?_,next1,by omega,by omega,by rw [es_is]; simp; omega,by rw [es_is]; simp [view,saying,spelled]⟩
    rw [here] at o1 o2 o3 o4 o5
    rw [show decide (some (word "INCLUDE") = some (word "OUTPUT_FORMAT")) = false by decide +kernel] at o1
    rw [show decide (some (word "INCLUDE") = some (word "OUTPUT_ARCH")) = false by decide +kernel] at o2
    rw [show decide (some (word "INCLUDE") = some (word "TARGET")) = false by decide +kernel] at o3
    rw [show decide (some (word "INCLUDE") = some (word "SEARCH_DIR")) = false by decide +kernel] at o4
    unfold other
    simp only [lift,bind_ok,o1,o2,o3,o4,o5,decide_true,Bool.false_eq_true,ite_false,ite_true,add,wrap,ran,core.option.Try.branch,push,add2,wrap2]
  | @assertion a holds m s r reads =>
    obtain ⟨here,lt,q,add,wrap,qv,next⟩ := start split_
    have holds_ : holds = true := by simpa [known] using good
    subst holds_
    obtain ⟨e,ran,rest_,lo,hi⟩ := assertion_run each next reads
    refine ⟨e,items,?_,rest_,by omega,hi,by omega,by simp [saying]⟩
    rw [here] at o1 o2 o3 o4 o5 o6
    rw [show decide (some (word "ASSERT") = some (word "OUTPUT_FORMAT")) = false by decide +kernel] at o1
    rw [show decide (some (word "ASSERT") = some (word "OUTPUT_ARCH")) = false by decide +kernel] at o2
    rw [show decide (some (word "ASSERT") = some (word "TARGET")) = false by decide +kernel] at o3
    rw [show decide (some (word "ASSERT") = some (word "SEARCH_DIR")) = false by decide +kernel] at o4
    rw [show decide (some (word "ASSERT") = some (word "INCLUDE")) = false by decide +kernel] at o5
    unfold other
    simp only [lift,bind_ok,o1,o2,o3,o4,o5,o6,decide_true,Bool.false_eq_true,ite_false,ite_true,add,wrap,ran]

/-! ## The whole script -/

/-- Only these commands start with a name other than INPUT and GROUP. -/
theorem Shape.apart {all r : List Token} {c : Command} (h : Shape all c r) (no : ∀ g ns, c ≠ .files g ns) :
    ∃ t rest, all = t :: rest ∧ t ≠ .mark 59 ∧ t ≠ word "GROUP" ∧ t ≠ word "INPUT" := by
  cases h with
  | files => exact (no _ _ rfl).elim
  | format | arch | target | dir | assertion | «include» => exact ⟨_,_,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem commands_end (each : List.Forall₂ (Is text) ws.val ts) (words1 : alloc.vec.Vec Word) (len_ : alloc.vec.Vec.len words1 = Slice.len ws)
    {k : Nat} (es : alloc.vec.Vec Item) (p : Std.Usize) (short : es.val.length ≤ ws.val.length) (split_ : ts.drop p.val = []) {cs : List Command}
    (reads : LinkReference.LibraryScript.commands k (ts.drop p.val) = some cs) :
    ∃ s, read_loop text words1 es p = ok (some s) ∧ s.val.length ≤ ws.val.length ∧
      s.val.map (view text) = es.val.map (view text) ++ cs.flatMap saying := by
  rw [split_] at reads
  have : cs = [] := by cases k <;> simpa [LinkReference.LibraryScript.commands] using reads.symm
  subst this
  have stop : ¬ p.val < ws.val.length := by
    have := List.drop_eq_nil_iff.mp split_
    rw [each.length_eq]; omega
  have c : ¬ p < Slice.len ws := by simpa using stop
  refine ⟨es,?_,short,by simp⟩
  unfold read_loop
  rw [loop.eq_def]
  simp only [read_loop.body,len_,c,ite_false,Std.bind_ok]

theorem commands_run (each : List.Forall₂ (Is text) ws.val ts) (words1 : alloc.vec.Vec Word) (deref : alloc.vec.Vec.deref words1 = ws)
    (len_ : alloc.vec.Vec.len words1 = Slice.len ws) (k : Nat) (es : alloc.vec.Vec Item) (p : Std.Usize)
    (le : p.val ≤ ws.val.length) (few : es.val.length ≤ p.val) {cs : List Command}
    (all : ∀ c ∈ cs, known c = true) (reads : LinkReference.LibraryScript.commands k (ts.drop p.val) = some cs) :
    ∃ s, read_loop text words1 es p = ok (some s) ∧ s.val.length ≤ ws.val.length ∧
      s.val.map (view text) = es.val.map (view text) ++ cs.flatMap saying := by
  induction k generalizing es p cs with
  | zero =>
    cases split_ : ts.drop p.val with
    | nil => exact commands_end each words1 len_ es p (by omega) split_ reads
    | cons => rw [split_] at reads; cases reads
  | succ k ih =>
    cases split_ : ts.drop p.val with
    | nil => exact commands_end each words1 len_ es p (by omega) split_ reads
    | cons t rest =>
    rw [split_] at reads
    obtain ⟨w,lt,index,is_,next⟩ := at_word each split_
    have here : ts[p.val]? = some t := by rw [← List.head?_drop,split_]; rfl
    have c : p < Slice.len ws := by simpa using lt
    obtain ⟨q,add,wrap,qv⟩ := next_word (ws := ws) p 1#usize (by simpa using lt)
    have qv : q.val = p.val + 1 := by simpa using qv
    rw [← qv] at next
    have semi := is_literal each p (Std.Array.make 1#usize [59#u8]) (.mark 59) (by decide) (by decide +kernel)
    have group_ := is_literal each p (Std.Array.make 5#usize [71#u8,82#u8,79#u8,85#u8,80#u8]) (word "GROUP") (by decide +kernel) (by decide +kernel)
    have input_ := is_literal each p (Std.Array.make 5#usize [73#u8,78#u8,80#u8,85#u8,84#u8]) (word "INPUT") (by decide +kernel) (by decide +kernel)
    rw [here] at semi group_ input_
    have loop_ (es' : alloc.vec.Vec Item) (p' : Std.Usize) (one : read_loop.body text words1 es p = ok (cont (es',p'))) (s : alloc.vec.Vec Item)
        (run : read_loop text words1 es' p' = ok (some s)) : read_loop text words1 es p = ok (some s) := by
      unfold read_loop at run ⊢
      rw [loop.eq_def]
      simp only [one,Std.bind_ok]
      exact run
    rw [LinkReference.LibraryScript.commands.eq_def] at reads
    split at reads
    · rename_i e; cases e
    · rename_i e _; cases e
    · rename_i k' ts' e1 e2
      cases e1
      obtain ⟨rfl,rfl⟩ := List.cons.inj e2
      obtain ⟨s,run,short,views⟩ := ih es q (by omega) (by omega) all (by rw [next]; exact reads)
      refine ⟨s,loop_ es q ?_ s run,short,views⟩
      unfold read_loop.body
      simp only [len_,c,ite_true,lift,bind_ok,deref,semi,decide_true,add,wrap]
    · rename_i k' e1 _ _
      cases e1
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reads
      obtain ⟨⟨c1,r⟩,one,cs',more,rfl⟩ := reads
      have here_known := all c1 (by simp)
      have all' : ∀ c ∈ cs', known c = true := fun c m => all c (by simp [m])
      have form := shape one
      by_cases no : ∀ g ns, c1 ≠ .files g ns
      · obtain ⟨t',rest',e',n1,n2,n3⟩ := form.apart no
        obtain ⟨rfl,rfl⟩ := List.cons.inj e'
        rw [← split_] at form
        obtain ⟨e,es',ran,rest_,lo,hi,few1,views1⟩ := other_run each es p few form here_known no
        obtain ⟨s,run,short,views⟩ := ih es' e hi few1 all' (by rw [rest_]; exact more)
        refine ⟨s,loop_ es' e ?_ s run,short,by rw [views,views1]; simp⟩
        rw [show decide (some t = some (Token.mark 59)) = false by simpa using n1] at semi
        rw [show decide (some t = some (word "GROUP")) = false by simpa using n2] at group_
        rw [show decide (some t = some (word "INPUT")) = false by simpa using n3] at input_
        unfold read_loop.body
        simp only [len_,c,ite_true,lift,bind_ok,deref,semi,group_,input_,Bool.false_eq_true,ite_false,ran,uncurry,core.option.Try.branch]
      · simp only [not_forall,not_not] at no
        obtain ⟨g,ns,rfl⟩ := no
        cases form with
        | files names =>
        cases g with
        | true =>
          obtain ⟨es1,push,es1_is⟩ := add_run (ws := ws) es .Group p few lt
          obtain ⟨e,es',ran,rest_,lo,hi,few1,views1⟩ := list_run each true es1 q (by rw [es1_is]; simp; omega) next names
          obtain ⟨s,run,short,views⟩ := ih es' e hi few1 all' (by rw [rest_]; exact more)
          refine ⟨s,loop_ es' e ?_ s run,short,by rw [views,views1,es1_is]; simp [saying,view]⟩
          simp only [ite_true] at semi group_
          rw [show decide (some (word "GROUP") = some (Token.mark 59)) = false by decide +kernel] at semi
          unfold read_loop.body
          simp only [len_,c,ite_true,lift,bind_ok,deref,semi,group_,decide_true,Bool.false_eq_true,ite_false,push,add,wrap,ran,
            uncurry,core.option.Try.branch]
        | false =>
          obtain ⟨e,es',ran,rest_,lo,hi,few1,views1⟩ := list_run each false es q (by omega) next names
          obtain ⟨s,run,short,views⟩ := ih es' e hi few1 all' (by rw [rest_]; exact more)
          refine ⟨s,loop_ es' e ?_ s run,short,by rw [views,views1]; simp [saying]⟩
          simp only [Bool.false_eq_true,ite_false] at semi group_ input_
          rw [show decide (some (word "INPUT") = some (Token.mark 59)) = false by decide +kernel] at semi
          rw [show decide (some (word "INPUT") = some (word "GROUP")) = false by decide +kernel] at group_
          unfold read_loop.body
          simp only [len_,c,ite_true,lift,bind_ok,deref,semi,group_,input_,decide_true,Bool.false_eq_true,ite_false,add,wrap,ran,
            uncurry,core.option.Try.branch]

/-- **Bald's reader of library scripts.** It reads each script that the reference reads for x86-64, and finds the same commands with the same
names. An ASSERT that holds saying nothing. -/
theorem read_run (text : Slice Std.U8) {j d k : Nat} {ts : List Token} {cs : List Command}
    (words_ : LinkReference.LibraryScript.tokens j d (raw text.val) = some ts) (commands_ : LinkReference.LibraryScript.commands k ts = some cs)
    (all : ∀ c ∈ cs, known c = true) : ∃ s, bald_library_script.read text = ok (some s) ∧ s.val.length ≤ text.val.length ∧
      s.val.map (view text) = cs.flatMap saying := by
  obtain ⟨ws,run,few,each⟩ := words_run text words_
  obtain ⟨s,ran,short,views⟩ := commands_run (ws := alloc.vec.Vec.deref ws) (by simpa [alloc.vec.Vec.deref] using each) ws rfl
    (UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.deref])) k (alloc.vec.Vec.new Item) 0#usize (by simp) (by simp) all (by simpa using commands_)
  refine ⟨s,?_,by simp only [alloc.vec.Vec.deref,Slice.from_val] at short; omega,by simpa using views⟩
  unfold bald_library_script.read
  simp only [run,bind_ok,core.option.Try.branch,ran]

#print axioms list_run
#print axioms file_run
#print axioms other_run
#print axioms read_run
end ScriptLists
