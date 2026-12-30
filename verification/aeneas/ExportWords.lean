import OrdinalWords
import StubBytes
import Straight
import PeLinkMeaningInput

/-! **Bald reads the value of `/export` as the Lean linker does.** -/
open Aeneas Aeneas.Std Result bald_pe_export_request
open ByteText (text)
open PeLink.Meaning (Ask readTarget exportWord readExport)
namespace ExportWords
set_option linter.unusedSimpArgs false

/-- Where a byte is first, and what is around it. -/
private theorem find_byte (c : Std.U8) (s : Slice Std.U8) :
    ∃ o, memchr_1.memchr.memchr c s = ok o ∧ ((∃ k, o = some k ∧ k.val < s.val.length ∧ c ∉ s.val.take k.val ∧ s.val = s.val.take k.val ++ c :: s.val.drop (k.val+1)) ∨ o = none ∧ c ∉ s.val) := by
  unfold memchr_1.memchr.memchr
  by_cases h : s.val.findIdx (· == c) < s.val.length
  · rw [dite_eq_left h]
    refine ⟨_,rfl,.inl ⟨_,rfl,?_⟩⟩
    have at_ : s.val[s.val.findIdx (· == c)] = c := by simpa using List.findIdx_getElem (w := h)
    show s.val.findIdx (· == c) < _ ∧ c ∉ s.val.take (s.val.findIdx (· == c)) ∧ s.val = s.val.take (s.val.findIdx (· == c)) ++ c :: s.val.drop (s.val.findIdx (· == c)+1)
    refine ⟨h,fun mem => ?_,?_⟩
    · obtain ⟨i,lt,is⟩ := List.getElem_of_mem mem
      rw [List.length_take] at lt
      rw [List.getElem_take] at is
      have := List.not_of_lt_findIdx (p := (· == c)) (xs := s.val) (i := i) (by omega)
      simp [is] at this
    · conv => lhs; rw [← List.take_append_drop (s.val.findIdx (· == c)) s.val,List.drop_eq_getElem_cons h,at_]
  · rw [dite_eq_right h]
    exact ⟨_,rfl,.inr ⟨rfl,fun mem => h (List.findIdx_lt_length_of_exists ⟨c,mem,by simp⟩)⟩⟩

/-- Whether there is a last dot. -/
private theorem find_last (c : Std.U8) (s : Slice Std.U8) : ∃ o, memchr_1.memchr.memrchr c s = ok o ∧ (o.isSome = true ↔ c ∈ s.val) := by
  unfold memchr_1.memchr.memrchr
  by_cases h : s.val.reverse.findIdx (· == c) < s.val.length
  · rw [dite_eq_left h]
    have mem : c ∈ s.val := by
      have h' : s.val.reverse.findIdx (· == c) < s.val.reverse.length := by simpa using h
      have at_ : s.val.reverse[s.val.reverse.findIdx (· == c)] = c := by simpa using List.findIdx_getElem (w := h')
      rw [← List.mem_reverse,← at_]; exact List.getElem_mem _
    exact ⟨_,rfl,by simp [mem]⟩
  · rw [dite_eq_right h]
    have no : c ∉ s.val := fun mem => h (by simpa using List.findIdx_lt_length_of_exists (p := (· == c)) (xs := s.val.reverse) ⟨c,List.mem_reverse.mpr mem,by simp⟩)
    exact ⟨_,rfl,by simp [no]⟩

/-- What stands before the first comma, and what Bald makes of it. -/
structure Cut (first : List Std.U8) (n : Names) : Prop where
  plain : 61#u8 ∉ first → n.«name».val = first ∧ n.target.val = first ∧ n.aliased = false ∧ n.dot = none
  /-- LLD takes `=NAME` for `NAME`. -/
  bare : ∀ t, first = 61#u8 :: t → 46#u8 ∉ t → n.«name».val = t ∧ n.target.val = t ∧ n.aliased = false ∧ n.dot = none
  other : ∀ a t, first = a ++ 61#u8 :: t → 61#u8 ∉ a → (a = [] → 46#u8 ∈ t) → n.«name».val = a ∧ n.target.val = t ∧ n.aliased = true ∧ (n.dot.isSome = true ↔ 46#u8 ∈ t)

/-- The first comma or equals sign. -/
private theorem find_either (s : Slice Std.U8) :
    ∃ o, memchr_1.memchr.memchr2 44#u8 61#u8 s = ok o ∧ ((∃ k, o = some k ∧ ∃ lt : k.val < s.val.length, 44#u8 ∉ s.val.take k.val ∧ 61#u8 ∉ s.val.take k.val ∧ (s.val[k.val] = 44#u8 ∨ s.val[k.val] = 61#u8)) ∨
      o = none ∧ 44#u8 ∉ s.val ∧ 61#u8 ∉ s.val) := by
  unfold memchr_1.memchr.memchr2
  by_cases h : s.val.findIdx (fun b => b == 44#u8 || b == 61#u8) < s.val.length
  · rw [dite_eq_left h]
    refine ⟨_,rfl,.inl ⟨_,rfl,h,?_⟩⟩
    show 44#u8 ∉ s.val.take (s.val.findIdx fun b => b == 44#u8 || b == 61#u8) ∧ 61#u8 ∉ s.val.take (s.val.findIdx fun b => b == 44#u8 || b == 61#u8) ∧ (s.val[s.val.findIdx fun b => b == 44#u8 || b == 61#u8] = _ ∨ s.val[s.val.findIdx fun b => b == 44#u8 || b == 61#u8] = _)
    have before : ∀ b ∈ s.val.take (s.val.findIdx fun b => b == 44#u8 || b == 61#u8), (b == 44#u8 || b == 61#u8) = false := by
      intro b mem
      obtain ⟨i,lt,is⟩ := List.getElem_of_mem mem
      rw [List.length_take] at lt
      rw [List.getElem_take] at is
      have := List.not_of_lt_findIdx (p := fun b => b == 44#u8 || b == 61#u8) (xs := s.val) (i := i) (by omega)
      rw [is] at this; simpa using this
    refine ⟨fun m => by have := before _ m; simp at this,fun m => by have := before _ m; simp at this,?_⟩
    have at_ := List.findIdx_getElem (w := h)
    simpa using at_
  · rw [dite_eq_right h]
    exact ⟨_,rfl,.inr ⟨rfl,fun m => h (List.findIdx_lt_length_of_exists ⟨_,m,by simp⟩),fun m => h (List.findIdx_lt_length_of_exists ⟨_,m,by simp⟩)⟩⟩

private theorem has_dot (s : Slice Std.U8) : core.slice.Slice.contains core.cmp.PartialEqU8 s 46#u8 = ok (decide (46#u8 ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : 46#u8 = c <;> simp [List.anyM,h,ih]
    rfl

/-- Where the names end, and the equals sign in them. -/
private theorem delimiters_exact (v : Slice Std.U8) (room : v.val.length < Std.Usize.max) :
    ∃ e equal, delimiters v = ok (e,equal) ∧ e.val ≤ v.val.length ∧ (e.val = v.val.length ∨ v.val[e.val]? = some 44#u8) ∧ 44#u8 ∉ v.val.take e.val ∧
      (equal = none ∧ 61#u8 ∉ v.val.take e.val ∨ ∃ q t, equal = some q ∧ q.val < e.val ∧ v.val.take e.val = v.val.take q.val ++ 61#u8 :: t ∧ 61#u8 ∉ v.val.take q.val) := by
  obtain ⟨o,search,found⟩ := find_either v
  unfold delimiters
  rcases found with ⟨k,rfl,lt,no1,no2,is⟩ | ⟨rfl,no1,no2⟩
  · obtain ⟨b,read,bv⟩ := Straight.result (Slice.index_usize_spec v k lt)
    by_cases q : b = 61#u8
    · obtain ⟨z,p1,p2,zv⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at zv
      obtain ⟨r,tail,rv⟩ := Stub.tail v z (by omega)
      obtain ⟨o,next,found⟩ := find_byte 44#u8 r
      have at_ : v.val.drop k.val = 61#u8 :: r.val := by rw [rv,zv,List.drop_eq_getElem_cons lt,← bv,q]
      have whole : v.val = v.val.take k.val ++ 61#u8 :: r.val := by rw [← at_]; exact (List.take_append_drop _ _).symm
      have kl : (v.val.take k.val).length = k.val := by rw [List.length_take]; omega
      have rl : r.val.length = v.val.length-(k.val+1) := by rw [rv,List.length_drop,zv]
      rcases found with ⟨j,rfl,jlt,no3,rs⟩ | ⟨rfl,no3⟩
      · obtain ⟨e,q1,q2,ev⟩ := Straight.plusSize z j (by omega)
        have taken : v.val.take e.val = v.val.take k.val ++ 61#u8 :: r.val.take j.val := by
          conv => lhs; rw [whole]
          rw [List.take_append,kl,List.take_of_length_le (by omega),show e.val-k.val = j.val+1 by omega,List.take_succ_cons]
        refine ⟨e,some k,?_,by omega,.inr ?_,?_,.inr ⟨k,_,rfl,by omega,taken,no2⟩⟩
        · simp only [search,read,q,ite_true,lift,p1,p2,core.slice.index.Slice.index,tail,next,core.option.Option.map_or,delimiters.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,q1,q2,bind_ok,bind_tc_ok]
        · have : v.val[e.val]? = r.val[j.val]? := by
            rw [rv,List.getElem?_drop,ev,zv]
          rw [this,rs,List.getElem?_append_right (by rw [List.length_take]; omega),List.length_take,Nat.min_eq_left (by omega),Nat.sub_self]; rfl
        · rw [taken]; simp only [List.mem_append,List.mem_cons,not_or]
          exact ⟨no1,by decide,no3⟩
      · refine ⟨v.len,some k,?_,by simp,.inl (by simp),?_,.inr ⟨k,r.val,rfl,by simpa using lt,?_,no2⟩⟩
        · simp only [search,read,q,ite_true,lift,p1,p2,core.slice.index.Slice.index,tail,next,core.option.Option.map_or,bind_ok,bind_tc_ok]
        · rw [show v.len.val = v.val.length by simp,List.take_length,whole]; simp only [List.mem_append,List.mem_cons,not_or]
          exact ⟨no1,by decide,no3⟩
        · rw [show v.len.val = v.val.length by simp,List.take_length]; exact whole
    · have comma : v.val[k.val] = 44#u8 := is.resolve_right (by rw [← bv]; exact q)
      exact ⟨k,none,by simp only [search,read,q,ite_false,bind_ok,bind_tc_ok],by omega,.inr (by rw [List.getElem?_eq_getElem lt,comma]),no1,.inl ⟨rfl,no2⟩⟩
  · exact ⟨v.len,none,by simp only [search,bind_ok,bind_tc_ok],by simp,.inl (by simp),by simpa using no1,.inl ⟨rfl,by simpa using no2⟩⟩

/-- Bald cuts a value at its first comma, and what stands before at its first equals sign. -/
theorem names_exact (v : Slice Std.U8) (room : v.val.length < Std.Usize.max) :
    ∃ n first, names v = ok n ∧ Cut first n ∧ 44#u8 ∉ first ∧ (v.val = first ∧ n.rest = none ∨ ∃ r, v.val = first ++ 44#u8 :: r.val ∧ n.rest = some r) := by
  obtain ⟨e,equal,ends,le,at_,no,cases_⟩ := delimiters_exact v room
  obtain ⟨z,p1,p2,zv⟩ := Straight.plusSize e 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at zv
  -- What follows the first comma, if there is one.
  obtain ⟨r,after,rests⟩ : ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v {start := z} = ok r ∧
      (v.val = v.val.take e.val ∧ r = none ∨ ∃ r', v.val = v.val.take e.val ++ 44#u8 :: r'.val ∧ r = some r') := by
    rcases at_ with all | comma
    · refine ⟨none,?_,.inl ⟨by rw [all,List.take_length],rfl⟩⟩
      have : ¬ z.val ≤ v.length := by rw [Slice.length]; omega
      simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,this]
    · obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp comma
      refine ⟨some (v.drop z),?_,.inr ⟨_,?_,rfl⟩⟩
      · have : z.val ≤ v.length := by rw [Slice.length]; omega
        simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,this]
      · conv => lhs; rw [← List.take_append_drop e.val v.val,List.drop_eq_getElem_cons lt,is]
        simp [zv]
  obtain ⟨s,spec,sv⟩ := Stub.head v e le
  generalize firstv : v.val.take e.val = first at sv no cases_ rests
  have sl : s.val.length = e.val := by rw [sv,← firstv,List.length_take]; omega
  unfold names
  rcases cases_ with ⟨rfl,plain⟩ | ⟨q,t,rfl,lt,cut,noeq⟩
  · refine ⟨⟨s,s,false,none,r⟩,first,?_,⟨fun _ => ⟨sv,sv,rfl,rfl⟩,fun t h => ?_,fun a t h => ?_⟩,no,?_⟩
    · simp only [ends,core.slice.index.Slice.index,spec,lift,p1,p2,after,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,uncurry_apply_pair]
    · rw [h] at plain; simp at plain
    · rw [h] at plain; simp at plain
    · exact rests
  · have ql : q.val < s.val.length := by omega
    obtain ⟨a,left,av⟩ := Stub.head s q (by omega)
    obtain ⟨y,y1,y2,yv⟩ := Straight.plusSize q 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at yv
    obtain ⟨d,right,dv⟩ := Stub.tail s y (by omega)
    have qt : (v.val.take q.val).length = q.val := by rw [List.length_take]; omega
    have av : a.val = v.val.take q.val := by rw [av,sv,cut,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
    have dv : d.val = t := by rw [dv,sv,cut,yv,List.drop_append,qt,List.drop_eq_nil_of_le (by omega)]; simp
    obtain ⟨o,last,dot⟩ := find_last 46#u8 d
    rw [dv] at dot
    have same : ∀ a' t', first = a' ++ 61#u8 :: t' → 61#u8 ∉ a' → a' = v.val.take q.val ∧ t' = t := by
      intro a' t' h no'
      have := cut.symm.trans h
      have g : ∀ (x y : List Std.U8) (m n : List Std.U8), x ++ 61#u8 :: m = y ++ 61#u8 :: n → 61#u8 ∉ x → 61#u8 ∉ y → y = x ∧ n = m := by
        intro x
        induction x with
        | nil => intro y m n h _ ny
                 cases y with
                 | nil => simp at h; exact ⟨rfl,h.symm⟩
                 | cons c y => simp at h; exact absurd (List.mem_cons.mpr (.inl h.1)) ny
        | cons c x ih => intro y m n h nx ny
                         cases y with
                         | nil => simp at h; exact absurd (List.mem_cons.mpr (.inl h.1.symm)) nx
                         | cons c' y =>
                           simp only [List.cons_append,List.cons.injEq] at h
                           obtain ⟨p,r⟩ := ih y m n h.2 (fun m => nx (List.mem_cons_of_mem _ m)) (fun m => ny (List.mem_cons_of_mem _ m))
                           exact ⟨by rw [h.1,p],r⟩
      exact g _ _ _ _ this noeq no'
    have not_plain : ¬ 61#u8 ∉ first := by rw [cut]; simp
    by_cases zero : q.val = 0
    · have q0 : q = 0#usize := UScalar.eq_of_val_eq zero
      subst q0
      have empty : v.val.take 0 = [] := rfl
      obtain ⟨d',right',dv'⟩ := Stub.tail s 1#usize (by show 1 ≤ _; omega)
      have dd : d' = d := (Slice.eq_iff d' d).mpr (by rw [dv',dv,sv,cut]; simp)
      subst dd
      have inside := has_dot d'
      rw [dv] at inside
      by_cases dotted : 46#u8 ∈ t
      · refine ⟨⟨a,d',true,o,r⟩,first,?_,⟨fun h => absurd h not_plain,fun t' h n => ?_,fun a' t' h n _ => ?_⟩,no,rests⟩
        · simp only [ends,core.slice.index.Slice.index,spec,lift,p1,p2,after,right',inside,dotted,decide_true,left,y1,y2,right,last,ite_true,bind_ok,bind_tc_ok,uncurry_apply_pair,UScalar.ofNatCore_val_eq]
        · exact absurd dotted (by rw [← (same [] t' h (by simp)).2]; exact n)
        · obtain ⟨x,y⟩ := same a' t' h n
          exact ⟨av.trans x.symm,dv.trans y.symm,rfl,by rw [y]; exact dot⟩
      · refine ⟨⟨d',d',false,none,r⟩,first,?_,⟨fun h => absurd h not_plain,fun t' h n => ?_,fun a' t' h n ask => ?_⟩,no,rests⟩
        · simp only [ends,core.slice.index.Slice.index,spec,lift,p1,p2,after,right',inside,dotted,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,uncurry_apply_pair,UScalar.ofNatCore_val_eq]
        · have := (same [] t' h (by simp)).2
          exact ⟨dv.trans this.symm,dv.trans this.symm,rfl,rfl⟩
        · obtain ⟨x,y⟩ := same a' t' h n
          exact absurd (ask x) (by rw [y]; exact dotted)
    · obtain ⟨m,qm⟩ := Nat.exists_eq_succ_of_ne_zero zero
      refine ⟨⟨a,d,true,o,r⟩,first,?_,⟨fun h => absurd h not_plain,fun t' h n => ?_,fun a' t' h n _ => ?_⟩,no,rests⟩
      · simp only [ends,core.slice.index.Slice.index,spec,lift,p1,p2,after,qm,left,y1,y2,right,last,ite_true,bind_ok,bind_tc_ok,uncurry_apply_pair]
      · have := congrArg List.length (same [] t' h (by simp)).1
        rw [qt] at this; simp at this; omega
      · obtain ⟨x,y⟩ := same a' t' h n
        exact ⟨av.trans x.symm,dv.trans y.symm,rfl,by rw [y]; exact dot⟩

/-- The number in Bald's record, if there is one. -/
def numbered : ExportNumbering → Option Nat
  | .Named n | .Noname n => some n.inner.val.val
  | _ => none

def nameless : ExportNumbering → Bool
  | .Noname _ | .GnuAutoNoname => true
  | _ => false

/-- What only import libraries need, in the words of the Lean linker. -/
def marks (data constant private_ : Bool) : List String :=
  (if data then ["data"] else []) ++ (if constant then ["constant"] else []) ++ if private_ then ["private"] else []

/-- Both have read the same attributes. -/
structure Keeps (r : Attributes) (a : Ask) : Prop where
  ordinal : a.ordinal = numbered r.numbering
  nameless : a.nameless = ExportWords.nameless r.numbering
  marks : a.marks = ExportWords.marks r.data r.constant r.«private»
  /-- The Lean linker doesn't know EXPORTAS. -/
  own : r.export_as = none

private theorem spelled (t s : Slice Std.U8) (word : String) (is : String.ofList ((s.val.map core.str.lowerAscii).map Char.ofNat) = word) :
    core.slice.ascii.SliceU8.eq_ignore_ascii_case t s = ok (decide ((text t.val).toLower = word)) := by
  unfold core.slice.ascii.SliceU8.eq_ignore_ascii_case
  exact congrArg ok (decide_eq_decide.mpr (ByteText.ignoring _ _ is))

private theorem marked (d c p : Bool) (a : Ask) (h : a.marks = marks d c p) :
    (a.mark "data").marks = marks true c p ∧ (a.mark "constant").marks = marks d true p ∧ (a.mark "private").marks = marks d c true := by
  simp only [Ask.mark,h]
  cases d <;> cases c <;> cases p <;> decide

private theorem back {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | _ => simp_all

/-- A number replaces the one before. -/
private theorem numbered_exact {t : Slice Std.U8} {a a' : Ask} (h : a.number PeLink.Link.number (text t.val) = .ok a') (source : Str) :
    a.nameless = false ∧ ∃ z, ordinal t source = ok (.Ok z) ∧ a' = {a with ordinal := some z.inner.val.val} := by
  unfold PeLink.Meaning.Ask.number PeLink.Link.ordinalOf at h
  cases n : a.nameless with
  | true => simp [n,CoreLink.require,Bind.bind,Except.bind,Pure.pure,Except.pure,Functor.map,Except.map] at h
  | false =>
    cases m : PeLink.Link.number (text t.val) with
    | error e => simp [n,m,CoreLink.require,Bind.bind,Except.bind,Pure.pure,Except.pure,Functor.map,Except.map] at h
    | ok k =>
      by_cases fits : 0 < k ∧ k < 65536
      · obtain ⟨z,run,zv⟩ := OrdinalWords.ordinal_exact m fits.1 fits.2 (source := source)
        refine ⟨rfl,z,run,?_⟩
        simp [n,m,CoreLink.require,fits,Bind.bind,Except.bind,Pure.pure,Except.pure,Functor.map,Except.map] at h
        rw [← h,zv]
      · simp [n,m,CoreLink.require,fits,Bind.bind,Except.bind,Pure.pure,Except.pure,Functor.map,Except.map] at h

/-- An attribute that both take. -/
theorem attribute_exact {r r' : Attributes} {o v : Slice Std.U8} {after : Option (Slice Std.U8)} {source : Str} {go : Bool} {whole : String} {a a' : Ask}
    (run : «attribute» r o after v source = ok (.Ok go,r')) (lean : exportWord whole a (text o.val) = .ok a') (keeps : Keeps r a) :
    go = true ∧ Keeps r' a' ∧ a'.name = a.name ∧ a'.target = a.target := by
  have t1 := spelled o (Array.to_slice (Array.make 6#usize [110#u8,111#u8,110#u8,97#u8,109#u8,101#u8])) "noname" (by simp [Array.to_slice,core.str.lowerAscii])
  have t2 := spelled o (Array.to_slice (Array.make 4#usize [100#u8,97#u8,116#u8,97#u8])) "data" (by simp [Array.to_slice,core.str.lowerAscii])
  have t3 := spelled o (Array.to_slice (Array.make 7#usize [112#u8,114#u8,105#u8,118#u8,97#u8,116#u8,101#u8])) "private" (by simp [Array.to_slice,core.str.lowerAscii])
  have t4 := spelled o (Array.to_slice (Array.make 8#usize [99#u8,111#u8,110#u8,115#u8,116#u8,97#u8,110#u8,116#u8])) "constant" (by simp [Array.to_slice,core.str.lowerAscii])
  have t5 := spelled o (Array.to_slice (Array.make 8#usize [101#u8,120#u8,112#u8,111#u8,114#u8,116#u8,97#u8,115#u8])) "exportas" (by simp [Array.to_slice,core.str.lowerAscii])
  obtain ⟨kept,named,mark,own⟩ := keeps
  obtain ⟨m1,m2,m3⟩ := marked _ _ _ a mark
  unfold exportWord at lean
  split at lean
  · -- An ordinal.
    rename_i n first
    obtain ⟨x,l,ov,xv,lv⟩ : ∃ x l, o.val = x :: l ∧ x = 64#u8 ∧ String.ofList n = text l := by
      unfold text at first
      rw [String.toList_ofList] at first
      cases h : o.val with
      | nil => rw [h] at first; simp at first
      | cons x l =>
        rw [h] at first; simp only [List.map_cons,List.cons.injEq] at first
        exact ⟨x,l,rfl,UScalar.eq_of_val_eq ((ByteText.is_char x '@').mp first.1),by rw [← first.2]; rfl⟩
    subst xv
    have other : ∀ word : String, word.toList.head? ≠ some '@' → decide ((text o.val).toLower = word) = false := by
      intro word no
      rw [decide_eq_false_iff_not]
      intro e
      apply no
      rw [← e,ov,ByteText.text_lower,String.toList_ofList]
      simp only [List.map_cons,List.head?_cons]
      decide
    rw [other _ (by decide)] at t1 t2 t3 t4 t5
    have two : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 2#usize) core.cmp.PartialEqU8 o (Array.make 2#usize [61#u8,61#u8]) = ok none := by
      rw [core.slice.Slice.strip_prefix_u8 (Array.Insts.CoreSliceSlicePattern Std.U8 2#usize) o (Array.make 2#usize [61#u8,61#u8]) (Array.to_slice (Array.make 2#usize [61#u8,61#u8])) rfl]
      simp [Slice.length,ov]
    obtain ⟨n,one,nv⟩ : ∃ n, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) core.cmp.PartialEqU8 o (Array.make 1#usize [64#u8]) = ok (some n) ∧ n.val = l := by
      refine ⟨(o.cutAt 1).2,?_,by simp [Slice.cutAt,ov]⟩
      rw [core.slice.Slice.strip_prefix_u8 (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) o (Array.make 1#usize [64#u8]) (Array.to_slice (Array.make 1#usize [64#u8])) rfl]
      simp [Slice.length,ov]
    rw [lv,← nv] at lean
    obtain ⟨has,z,read,av⟩ := numbered_exact lean source
    have name_ : ExportNumbering.noname r.numbering = ok false := by
      rw [has] at named
      cases num : r.numbering <;> rw [num] at named <;> simp [nameless] at named <;> rfl
    unfold «attribute» at run
    simp only [lift,t1,t2,t3,t4,t5,two,one,read,name_,core.option.Option.filter,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    subst av
    exact ⟨rfl,⟨rfl,by show a.nameless = _; rw [has]; rfl,mark,own⟩,rfl,rfl⟩
  · -- One of the words.
    split at lean
    · rename_i w
      simp only [w,decide_true] at t1
      unfold «attribute» at run
      simp only [lift,t1,ite_true,bind_ok,bind_tc_ok] at run
      cases num : r.numbering with
      | Named n => 
        simp only [num,ExportNumbering.number,ExportNumbering.strict,ExportNumbering.gnu,ite_true,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        cases lean
        exact ⟨rfl,⟨by rw [kept,num]; rfl,rfl,mark,own⟩,rfl,rfl⟩
      | Noname n =>
        have kept : a.ordinal = some n.inner.val.val := by rw [kept,num]; rfl
        simp only [num,ExportNumbering.number,ExportNumbering.strict,ExportNumbering.gnu,ite_true,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        cases lean
        exact ⟨rfl,⟨kept,rfl,mark,own⟩,rfl,rfl⟩
      | Auto =>
        simp [num,ExportNumbering.number,ExportNumbering.strict,ExportNumbering.gnu,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        obtain ⟨_,_,run⟩ := back run
        obtain ⟨_,_,run⟩ := back run
        simp at run
      | GnuAutoNoname =>
        simp [num,ExportNumbering.number,ExportNumbering.strict,ExportNumbering.gnu,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        obtain ⟨_,_,run⟩ := back run
        obtain ⟨_,_,run⟩ := back run
        simp at run
    all_goals first
      | (rename_i w
         have e1 : ("data" = "noname") = False := by decide
         rw [w] at t1 t2 t3 t4 t5 lean
         unfold «attribute» at run
         simp [lift,t1,t2,t3,t4] at run
         obtain ⟨rfl,rfl⟩ := run
         cases lean
         exact ⟨rfl,⟨kept,named,by first | exact m1 | exact m2 | exact m3,own⟩,rfl,rfl⟩)
      | cases lean

/-- The words between commas. -/
private theorem words_last {l : List Std.U8} (no : 44#u8 ∉ l) : PeLink.Link.fields (text l) ',' = [text l] := by
  unfold PeLink.Link.fields
  have apart : ∀ x ∈ (text l).toList, (x == ',') = false := by
    intro x mem
    unfold text at mem
    rw [String.toList_ofList] at mem
    obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
    refine beq_eq_false_iff_ne.mpr fun e => no ?_
    have : b = 44#u8 := UScalar.eq_of_val_eq ((ByteText.is_char b ',').mp e)
    rwa [← this]
  rw [List.splitOn_eq_splitOnP,List.splitOnP_eq_singleton apart,List.map_cons,List.map_nil,String.ofList_toList]

private theorem words_more {a l : List Std.U8} (no : 44#u8 ∉ a) : PeLink.Link.fields (text (a ++ 44#u8 :: l)) ',' = text a :: PeLink.Link.fields (text l) ',' := by
  unfold PeLink.Link.fields text
  rw [String.toList_ofList,String.toList_ofList,List.map_append,List.map_cons]
  have apart : ∀ x ∈ a.map (fun b : Std.U8 => Char.ofNat b.val), (x == ',') = false := by
    intro x mem
    obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
    refine beq_eq_false_iff_ne.mpr fun e => no ?_
    have : b = 44#u8 := UScalar.eq_of_val_eq ((ByteText.is_char b ',').mp e)
    rwa [← this]
  have comma : Char.ofNat (44#u8 : Std.U8).val = ',' := by decide
  rw [comma,List.splitOn_eq_splitOnP,List.splitOnP_append_cons_of_forall_mem apart ',' (by simp),List.splitOn_eq_splitOnP,List.map_cons]

/-- The attributes that are left. -/
private def left (rest : Option (Slice Std.U8)) : List String :=
  match rest with
  | none => []
  | some s => PeLink.Link.fields (text s.val) ','

/-- All attributes, if both take them. -/
theorem attributes_exact {v : Slice Std.U8} {source : Str} {whole : String} : ∀ (n : Nat) (rest : Option (Slice Std.U8)) {r r' : Attributes} {a a' : Ask},
    (match rest with | none => 0 | some s => s.val.length+1) = n → attributes_loop rest v source r = ok (.Ok r') → (left rest).foldlM (exportWord whole) a = .ok a' → Keeps r a →
    Keeps r' a' ∧ a'.name = a.name ∧ a'.target = a.target := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro rest r r' a a' size run lean keeps
  unfold attributes_loop at run
  rw [loop.eq_1] at run
  cases rest with
  | none =>
    simp only [attributes_loop.body,bind_ok,bind_tc_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at run
    subst run
    cases lean
    exact ⟨keeps,rfl,rfl⟩
  | some s =>
    have top := s.property
    obtain ⟨o,search,found⟩ := find_byte 44#u8 s
    -- What a round does with a word and the words after it.
    have round : ∀ (w : Slice Std.U8) (after : Option (Slice Std.U8)) (ws : List String), left (some s) = text w.val :: ws → left after = ws →
        (match after with | none => 0 | some s => s.val.length+1) < n →
        (do
          let (x,y) ← «attribute» r w after v source
          let cf ← core.result.Result.Insts.CoreOpsTry.branch x
          match cf with
          | .Continue val => if val then ok (ControlFlow.cont (after,y)) else ok (ControlFlow.cont (none,y))
          | .Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Attributes (core.convert.FromSame anyhow.Error) residual
            ok (ControlFlow.done r1)) = attributes_loop.body v source (some s) r →
        Keeps r' a' ∧ a'.name = a.name ∧ a'.target = a.target := by
      intro w after ws cut rest_ less same
      dsimp only at run
      rw [← same] at run
      rw [cut,List.foldlM_cons] at lean
      cases word : exportWord whole a (text w.val) with
      | error e => rw [word] at lean; cases lean
      | ok b =>
        rw [word] at lean
        have lean : ws.foldlM (exportWord whole) b = .ok a' := lean
        obtain ⟨flow,first,run⟩ := back run
        obtain ⟨⟨x,y⟩,step,first⟩ := back first
        cases x with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at first
          rw [← first] at run; simp at run
        | Ok go =>
          obtain ⟨rfl,kept,n1,t1⟩ := attribute_exact step word keeps
          simp only [core.result.Result.Insts.CoreOpsTry.branch,ite_true,bind_ok,bind_tc_ok,uncurry_apply_pair,Result.ok.injEq] at first
          subst first
          obtain ⟨k,n2,t2⟩ := ih _ less after rfl run (by rw [rest_]; exact lean) kept
          exact ⟨k,n2.trans n1,t2.trans t1⟩
    rcases found with ⟨k,rfl,lt,no,cut⟩ | ⟨rfl,no⟩
    · obtain ⟨w,c1,wv⟩ := Stub.head s k (by omega)
      obtain ⟨z,p1,p2,zv⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at zv
      obtain ⟨u,c2,uv⟩ := Stub.tail s z (by omega)
      refine round w (some u) (left (some u)) (by show PeLink.Link.fields _ _ = _; rw [cut,words_more no,← wv,← zv,← uv]; rfl) rfl ?_ ?_
      · subst size; show u.val.length+1 < s.val.length+1; rw [uv,List.length_drop]; omega
      · simp only [attributes_loop.body,search,core.slice.index.Slice.index,c1,c2,p1,p2,lift,bind_ok,bind_tc_ok,uncurry_apply_pair]; rfl
    · refine round s none [] (by show PeLink.Link.fields _ _ = _; rw [words_last no]) rfl ?_ ?_
      · subst size; show 0 < s.val.length+1; omega
      · simp only [attributes_loop.body,search,bind_ok,bind_tc_ok,uncurry_apply_pair]; rfl

/-- One request, as Bald and the Lean linker keep it. -/
structure Means (r : ExportRequest) (a : Ask) : Prop where
  «name» : a.name = text r.«name».val
  target : a.target = match r.destination with | .Local => .inr (text r.target.val) | .Forwarder => .inl (.forward (text r.target.val))
  ordinal : a.ordinal = numbered r.numbering
  nameless : a.nameless = ExportWords.nameless r.numbering
  marks : a.marks = ExportWords.marks r.data r.constant r.«private»
  renames : r.renames = none

private theorem empty_text (l : List Std.U8) : text l = "" ↔ l = [] := by
  constructor
  · intro h; exact ByteText.text_inj (h.trans rfl)
  · rintro rfl; rfl

private theorem first_at {c : Std.U8} : ∀ {l : List Std.U8}, c ∈ l → ∃ p t, l = p ++ c :: t ∧ c ∉ p
  | d :: l, m => by
    by_cases e : c = d
    · subst e; exact ⟨[],l,rfl,by simp⟩
    · obtain ⟨p,t,rfl,no⟩ := first_at ((List.mem_cons.mp m).resolve_left e)
      exact ⟨d :: p,t,rfl,by simp [e,no]⟩

/-- A request needs both names. -/
private def checked (x : Ask) : CoreLink.Result Ask := do
  CoreLink.require (!x.name.isEmpty && x.target != .inr "") "an export without a name"
  return x

private theorem settle {x a : Ask} (h : checked x = .ok a) : a = x ∧ x.name ≠ "" ∧ x.target ≠ .inr "" := by
  unfold checked at h
  cases c : (!x.name.isEmpty && x.target != .inr "") with
  | false => simp [c,CoreLink.require,Bind.bind,Except.bind] at h
  | true =>
    simp [c,CoreLink.require,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at c
    exact ⟨h.symm,by simpa using c.1,c.2⟩

private theorem ordinary {l : List Std.U8} (no : 61#u8 ∉ l) : ∀ x ∈ l.map (fun b : Std.U8 => Char.ofNat b.val), (x != '=') = true := by
  intro x mem
  obtain ⟨b,inside,rfl⟩ := List.mem_map.mp mem
  refine bne_iff_ne.mpr fun e => no ?_
  have : b = 61#u8 := UScalar.eq_of_val_eq ((ByteText.is_char b '=').mp e)
  rwa [← this]

private theorem all_of {α : Type} {p : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  conv => lhs; rw [← List.append_nil l]
  rw [List.takeWhile_append_of_pos h]; simp

private theorem none_of {α : Type} {p : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = true) : l.dropWhile p = [] := by
  conv => lhs; rw [← List.append_nil l]
  rw [List.dropWhile_append_of_pos h]; simp

/-- The Lean linker on names without an equals sign, and with one. -/
private theorem lean_plain {l : List Std.U8} (no : 61#u8 ∉ l) : readTarget (text l) = checked ⟨text l,.inr (text l),none,false,false,[],false⟩ := by
  have chars : (text l).toList = l.map fun b : Std.U8 => Char.ofNat b.val := by unfold text; rw [String.toList_ofList]
  unfold readTarget
  rw [chars,List.span_eq_takeWhile_dropWhile,all_of (ordinary no),none_of (ordinary no)]
  rfl

private theorem lean_named {p t : List Std.U8} (no : 61#u8 ∉ p) : readTarget (text (p ++ 61#u8 :: t)) = checked (
    if p = [] ∧ 46#u8 ∉ t then ⟨text t,.inr (text t),none,false,false,[],false⟩
    else ⟨text p,if 46#u8 ∈ t then .inl (.forward (text t)) else .inr (text t),none,false,false,[],false⟩) := by
  have mark : Char.ofNat (61#u8 : Std.U8).val = '=' := by decide
  have chars : (text (p ++ 61#u8 :: t)).toList = p.map (fun b : Std.U8 => Char.ofNat b.val) ++ '=' :: t.map fun b : Std.U8 => Char.ofNat b.val := by
    unfold text; rw [String.toList_ofList,List.map_append,List.map_cons,mark]
  have dots : (t.map fun b : Std.U8 => Char.ofNat b.val).contains '.' = decide (46#u8 ∈ t) := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem,decide_eq_true_eq]
    constructor
    · intro m
      obtain ⟨b,inside,e⟩ := List.mem_map.mp m
      have : b = 46#u8 := UScalar.eq_of_val_eq ((ByteText.is_char b '.').mp e)
      rwa [← this]
    · intro m; exact List.mem_map.mpr ⟨_,m,by decide⟩
  have none_ : (p.map fun b : Std.U8 => Char.ofNat b.val).isEmpty = decide (p = []) := by cases p <;> simp
  unfold readTarget
  rw [chars,List.span_eq_takeWhile_dropWhile,List.takeWhile_append_of_pos (ordinary no),List.dropWhile_append_of_pos (ordinary no)]
  simp only [List.takeWhile_cons,List.dropWhile_cons,bne_self_eq_false,Bool.false_eq_true,ite_false,List.append_nil]
  rw [dots,none_]
  by_cases e : p = [] <;> by_cases d : 46#u8 ∈ t <;> simp only [e,d,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,Bool.false_and,
    ite_true,ite_false,Bool.false_eq_true,not_true,not_false,and_true,and_false,false_and,and_self] <;> rfl

/-- What the Lean linker makes of the names, and Bald. -/
private theorem target_exact {first : List Std.U8} {n : Names} {a : Ask} (cut : Cut first n) (lean : readTarget (text first) = .ok a) :
    a.name = text n.«name».val ∧ n.«name».val ≠ [] ∧ n.target.val ≠ [] ∧
      a.target = (if n.dot.isSome then .inl (.forward (text n.target.val)) else .inr (text n.target.val)) ∧ (n.aliased = false → n.target.val = n.«name».val) ∧
      a.ordinal = none ∧ a.nameless = false ∧ a.marks = [] := by
  have full : ∀ {l : List Std.U8}, text l ≠ "" → l ≠ [] := fun h e => h ((empty_text _).mpr e)
  by_cases eq : 61#u8 ∈ first
  · obtain ⟨p,t,split,no⟩ := first_at eq
    rw [split,lean_named no] at lean
    by_cases plain : p = [] ∧ 46#u8 ∉ t
    · obtain ⟨n1,n2,n3,n4⟩ := cut.bare t (by rw [split,plain.1]; rfl) plain.2
      rw [ite_eq_left plain] at lean
      obtain ⟨is,name_,_⟩ := settle lean
      rw [is,n1,n2,n4]
      exact ⟨rfl,full name_,full name_,rfl,fun _ => rfl,rfl,rfl,rfl⟩
    · obtain ⟨n1,n2,n3,n4⟩ := cut.other p t split no (fun e => by by_contra h; exact plain ⟨e,h⟩)
      rw [ite_eq_right plain] at lean
      obtain ⟨is,name_,aim⟩ := settle lean
      rw [is,n1,n2,n3]
      by_cases dotted : 46#u8 ∈ t
      · rw [n4.mpr dotted]
        refine ⟨rfl,full name_,by rintro rfl; simp at dotted,?_,(fun h => by cases h),rfl,rfl,rfl⟩
        rw [ite_eq_left dotted]; rfl
      · have none' : n.dot.isSome = false := by rw [Bool.eq_false_iff]; exact fun h => dotted (n4.mp h)
        rw [none']
        rw [ite_eq_right dotted] at aim
        refine ⟨rfl,full name_,fun e => aim (by rw [e]; rfl),?_,(fun h => by cases h),rfl,rfl,rfl⟩
        rw [ite_eq_right dotted]; rfl
  · obtain ⟨n1,n2,n3,n4⟩ := cut.plain eq
    rw [lean_plain eq] at lean
    obtain ⟨is,name_,_⟩ := settle lean
    rw [is,n1,n2,n4]
    exact ⟨rfl,full name_,full name_,rfl,fun _ => rfl,rfl,rfl,rfl⟩

/-- **A request that both take asks for the same export**: name, target, number, and what importers have to know. A target with a dot is in another DLL. -/
theorem request_exact {v : Slice Std.U8} {source : Str} {r : ExportRequest} {a : Ask} (room : v.val.length < Std.Usize.max)
    (run : parse_export v source = ok (.Ok r)) (lean : readExport (text v.val) = .ok (some a)) : Means r a := by
  obtain ⟨n,first,named,cut,no,rest⟩ := names_exact v room
  have words : PeLink.Link.fields (text v.val) ',' = text first :: left n.rest := by
    rcases rest with ⟨h,e⟩ | ⟨u,h,e⟩
    · rw [h,words_last no,e]; rfl
    · rw [h,words_more no,e]; rfl
  unfold readExport at lean
  rw [words] at lean
  dsimp only at lean
  cases t : readTarget (text first) with
  | error e => simp [t,Bind.bind,Except.bind] at lean
  | ok b =>
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := target_exact cut t
    cases f : (left n.rest).foldlM (exportWord (text v.val)) {b with decorated := true} with
    | error e => simp [t,f,Bind.bind,Except.bind] at lean
    | ok a' =>
      have same : a' = a := by simpa [t,f,Bind.bind,Except.bind,Pure.pure,Except.pure] using lean
      subst same
      have start : Keeps ⟨.Auto,false,false,false,none⟩ {b with decorated := true} := ⟨b6,b7,b8,rfl⟩
      have e1 : core.slice.Slice.is_empty n.«name» = ok false := by simp [core.slice.Slice.is_empty,b2]
      have e2 : core.slice.Slice.is_empty n.target = ok false := by simp [core.slice.Slice.is_empty,b3]
      have copy : ∀ s : Slice Std.U8, ∃ w, alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok w ∧ w.val = s.val := fun s => by
        obtain ⟨w,run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
        exact ⟨w,run,by rw [is]; rfl⟩
      obtain ⟨nv,nr,nw⟩ := copy n.«name»
      obtain ⟨tv,tr,tw⟩ := copy n.target
      have build : ∀ (forward : Bool), n.dot.isSome = forward → (do
          let x ← attributes n.rest v source
          let cf ← core.result.Result.Insts.CoreOpsTry.branch x
          match cf with
          | .Continue y => do
            let nm ← bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from n.«name»
            let tg ← if n.aliased then bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from n.target else bstr.bstring.BString.Insts.CoreCloneClone.clone nm
            let aim ← if forward then ok (bald_pe_write_types.ExportTarget.Forwarder tg) else ok (bald_pe_write_types.ExportTarget.Local tg)
            let request ← ExportRequest.new nm aim y.numbering
            match y.export_as with
            | none => ok (core.result.Result.Ok {request with data := y.data, «private» := y.«private», constant := y.constant})
            | some other => do
              let b3 ← bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from other
              let er ← bald_pe_write_types.ExportRenames.Insts.CoreDefaultDefault.default
              ok (core.result.Result.Ok {request with data := y.data, «private» := y.«private», constant := y.constant, renames := some {er with export_as := some b3}})
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ExportRequest (core.convert.FromSame anyhow.Error) residual) = ok (.Ok r) → Means r a' := by
        intro forward is run
        obtain ⟨x,took,run⟩ := back run
        cases x with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok y =>
          obtain ⟨kept,n1,t1⟩ := attributes_exact _ n.rest rfl took f start
          have n1 : a'.name = b.name := n1
          have t1 : a'.target = b.target := t1
          have own := kept.own
          have tg : (if n.aliased then ok tv else ok nv) = ok (if n.aliased then tv else nv) := by cases n.aliased <;> rfl
          have tgv : (if n.aliased then tv else nv).val = n.target.val := by
            cases al : n.aliased with
            | true => exact tw
            | false => exact nw.trans (b5 al).symm
          cases forward with
          | false =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from,bstr.bstring.BString.Insts.CoreCloneClone.clone,nr,tr,tg,
              Bool.false_eq_true,ite_false,ExportRequest.new,own,bind_ok,bind_tc_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at run
            subst run
            exact ⟨by rw [n1,b1]; exact congrArg text nw.symm,by rw [t1,b4,is]; exact congrArg (fun l => Sum.inr (text l)) tgv.symm,kept.ordinal,kept.nameless,kept.marks,rfl⟩
          | true =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from,bstr.bstring.BString.Insts.CoreCloneClone.clone,nr,tr,tg,
              ite_true,ExportRequest.new,own,bind_ok,bind_tc_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at run
            subst run
            exact ⟨by rw [n1,b1]; exact congrArg text nw.symm,by rw [t1,b4,is]; exact congrArg (fun l => Sum.inl (PeLink.ExportTarget.forward (text l))) tgv.symm,kept.ordinal,kept.nameless,kept.marks,rfl⟩
      unfold parse_export at run
      simp only [named,e1,e2,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
      cases d : n.dot with
      | none =>
        rw [d] at run
        exact build false (by rw [d]; rfl) run
      | some at_ =>
        rw [d] at run
        dsimp only at run
        by_cases start_ : at_ = 0#usize
        · rw [ite_eq_left start_] at run
          repeat (obtain ⟨_,_,run⟩ := back run)
          simp at run
        · rw [ite_eq_right start_] at run
          obtain ⟨i,_,run⟩ := back run
          by_cases end_ : i = n.target.len
          · rw [ite_eq_left end_] at run
            repeat (obtain ⟨_,_,run⟩ := back run)
            simp at run
          · rw [ite_eq_right end_] at run
            exact build true (by rw [d]; rfl) run

#print axioms names_exact
#print axioms attribute_exact
#print axioms attributes_exact
#print axioms request_exact

end ExportWords
