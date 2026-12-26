import NativeReads

/-! Positions select words in the original snapshot, including their literal escapes.
The addresses passed to option registration may all be the same. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativePositions
open NativeWords NativeMarks NativeHex
set_option linter.unusedSimpArgs false

structure Position where
  raw : Str
  address : Std.Usize
  read : Bool
  path : List Std.U8
  native : Bool

/-- Unquoted ordinary words, escaped text (of any spelling), or a native word
with its printable prefix and its encoded suffix. -/
def Valid (x : Position) : Prop :=
  if x.native then ∃ pre suf m, Cut x.path pre suf m ∧ Slice.val x.raw = pre ++ m ++ digits suf ∧ 0#u8 ∉ suf
  else Slice.val x.raw = quote ++ x.path ∨
    (Slice.val x.raw = x.path ∧ ¬ quote <+: x.path ∧ ¬ mark <+: x.path ∧ ¬ whole <+: x.path ∧ joined_token x.raw = ok none)

def shown (x : Position) := if x.native then Slice.val x.raw else x.path

private theorem text (x : Position) (valid : Valid x) (h : x.native = false) :
    ∃ s, register x.raw = ok (s,none) ∧ Slice.val s = x.path := by
  simp only [Valid,h,Bool.false_eq_true,ite_false] at valid
  rcases valid with escaped | ⟨same,a,b,c,d⟩
  · have here : Slice.val LITERAL <+: Slice.val x.raw := by rw [escaped]; exact List.prefix_append ..
    refine ⟨Str.dropBytes x.raw quote.length,?_,by simp [Str.dropBytes,escaped]⟩
    unfold register
    rw [strip_str,ite_eq_left here,bind_ok]
    rfl
  · refine ⟨x.raw,?_,same⟩
    have away : ¬ Slice.val LITERAL <+: Slice.val x.raw := by rw [same]; exact a
    unfold register
    rw [strip_str,ite_eq_right away]
    simp [token_exact,d,same,b,c]

theorem prepare_exact (x : Position) (valid : Valid x) (p : Parse) (room : p.tokens.val.length < Std.Usize.max) :
    ∃ s q, Parse.prepare_word p x.raw x.address = ok (s,q) ∧ Slice.val s = shown x ∧
      q.tokens.val.length = p.tokens.val.length + x.native.toNat ∧ q.consumed = p.consumed ∧ q.active = p.active := by
  cases h : x.native with
  | false =>
    obtain ⟨s,run,sv⟩ := text x valid h
    exact ⟨s,p,by simp [Parse.prepare_word,run],by simp [shown,h,sv],by simp [h],rfl,rfl⟩
  | true =>
    simp only [Valid,h,ite_true] at valid
    obtain ⟨pre,suf,m,cut,is,-⟩ := valid
    obtain ⟨t,run,-⟩ := token_found _ _ _ _ cut x.raw is
    obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec p.tokens (x.address,Slice.len t) room)
    refine ⟨x.raw,{p with tokens := v},?_,by simp [shown,h],by simp [vv,h],rfl,rfl⟩
    simp [Parse.prepare_word,run,core.str.Str.len,push]

theorem read_exact (x : Position) (valid : Valid x) (p : Parse) (room : p.consumed.val < Std.Usize.max) :
    ∃ w c, Parse.positional_bytes p x.raw = ok (.Ok w,{p with consumed := c}) ∧
      w.val = x.path ∧ c.val = p.consumed.val + x.native.toNat := by
  cases h : x.native with
  | false =>
    obtain ⟨s,run,sv⟩ := text x valid h
    obtain ⟨v,copy,vv⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (s : Slice Std.U8) (fun _ _ => rfl))
    refine ⟨v,p.consumed,?_,(congrArg Slice.val vv).symm.trans sv,by simp [h]⟩
    simp only [Parse.positional_bytes,run,bind_ok,uncurry]
    refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
    exact (Straight.pass copy _).trans rfl
  | true =>
    simp only [Valid,h,ite_true] at valid
    obtain ⟨pre,suf,m,cut,is,clean⟩ := valid
    obtain ⟨t,run,tv⟩ := token_found _ _ _ _ cut x.raw is
    have dec := NativeReads.decode_exact p t m suf (cut.marker.imp id (·.1)) tv room
    rw [ite_eq_right clean] at dec
    obtain ⟨w,c,read,wv,cv⟩ := dec
    have len : (Slice.len x.raw).val = pre.length + (Slice.len t).val := by simp [is,tv,Nat.add_assoc]
    unfold Parse.positional_bytes
    simp only [run,bind_ok,uncurry,core.str.Str.len]
    by_cases empty : pre = []
    · have eq : Slice.len t = Slice.len x.raw := UScalar.eq_of_val_eq (by simp [len,empty])
      exact ⟨w,c,by simp [eq,read],by rw [cut.split,empty,List.nil_append,wv],by simp [h,cv]⟩
    have ne : Slice.len t ≠ Slice.len x.raw := by
      intro eq
      rw [eq] at len
      exact empty (List.length_eq_zero_iff.mp (by omega))
    obtain ⟨i,sub,subw,iv⟩ := Straight.minusSize (Slice.len x.raw) (Slice.len t) (by omega)
    have atPre : i.val = pre.length := by omega
    have marker : m = mark := cut.marker.resolve_right (fun k => empty k.2)
    obtain ⟨q,r,split,qv,-⟩ := cut_at x.raw i (by
      rw [is,marker,atPre,List.append_assoc,List.drop_left]
      exact List.prefix_append ..)
    have qv : Slice.val q = pre := by simpa [atPre,is,List.append_assoc] using qv
    obtain ⟨v,copy,vv⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (q : Slice Std.U8) (fun _ _ => rfl))
    have vv : v.val = pre := (congrArg Slice.val vv).symm.trans qv
    have dv : (alloc.vec.Vec.deref w).val = suf := (Slice.from_val ..).trans wv
    have size : pre.length + suf.length ≤ Std.Usize.max := by
      have bound := Slice.length_ineq x.raw
      rw [is,List.length_append,List.length_append,count] at bound
      omega
    obtain ⟨u,more,uv⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v (alloc.vec.Vec.deref w)
      (fun _ _ => rfl) (by rw [vv,dv]; exact size))
    refine ⟨u,c,?_,by rw [uv,vv,dv,cut.split],by simp [h,cv]⟩
    simp only [ne,ite_false,read,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,sub,subw,lift,split]
    refine (Straight.pass (x := (q : Slice Std.U8)) rfl _).trans ?_
    refine (Straight.pass copy _).trans ?_
    exact (Straight.pass more _).trans rfl

/-- Run the two parser passes in order. The second pass can skip any positions. -/
def prepare (p : Parse) : List Position → Result (List (List Std.U8) × Parse)
  | [] => ok ([],p)
  | x :: xs => do
    let (s,q) ← Parse.prepare_word p x.raw x.address
    let (ss,r) ← prepare q xs
    ok (Slice.val s :: ss,r)

def paths (p : Parse) : List Position → Result (List (List Std.U8) × Parse)
  | [] => ok ([],p)
  | x :: xs => do
    let (result,q) ← Parse.positional_bytes p x.raw
    match result with
    | .Err _ => fail .panic
    | .Ok w =>
      let (ws,r) ← paths q xs
      ok (w.val :: ws,r)

private theorem prepared (xs : List Position) (valid : ∀ x ∈ xs, Valid x) (p : Parse)
    (room : p.tokens.val.length + xs.length ≤ Std.Usize.max) :
    ∃ q, prepare p xs = ok (xs.map shown,q) ∧ q.tokens.val.length = p.tokens.val.length + (xs.filter Position.native).length ∧
      q.consumed = p.consumed ∧ q.active = p.active := by
  induction xs generalizing p with
  | nil => exact ⟨p,by simp [prepare]⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room
    obtain ⟨s,q,run,sv,qv,qc,qa⟩ := prepare_exact x (valid _ (by simp)) p (by omega)
    have small : x.native.toNat ≤ 1 := by cases x.native <;> decide
    obtain ⟨r,rest,rv,rc,ra⟩ := ih (fun y hy => valid _ (List.mem_cons_of_mem _ hy)) q (by omega)
    refine ⟨r,by simp [prepare,run,sv,rest],?_,rc.trans qc,ra.trans qa⟩
    cases h : x.native <;> simp [List.filter_cons,h] at qv ⊢ <;> omega

private theorem decoded (xs : List Position) (valid : ∀ x ∈ xs, Valid x) (p : Parse)
    (room : p.consumed.val + xs.length ≤ Std.Usize.max) :
    ∃ q, paths p xs = ok (xs.map Position.path,q) ∧ q.tokens = p.tokens ∧
      q.consumed.val = p.consumed.val + (xs.filter Position.native).length := by
  induction xs generalizing p with
  | nil => exact ⟨p,by simp [paths]⟩
  | cons x xs ih =>
    simp only [List.length_cons] at room
    obtain ⟨w,c,run,wv,cv⟩ := read_exact x (valid _ (by simp)) p (by omega)
    have small : x.native.toNat ≤ 1 := by cases x.native <;> decide
    obtain ⟨r,rest,rt,rv⟩ := ih (fun y hy => valid _ (List.mem_cons_of_mem _ hy)) {p with consumed := c} (by dsimp; omega)
    refine ⟨r,by simp [paths,run,wv,rest],rt,?_⟩
    dsimp at rv
    cases h : x.native <;> simp [List.filter_cons,h] at cv ⊢ <;> omega

def initial : Parse := { active := true, tokens := alloc.vec.Vec.new _, consumed := 0#usize }

def Correct (xs : List Position) : Prop :=
  ∃ p q result, prepare initial xs = ok (xs.map shown,p) ∧
    paths p (xs.filter Position.read) = ok ((xs.filter Position.read).map Position.path,q) ∧
    Parse.finish q = ok result ∧ (result = .Ok () ↔ ∀ x ∈ xs, x.native = true → x.read = true)

/-- Each selected word gives its original bytes, in order. Finish succeeds iff every
native position was selected. No condition relates addresses, even for equal words. -/
theorem account (xs : List Position) (valid : ∀ x ∈ xs, Valid x) (room : xs.length ≤ Std.Usize.max) : Correct xs := by
  obtain ⟨p,run,pv,pc,-⟩ := prepared xs valid initial (by simpa [initial] using room)
  simp [initial] at pv pc
  obtain ⟨q,read,qt,qc⟩ := decoded (xs.filter Position.read)
    (fun x h => valid x (List.mem_filter.mp h).1) p (by simpa [pc] using (List.length_filter_le Position.read xs).trans room)
  obtain ⟨r,finish,iff⟩ := NativeReads.finish_exact q
  refine ⟨p,q,r,run,read,finish,?_⟩
  rw [iff,qt,pv,qc,pc]
  rw [show (0#usize).val = 0 from rfl,Nat.zero_add]
  have same : (xs.filter Position.read).filter Position.native = (xs.filter Position.native).filter Position.read := by
    simp [List.filter_filter,Bool.and_comm]
  rw [same,eq_comm,List.length_filter_eq_length_iff]
  simp [List.mem_filter]

private def twin (read : Bool) : Position :=
  ⟨toStr "--bald-internal-native-file=2dff",0#usize,read,[45#u8,255#u8],true⟩

private def decoy : Position :=
  ⟨toStr "--bald-internal-literal-file=--bald-internal-native-file=2dff",0#usize,true,
    Slice.val (twin true).raw,false⟩

private theorem literal (rd : Bool) : Valid {decoy with read := rd} := by
  simp only [Valid,decoy,Bool.false_eq_true,ite_false]
  exact Or.inl (by decide +kernel)

private theorem encoded (read : Bool) : Valid (twin read) := by
  simp only [Valid,twin,ite_true]
  refine ⟨[],[45#u8,255#u8],mark,⟨rfl,.inl rfl,?_⟩,by decide +kernel,by decide +kernel⟩
  rw [show NativePrefix.joined [45#u8,255#u8] = none by decide +kernel]
  simp

/-- Both positions display the same word. Reading just the decoy leaves the
token outstanding. Reading both gives text followed by the two decoded bytes. -/
theorem twins (read : Bool) :
    ∃ p q r, prepare initial [decoy,twin read] = ok ([decoy.path,decoy.path],p) ∧
      paths p ([decoy,twin read].filter Position.read) =
        ok (if read then [decoy.path,[45#u8,255#u8]] else [decoy.path],q) ∧
      Parse.finish q = ok r ∧ (r = .Ok () ↔ read = true) := by
  obtain ⟨p,q,r,prep,run,done,iff⟩ := account [decoy,twin read] (by simp [show Valid decoy from literal true,encoded]) (by simp; scalar_tac)
  refine ⟨p,q,r,prep,?_,done,?_⟩
  · cases read <;> exact run
  · simpa [decoy,twin] using iff

private def plainWord (rd : Bool) : Position :=
  let s := toStr "--no-whole-archive"
  ⟨s,0#usize,rd,Slice.val s,false⟩

private def lastWord (rd : Bool) : Position :=
  ⟨toStr "--bald-internal-native-file=2d80",0#usize,rd,[45#u8,128#u8],true⟩

/-- The former Kani input, with the two independent native obligations. -/
theorem original (a b c d : Bool) :
    let xs := [{decoy with read := a},twin b,plainWord c,lastWord d]
    ∃ p q r, prepare initial xs = ok (xs.map shown,p) ∧
      paths p (xs.filter Position.read) = ok ((xs.filter Position.read).map Position.path,q) ∧
      Parse.finish q = ok r ∧ (r = .Ok () ↔ b = true ∧ d = true) := by
  have plain : Valid (plainWord c) := by
    simp only [Valid,plainWord,Bool.false_eq_true,ite_false]
    refine .inr ⟨trivial,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
    rw [joined_none _ (by decide +kernel),ite_eq_right (by decide +kernel)]
  have last : Valid (lastWord d) := by
    simp only [Valid,lastWord,ite_true]
    refine ⟨[],[45#u8,128#u8],mark,⟨rfl,.inl rfl,?_⟩,by decide +kernel,by decide +kernel⟩
    rw [show NativePrefix.joined [45#u8,128#u8] = none by decide +kernel]
    simp
  obtain ⟨p,q,r,prep,run,done,iff⟩ := account [{decoy with read := a},twin b,plainWord c,lastWord d]
    (by simp [literal,encoded,plain,last]) (by simp; scalar_tac)
  exact ⟨p,q,r,prep,run,done,by simpa [decoy,twin,plainWord,lastWord] using iff⟩

end NativePositions

open NativePositions
#print axioms prepare_exact
#print axioms read_exact
#print axioms account
#print axioms twins
#print axioms original
