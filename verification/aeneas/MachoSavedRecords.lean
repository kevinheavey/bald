import Straight
import MachoPatchSaved

/-! What a refused patch puts back: every record as it was before the first edit. -/
open Aeneas Aeneas.Std Result
open bald_macho_patch_saved bald_macho_patch_snapshot
namespace MachoSavedRecords
set_option linter.unusedSimpArgs false

/-- The part of a section that an edit may change. -/
def hashed (s : SectionRecord) : Std.U64 × Std.U64 := (s.content,s.windows)

/-- What an edit may change of a member: its name, its content, and its sections' hashes. -/
def row (m : MemberRecord) : String × Std.U64 × List (Std.U64 × Std.U64) :=
  (m.name,m.content,match m.kind with | .Linked o => o.sections.val.map hashed | .Unlinked _ => [])

abbrev Saved := String × Std.U64 × alloc.vec.Vec (Std.U64 × Std.U64)

def shown (r : Saved) : String × Std.U64 × List (Std.U64 × Std.U64) := (r.1,r.2.1,r.2.2.val)

/-- Two versions of a section, where an edit changed one into the other. -/
def SameSection (a b : SectionRecord) : Prop := a.patchable = b.patchable ∧ a.atoms = b.atoms

inductive SameKind : MemberKind → MemberKind → Prop
  | linked {a b : ObjectRecord} : a.structure = b.structure → List.Forall₂ SameSection a.sections.val b.sections.val → SameKind (.Linked a) (.Linked b)
  | unlinked (n) : SameKind (.Unlinked n) (.Unlinked n)

def SameMember (a b : MemberRecord) : Prop := a.loading = b.loading ∧ a.providers = b.providers ∧ SameKind a.kind b.kind

def SameFile (a b : FileRecord) : Prop := a.path = b.path ∧ a.archive = b.archive ∧ List.Forall₂ SameMember a.members.val b.members.val

theorem step {α β} {x : Result α} {f : α → Result β} {v : β} (run : (x >>= f) = ok v) : ∃ y, x = ok y ∧ f y = ok v := by
  cases x with
  | ret y => exact ⟨y,rfl,by simpa using run⟩
  | vis e k => simp at run
  | div => simp at run

private theorem vec_same {α} {a b : alloc.vec.Vec α} (h : a.val = b.val) : a = b := (alloc.vec.Vec.eq_iff ..).mpr h

/-- Entries before `k` come from `a`, the others from `b`. -/
private theorem set_next {α} {a b : List α} {k : Nat} (h : k < a.length) (len : a.length = b.length) :
    (a.take k ++ b.drop k).set k a[k] = a.take (k+1) ++ b.drop (k+1) := by
  have l : (a.take k).length = k := by rw [List.length_take]; omega
  rw [List.set_append_right _ _ (by omega),l,Nat.sub_self,List.drop_eq_getElem_cons (by omega),List.set_cons_zero,
    List.take_succ_eq_append_getElem h,List.append_assoc]; rfl

private theorem put_hashes_run {a b : List SectionRecord} (same : List.Forall₂ SameSection a b) (rows : Slice (Std.U64 × Std.U64))
    (are : rows.val = a.map hashed) : ∀ (left : Nat) (k : Std.Usize) (s : Slice SectionRecord), left = a.length - k.val → k.val ≤ a.length →
    s.val = a.take k.val ++ b.drop k.val → ∃ r, put_hashes_loop s rows k = ok r ∧ r.val = a := by
  have size := same.length_eq
  have count : rows.val.length = a.length := by rw [are,List.length_map]
  have len : (Slice.len rows).val = a.length := by simp [← count]
  intro left
  induction left with
  | zero =>
    intro k s all le is
    refine ⟨s,?_,by rw [is,List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega),List.append_nil]⟩
    unfold put_hashes_loop
    rw [loop.eq_def]
    simp only [put_hashes_loop.body,show ¬ k < Slice.len rows from by change ¬ k.val < (Slice.len rows).val; omega,ite_false,bind_ok]
  | succ left ih =>
    intro k s all le is
    have h : k.val < a.length := by omega
    have long : s.val.length = a.length := by rw [is,List.length_append,List.length_take,List.length_drop]; omega
    have top := rows.property
    obtain ⟨j,add,wadd,j_⟩ := Straight.plusSize k 1#usize (by change _ + 1 ≤ _; omega)
    have j_ : j.val = k.val + 1 := j_
    obtain ⟨x,get,x_⟩ := Straight.result (Slice.index_usize_spec rows k (by change k.val < rows.val.length; omega))
    have x_ : x = hashed a[k.val] := by rw [x_]; simp [are]
    obtain ⟨⟨y,back⟩,get1,y_,back_⟩ := Straight.result (Slice.index_mut_usize_spec s k (by change k.val < s.val.length; omega))
    subst back_
    let s1 := s.set k { y with content := x.1 }
    have s1_ : s1.val = s.val.set k.val { y with content := x.1 } := by simp [s1]
    obtain ⟨⟨z,back⟩,get2,z_,back_⟩ := Straight.result (Slice.index_mut_usize_spec s1 k (by change k.val < s1.val.length; rw [s1_,List.length_set]; omega))
    subst back_
    have old : y = b[k.val]'(by omega) := by
      rw [y_]; simp only [is]
      rw [List.getElem_append_right (by rw [List.length_take]; omega)]; simp [List.length_take,Nat.min_eq_left le]
    have z_ : z = { y with content := x.1 } := by rw [z_]; simp [s1_]
    obtain ⟨p1,p2⟩ := (List.forall₂_iff_get.mp same).2 k.val h (by omega)
    have new : { z with windows := x.2 } = a[k.val] := by
      rw [z_,x_,old]
      change (⟨_,_,(b[k.val]'(by omega)).patchable,(b[k.val]'(by omega)).atoms⟩ : SectionRecord) = _
      have p1 : a[k.val].patchable = (b[k.val]'(by omega)).patchable := p1
      have p2 : a[k.val].atoms = (b[k.val]'(by omega)).atoms := p2
      rw [← p1,← p2]; rfl
    obtain ⟨r,run,r_⟩ := ih j (s1.set k a[k.val]) (by omega) (by omega) (by
      rw [show (s1.set k a[k.val]).val = s1.val.set k.val a[k.val] by simp,s1_,List.set_set,is,set_next h size,j_])
    refine ⟨r,?_,r_⟩
    unfold put_hashes_loop at run ⊢
    rw [loop.eq_def]
    have body : put_hashes_loop.body rows s k = ok (.cont (s1.set k a[k.val],j)) := by
      simp only [put_hashes_loop.body,show k < Slice.len rows from by change k.val < (Slice.len rows).val; omega,ite_true,get,bind_ok,get1,get2,
        add,wadd,lift,uncurry,s1] at get2 ⊢
      simp only [get2,bind_ok,uncurry,new]
    simp only [body,bind_ok]
    exact run

/-- The hashes of a section list go back into any edited version of it. -/
theorem put_hashes_exact {a : List SectionRecord} {b : Slice SectionRecord} (same : List.Forall₂ SameSection a b.val) {rows : Slice (Std.U64 × Std.U64)}
    (are : rows.val = a.map hashed) : ∃ r, put_hashes b rows = ok r ∧ r.val = a :=
  put_hashes_run same rows are _ 0#usize b rfl (by simp) (by simp)

/-- Entries from `n` on come from `a`, the others from `b`. -/
private theorem set_last {α} {a b : List α} {n : Nat} (h : n < a.length) (len : a.length = b.length) :
    (b.take (n+1) ++ a.drop (n+1)).set n a[n] = b.take n ++ a.drop n := by
  rw [List.take_succ_eq_append_getElem (by omega),List.append_assoc]
  have l : (b.take n).length = n := by rw [List.length_take]; omega
  rw [List.set_append_right _ _ (by omega),l,Nat.sub_self,List.drop_eq_getElem_cons h]; rfl

private theorem member_back {x : Saved} {a b : MemberRecord} (same : SameMember a b) (is : shown x = row a) :
    ∃ c, (match b.kind with
      | .Linked object => do
        let (s,back) ← lift (alloc.vec.Vec.deref_mut object.sections)
        let r ← put_hashes s x.2.2.deref
        ok { b with «name» := x.1, content := x.2.1, kind := .Linked { object with sections := back r } }
      | .Unlinked _ => ok { b with «name» := x.1, content := x.2.1 }) = ok c ∧ c = a := by
  obtain ⟨p1,p2,kinds⟩ := same
  obtain ⟨n,c,h⟩ := x
  obtain ⟨name_,content_,loading_,providers_,kind_⟩ := a
  obtain ⟨name',content',loading',providers',kind'⟩ := b
  simp only at p1 p2 kinds
  subst p1 p2
  simp only [shown,row,Prod.mk.injEq] at is
  obtain ⟨rfl,rfl,are⟩ := is
  cases kinds with
  | unlinked n => exact ⟨_,rfl,rfl⟩
  | @linked oa ob h1 h2 =>
    obtain ⟨r,run,r_⟩ := put_hashes_exact (b := ob.sections.slice) h2 (rows := h.deref) (by rw [alloc.vec.Vec.deref,Slice.from_val]; exact are)
    have : (⟨r⟩ : alloc.vec.Vec SectionRecord) = oa.sections := vec_same r_
    refine ⟨_,?_,rfl⟩
    simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry,run,this,← h1]

theorem put_back_run {a b : List MemberRecord} (same : List.Forall₂ SameMember a b) : ∀ (n : Nat) (rows : alloc.vec.Vec Saved) (s : Slice MemberRecord),
    n ≤ a.length → rows.val.map shown = (a.take n).map row → s.val = b.take n ++ a.drop n → ∃ r, put_back_loop rows s = ok r ∧ r.val = a := by
  have size := same.length_eq
  intro n
  induction n with
  | zero =>
    intro rows s _ are is
    have : rows.val = [] := by simpa using are
    refine ⟨s,?_,by simpa using is⟩
    unfold put_back_loop
    rw [loop.eq_def]
    simp [put_back_loop.body,alloc.vec.Vec.pop_empty _ this]
  | succ n ih =>
    intro rows s le are is
    have h : n < a.length := by omega
    have count : rows.val.length = n+1 := by
      have := congrArg List.length are; simpa [Nat.min_eq_left le] using this
    obtain ⟨⟨o,rows1⟩,pop,o_,rows1_⟩ := Straight.result (alloc.vec.Vec.pop_spec rows)
    have last : o = some (rows.val[n]'(by omega)) := by
      have o_ : o = rows.val.getLast? := o_
      have at_ : rows.val.length - 1 = n := by omega
      rw [o_,List.getLast?_eq_getElem?]; simp only [at_]; exact List.getElem?_eq_getElem _
    have x_ : shown (rows.val[n]'(by omega)) = row a[n] := by
      have := congrArg (·[n]?) are
      simpa [List.getElem?_take,count,h] using this
    have rows1_ : rows1.val = rows.val.dropLast := rows1_
    have len : (alloc.vec.Vec.len rows1).val = n := by simp [rows1_,count]
    have long : s.val.length = a.length := by rw [is,List.length_append,List.length_take,List.length_drop]; omega
    obtain ⟨⟨y,back⟩,get,y_,back_⟩ := Straight.result (Slice.index_mut_usize_spec s (alloc.vec.Vec.len rows1)
      (by change (alloc.vec.Vec.len rows1).val < s.val.length; omega))
    subst back_
    have old : y = b[n]'(by omega) := by
      rw [y_]; simp only [is,len]
      rw [List.getElem_append_left (by rw [List.length_take]; omega)]; simp
    obtain ⟨c,run,rfl⟩ := member_back (b := y) (by rw [old]; exact (List.forall₂_iff_get.mp same).2 n h (by omega)) x_
    obtain ⟨r,go,r_⟩ := ih rows1 (s.set (alloc.vec.Vec.len rows1) a[n]) (by omega) (by
        rw [rows1_,List.map_dropLast,are,← List.map_dropLast,List.dropLast_take]; congr 2; omega)
      (by rw [Slice.set_val_eq,len,is,set_last h size])
    refine ⟨r,?_,r_⟩
    unfold put_back_loop at go ⊢
    rw [loop.eq_def]
    have body : put_back_loop.body rows s = ok (.cont (rows1,s.set (alloc.vec.Vec.len rows1) a[n])) := by
      simp only [put_back_loop.body,pop,last,bind_ok,uncurry,get]
      revert run
      cases y.kind with
      | Linked object =>
        intro run
        obtain ⟨p,h1,run⟩ := MachoSavedRecords.step run
        obtain rfl : _ = p := by simpa [lift] using h1
        obtain ⟨q,h2,run⟩ := MachoSavedRecords.step run
        have h2 : put_hashes object.sections.slice (rows.val[n]'(by omega)).2.2.deref = ok q := h2
        simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry,h2]
        have run := by simpa using run
        rw [← run]
      | Unlinked m =>
        intro run
        have run := by simpa using run
        rw [← run]
    simp only [body,bind_ok]
    exact go

/-- Saved members go back into any edited version of them. -/
theorem put_back_exact {a : List MemberRecord} {b : Slice MemberRecord} (same : List.Forall₂ SameMember a b.val) {rows : alloc.vec.Vec Saved}
    (are : rows.val.map shown = a.map row) : ∃ r, put_back b rows = ok r ∧ r.val = a :=
  put_back_run same a.length rows b (Nat.le_refl _) (by simpa using are) (by simp [same.length_eq])

private theorem hashes_run (l : Slice SectionRecord) : ∀ (left : Nat) (rows : alloc.vec.Vec (Std.U64 × Std.U64)), left = l.val.length - rows.val.length →
    rows.val = (l.val.take rows.val.length).map hashed → ∃ r, hashes_loop l rows = ok r ∧ r.val = l.val.map hashed := by
  have top : l.val.length ≤ Std.Usize.max := l.property
  intro left
  induction left with
  | zero =>
    intro rows all are
    have a_ : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
    have b_ : (Slice.len l).val = l.val.length := by simp
    refine ⟨rows,?_,by rw [are,List.take_of_length_le (by omega)]⟩
    unfold hashes_loop
    rw [loop.eq_def]
    simp only [hashes_loop.body,show ¬ alloc.vec.Vec.len rows < Slice.len l from by change ¬ (alloc.vec.Vec.len rows).val < (Slice.len l).val; omega,
      ite_false,bind_ok]
  | succ left ih =>
    intro rows all are
    have a_ : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
    have b_ : (Slice.len l).val = l.val.length := by simp
    obtain ⟨x,get,x_⟩ := Straight.result (Slice.index_usize_spec l (alloc.vec.Vec.len rows) (by change (alloc.vec.Vec.len rows).val < l.val.length; omega))
    obtain ⟨rows1,push,rows1_⟩ := Straight.result (alloc.vec.Vec.push_spec rows (x.content,x.windows) (by omega))
    have h : rows.val.length < l.val.length := by omega
    have x_ : x = l.val[rows.val.length] := by rw [x_]; simp
    have more : rows1.val.length = rows.val.length + 1 := by rw [rows1_]; simp
    obtain ⟨r,go,r_⟩ := ih rows1 (by omega) (by
      rw [more,List.take_succ_eq_append_getElem h,List.map_append,← are,rows1_,← x_]; rfl)
    refine ⟨r,?_,r_⟩
    unfold hashes_loop at go ⊢
    rw [loop.eq_def]
    simp only [hashes_loop.body,show alloc.vec.Vec.len rows < Slice.len l from by change (alloc.vec.Vec.len rows).val < (Slice.len l).val; omega,
      ite_true,get,push,bind_ok]
    exact go

private theorem saved_run (l : Slice MemberRecord) : ∀ (left : Nat) (rows : alloc.vec.Vec Saved), left = l.val.length - rows.val.length →
    rows.val.map shown = (l.val.take rows.val.length).map row → ∃ r, saved_loop l rows = ok r ∧ r.val.map shown = l.val.map row := by
  have top : l.val.length ≤ Std.Usize.max := l.property
  intro left
  induction left with
  | zero =>
    intro rows all are
    have a_ : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
    have b_ : (Slice.len l).val = l.val.length := by simp
    refine ⟨rows,?_,by rw [are,List.take_of_length_le (by omega)]⟩
    unfold saved_loop
    rw [loop.eq_def]
    simp only [saved_loop.body,show ¬ alloc.vec.Vec.len rows < Slice.len l from by change ¬ (alloc.vec.Vec.len rows).val < (Slice.len l).val; omega,
      ite_false,bind_ok]
  | succ left ih =>
    intro rows all are
    have a_ : (alloc.vec.Vec.len rows).val = rows.val.length := by simp
    have b_ : (Slice.len l).val = l.val.length := by simp
    obtain ⟨x,get,x_⟩ := Straight.result (Slice.index_usize_spec l (alloc.vec.Vec.len rows) (by change (alloc.vec.Vec.len rows).val < l.val.length; omega))
    obtain ⟨hs,made,hs_⟩ : ∃ hs, (match x.kind with
        | .Linked object => hashes (alloc.vec.Vec.deref object.sections)
        | .Unlinked _ => ok (alloc.vec.Vec.new (Std.U64 × Std.U64))) = ok hs ∧ (x.name,x.content,hs.val) = row x := by
      rw [row]
      cases x.kind with
      | Unlinked n => exact ⟨_,rfl,rfl⟩
      | Linked o =>
        obtain ⟨r,run,r_⟩ := hashes_run o.sections.deref _ (alloc.vec.Vec.with_capacity _ (Slice.len o.sections.deref)) rfl (by simp [alloc.vec.Vec.with_capacity])
        refine ⟨r,run,?_⟩
        rw [r_,alloc.vec.Vec.deref,Slice.from_val]
    obtain ⟨rows1,push,rows1_⟩ := Straight.result (alloc.vec.Vec.push_spec rows (x.name,x.content,hs) (by omega))
    have h : rows.val.length < l.val.length := by omega
    have x_ : x = l.val[rows.val.length] := by rw [x_]; simp
    have more : rows1.val.length = rows.val.length + 1 := by rw [rows1_]; simp
    obtain ⟨r,go,r_⟩ := ih rows1 (by omega) (by
      rw [more,List.take_succ_eq_append_getElem h,List.map_append,← are,rows1_,← x_,List.map_append]
      exact congrArg (_ ++ [·]) hs_)
    refine ⟨r,?_,r_⟩
    have body : saved_loop.body l rows = ok (.cont rows1) := by
      simp only [saved_loop.body,show alloc.vec.Vec.len rows < Slice.len l from by change (alloc.vec.Vec.len rows).val < (Slice.len l).val; omega,
        ite_true,get,alloc.string.String.Insts.CoreCloneClone.clone,bind_ok]
      refine (Straight.pass made _).trans ?_
      simp only [push,bind_ok]
    unfold saved_loop at go ⊢
    rw [loop.eq_def]
    simp only [body,bind_ok]
    exact go

/-- `saved` succeeds and holds all that an edit may change. -/
theorem saved_exact (l : Slice MemberRecord) : ∃ r, saved l = ok r ∧ r.val.map shown = l.val.map row :=
  saved_run l _ (alloc.vec.Vec.with_capacity _ (Slice.len l)) rfl (by simp [alloc.vec.Vec.with_capacity])

/-- The records and the log after any number of edits of the snapshot `start`. An edit first saves the members of a file and
then changes them. -/
inductive Trial (start : List FileRecord) : List FileRecord → List (Std.Usize × alloc.vec.Vec Saved) → Prop
  | begin : Trial start start []
  | edit {files log i rows f} (before : Trial start files log) (h : i.val < files.length) (save : saved files[i.val].members.deref = ok rows)
      (changed : SameFile files[i.val] f) : Trial start (files.set i.val f) (log ++ [(i,rows)])

/-- After any edits, `undo` gives the records as they were before the first. -/
theorem undo_exact {start files : List FileRecord} {log : List (Std.Usize × alloc.vec.Vec Saved)} (trial : Trial start files log) :
    ∀ (l : alloc.vec.Vec (Std.Usize × alloc.vec.Vec Saved)) (s : Slice FileRecord), l.val = log → s.val = files → ∃ r, undo s l = ok r ∧ r.val = start := by
  induction trial with
  | begin =>
    intro l s l_ s_
    refine ⟨s,?_,s_⟩
    unfold undo undo_loop
    rw [loop.eq_def]
    simp [undo_loop.body,alloc.vec.Vec.pop_empty _ l_]
  | @edit files log i rows f before h save changed ih =>
    intro l s l_ s_
    have top : l.val.length ≤ Std.Usize.max := l.property
    let l1 : alloc.vec.Vec (Std.Usize × alloc.vec.Vec Saved) := ⟨.from log (by rw [l_] at top; simp at top; omega)⟩
    have l1_ : l1.val = log := Slice.from_val _ _
    have pop := alloc.vec.Vec.pop_last l1 (i,rows) l (by rw [l_,l1_])
    obtain ⟨⟨y,back⟩,get,y_,back_⟩ := Straight.result (Slice.index_mut_usize_spec s i (by change i.val < s.val.length; rw [s_]; simpa using h))
    subst back_
    have y_ : y = f := by rw [y_]; simp [s_]
    subst y_
    obtain ⟨p1,p2,members⟩ := changed
    obtain ⟨rows',save',are⟩ := saved_exact files[i.val].members.deref
    rw [save] at save'
    obtain rfl : rows = rows' := by simpa using save'
    obtain ⟨m,put,m_⟩ := put_back_exact (b := y.members.slice) members (rows := rows) (by rw [are,alloc.vec.Vec.deref,Slice.from_val])
    have whole : (({ y with members := ⟨m⟩ }) : FileRecord) = files[i.val] := by
      have : (⟨m⟩ : alloc.vec.Vec MemberRecord) = files[i.val].members := vec_same m_
      rw [this,← p1,← p2]
    obtain ⟨r,go,r_⟩ := ih l1 (s.set i files[i.val]) l1_ (by rw [Slice.set_val_eq,s_,List.set_set,List.set_getElem_self])
    refine ⟨r,?_,r_⟩
    have body : undo_loop.body l s = ok (.cont (l1,s.set i files[i.val])) := by
      simp only [undo_loop.body,pop,bind_ok,uncurry,get,lift,alloc.vec.Vec.deref_mut,put,whole]
    unfold undo undo_loop at go ⊢
    rw [loop.eq_def]
    simp only [body,bind_ok]
    exact go

#print axioms saved_exact
#print axioms put_back_exact
#print axioms undo_exact
#print axioms put_hashes_exact

end MachoSavedRecords
