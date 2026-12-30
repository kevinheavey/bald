import TbdRead
import PartialLoop

/-! Values in a tree of JSON, for Bald and for the Lean linker. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
open bald_macho_tbd_syntax.schema (SymbolKey)
set_option linter.unusedSimpArgs false
abbrev Json := serde_json.value.Value

/-- What the Lean linker makes of a value. -/
def Made (j : Json) (n : Node) : Prop := ∃ depth, ofJson depth j = .ok n

theorem spelled_inj {a b : List Std.U8} (h : spelled (raw a) = spelled (raw b)) : a = b := by
  have h := congrArg String.toList h
  have to_ (l : List Std.U8) : (spelled (raw l)).toList = l.map fun b => Char.ofNat b.val := by
    simp only [spelled,CoreLink.spell,CoreLink.ofLetters,String.toList_ofList,raw,List.map_map]; rfl
  rw [to_,to_] at h
  have one : ∀ x y : Std.U8, Char.ofNat x.val = Char.ofNat y.val → x = y := by
    intro x y e
    have small (z : Std.U8) : (Char.ofNat z.val).toNat = z.val := by
      have : z.val < 256 := by scalar_tac
      rw [Char.toNat_ofNat]; rw [ite_eq_left (by exact .inl (by omega))]
    exact UScalar.eq_of_val_eq (by rw [← small x,← small y,e])
  exact List.map_injective_iff.mpr one h

/-- What the kinds of values are. -/
theorem Made.kinds {j : Json} {n : Node} (h : Made j n) :
    match (j : Lean.Json) with
    | .str s => n = if s.isEmpty then .table [] else .text (CoreLink.named s)
    | .arr xs => ∃ ys, n = .list ys ∧ List.Forall₂ Made xs.toList ys
    | .obj rows => ∃ ys, n = .table ys ∧ List.Forall₂ (fun (a : String × Lean.Json) b => b.1 = CoreLink.named a.1 ∧ Made a.2 b.2) rows.toList ys
    | _ => n = .table [] := by
  obtain ⟨d,h⟩ := h
  cases d with
  | zero => cases j <;> cases h
  | succ d =>
  have all {α β : Type} {f : α → CoreLink.Result β} {R : α → β → Prop} (one : ∀ x y, f x = .ok y → R x y) : ∀ {xs : List α} {ys}, xs.mapM f = .ok ys → List.Forall₂ R xs ys := by
    intro xs
    induction xs with
    | nil => intro ys h; cases h; exact .nil
    | cons x xs ih =>
      intro ys h
      obtain ⟨y,zs,a,b,rfl⟩ := Stub.mapM_cons_ok h
      exact .cons (one _ _ a) (ih b)
  cases j with
  | null => cases h; rfl
  | bool => cases h; rfl
  | num => cases h; rfl
  | str s =>
    have h : (Except.ok (if s.isEmpty then .table [] else .text (CoreLink.named s)) : CoreLink.Result Node) = .ok n := h
    exact (Except.ok.inj h).symm
  | arr xs =>
    obtain ⟨ys,a,h⟩ := Stub.ok_split (x := xs.toList.mapM (ofJson d)) h
    cases h
    exact ⟨ys,rfl,all (fun x y k => ⟨d,k⟩) a⟩
  | obj rows =>
    obtain ⟨ys,a,h⟩ := Stub.ok_split (x := rows.toList.mapM fun (k,v) => do return (CoreLink.named k,← ofJson d v)) h
    cases h
    refine ⟨ys,rfl,all (fun x y k => ?_) a⟩
    obtain ⟨m,a,k⟩ := Stub.ok_split k
    cases k
    exact ⟨rfl,d,a⟩

theorem named_empty {s : String} (h : CoreLink.named s = "") : s = "" := by
  have := bytes_named s
  rw [h] at this
  exact bytes_inj (spelled_inj (this.trans (by decide +kernel : "" = spelled (raw (bytes "")))))

/-- What a key leads to. -/
def below_ (key : List Std.U8) : Lean.Json → Option Json
  | .obj rows => (rows.toList.find? fun row => alloc.string.String.bytes row.1 == key).map (·.2)
  | _ => none

theorem get_is (j : Json) (key : Str) : serde_json.value.Value.get (Shared0T.Insts.Serde_jsonValueIndexIndex Str.Insts.Serde_jsonValueIndexIndex) j key = ok (below_ key.val j) := by
  cases j <;> rfl

/-- A key leads to the same value for both. -/
theorem value_ok {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key) {o}
    (h : serde_json.value.Value.get (Shared0T.Insts.Serde_jsonValueIndexIndex Str.Insts.Serde_jsonValueIndexIndex) j (toStr key hl) = ok o) :
    (o = none → n.get? key = none) ∧ ∀ v, o = some v → ∃ m, n.get? key = some m ∧ Made v m := by
  have k := made.kinds
  rw [get_is] at h
  have h := ParseRun.same h
  cases j with
  | null => cases k; cases h; exact ⟨fun _ => rfl,fun _ e => by cases e⟩
  | bool => cases k; cases h; exact ⟨fun _ => rfl,fun _ e => by cases e⟩
  | num => cases k; cases h; exact ⟨fun _ => rfl,fun _ e => by cases e⟩
  | str s =>
    simp only at k
    subst k
    cases h
    exact ⟨fun _ => by split <;> rfl,fun _ e => by cases e⟩
  | arr => obtain ⟨_,rfl,_⟩ := k; cases h; exact ⟨fun _ => rfl,fun _ e => by cases e⟩
  | obj rows =>
    obtain ⟨ys,rfl,all⟩ := k
    subst h
    simp only [Node.get?,below_]
    clear made
    generalize rows.toList = xs at all
    rw [toStr_bytes]
    induction all with
    | nil => exact ⟨fun _ => rfl,fun _ e => by cases e⟩
    | @cons a b xs ys r _ ih =>
      obtain ⟨b1,b2⟩ := b
      obtain ⟨rfl,m⟩ := r
      rw [List.find?_cons,List.lookup_cons]
      have same_ : (alloc.string.String.bytes a.1 == bytes key) = (key == CoreLink.named a.1) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq,beq_iff_eq]
        constructor
        · intro e; rw [← bytes_named,← ascii]; exact congrArg (fun x => spelled (raw x)) e.symm
        · intro e; rw [← bytes_named,← ascii] at e; exact (spelled_inj e).symm
      rw [same_]
      cases key == CoreLink.named a.1 with
      | true => exact ⟨fun e => (by cases e),fun v e => (by cases e; exact ⟨_,rfl,m⟩)⟩
      | false => exact ih

theorem not_empty {j : Json} (made : Made j (.text "")) : False := by
  have k := made.kinds
  cases j with
  | null => cases k
  | bool => cases k
  | num => cases k
  | arr => obtain ⟨_,e,_⟩ := k; cases e
  | obj => obtain ⟨_,e,_⟩ := k; cases e
  | str s =>
    simp only at k
    split at k
    · cases k
    · rename_i ne
      injection k with k
      exact ne (by rw [named_empty k.symm]; decide +kernel)

/-- The list under a key. Where the Lean linker finds none, neither does Bald. -/
theorem array_ok {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key) {o} (h : tree.array j (toStr key hl) = ok o)
    {ys} (lean : n.items key = .ok ys) : (o = none → ys = [] ∧ n.get? key = none) ∧ ∀ v, o = some v → List.Forall₂ Made v.val ys ∧ n.get? key = some (.list ys) := by
  unfold tree.array at h
  peel h with o1 h1
  obtain ⟨a1,a2⟩ := value_ok made ascii h1
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨v,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨m,g,made'⟩ := a2 v rfl
    have k := made'.kinds
    have h : serde_json.value.Value.as_array v = ok o := h
    unfold serde_json.value.Value.as_array at h
    unfold Node.items at lean
    rw [g] at lean
    cases v with
    | null => cases k; cases lean
    | bool => cases k; cases lean
    | num => cases k; cases lean
    | obj => obtain ⟨_,rfl,_⟩ := k; cases lean
    | str s =>
      simp only at k
      split at k
      · subst k; cases lean
      · split at lean
        · rename_i e; cases e
        · rename_i e; cases e; exact (not_empty made').elim
        · rename_i e; cases e; cases k
        · cases lean
    | arr xs =>
      obtain ⟨zs,rfl,all⟩ := k
      cases lean
      simp only at h
      split at h
      · obtain rfl := ParseRun.same h
        refine ⟨fun e => (by cases e),fun v e => ?_⟩
        cases e
        exact ⟨by rw [show (⟨Slice.from xs.toList _⟩ : alloc.vec.Vec Json).val = xs.toList from Slice.from_val _ _]; exact all,g⟩
      · simp at h
  · have h : ok (none : Option (alloc.vec.Vec Json)) = ok o := by simpa [core.option.FromResidual.from_residual] using h
    cases ParseRun.same h
    have g := a1 rfl
    refine ⟨fun _ => ⟨?_,g⟩,fun _ e => by cases e⟩
    unfold Node.items at lean
    rw [g] at lean
    exact (Except.ok.inj lean).symm

/-- A text. -/
theorem text_ok {j : Json} {n : Node} (made : Made j n) {o} (h : serde_json.value.Value.as_str j = ok o) {what w} (lean : n.string what = .ok w) : ∃ t, o = some t ∧ S t = w := by
  have k := made.kinds
  unfold serde_json.value.Value.as_str at h
  cases j with
  | null => cases k; cases lean
  | bool => cases k; cases lean
  | num => cases k; cases lean
  | obj => obtain ⟨_,rfl,_⟩ := k; cases lean
  | arr => obtain ⟨_,rfl,_⟩ := k; cases lean
  | str s =>
    simp only at k h
    split at k
    · subst k; cases lean
    · subst k
      cases lean
      peel h with t ht
      refine ⟨t,(ParseRun.same h).symm,?_⟩
      unfold S
      rw [← alloc.string.String.bytes_of_borrow ht]
      exact bytes_named s

theorem string_ok {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key) {o} (h : tree.string j (toStr key hl) = ok o) :
    (n.get? key = none → o = none) ∧ ∀ m what w, n.get? key = some m → m.string what = .ok w → ∃ t, o = some t ∧ S t = w := by
  unfold tree.string at h
  peel h with o1 h1
  obtain ⟨a1,a2⟩ := value_ok made ascii h1
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨v,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨m,g,made'⟩ := a2 v rfl
    refine ⟨fun e => (by rw [g] at e; cases e),fun m' what w e lean => ?_⟩
    rw [g] at e
    cases e
    exact text_ok made' h lean
  · have h : ok (none : Option Str) = ok o := by simpa [core.option.FromResidual.from_residual] using h
    cases ParseRun.same h
    exact ⟨fun _ => rfl,fun m _ _ e => by rw [a1 rfl] at e; exact absurd e (by simp)⟩

/-! Loops over a list -/

/-- What a loop over a list does. `z` is what the Lean linker makes of an item, and `I` says where the loop stands after the first ones. -/
theorem walk {S R Z : Type} {body : core.slice.iter.Iter Json × S → Result (ControlFlow (core.slice.iter.Iter Json × S) R)} {v : Slice Json} {Rel : Json → Z → Prop} {zs : List Z}
    (rel : List.Forall₂ Rel v.val zs) (I : List Z → S → Prop) (Q : R → Prop)
    (last : ∀ it s out, core.slice.iter.IteratorSliceIter.next it = ok (none,it) → I zs s → body (it,s) = ok out → ∃ r, out = .done r ∧ Q r)
    (step : ∀ it it1 s out pre x z post, core.slice.iter.IteratorSliceIter.next it = ok (some x,it1) → Rel x z → zs = pre++z::post → I pre s → body (it,s) = ok out →
      (∃ s', out = .cont (it1,s') ∧ I (pre++[z]) s') ∨ ∃ r, out = .done r ∧ Q r)
    {s : S} {r : R} (start : I [] s) (run : loop body (⟨v,0⟩,s) = ok r) : Q r := by
  refine PartialLoop.returns_any (fun x => x.1.slice = v ∧ x.1.i ≤ zs.length ∧ I (zs.take x.1.i) x.2) Q ?_ ⟨rfl,Nat.zero_le _,by simpa using start⟩ run
  rintro ⟨⟨w,i⟩,s⟩ out ⟨rfl,le,inv⟩ b
  simp only at le inv
  have len := rel.length_eq
  rcases Nat.lt_or_ge i zs.length with lt | ge
  · have lt' : i < w.val.length := by rw [len]; exact lt
    obtain ⟨n1,_,_⟩ := LoopRounds.item w i _ _ (List.drop_eq_getElem_cons lt')
    have r1 : Rel w.val[i] zs[i] := rel.get lt' lt
    rcases step _ _ _ _ (zs.take i) _ _ (zs.drop (i+1)) n1 r1 (by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]) inv b with ⟨s',rfl,i'⟩ | ⟨r,rfl,q⟩
    · refine ⟨rfl,lt,?_⟩
      rw [List.take_succ_eq_append_getElem lt]; exact i'
    · exact q
  · have n1 := LoopRounds.noItem w i (List.drop_eq_nil_of_le (by rw [len]; exact ge))
    obtain ⟨r,rfl,q⟩ := last _ _ _ n1 (by rw [List.take_of_length_le ge] at inv; exact inv) b
    exact q

theorem walk1 {R Z : Type} {body : core.slice.iter.Iter Json → Result (ControlFlow (core.slice.iter.Iter Json) R)} {v : Slice Json} {Rel : Json → Z → Prop} {zs : List Z}
    (rel : List.Forall₂ Rel v.val zs) (I : List Z → Prop) (Q : R → Prop)
    (last : ∀ it out, core.slice.iter.IteratorSliceIter.next it = ok (none,it) → I zs → body it = ok out → ∃ r, out = .done r ∧ Q r)
    (step : ∀ it it1 out pre x z post, core.slice.iter.IteratorSliceIter.next it = ok (some x,it1) → Rel x z → zs = pre++z::post → I pre → body it = ok out →
      (out = .cont it1 ∧ I (pre++[z])) ∨ ∃ r, out = .done r ∧ Q r)
    {r : R} (start : I []) (run : loop body ⟨v,0⟩ = ok r) : Q r := by
  refine PartialLoop.returns_any (fun x => x.slice = v ∧ x.i ≤ zs.length ∧ I (zs.take x.i)) Q ?_ ⟨rfl,Nat.zero_le _,by simpa using start⟩ run
  rintro ⟨w,i⟩ out ⟨rfl,le,inv⟩ b
  simp only at le inv
  have len := rel.length_eq
  rcases Nat.lt_or_ge i zs.length with lt | ge
  · have lt' : i < w.val.length := by rw [len]; exact lt
    obtain ⟨n1,_,_⟩ := LoopRounds.item w i _ _ (List.drop_eq_getElem_cons lt')
    have r1 : Rel w.val[i] zs[i] := rel.get lt' lt
    rcases step _ _ _ (zs.take i) _ _ (zs.drop (i+1)) n1 r1 (by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]) inv b with ⟨rfl,i'⟩ | ⟨r,rfl,q⟩
    · refine ⟨rfl,lt,?_⟩
      rw [List.take_succ_eq_append_getElem lt]; exact i'
    · exact q
  · have n1 := LoopRounds.noItem w i (List.drop_eq_nil_of_le (by rw [len]; exact ge))
    obtain ⟨r,rfl,q⟩ := last _ _ n1 (by rw [List.take_of_length_le ge] at inv; exact inv) b
    exact q

/-! The lists of a tree -/

/-- Lists that a function of the Lean linker takes item by item. -/
theorem each_ {Z : Type} {f : Node → CoreLink.Result Z} : ∀ {v : List Json} {ys zs}, List.Forall₂ Made v ys → ys.mapM f = .ok zs → List.Forall₂ (fun j z => ∃ n, Made j n ∧ f n = .ok z) v zs := by
  intro v ys zs h
  induction h generalizing zs with
  | nil => intro e; cases e; exact .nil
  | cons a _ ih =>
    intro e
    obtain ⟨z,zs',e1,e2,rfl⟩ := Stub.mapM_cons_ok e
    exact .cons ⟨_,a,e1⟩ (ih e2)

theorem tree_strings {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key) {words words' : alloc.vec.Vec String} (h : tree.strings j (toStr key hl) words = ok words')
    {ws} (lean : n.strings key = .ok ws) : words'.val.map CoreLink.named = words.val.map CoreLink.named++ws := by
  unfold Node.strings at lean
  obtain ⟨ys,e1,e2⟩ := Stub.ok_split lean
  unfold tree.strings at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made ascii ho e1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases e2
    cases ParseRun.same h
    simp
  | some v =>
    obtain ⟨all,_⟩ := a2 v rfl
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.strings_loop at h
    refine walk (v := alloc.vec.Vec.deref v) (s := words)  (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using all) e2) (fun pre (w : alloc.vec.Vec String) => w.val.map CoreLink.named = words.val.map CoreLink.named++pre) (fun (r : alloc.vec.Vec String) => r.val.map CoreLink.named = words.val.map CoreLink.named++ws) ?_ ?_ (by simp) h
    · intro it s out nx i b
      unfold tree.strings_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · intro it it1 s out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.strings_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      peel b with o1 h1
      obtain ⟨t,rfl,tz⟩ := text_ok mx h1 sm
      simp only at b
      peel b with s1 hs
      peel b with w1 hw
      refine .inl ⟨w1,(ParseRun.same b).symm,?_⟩
      rw [pushed_ok hw,List.map_append,i,List.map_singleton,owned_ok hs,List.append_assoc]
      exact congrArg (fun x => _++(pre++[x])) tz

/-! Exported names -/

open MachoLink (LibraryExport)

/-- `b` has the names of `a` and those of `ys`, in any order. -/
structure More (asked : String → Bool) (a b : Lists) (ys : List LibraryExport) : Prop where
  exports : ∃ E, names_ b.exports = names_ a.exports++E ∧ ∀ x, x ∈ E ↔ asked x = true ∧ ∃ y ∈ ys, y.name = x
  weak : ∃ W, names_ b.weak_exports = names_ a.weak_exports++W ∧ ∀ x, x ∈ W ↔ ∃ y ∈ ys, y.name = x ∧ y.weak = true
  threads : ∃ T, names_ b.thread_local_exports = names_ a.thread_local_exports++T ∧ ∀ x, x ∈ T ↔ asked x = true ∧ ∃ y ∈ ys, y.name = x ∧ y.threadLocal = true
  reexported : b.reexported = a.reexported

theorem More.nil (asked) (a : Lists) : More asked a a [] := ⟨⟨[],by simp,by simp⟩,⟨[],by simp,by simp⟩,⟨[],by simp,by simp⟩,rfl⟩

theorem More.trans {asked} {a b c : Lists} {xs ys} (h : More asked a b xs) (k : More asked b c ys) : More asked a c (xs++ys) := by
  obtain ⟨⟨E1,e1,e2⟩,⟨W1,w1,w2⟩,⟨T1,t1,t2⟩,r1⟩ := h
  obtain ⟨⟨E2,e3,e4⟩,⟨W2,w3,w4⟩,⟨T2,t3,t4⟩,r2⟩ := k
  refine ⟨⟨E1++E2,by rw [e3,e1,List.append_assoc],fun x => ?_⟩,⟨W1++W2,by rw [w3,w1,List.append_assoc],fun x => ?_⟩,⟨T1++T2,by rw [t3,t1,List.append_assoc],fun x => ?_⟩,r2.trans r1⟩
  · rw [List.mem_append,e2,e4]; simp only [List.mem_append,or_and_right,exists_or,and_or_left]
  · rw [List.mem_append,w2,w4]; simp only [List.mem_append,or_and_right,exists_or]
  · rw [List.mem_append,t2,t4]; simp only [List.mem_append,or_and_right,exists_or,and_or_left]

theorem More.congr {asked} {a b : Lists} {xs ys} (h : More asked a b xs) (e : ∀ y, y ∈ xs ↔ y ∈ ys) : More asked a b ys := by
  obtain ⟨⟨E1,e1,e2⟩,⟨W1,w1,w2⟩,⟨T1,t1,t2⟩,r1⟩ := h
  exact ⟨⟨E1,e1,fun x => by rw [e2]; simp only [e]⟩,⟨W1,w1,fun x => by rw [w2]; simp only [e]⟩,⟨T1,t1,fun x => by rw [t2]; simp only [e]⟩,r1⟩

theorem Added.more {asked} {a b : Lists} {kind : SymbolKey} {w : String} (h : Added a kind asked [w] b) : More asked a b [⟨w,isWeak kind,isTls kind⟩] := by
  refine ⟨⟨_,h.exports,fun x => ?_⟩,⟨_,h.weak,fun x => ?_⟩,⟨_,h.threads,fun x => ?_⟩,h.reexported⟩
  · simp only [List.mem_filter,List.mem_singleton,exists_eq_left]
    constructor
    · rintro ⟨rfl,a⟩; exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩; exact ⟨rfl,a⟩
  · cases isWeak kind
    · simp
    · simp only [ite_true,List.mem_singleton,exists_eq_left,and_true]; exact eq_comm
  · cases isTls kind
    · simp
    · simp only [ite_true,List.mem_filter,List.mem_singleton,exists_eq_left,and_true]
      constructor
      · rintro ⟨rfl,a⟩; exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩; exact ⟨rfl,a⟩

theorem tree_plain {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key)
    {a b : Lists} {kind : SymbolKey} (h : tree.plain keeper j (toStr key hl) keep a kind = ok b) {ws} (lean : n.strings key = .ok ws) : More asked a b (ws.map (⟨·,isWeak kind,isTls kind⟩)) := by
  unfold Node.strings at lean
  obtain ⟨ys,e1,e2⟩ := Stub.ok_split lean
  unfold tree.plain at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made ascii ho e1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases e2
    cases ParseRun.same h
    exact .nil _ _
  | some v =>
    obtain ⟨all,_⟩ := a2 v rfl
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.plain_loop at h
    refine walk (v := alloc.vec.Vec.deref v) (s := a)  (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using all) e2) (fun pre (l : Lists) => More asked a l (pre.map (⟨·,isWeak kind,isTls kind⟩)))
      (fun (r : Lists) => More asked a r (ws.map (⟨·,isWeak kind,isTls kind⟩))) ?_ ?_ (More.nil _ _) h
    · intro it s out nx i b
      unfold tree.plain_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · intro it it1 s out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.plain_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      peel b with o1 h1
      obtain ⟨t,rfl,tz⟩ := text_ok mx h1 sm
      simp only at b
      peel b with s1 hs
      obtain rfl := ParseRun.same hs
      peel b with l1 hw
      refine .inl ⟨l1,(ParseRun.same b).symm,?_⟩
      have := (symbol_ok asks hw).more
      rw [List.map_append]
      refine i.trans ?_
      rw [show spelled (raw t.val) = z from tz] at this
      exact this

theorem tree_runtime {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key)
    {pre_ : Slice Std.U8} {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)} (h : tree.runtime keeper j (toStr key hl) pre_ keep a = ok b) {ws} (lean : n.strings key = .ok ws) :
    names_ b = names_ a++(ws.map (S pre_++·)).filter asked := by
  unfold Node.strings at lean
  obtain ⟨ys,e1,e2⟩ := Stub.ok_split lean
  unfold tree.runtime at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made ascii ho e1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases e2
    cases ParseRun.same h
    simp
  | some v =>
    obtain ⟨all,_⟩ := a2 v rfl
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.runtime_loop at h
    refine walk (v := alloc.vec.Vec.deref v) (s := a)  (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using all) e2) (fun pre (l : alloc.vec.Vec (alloc.vec.Vec Std.U8)) => names_ l = names_ a++(pre.map (S pre_++·)).filter asked)
      (fun (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) => names_ r = names_ a++(ws.map (S pre_++·)).filter asked) ?_ ?_ (by simp) h
    · intro it s out nx i b
      unfold tree.runtime_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · intro it it1 s out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.runtime_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      peel b with o1 h1
      obtain ⟨t,rfl,tz⟩ := text_ok mx h1 sm
      simp only at b
      peel b with s1 hs
      obtain rfl := ParseRun.same hs
      peel b with l1 hw
      refine .inl ⟨l1,(ParseRun.same b).symm,?_⟩
      have := runtime_name_ok asks hw
      rw [this,i,List.map_append,List.filter_append,List.append_assoc,show spelled (raw t.val) = z from tz]
      rfl

def jsonKeys : MachoLink.Read.Keys := ⟨"global","thread_local","objc_class","objc_eh_type","objc_ivar","weak"⟩

/-- The names of a `data` or `text` record. -/
theorem tree_symbols {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) {j : Json} {n : Node} (made : Made j n)
    {a b : Lists} (h : tree.symbols keeper j keep a = ok b) {ys} (lean : MachoLink.Read.namesOf jsonKeys n id = .ok ys) : More asked a b ys := by
  unfold MachoLink.Read.namesOf jsonKeys at lean
  obtain ⟨z1,h1,lean⟩ := Stub.ok_split lean
  obtain ⟨z2,h2,lean⟩ := Stub.ok_split lean
  obtain ⟨z3,h3,lean⟩ := Stub.ok_split lean
  obtain ⟨z4,h4,lean⟩ := Stub.ok_split lean
  obtain ⟨z5,h5,lean⟩ := Stub.ok_split lean
  obtain ⟨z6,h6,lean⟩ := Stub.ok_split lean
  cases lean
  unfold tree.symbols at h
  peel h with l1 r1
  peel h with l2 r2
  peel h with run rr
  rw [asks.runtime] at rr
  obtain rfl := ParseRun.same rr
  peel h with l3 r3
  have p1 := tree_plain asks made (by decide +kernel) r1 h1
  have p2 := tree_plain asks made (by decide +kernel) r2 h2
  have p6 := tree_plain asks made (by decide +kernel) h h6
  -- The names of the runtime, if anybody asks for them.
  have p3 : More asked l2 l3 ((z3.map ("_OBJC_CLASS_$_"++·)++z3.map ("_OBJC_METACLASS_$_"++·)++z4.map ("_OBJC_EHTYPE_$_"++·)++z5.map ("_OBJC_IVAR_$_"++·)).map (⟨·,false,false⟩)) := by
    have some_ {l : Lists} {ws : List String} (e : names_ l.exports = names_ l2.exports++ws.filter asked) (o : l.weak_exports = l2.weak_exports ∧ l.thread_local_exports = l2.thread_local_exports ∧ l.reexported = l2.reexported) :
        More asked l2 l (ws.map (⟨·,false,false⟩)) := by
      refine ⟨⟨_,e,fun x => ?_⟩,⟨[],by rw [o.1]; simp,by simp⟩,⟨[],by rw [o.2.1]; simp,by simp⟩,o.2.2⟩
      rw [List.mem_filter]
      constructor
      · rintro ⟨m,a⟩; exact ⟨a,_,List.mem_map_of_mem m,rfl⟩
      · rintro ⟨a,y,m,rfl⟩; obtain ⟨w,m',e⟩ := List.mem_map.mp m; subst e; exact ⟨m',a⟩
    rcases ParseRun.tested r3 with ⟨_,r3⟩ | ⟨no,r3⟩
    · peel r3 with s1 e1
      peel r3 with v1 q1
      peel r3 with s2 e2
      peel r3 with v2 q2
      peel r3 with s3 e3
      peel r3 with v3 q3
      peel r3 with s4 e4
      peel r3 with v4 q4
      obtain rfl := ParseRun.same r3
      have t1 := tree_runtime asks made (by decide +kernel) q1 h3
      have t2 := tree_runtime asks made (by decide +kernel) q2 h3
      have t3 := tree_runtime asks made (by decide +kernel) q3 h4
      have t4 := tree_runtime asks made (by decide +kernel) q4 h5
      rw [show S s1 = "_OBJC_CLASS_$_" by rw [← ParseRun.same e1]; decide +kernel] at t1
      rw [show S s2 = "_OBJC_METACLASS_$_" by rw [← ParseRun.same e2]; decide +kernel] at t2
      rw [show S s3 = "_OBJC_EHTYPE_$_" by rw [← ParseRun.same e3]; decide +kernel] at t3
      rw [show S s4 = "_OBJC_IVAR_$_" by rw [← ParseRun.same e4]; decide +kernel] at t4
      refine some_ (l := { l2 with exports := v4 }) ?_ ⟨rfl,rfl,rfl⟩
      rw [show ({ l2 with exports := v4 } : Lists).exports = v4 from rfl,t4,t3,t2,t1]
      simp only [List.filter_append,List.append_assoc]
    · obtain rfl := ParseRun.same r3
      have no : rt = false := by simpa using no
      refine some_ ?_ ⟨rfl,rfl,rfl⟩
      have gone (kind : SymbolKey) (w) := quiet no kind 5 w
      have c (w) := gone .Classes w
      have e (w) := gone .Eh w
      have i (w) := gone .Ivars w
      have five (w : String) : MachoLink.Read.bare 5 w = w := by unfold MachoLink.Read.bare; split <;> rfl
      simp only [runtimeNames,five] at c e i
      suffices ((z3.map ("_OBJC_CLASS_$_"++·)++z3.map ("_OBJC_METACLASS_$_"++·)++z4.map ("_OBJC_EHTYPE_$_"++·)++z5.map ("_OBJC_IVAR_$_"++·)).filter asked) = [] by rw [this]; simp
      rw [List.filter_eq_nil_iff]
      intro x m
      simp only [List.mem_append,List.mem_map] at m
      rcases m with ((⟨w,_,rfl⟩ | ⟨w,_,rfl⟩) | ⟨w,_,rfl⟩) | ⟨w,_,rfl⟩
      · exact List.filter_eq_nil_iff.mp (c w) _ (by simp)
      · exact List.filter_eq_nil_iff.mp (c w) _ (by simp)
      · exact List.filter_eq_nil_iff.mp (e w) _ (by simp)
      · exact List.filter_eq_nil_iff.mp (i w) _ (by simp)
  refine (((p1.trans p2).trans p3).trans p6).congr fun y => ?_
  simp only [isWeak,isTls,List.mem_append,List.map_append,id]
  tauto

/-! Targets -/

/-- A whole text as a piece. -/
def all_ (e : Std.Usize) : scan.Piece := { start := 0#usize, «end» := e, next := e }

theorem word_all {t : Str} {e : Std.Usize} (h : e = Slice.len t) : word t (all_ e) = S t := by
  subst h
  unfold word S all_
  congr 2
  simp [part,Slice.len]

theorem has_platform_ok {t : Str} (ne : 0 < t.val.length) {b} (h : targets.has_platform t = ok b) : b = (S t).toList.contains '-' := by
  unfold targets.has_platform at h
  peel h with s hs
  obtain rfl : t = s := ParseRun.same hs
  peel h with e he
  have e_ := (ParseRun.same he).symm
  peel h with c hc
  have len : e.val = t.val.length := by rw [e_]; simp [Slice.len]
  obtain ⟨_,le,_,full,_⟩ := cut_dash (t := t) (p := all_ e) (by rw [show (all_ e).start = 0#usize from rfl]; show 0 < e.val; omega) (by show e.val ≤ _; omega) hc
  rw [word_all e_] at full
  have full : c = e ↔ _ := full
  have le : c.val ≤ e.val := le
  rw [← ParseRun.same h]
  cases k : (S t).toList.contains '-' with
  | false => have := full.mpr k; subst this; simp
  | true =>
    have ne : c ≠ e := fun x => by have := full.mp x; rw [k] at this; cases this
    have : c.val ≠ e.val := fun x => ne (UScalar.eq_of_val_eq x)
    exact decide_eq_true (show c.val < e.val by omega)

theorem compare_ok {t : Str} (ne : 0 < t.val.length) {want : targets.Want} {implicit : Bool} {m} (h : targets.compare t want implicit = ok m) :
    m.cpu = hasCpu (S want.cpu) (S t) ∧ m.exact = isExact (S want.cpu) (S want.platform) implicit (S t) := by
  unfold targets.compare at h
  peel h with e he
  have e_ := (ParseRun.same he).symm
  peel h with s hs
  obtain rfl : t = s := ParseRun.same hs
  peel h with c hc
  have len : e.val = t.val.length := by rw [e_]; simp [Slice.len]
  obtain ⟨_,le,cpu_,full,plat⟩ := cut_dash (t := t) (p := all_ e) (by show 0 < e.val; omega) (by show e.val ≤ _; omega) hc
  rw [word_all e_] at cpu_ full plat
  have full : c = e ↔ _ := full
  have le : c.val ≤ e.val := le
  peel h with s1 h1
  have v1 : S s1 = archOf (S t) := by
    refine cpu_ s1 ?_
    unfold core.str.traits.Str.index at h1
    simp only [Str.rangeIndex] at h1
    peel h1 with pr hp
    unfold core.str.Str.split_at at hp
    split at hp
    · rw [← ParseRun.same h1,← ParseRun.same hp]
      simp [part,all_]
    · simp at hp
  peel h with s2 h2
  obtain ⟨s2',r2,f2⟩ := family_ok s1
  obtain rfl := ParseRun.same (r2.symm.trans h2)
  peel h with s3 h3
  obtain ⟨s3',r3,f3⟩ := family_ok want.cpu
  obtain rfl := ParseRun.same (r3.symm.trans h3)
  have cpu : hasCpu (S want.cpu) (S t) = (S s2' == S s3') := by unfold hasCpu; rw [f2,f3,v1]
  peel h with b hb
  have hb : b = !(S s2' == S s3') := by
    simp only [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEqStr,core.cmp.PartialEq.ne.default,is_same] at hb
    simp only [bind_ok,bind_tc_ok] at hb
    rw [← ParseRun.same hb]
  unfold isExact
  rw [cpu]
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  · rw [← ParseRun.same h]
    rw [hb] at x
    have : (S s2' == S s3') = false := by simpa using x
    rw [this]; exact ⟨rfl,rfl⟩
  have same_ : (S s2' == S s3') = true := by rw [hb] at x; simpa using x
  rw [same_]
  simp only [Bool.true_and]
  peel h with b1 h1
  have b1_ := empty_ok h1
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  · rw [← ParseRun.same h,← b1_,x]; exact ⟨rfl,rfl⟩
  rw [← b1_,Bool.eq_false_iff.mpr x]
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  · rw [← ParseRun.same h,full.mp x]; exact ⟨rfl,rfl⟩
  have dash_ : (S t).toList.contains '-' = true := by
    cases k : (S t).toList.contains '-' with
    | true => rfl
    | false => exact absurd (full.mpr k) x
  have lt : c.val < e.val := by
    rcases Nat.lt_or_eq_of_le le with l | l
    · exact l
    · exact absurd (UScalar.eq_of_val_eq l) x
  rw [dash_]
  peel h with i hi
  have i_ : i.val = c.val+1 := one (t := t) hi (by omega)
  peel h with p hp
  have v2 : S p = platformOf (S t) := by
    refine plat i p i_ ?_ x
    unfold core.str.traits.Str.index at hp
    simp only [Str.rangeIndex] at hp
    peel hp with pr hq
    unfold core.str.Str.split_at at hq
    split at hq
    · rw [← ParseRun.same hp,← ParseRun.same hq]
      show (Slice.drop t i).val = part t.val i.val e.val
      simp only [Slice.drop,part,Slice.from_val]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    · simp at hq
  rw [is_same,v2] at h
  simp only [bind_ok,bind_tc_ok] at h
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  · rw [← ParseRun.same h,x]; exact ⟨rfl,rfl⟩
  rw [Bool.eq_false_iff.mpr x]
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  swap
  · rw [← ParseRun.same h,Bool.eq_false_iff.mpr x]; exact ⟨rfl,rfl⟩
  rw [x]
  rw [is_lit _ _ _ (by decide +kernel),v2] at h
  simp only [bind_ok,bind_tc_ok] at h
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  swap
  · rw [← ParseRun.same h,Bool.eq_false_iff.mpr x]; exact ⟨rfl,rfl⟩
  rw [x]
  rw [is_lit _ _ _ (by decide +kernel)] at h
  simp only [bind_ok,bind_tc_ok] at h
  rw [← ParseRun.same h]
  exact ⟨rfl,rfl⟩

theorem wanted_ok {t install : Str} (ne : 0 < t.val.length) {want : targets.Want} {implicit : Bool} {b} (h : tree.wanted t (some want) implicit install = ok b) :
    b = (isExact (S want.cpu) (S want.platform) implicit (S t) || hasCpu (S want.cpu) (S t) && exemptName (S install)) := by
  unfold tree.wanted at h
  simp only at h
  peel h with m hm
  obtain ⟨c,e⟩ := compare_ok ne hm
  rw [← c,← e]
  rcases ParseRun.tested h with ⟨x,h⟩ | ⟨x,h⟩
  · rw [← ParseRun.same h,x]; rfl
  rw [Bool.eq_false_iff.mpr x]
  rcases ParseRun.tested h with ⟨y,h⟩ | ⟨y,h⟩
  · rw [exempt_ok] at h; rw [← ParseRun.same h,y]; rfl
  · rw [← ParseRun.same h,Bool.eq_false_iff.mpr y]; rfl

theorem two_steps {Z W : Type} {f : Node → CoreLink.Result Z} {g : Z → CoreLink.Result W} : ∀ {v : List Json} {ys zs ws}, List.Forall₂ Made v ys → ys.mapM f = .ok zs → zs.mapM g = .ok ws →
    List.Forall₂ (fun j w => ∃ n z, Made j n ∧ f n = .ok z ∧ g z = .ok w) v ws := by
  intro v ys zs ws h
  induction h generalizing zs ws with
  | nil => intro e e'; cases e; cases e'; exact .nil
  | cons a _ ih =>
    intro e e'
    obtain ⟨z,zs',e1,e2,rfl⟩ := Stub.mapM_cons_ok e
    obtain ⟨w,ws',e3,e4,rfl⟩ := Stub.mapM_cons_ok e'
    exact .cons ⟨_,_,a,e1,e3⟩ (ih e2 e4)

/-- A target has a name. -/
theorem target_named {t : Str} {w : String} {r} (e : S t = w) (h : MachoLink.Read.readTarget w = .ok r) : 0 < t.val.length ∧ (S t).toList.contains '-' = true := by
  obtain ⟨_,d⟩ := Stub.target_is h
  rw [← e] at d
  refine ⟨Nat.pos_of_ne_zero fun z => ?_,d⟩
  rw [S_toList,List.eq_nil_of_length_eq_zero z] at d
  cases d

/-- What Bald and the Lean linker compare targets with. -/
structure Linking (want : targets.Want) (link : MachoLink.Wanted) (install : Str) (st : MachoLink.Read.Stub) : Prop where
  aimed : Aimed want link
  install_ : S install = st.installName

theorem Linking.wanted {want link install st} (k : Linking want link install st) {t : Str} {w r} (e : S t = w) (h : MachoLink.Read.readTarget w = .ok r) {implicit b}
    (run : tree.wanted t (some want) implicit install = ok b) : b = st.runs link implicit r := by
  have fit : Stub.Fitting link (aim want fun _ => true) := ⟨k.aimed.cpu,k.aimed.platform⟩
  rw [wanted_ok (target_named e h).1 run,k.install_,e,Stub.runs_is fit h]
  rfl

theorem tree_applies {want link install st} (k : Linking want link install st) {implicit : Bool} {j : Json} {n : Node} (made : Made j n) {b} (h : tree.applies true j (some want) implicit install = ok b)
    {o} (lean : MachoLink.Read.readTargets n = .ok o) : b = o.all (·.any (st.runs link implicit)) := by
  unfold tree.applies at h
  simp only [ite_true] at h
  peel h with a ha
  unfold MachoLink.Read.readTargets at lean
  split at lean
  · rename_i none_
    cases lean
    have g : n.get? "targets" = none := by simpa using none_
    have := array_ok made (by decide +kernel) ha (ys := []) (by unfold Node.items; rw [g]; rfl)
    cases a with
    | none => exact (ParseRun.same h).symm
    | some v => have := (this.2 v rfl).2; rw [g] at this; cases this
  · rename_i some_
    obtain ⟨ws,e1,lean⟩ := Stub.ok_split lean
    obtain ⟨ts,e2,lean⟩ := Stub.ok_split lean
    cases lean
    unfold Node.strings at e1
    obtain ⟨ys,e0,e1⟩ := Stub.ok_split e1
    obtain ⟨a1,a2⟩ := array_ok made (by decide +kernel) ha e0
    cases a with
    | none => exact absurd (show (n.get? "targets").isNone = true by rw [(a1 rfl).2]; rfl) some_
    | some v =>
      simp only at h
      peel h with it hi
      obtain rfl := ParseRun.same hi
      unfold tree.applies_loop0 at h
      have all := two_steps (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using (a2 v rfl).1) e1 e2
      refine walk1 (v := alloc.vec.Vec.deref v) all (fun pre => pre.any (st.runs link implicit) = false) (fun (r : Bool) => r = ts.any (st.runs link implicit)) ?_ ?_ rfl h
      · intro it out nx i b
        unfold tree.applies_loop0.body at b
        simp only [nx,bind_ok,bind_tc_ok] at b
        exact ⟨_,(ParseRun.same b).symm,i.symm⟩
      · intro it it1 out pre x z post nx ⟨m,w,mx,sm,rt⟩ zs_ i b
        unfold tree.applies_loop0.body at b
        simp only [nx,bind_ok,bind_tc_ok] at b
        peel b with o1 h1
        obtain ⟨t,rfl,tz⟩ := text_ok mx h1 sm
        simp only at b
        peel b with x1 h2
        obtain ⟨it2,ap⟩ := x1
        have ap_ : it2 = it1 ∧ ap = st.runs link implicit z := by
          peel h2 with c1 h3
          have c1_ := k.wanted tz rt h3
          rcases ParseRun.tested h2 with ⟨y,h2⟩ | ⟨y,h2⟩
          · simp only [ite_true,core.option.Option.is_none,Bool.false_eq_true,ite_false] at h2
            peel h2 with c2 h4
            have c2_ := has_platform_ok (target_named tz rt).1 h4
            rw [(target_named tz rt).2] at c2_
            have h2 := ParseRun.same h2
            simp only [Prod.mk.injEq] at h2
            exact ⟨h2.1.symm,by rw [← h2.2,c2_,← c1_,y]⟩
          · have h2 := ParseRun.same h2
            simp only [Prod.mk.injEq] at h2
            exact ⟨h2.1.symm,by rw [← h2.2,← c1_,Bool.eq_false_iff.mpr y]⟩
        obtain ⟨rfl,ap_⟩ := ap_
        rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
        · refine .inr ⟨true,(ParseRun.same b).symm,?_⟩
          rw [zs_,List.any_append,List.any_cons,← ap_,y]; simp
        · refine .inl ⟨(ParseRun.same b).symm,?_⟩
          rw [List.any_append,i,List.any_cons,← ap_,Bool.eq_false_iff.mpr y]; rfl

/-! The parts of a library -/

open MachoLink.Read (For)

/-- What the Lean linker makes of an entry of exports. -/
def fiveExport (e : Node) : CoreLink.Result (For LibraryExport) := do
  let sets := ["data","text"].filterMap e.get?
  return ⟨← MachoLink.Read.readTargets e,(← sets.mapM (MachoLink.Read.namesOf jsonKeys · id)).flatten⟩

theorem mem_pick_append {α : Type} {w : MachoLink.Read.Slice → Bool} {xs : List (For α)} {z : For α} : MachoLink.Read.pick w (xs++[z]) = MachoLink.Read.pick w xs++if z.targets.all (·.any w) then z.items else [] := by
  unfold MachoLink.Read.pick
  rw [List.filter_append,List.flatMap_append,List.filter_cons,List.filter_nil]
  split <;> simp

theorem two_records {m : Node} {sets : List (List LibraryExport)} {F : Node → CoreLink.Result (List LibraryExport)} (h : (["data","text"].filterMap m.get?).mapM F = .ok sets) :
    ∃ p q, (match m.get? "data" with | some r => F r | none => .ok []) = .ok p ∧ (match m.get? "text" with | some r => F r | none => .ok []) = .ok q ∧ sets.flatten = p++q := by
  cases a : m.get? "data" <;> cases b : m.get? "text" <;> simp only [List.filterMap_cons,a,b,List.filterMap_nil] at h
  · cases h; exact ⟨[],[],rfl,rfl,rfl⟩
  · obtain ⟨y,zs,e1,e2,rfl⟩ := Stub.mapM_cons_ok h; cases e2; exact ⟨[],y,rfl,e1,by simp⟩
  · obtain ⟨y,zs,e1,e2,rfl⟩ := Stub.mapM_cons_ok h; cases e2; exact ⟨y,[],e1,rfl,by simp⟩
  · obtain ⟨y,zs,e1,e2,rfl⟩ := Stub.mapM_cons_ok h
    obtain ⟨y2,zs2,e3,e4,rfl⟩ := Stub.mapM_cons_ok e2
    cases e4
    exact ⟨y,y2,e1,e3,by simp⟩

theorem tree_exports {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) {want link install st} (k : Linking want link install st) {implicit : Bool}
    {j : Json} {n : Node} (made : Made j n) {key : String} {hl} (ascii : spelled (raw (bytes key)) = key) {a b : Lists} (h : tree.exports true keeper j (toStr key hl) (some want) implicit install keep a = ok b)
    {ys zs} (l1 : n.items key = .ok ys) (l2 : ys.mapM fiveExport = .ok zs) : More asked a b (MachoLink.Read.pick (st.runs link implicit) zs) := by
  unfold tree.exports at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made ascii ho l1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases l2
    cases ParseRun.same h
    exact .nil _ _
  | some v =>
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.exports_loop at h
    refine walk (v := alloc.vec.Vec.deref v) (s := a) (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using (a2 v rfl).1) l2)
      (fun pre (l : Lists) => More asked a l (MachoLink.Read.pick (st.runs link implicit) pre)) (fun (r : Lists) => More asked a r (MachoLink.Read.pick (st.runs link implicit) zs)) ?_ ?_ (More.nil _ _) h
    · intro it s out nx i b
      unfold tree.exports_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · intro it it1 s out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.exports_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      unfold fiveExport at sm
      obtain ⟨tg,e1,sm⟩ := Stub.ok_split sm
      obtain ⟨sets,e2,sm⟩ := Stub.ok_split sm
      cases sm
      peel b with ap hap
      have ap_ := tree_applies k mx hap e1
      rw [mem_pick_append]
      rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
      rotate_left
      · refine .inl ⟨s,(ParseRun.same b).symm,?_⟩
        rw [ite_eq_right (by rw [← ap_]; exact y),List.append_nil]; exact i
      rw [ite_eq_left (by rw [← ap_]; exact y)]
      peel b with o1 h1
      obtain ⟨b1,b2⟩ := value_ok mx (by decide +kernel) h1
      peel b with l1 h2
      peel b with o2 h3
      obtain ⟨c1,c2⟩ := value_ok mx (by decide +kernel) h3
      obtain ⟨p,q,p1,q1,same_⟩ := two_records e2
      rw [same_]
      have first : More asked s l1 p := by
        cases o1 with
        | none => rw [b1 rfl] at p1; cases p1; cases ParseRun.same h2; exact .nil _ _
        | some r =>
          obtain ⟨m',g,mr⟩ := b2 r rfl
          rw [g] at p1
          exact tree_symbols asks quiet mr h2 p1
      have second : ∃ l2, More asked l1 l2 q ∧ out = .cont (it1,l2) := by
        cases o2 with
        | none => rw [c1 rfl] at q1; cases q1; exact ⟨l1,.nil _ _,(ParseRun.same b).symm⟩
        | some r =>
          obtain ⟨m',g,mr⟩ := c2 r rfl
          rw [g] at q1
          simp only at b
          peel b with l2 h4
          exact ⟨l2,tree_symbols asks quiet mr h4 q1,(ParseRun.same b).symm⟩
      obtain ⟨l2,second,rfl⟩ := second
      exact .inl ⟨l2,rfl,i.trans (first.trans second)⟩

theorem tree_passes {want link install st} (k : Linking want link install st) {implicit : Bool} {j : Json} {n : Node} (made : Made j n) {a b : alloc.vec.Vec String}
    (h : tree.passes true j (some want) implicit install a = ok b) {zs : List (For String)} (lean : MachoLink.Read.entries n "reexported_libraries" "names" [] = .ok zs) :
    b.val.map CoreLink.named = a.val.map CoreLink.named++MachoLink.Read.pick (st.runs link implicit) zs := by
  unfold MachoLink.Read.entries at lean
  obtain ⟨ys,l1,l2⟩ := Stub.ok_split lean
  unfold tree.passes at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made (by decide +kernel) ho l1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases l2
    cases ParseRun.same h
    simp [MachoLink.Read.pick]
  | some v =>
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.passes_loop at h
    refine walk (v := alloc.vec.Vec.deref v) (s := a) (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using (a2 v rfl).1) l2)
      (fun pre (l : alloc.vec.Vec String) => l.val.map CoreLink.named = a.val.map CoreLink.named++MachoLink.Read.pick (st.runs link implicit) pre)
      (fun (r : alloc.vec.Vec String) => r.val.map CoreLink.named = a.val.map CoreLink.named++MachoLink.Read.pick (st.runs link implicit) zs) ?_ ?_ (by simp [MachoLink.Read.pick]) h
    · intro it s out nx i b
      unfold tree.passes_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · intro it it1 s out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.passes_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      simp only [List.isEmpty_nil,ite_true] at sm
      obtain ⟨tg,e1,sm⟩ := Stub.ok_split sm
      obtain ⟨ws,e2,sm⟩ := Stub.ok_split sm
      cases sm
      peel b with ap hap
      have ap_ := tree_applies k mx hap e1
      rw [mem_pick_append]
      rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
      rotate_left
      · refine .inl ⟨s,(ParseRun.same b).symm,?_⟩
        rw [ite_eq_right (by rw [← ap_]; exact y),List.append_nil]; exact i
      rw [ite_eq_left (by rw [← ap_]; exact y)]
      peel b with s1 h1
      refine .inl ⟨s1,(ParseRun.same b).symm,?_⟩
      rw [tree_strings mx (by decide +kernel) h1 e2,i,List.append_assoc]

theorem targets_list {j : Json} {n : Node} (made : Made j n) {hl} {o} (h : tree.array j (toStr "targets" hl) = ok o) {tg} (lean : MachoLink.Read.readTargets n = .ok tg) :
    o = none ∧ tg = none ∨ ∃ v ts, o = some v ∧ tg = some ts ∧ v.val.length = ts.length := by
  unfold MachoLink.Read.readTargets at lean
  split at lean
  · rename_i none_
    cases lean
    have g : n.get? "targets" = none := by simpa using none_
    have := array_ok made (by decide +kernel) h (ys := []) (by unfold Node.items; rw [g]; rfl)
    cases o with
    | none => exact .inl ⟨rfl,rfl⟩
    | some v => have := (this.2 v rfl).2; rw [g] at this; cases this
  · rename_i some_
    obtain ⟨ws,e1,lean⟩ := Stub.ok_split lean
    obtain ⟨ts,e2,lean⟩ := Stub.ok_split lean
    cases lean
    unfold Node.strings at e1
    obtain ⟨ys,e0,e1⟩ := Stub.ok_split e1
    obtain ⟨a1,a2⟩ := array_ok made (by decide +kernel) h e0
    cases o with
    | none => exact absurd (show (n.get? "targets").isNone = true by rw [(a1 rfl).2]; rfl) some_
    | some v => exact .inr ⟨v,ts,rfl,rfl,(two_steps (a2 v rfl).1 e1 e2).length_eq⟩

/-- What the Lean linker makes of a parent umbrella. -/
def fiveUmbrella (e : Node) : CoreLink.Result (For String) := do
  let some u := e.get? "umbrella" | throw "missing umbrella"
  return ⟨← MachoLink.Read.readTargets e,[← u.string "umbrella"]⟩

/-- What the Lean linker takes from entries for any target. -/
def anyone_ (zs : List (For String)) : List String := (zs.filter fun x => x.targets.all (!·.isEmpty)).flatMap (·.items)

theorem tree_clients {j : Json} {n : Node} (made : Made j n) {wanted : Bool} {a b : alloc.vec.Vec String} {limited} (h : tree.clients j wanted a = ok (limited,b))
    {zs : List (For String)} (lean : MachoLink.Read.entries n "allowable_clients" "clients" [] = .ok zs) :
    b.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ zs else []) ∧ (anyone_ zs ≠ [] → limited = true) := by
  unfold MachoLink.Read.entries at lean
  obtain ⟨ys,l1,l2⟩ := Stub.ok_split lean
  unfold tree.clients at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made (by decide +kernel) ho l1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases l2
    have h := ParseRun.same h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [anyone_]
  | some v =>
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.clients_loop at h
    have append_ (pre : List (For String)) (z) : anyone_ (pre++[z]) = anyone_ pre++if z.targets.all (!·.isEmpty) then z.items else [] := by
      unfold anyone_; rw [List.filter_append,List.flatMap_append,List.filter_cons,List.filter_nil]; split <;> simp
    refine walk (v := alloc.vec.Vec.deref v) (s := (a,false)) (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using (a2 v rfl).1) l2)
      (fun pre (l : alloc.vec.Vec String × Bool) => l.1.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ pre else []) ∧ (anyone_ pre ≠ [] → l.2 = true))
      (fun (r : Bool × alloc.vec.Vec String) => r.2.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ zs else []) ∧ (anyone_ zs ≠ [] → r.1 = true)) ?_ ?_ (by simp [anyone_]) h
    · rintro it ⟨s1,s2⟩ out nx i b
      unfold tree.clients_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · rintro it it1 ⟨s1,s2⟩ out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.clients_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      simp only [List.isEmpty_nil,ite_true] at sm
      obtain ⟨tg,e1,sm⟩ := Stub.ok_split sm
      obtain ⟨ws,e2,sm⟩ := Stub.ok_split sm
      cases sm
      rw [append_]
      -- An entry that counts.
      have counts_ {hl} (b : (if wanted then do
            let names2 ← tree.strings x (toStr "clients" hl) s1
            ok (cont (it1,names2,true))
          else ok (cont (it1,s1,true))) = ok out) : ∃ s', out = .cont (it1,s') ∧ s'.1.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ pre++ws else []) ∧ s'.2 = true := by
        rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
        · peel b with s3 h1
          refine ⟨(s3,true),(ParseRun.same b).symm,?_,rfl⟩
          have := i.1
          rw [ite_eq_left y] at this ⊢
          rw [tree_strings mx (by decide +kernel) h1 e2]
          show s1.val.map _++ws = _
          rw [show s1.val.map CoreLink.named = _ from this,List.append_assoc]
        · refine ⟨(s1,true),(ParseRun.same b).symm,?_,rfl⟩
          have := i.1
          rw [ite_eq_right y] at this ⊢
          exact this
      have done_ (c : ∃ s', out = .cont (it1,s') ∧ s'.1.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ pre++ws else []) ∧ s'.2 = true) :
          (∃ s', out = .cont (it1,s') ∧ s'.1.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ pre++ws else []) ∧ (anyone_ pre++ws ≠ [] → s'.2 = true)) ∨
          ∃ r, out = .done r ∧ r.2.val.map CoreLink.named = a.val.map CoreLink.named++(if wanted then anyone_ zs else []) ∧ (anyone_ zs ≠ [] → r.1 = true) := by
        obtain ⟨s',c1,c2,c3⟩ := c
        exact .inl ⟨s',c1,c2,fun _ => c3⟩
      peel b with o1 h1
      rcases targets_list mx h1 e1 with ⟨rfl,rfl⟩ | ⟨w,ts,rfl,rfl,len⟩
      · exact done_ (counts_ b)
      · simp only at b
        peel b with em he
        have em_ : em = ts.isEmpty := by
          have := ParseRun.same he
          rw [← this]
          show decide (w.length = 0) = _
          rw [show w.length = ts.length from len]
          cases ts <;> simp
        rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
        · refine .inl ⟨_,(ParseRun.same b).symm,?_⟩
          rw [em_] at y
          simp only [Option.all_some,y,Bool.not_true,Bool.false_eq_true,ite_false,List.append_nil]
          exact i
        · rw [em_] at y
          simp only [Option.all_some,Bool.eq_false_iff.mpr y]
          exact done_ (counts_ b)

theorem tree_umbrella {want link install st} (k : Linking want link install st) {implicit : Bool} {j : Json} {n : Node} (made : Made j n) {b : Option String}
    (h : tree.umbrella true j (some want) implicit install = ok b) {ys} {zs : List (For String)} (l1 : n.items "parent_umbrellas" = .ok ys) (l2 : ys.mapM fiveUmbrella = .ok zs) :
    b.map CoreLink.named = (MachoLink.Read.pick (st.runs link implicit) zs).head? := by
  unfold tree.umbrella at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made (by decide +kernel) ho l1
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨v,rfl,rfl⟩ | ⟨rfl,rfl⟩
  rotate_left
  · obtain ⟨rfl,_⟩ := a1 rfl
    cases l2
    have h : ok (none : Option String) = ok b := by simpa [core.option.FromResidual.from_residual] using h
    cases ParseRun.same h
    rfl
  simp only at h
  peel h with it hi
  obtain rfl := ParseRun.same hi
  unfold tree.umbrella_loop at h
  refine walk1 (v := alloc.vec.Vec.deref v) (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using (a2 v rfl).1) l2)
    (fun pre => MachoLink.Read.pick (st.runs link implicit) pre = []) (fun (r : Option String) => r.map CoreLink.named = (MachoLink.Read.pick (st.runs link implicit) zs).head?) ?_ ?_ rfl h
  · intro it out nx i b
    unfold tree.umbrella_loop.body at b
    simp only [nx,bind_ok,bind_tc_ok] at b
    exact ⟨_,(ParseRun.same b).symm,by rw [i]; rfl⟩
  · intro it it1 out pre x z post nx ⟨m,mx,sm⟩ zs_ i b
    unfold tree.umbrella_loop.body at b
    simp only [nx,bind_ok,bind_tc_ok] at b
    unfold fiveUmbrella at sm
    cases g : m.get? "umbrella" with
    | none => simp only [g] at sm; cases sm
    | some u =>
    simp only [g] at sm
    obtain ⟨tg,e1,sm⟩ := Stub.ok_split sm
    obtain ⟨w,e2,sm⟩ := Stub.ok_split sm
    cases sm
    peel b with ap hap
    have ap_ := tree_applies k mx hap e1
    rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
    rotate_left
    · refine .inl ⟨(ParseRun.same b).symm,?_⟩
      rw [mem_pick_append,i,ite_eq_right (by rw [← ap_]; exact y)]; rfl
    peel b with o1 h1
    obtain ⟨t,rfl,tz⟩ := (string_ok mx (by decide +kernel) h1).2 _ _ _ g e2
    simp only at b
    peel b with s1 h2
    refine .inr ⟨_,(ParseRun.same b).symm,?_⟩
    have all : MachoLink.Read.pick (st.runs link implicit) zs = w::MachoLink.Read.pick (st.runs link implicit) post := by
      rw [zs_]
      unfold MachoLink.Read.pick at i ⊢
      rw [List.filter_append,List.flatMap_append,i,List.filter_cons,ite_eq_left (by rw [← ap_]; exact y)]
      rfl
    rw [all,Option.map_some,owned_ok h2]
    exact congrArg some tz

/-- What the Lean linker makes of one target of a library. -/
def fiveTarget (e : Node) : CoreLink.Result (MachoLink.Read.Slice × Nat) := do
  let some t := e.get? "target" | throw "missing target"
  let minimum ← match e.get? "min_deployment" with
    | some v => MachoLink.Read.readVersion (← v.string "min_deployment")
    | none => pure 0
  return (← MachoLink.Read.readTarget (← t.string "target"),minimum)

theorem tree_serves {want link install st} (k : Linking want link install st) {implicit : Bool} {j : Json} {n : Node} (made : Made j n) {b}
    (h : tree.serves true j (some want) implicit install = ok b) {ys zs} (l1 : n.items "target_info" = .ok ys) (l2 : ys.mapM fiveTarget = .ok zs) : b = zs.any (st.runs link implicit ·.1) := by
  unfold tree.serves at h
  peel h with o ho
  obtain ⟨a1,a2⟩ := array_ok made (by decide +kernel) ho l1
  cases o with
  | none =>
    obtain ⟨rfl,_⟩ := a1 rfl
    cases l2
    exact (ParseRun.same h).symm
  | some v =>
    simp only at h
    peel h with it hi
    obtain rfl := ParseRun.same hi
    unfold tree.serves_loop at h
    refine walk (v := alloc.vec.Vec.deref v) (s := false) (each_ (show List.Forall₂ Made (alloc.vec.Vec.deref v).val ys by simpa [alloc.vec.Vec.deref] using (a2 v rfl).1) l2)
      (fun pre (l : Bool) => l = pre.any (st.runs link implicit ·.1)) (fun (r : Bool) => r = zs.any (st.runs link implicit ·.1)) ?_ ?_ rfl h
    · intro it s out nx i b
      unfold tree.serves_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      exact ⟨_,(ParseRun.same b).symm,i⟩
    · intro it it1 s out pre x z post nx ⟨m,mx,sm⟩ _ i b
      unfold tree.serves_loop.body at b
      simp only [nx,bind_ok,bind_tc_ok] at b
      unfold fiveTarget at sm
      cases g : m.get? "target" with
      | none => simp only [g] at sm; cases sm
      | some u =>
      simp only [g] at sm
      obtain ⟨w,e2,e3⟩ : ∃ w, u.string "target" = .ok w ∧ MachoLink.Read.readTarget w = .ok z.1 := by
        split at sm
        · obtain ⟨_,_,sm⟩ := Stub.ok_split sm
          obtain ⟨_,_,sm⟩ := Stub.ok_split sm
          obtain ⟨w,e2,sm⟩ := Stub.ok_split sm
          obtain ⟨tg,e3,sm⟩ := Stub.ok_split sm
          cases sm; exact ⟨w,e2,e3⟩
        · obtain ⟨_,_,sm⟩ := Stub.ok_split sm
          obtain ⟨w,e2,sm⟩ := Stub.ok_split sm
          obtain ⟨tg,e3,sm⟩ := Stub.ok_split sm
          cases sm; exact ⟨w,e2,e3⟩
      peel b with o1 h1
      obtain ⟨t,rfl,tz⟩ := (string_ok mx (by decide +kernel) h1).2 _ _ _ g e2
      simp only at b
      rw [List.any_append,← i]
      rcases ParseRun.tested b with ⟨y,b⟩ | ⟨y,b⟩
      · exact .inl ⟨true,(ParseRun.same b).symm,by rw [y]; rfl⟩
      · peel b with l1 h2
        refine .inl ⟨l1,(ParseRun.same b).symm,?_⟩
        rw [k.wanted tz e3 h2,Bool.eq_false_iff.mpr y]; simp

end bald_macho_tbd_lines
