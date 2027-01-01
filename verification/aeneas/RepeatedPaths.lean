import InputCacheIndex
import Straight

/-! A walk over rows keeps the place of the last row with each path. Its pairs
drop the earlier rows and adjust the kept row once. A table is a list of
places, and a lookup gives a place with the same hash and path. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result
open bald_input_cache_index
namespace RepeatedPaths

abbrev Row (V : Type) := Option (Slice Std.U8 × V)
abbrev Table := hashbrown_1.table.HashTable (Std.U64 × Std.U32) allocator_api2.stable.alloc.global.Global

variable {V : Type}

/-- The path of a row, if the row is not left out. -/
def path (E : List (Row V)) (i : Nat) : Option (List Std.U8) := (E[i]?).bind fun r => r.map (·.1.val)

private theorem all_equal : ∀ a b : List Std.U8, a.length = b.length →
    List.allM (fun (x,y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (!b)) (List.zip a b) = ok (decide (a = b))
  | [],[],_ => rfl
  | x :: a,y :: b,h => by
    have rest := all_equal a b (by simpa using h)
    have head : (do let b ← core.cmp.PartialEqU8.ne x y; ok (!b) : Result Bool) = ok (decide (x = y)) := by
      by_cases e : x = y
      · subst e; simp [core.cmp.PartialEqU8]
      · have : ¬ x.val = y.val := fun k => e (UScalar.eq_of_val_eq k)
        simp [core.cmp.PartialEqU8,e,this]
    rw [List.zip_cons_cons,List.allM]
    refine (Straight.pass head _).trans ?_
    by_cases e : x = y
    · simp only [e,decide_true]; exact rest.trans (by simp)
    · simp [e]; rfl
  | [],_ :: _,h => by simp at h
  | _ :: _,[],h => by simp at h

private theorem paths_equal (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  by_cases h : a.val.length = b.val.length
  · rw [ite_eq_left (show a.length = b.length from h)]; simpa using all_equal a.val b.val h
  · rw [ite_eq_right (show ¬ a.length = b.length from h),decide_eq_false fun e => h (by rw [e])]

theorem same_exact (E : Slice (Row V)) (a b : Std.Usize) (ha : a.val < E.val.length) (hb : b.val < E.val.length) :
    same_path E a b = ok (decide (path E.val a.val ≠ none ∧ path E.val a.val = path E.val b.val)) := by
  obtain ⟨x,rx,ex⟩ := Straight.result (Slice.index_usize_spec E a (by exact ha))
  obtain ⟨y,ry,ey⟩ := Straight.result (Slice.index_usize_spec E b (by exact hb))
  have px : path E.val a.val = x.map (·.1.val) := by rw [path,List.getElem?_eq_getElem ha,Option.bind_some,ex]
  have py : path E.val b.val = y.map (·.1.val) := by rw [path,List.getElem?_eq_getElem hb,Option.bind_some,ey]
  rw [px,py]
  unfold same_path
  simp only [rx,ry,bind_ok,bind_tc_ok]
  rcases x with _ | ⟨p,v⟩
  · simp
  · rcases y with _ | ⟨q,w⟩
    · simp
    · simp only [paths_equal,Option.map_some]; simp

/-- What a lookup does: the first entry with this hash that passes, and a way to change its place. -/
theorem find_exact {T0 : Type} (I : core.ops.function.Fn T0 Std.U32 Bool) (t : Table) (hash : Std.U64) (same : T0) (g : Std.U32 → Bool)
    (pure_ : ∀ e ∈ t, I.call same e.2 = ok (g e.2)) :
    ∃ r back, find_place I t hash same = ok (r,back) ∧
      ((r = none ∧ back none = t ∧ ∀ e ∈ t, ¬ (e.1 = hash ∧ g e.2 = true)) ∨
        ∃ l e w, t = l ++ e :: w ∧ e.1 = hash ∧ g e.2 = true ∧ r = some e.2 ∧ ∀ q, back (some q) = l ++ (hash,q) :: w) := by
  have go : ∀ (u : List (Std.U64 × Std.U32)) (k : Nat), (∀ e ∈ u, I.call same e.2 = ok (g e.2)) →
      ∃ r, (u.zipIdx k).foldr (fun (e,i) rest => do
          let hit ← if e.1 = hash then I.call same e.2 else ok false
          if hit then ok (some (e.2,i)) else rest) (ok none) = ok r ∧
        ((r = none ∧ ∀ e ∈ u, ¬ (e.1 = hash ∧ g e.2 = true)) ∨
          ∃ l e w, u = l ++ e :: w ∧ e.1 = hash ∧ g e.2 = true ∧ r = some (e.2,k + l.length)) := by
    intro u
    induction u with
    | nil => exact fun k _ => ⟨none,rfl,.inl ⟨rfl,by simp⟩⟩
    | cons e u ih =>
      intro k p
      obtain ⟨r,run,spec⟩ := ih (k + 1) fun x hx => p x (by simp [hx])
      have hit : (if e.1 = hash then I.call same e.2 else ok false : Result Bool) = ok (decide (e.1 = hash ∧ g e.2 = true)) := by
        by_cases c : e.1 = hash
        · rw [ite_eq_left c,p e (by simp)]; simp [c]
        · rw [ite_eq_right c]; simp [c]
      rw [List.zipIdx_cons,List.foldr_cons,run]
      dsimp only
      rw [hit,bind_ok]
      by_cases c : e.1 = hash ∧ g e.2 = true
      · exact ⟨some (e.2,k),by simp only [c,and_self,decide_true,ite_true],.inr ⟨[],e,u,rfl,c.1,c.2,rfl⟩⟩
      · refine ⟨r,by simp only [c,decide_false,Bool.false_eq_true,ite_false],?_⟩
        rcases spec with ⟨rfl,no⟩ | ⟨l,x,w,rfl,a,b,rfl⟩
        · refine .inl ⟨rfl,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact c
          · exact no x hx
        · exact .inr ⟨e :: l,x,w,rfl,a,b,by simp only [List.length_cons]; congr 2; omega⟩
  obtain ⟨r,run,spec⟩ := go t 0 pure_
  unfold find_place
  rw [run,bind_ok]
  rcases spec with ⟨rfl,no⟩ | ⟨l,e,w,rfl,a,b,rfl⟩
  · exact ⟨_,_,rfl,.inl ⟨rfl,rfl,no⟩⟩
  · refine ⟨_,_,rfl,.inr ⟨l,e,w,rfl,a,b,rfl,fun q => ?_⟩⟩
    simp

/-- Drop the row at the first place and adjust the one at the second. -/
def swap {T : Type} (f : T → T) (E : List (Option T)) (p : Nat × Nat) : List (Option T) :=
  (E.set p.1 none).modify p.2 (·.map f)

/-- `replace` gives the later row, and storing its new value finishes the exchange. -/
theorem replace_exact {T : Type} (E : Slice (Option T)) (a b : Std.Usize) (ha : a.val < E.val.length) (hb : b.val < E.val.length) (f : T → T) :
    ∃ r back, bald_input_cache_index.replace E a b = ok (r,back) ∧ (back (r.map f)).val = swap f E.val (a.val,b.val) := by
  obtain ⟨⟨o,b1⟩,cut,eo,eb⟩ := Straight.result (Slice.index_mut_usize_spec E a (by exact ha))
  have same : b1 o = E := by rw [eb,eo]; exact Slice.ext _ _ (by simp)
  obtain ⟨E2,up,e2⟩ := Straight.result (Slice.update_spec E a none (by exact ha))
  have e2 : E2.val = E.val.set a.val none := by rw [e2]; simp
  have hb' : b.val < E2.val.length := by rw [e2,List.length_set]; exact hb
  obtain ⟨⟨x,b2⟩,cut',ex,eb'⟩ := Straight.result (Slice.index_mut_usize_spec E2 b (by exact hb'))
  unfold bald_input_cache_index.replace
  simp only [cut,same,up,cut',uncurry,bind_ok,bind_tc_ok]
  have done_ : (b2 (x.map f)).val = swap f E.val (a.val,b.val) := by
    rw [eb',ex]
    unfold swap
    rw [← e2,List.modify_eq_set_getElem?]
    simp [List.getElem?_eq_getElem hb']
  cases x with
  | none => exact ⟨none,_,Straight.pass rfl _,done_⟩
  | some x => exact ⟨some x,_,Straight.pass rfl _,done_⟩

open Classical in
/-- The rows after the pairs of the rows in `done` were exchanged. -/
def Settled (f : V → V) (E : List (Row V)) (done : List Nat) (G : List (Row V)) : Prop :=
  G.length = E.length ∧ ∀ i, G[i]? = if i ∈ done ∧ path E i ≠ none then
      if ∃ k ∈ done, i < k ∧ path E k = path E i then some none
      else if ∃ k ∈ done, k < i ∧ path E k = path E i then (E[i]?).map (·.map fun r => (r.1,f r.2)) else E[i]?
    else E[i]?

/-- The table has one place for each path among the rows in `done`: that of the last such row. -/
def Kept (E : List (Row V)) (hash : Nat → Std.U64) (done : List Nat) (t : Table) : Prop :=
  (List.map (fun e => e.2.val) t).Nodup ∧
  (∀ e ∈ t, e.2.val ∈ done ∧ path E e.2.val ≠ none ∧ e.1 = hash e.2.val ∧ ∀ k ∈ done, path E k = path E e.2.val → k ≤ e.2.val) ∧
  ∀ i ∈ done, path E i ≠ none → ∃ e ∈ t, path E e.2.val = path E i

def pairs (R : alloc.vec.Vec (Std.Usize × Std.Usize)) : List (Nat × Nat) := R.val.map fun p => (p.1.val,p.2.val)

def value (f : V → V) (r : Slice Std.U8 × V) : Slice Std.U8 × V := (r.1,f r.2)

private theorem skipped (f : V → V) (E G : List (Row V)) (done : List Nat) (n : Nat) (none_ : path E n = none) (s : Settled f E done G) :
    Settled f E (done ++ [n]) G := by
  refine ⟨s.1,fun i => ?_⟩
  rw [s.2 i]
  by_cases c : path E i = none
  · simp [c]
  · have ne : i ≠ n := fun e => c (e ▸ none_)
    have a : (∃ k ∈ done ++ [n], i < k ∧ path E k = path E i) ↔ ∃ k ∈ done, i < k ∧ path E k = path E i := by
      constructor
      · rintro ⟨k,h,x,y⟩
        rcases List.mem_append.mp h with h | h
        · exact ⟨k,h,x,y⟩
        · rw [List.mem_singleton.mp h,none_] at y; exact absurd y.symm c
      · rintro ⟨k,h,x⟩; exact ⟨k,by simp [h],x⟩
    have b : (∃ k ∈ done ++ [n], k < i ∧ path E k = path E i) ↔ ∃ k ∈ done, k < i ∧ path E k = path E i := by
      constructor
      · rintro ⟨k,h,x,y⟩
        rcases List.mem_append.mp h with h | h
        · exact ⟨k,h,x,y⟩
        · rw [List.mem_singleton.mp h,none_] at y; exact absurd y.symm c
      · rintro ⟨k,h,x⟩; exact ⟨k,by simp [h],x⟩
    simp only [a,b]
    simp only [List.mem_append,List.mem_singleton,ne,or_false]

private theorem fresh (f : V → V) (E G : List (Row V)) (done : List Nat) (n : Nat) (last : ∀ k ∈ done, k < n)
    (new : ∀ k ∈ done, path E k ≠ path E n) (s : Settled f E done G) : Settled f E (done ++ [n]) G := by
  refine ⟨s.1,fun i => ?_⟩
  rw [s.2 i]
  by_cases e : i = n
  · subst e
    have a : ¬ i ∈ done := fun h => absurd (last i h) (Nat.lt_irrefl _)
    have b : ¬ ∃ k ∈ done ++ [i], i < k ∧ path E k = path E i := by
      rintro ⟨k,h,x,y⟩
      rcases List.mem_append.mp h with h | h
      · exact new k h y
      · rw [List.mem_singleton.mp h] at x; omega
    have c : ¬ ∃ k ∈ done ++ [i], k < i ∧ path E k = path E i := by
      rintro ⟨k,h,x,y⟩
      rcases List.mem_append.mp h with h | h
      · exact new k h y
      · rw [List.mem_singleton.mp h] at x; omega
    simp only [a,b,c,false_and,ite_false,ite_self]
  · by_cases m : i ∈ done
    · have a : (∃ k ∈ done ++ [n], i < k ∧ path E k = path E i) ↔ ∃ k ∈ done, i < k ∧ path E k = path E i := by
        constructor
        · rintro ⟨k,h,x,y⟩
          rcases List.mem_append.mp h with h | h
          · exact ⟨k,h,x,y⟩
          · rw [List.mem_singleton.mp h] at y; exact absurd y.symm (new i m)
        · rintro ⟨k,h,x⟩; exact ⟨k,by simp [h],x⟩
      have b : (∃ k ∈ done ++ [n], k < i ∧ path E k = path E i) ↔ ∃ k ∈ done, k < i ∧ path E k = path E i := by
        constructor
        · rintro ⟨k,h,x,y⟩
          rcases List.mem_append.mp h with h | h
          · exact ⟨k,h,x,y⟩
          · have := last i m; rw [List.mem_singleton.mp h] at x; omega
        · rintro ⟨k,h,x⟩; exact ⟨k,by simp [h],x⟩
      simp only [a,b]
      simp only [List.mem_append,List.mem_singleton,e,or_false]
    · rw [ite_eq_right (fun h => m h.1),ite_eq_right (fun h => m (by simpa [e] using h.1))]

private theorem repeated (f : V → V) (E G : List (Row V)) (done : List Nat) (n j : Nat) (last : ∀ k ∈ done, k < n) (room : n < E.length)
    (mem : j ∈ done) (some_ : path E n ≠ none) (same : path E j = path E n) (top : ∀ k ∈ done, path E k = path E n → k ≤ j)
    (s : Settled f E done G) : Settled f E (done ++ [n]) (swap (value f) G (j,n)) := by
  have jn := last j mem
  refine ⟨by simp [swap,s.1],fun i => ?_⟩
  unfold swap
  rw [List.getElem?_modify,List.getElem?_set]
  dsimp only
  by_cases e : i = n
  · subst e
    have a : ¬ i ∈ done := fun h => absurd (last i h) (Nat.lt_irrefl _)
    have b : ¬ ∃ k ∈ done ++ [i], i < k ∧ path E k = path E i := by
      rintro ⟨k,h,x,y⟩
      rcases List.mem_append.mp h with h | h
      · have := last k h; omega
      · rw [List.mem_singleton.mp h] at x; omega
    have c : ∃ k ∈ done ++ [i], k < i ∧ path E k = path E i := ⟨j,by simp [mem],jn,same⟩
    have d : i ∈ done ++ [i] ∧ path E i ≠ none := ⟨by simp,some_⟩
    rw [ite_eq_left d,ite_eq_right b,ite_eq_left c,ite_eq_right (show ¬ j = i by omega),s.2 i,ite_eq_right (fun h => a h.1)]
    simp only [ite_true]
    cases E[i]? <;> rfl
  · have e' : ¬ n = i := fun h => e h.symm
    simp only [e',ite_false,id_map']
    by_cases ij : j = i
    · subst ij
      have a : ∃ k ∈ done ++ [n], j < k ∧ path E k = path E j := ⟨n,by simp,jn,same.symm⟩
      have d : j ∈ done ++ [n] ∧ path E j ≠ none := ⟨by simp [mem],same ▸ some_⟩
      rw [ite_eq_left d,ite_eq_left a]
      simp [s.1,show j < E.length by omega]
    · rw [ite_eq_right ij,s.2 i]
      by_cases m : i ∈ done
      · have a : (∃ k ∈ done ++ [n], i < k ∧ path E k = path E i) ↔ ∃ k ∈ done, i < k ∧ path E k = path E i := by
          constructor
          · rintro ⟨k,h,x,y⟩
            rcases List.mem_append.mp h with h | h
            · exact ⟨k,h,x,y⟩
            · rw [List.mem_singleton.mp h] at y
              have := top i m y.symm
              exact ⟨j,mem,by omega,same.trans y⟩
          · rintro ⟨k,h,x⟩; exact ⟨k,by simp [h],x⟩
        have b : (∃ k ∈ done ++ [n], k < i ∧ path E k = path E i) ↔ ∃ k ∈ done, k < i ∧ path E k = path E i := by
          constructor
          · rintro ⟨k,h,x,y⟩
            rcases List.mem_append.mp h with h | h
            · exact ⟨k,h,x,y⟩
            · have := last i m; rw [List.mem_singleton.mp h] at x; omega
          · rintro ⟨k,h,x⟩; exact ⟨k,by simp [h],x⟩
        simp only [a,b]
        simp only [List.mem_append,List.mem_singleton,e,or_false]
      · rw [ite_eq_right (fun h => m h.1),ite_eq_right (fun h => m (by simpa [e] using h.1))]

/-- One row: its place enters the table, and a repeat of its path is noted. -/
theorem index_exact (E : Slice (Row V)) (hash : Nat → Std.U64) (H : List Std.U8 → Std.U64)
    (coded : ∀ i, i < E.val.length → hash i = (path E.val i).elim 0#u64 H) (small : E.val.length ≤ 2 ^ 32)
    (n : Std.Usize) (room : n.val < E.val.length) (t : Table) (R : alloc.vec.Vec (Std.Usize × Std.Usize)) (done : List Nat)
    (last : ∀ k ∈ done, k < n.val) (kept : Kept E.val hash done t) (few : R.val.length ≤ n.val)
    (settled : ∀ f, Settled f E.val done ((pairs R).foldl (swap (value f)) E.val)) :
    ∃ t' R', index_row E (hash n.val) n t R = ok (.Ok (),t',R') ∧ Kept E.val hash (done ++ [n.val]) t' ∧ R'.val.length ≤ n.val + 1 ∧
      ∀ f, Settled f E.val (done ++ [n.val]) ((pairs R').foldl (swap (value f)) E.val) := by
  obtain ⟨row,get,er⟩ := Straight.result (Slice.index_usize_spec E n (by exact room))
  have pr : path E.val n.val = row.map (·.1.val) := by rw [path,List.getElem?_eq_getElem room,Option.bind_some,er]
  have cap := E.property
  by_cases left : path E.val n.val = none
  · have zero : hash n.val = 0#u64 := by rw [coded _ room,left]; rfl
    have gone : row = none := by rw [pr] at left; simpa using left
    subst gone
    refine ⟨t,R,?_,?_,by omega,fun f => skipped f _ _ _ _ left (settled f)⟩
    · unfold index_row
      rw [ite_eq_left zero]
      simp [get,core.option.Option.is_none]
    · obtain ⟨a,b,c⟩ := kept
      refine ⟨a,fun e he => ?_,fun i hi p => ?_⟩
      · obtain ⟨m,p,x,y⟩ := b e he
        refine ⟨by simp [m],p,x,fun k hk q => ?_⟩
        rcases List.mem_append.mp hk with hk | hk
        · exact y k hk q
        · rw [List.mem_singleton.mp hk,left] at q; exact absurd q.symm p
      · rcases List.mem_append.mp hi with hi | hi
        · exact c i hi p
        · rw [List.mem_singleton.mp hi] at p; exact absurd left p
  · obtain ⟨w,rfl⟩ : ∃ w, row = some w := by
      cases row with
      | none => rw [pr] at left; exact absurd rfl left
      | some w => exact ⟨w,rfl⟩
    have fits : n.val ≤ UScalar.max .U32 := by have : UScalar.max .U32 = 2 ^ 32 - 1 := by scalar_tac
                                               omega
    have conv : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok (UScalar.cast .U32 n)) := by
      unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
      exact ite_eq_left fits
    have place : (UScalar.cast .U32 n : Std.U32).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change n.val < 2 ^ 32; omega)
    obtain ⟨nodup,rows,all⟩ := kept
    have wide (q : Std.U32) : (UScalar.cast .Usize q : Std.Usize).val = q.val := U32.cast_Usize_val_eq q
    let g : Std.U32 → Bool := fun q => decide (path E.val q.val ≠ none ∧ path E.val q.val = path E.val n.val)
    have calls : ∀ e ∈ t, (index_row.closure_1.Insts.CoreOpsFunctionFnTupleU32Bool V).call (E,n) e.2 = ok (g e.2) := by
      intro e he
      have := last _ (rows e he).1
      have h := same_exact E (UScalar.cast .Usize e.2) n (by rw [wide]; omega) room
      rw [wide] at h
      exact (Straight.pass rfl _).trans h
    obtain ⟨r,back,find,spec⟩ := find_exact (index_row.closure_1.Insts.CoreOpsFunctionFnTupleU32Bool V) t (hash n.val) (E,n) g calls
    have code : ∀ i, i < E.val.length → path E.val i = path E.val n.val → hash i = hash n.val := fun i hi p => by rw [coded i hi,coded _ room,p]
    rcases spec with ⟨rfl,keep,no⟩ | ⟨l,e,u,split,same,hit,rfl,put⟩
    · have new : ∀ k ∈ done, path E.val k ≠ path E.val n.val := by
        intro k hk p
        obtain ⟨e,he,q⟩ := all k hk (p ▸ left)
        obtain ⟨m,x,y,_⟩ := rows e he
        exact no e he ⟨by rw [y]; exact code _ (by have := last _ m; omega) (q.trans p),decide_eq_true ⟨x,q.trans p⟩⟩
      refine ⟨(hash n.val,UScalar.cast .U32 n) :: t,R,?_,?_,by omega,fun f => fresh f _ _ _ _ last new (settled f)⟩
      · unfold index_row
        by_cases z : hash n.val = 0#u64
        · rw [ite_eq_left z]
          simp only [get,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,conv,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,find,keep,add_place,
            uncurry,bind_ok,bind_tc_ok]
        · rw [ite_eq_right z]
          simp only [conv,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,find,keep,add_place,uncurry,bind_ok,bind_tc_ok]
      · refine ⟨?_,?_,?_⟩
        · rw [List.map_cons,List.nodup_cons]
          refine ⟨fun h => ?_,nodup⟩
          obtain ⟨e,he,q⟩ := List.mem_map.mp h
          have := last _ (rows e he).1
          rw [place] at q; omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · rw [place]
            refine ⟨by simp,left,rfl,fun k hk _ => ?_⟩
            rcases List.mem_append.mp hk with hk | hk
            · exact (last k hk).le
            · exact (List.mem_singleton.mp hk).le
          · obtain ⟨m,p,x,y⟩ := rows e he
            refine ⟨by simp [m],p,x,fun k hk q => ?_⟩
            rcases List.mem_append.mp hk with hk | hk
            · exact y k hk q
            · rw [List.mem_singleton.mp hk] at q; exact absurd q.symm (new _ m)
        · intro i hi p
          rcases List.mem_append.mp hi with hi | hi
          · obtain ⟨e,he,q⟩ := all i hi p; exact ⟨e,List.mem_cons_of_mem _ he,q⟩
          · exact ⟨_,List.mem_cons_self,by rw [place,List.mem_singleton.mp hi]⟩
    · obtain ⟨some_,eq⟩ := of_decide_eq_true hit
      have he : e ∈ t := by rw [split]; simp
      obtain ⟨mem,_,_,top⟩ := rows e he
      have before := last _ mem
      obtain ⟨R',push,eR⟩ := Straight.result (alloc.vec.Vec.push_spec R (UScalar.cast .Usize e.2,n) (by scalar_tac))
      have ep : pairs R' = pairs R ++ [(e.2.val,n.val)] := by
        have : R'.val = R.val ++ [(UScalar.cast .Usize e.2,n)] := eR
        rw [pairs,this,List.map_append]; simp only [List.map_cons,List.map_nil,wide]; rfl
      have distinct := nodup
      rw [split,List.map_append,List.map_cons] at distinct
      have others : ∀ x, x ∈ l ∨ x ∈ u → x ∈ t ∧ x.2.val ≠ e.2.val := by
        intro x hx
        refine ⟨by rw [split]; rcases hx with hx | hx <;> simp [hx],fun q => ?_⟩
        have parts := List.nodup_append.mp distinct
        rcases hx with hx | hx
        · exact parts.2.2 _ (List.mem_map_of_mem (f := fun e : Std.U64 × Std.U32 => e.2.val) hx) _ List.mem_cons_self q
        · exact (List.nodup_cons.mp parts.2.1).1 (q ▸ List.mem_map_of_mem (f := fun e : Std.U64 × Std.U32 => e.2.val) hx)
      have apart : ∀ x, x ∈ l ∨ x ∈ u → path E.val x.2.val ≠ path E.val n.val := by
        intro x hx p
        obtain ⟨m,ne⟩ := others x hx
        obtain ⟨m',_,_,top'⟩ := rows x m
        have a := top _ m' (p.trans eq.symm)
        have b := top' _ mem (eq.trans p.symm)
        omega
      refine ⟨l ++ (hash n.val,UScalar.cast .U32 n) :: u,R',?_,?_,?_,fun f => ?_⟩
      · unfold index_row
        by_cases z : hash n.val = 0#u64
        · rw [ite_eq_left z]
          simp only [get,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,conv,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,find,put,push,lift,
            uncurry,bind_ok,bind_tc_ok]
        · rw [ite_eq_right z]
          simp only [conv,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,find,put,push,lift,uncurry,bind_ok,bind_tc_ok]
      · refine ⟨?_,?_,?_⟩
        · have away : ∀ x, x ∈ l ∨ x ∈ u → x.2.val ≠ n.val := fun x hx => by
            have := last _ (rows x (others x hx).1).1; omega
          rw [List.map_append,List.map_cons]
          have parts := List.nodup_append.mp distinct
          refine List.nodup_append.mpr ⟨parts.1,List.nodup_cons.mpr ⟨fun h => ?_,(List.nodup_cons.mp parts.2.1).2⟩,fun a ha b hb => ?_⟩
          · obtain ⟨x,hx,q⟩ := List.mem_map.mp h
            exact away x (.inr hx) (by rw [q,place])
          · rcases List.mem_cons.mp hb with rfl | hb
            · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
              rw [place]; exact away x (.inl hx)
            · exact parts.2.2 a ha b (List.mem_cons_of_mem _ hb)
        · intro x hx
          have hx : (x ∈ l ∨ x ∈ u) ∨ x = (hash n.val,UScalar.cast .U32 n) := by
            rcases List.mem_append.mp hx with h | h
            · exact .inl (.inl h)
            · rcases List.mem_cons.mp h with h | h
              · exact .inr h
              · exact .inl (.inr h)
          rcases hx with hx | rfl
          · obtain ⟨m,p,c,y⟩ := rows x (others x hx).1
            refine ⟨by simp [m],p,c,fun k hk q => ?_⟩
            rcases List.mem_append.mp hk with hk | hk
            · exact y k hk q
            · rw [List.mem_singleton.mp hk] at q; exact absurd q.symm (apart x hx)
          · rw [place]
            refine ⟨by simp,left,rfl,fun k hk _ => ?_⟩
            rcases List.mem_append.mp hk with hk | hk
            · exact (last k hk).le
            · exact (List.mem_singleton.mp hk).le
        · intro i hi p
          have mine : ∃ x ∈ l ++ (hash n.val,UScalar.cast .U32 n) :: u, path E.val x.2.val = path E.val n.val :=
            ⟨(hash n.val,UScalar.cast .U32 n),by simp,by rw [place]⟩
          rcases List.mem_append.mp hi with hi | hi
          · obtain ⟨x,hx,q⟩ := all i hi p
            rw [split] at hx
            rcases List.mem_append.mp hx with h | h
            · exact ⟨x,by simp [h],q⟩
            · rcases List.mem_cons.mp h with rfl | h
              · rw [← q,eq]; exact mine
              · exact ⟨x,by simp [h],q⟩
          · rw [List.mem_singleton.mp hi]; exact mine
      · have : R'.val = R.val ++ [(UScalar.cast .Usize e.2,n)] := eR
        rw [this,List.length_append,List.length_singleton]; omega
      · rw [ep,List.foldl_append]
        exact repeated f _ _ _ _ _ last room mem left eq (fun k hk q => top k hk (q.trans eq.symm)) (settled f)

/-- The rows of one shard, one after another. -/
def walk (E : Slice (Row V)) (hash : Nat → Std.U64) : List Std.Usize → Table → alloc.vec.Vec (Std.Usize × Std.Usize) →
    Result (core.result.Result Unit bald_failure.Failure × Table × alloc.vec.Vec (Std.Usize × Std.Usize))
  | [],t,R => ok (.Ok (),t,R)
  | n :: ns,t,R => do
    let (r,t,R) ← index_row E (hash n.val) n t R
    match r with
    | .Err e => ok (.Err e,t,R)
    | .Ok _ => walk E hash ns t R

/-- After a walk in row order, each path has its last row, adjusted once if an earlier row had
the same path. Earlier rows are gone, and rows outside the walk stay as they were. -/
theorem walk_exact (E : Slice (Row V)) (hash : Nat → Std.U64) (H : List Std.U8 → Std.U64)
    (coded : ∀ i, i < E.val.length → hash i = (path E.val i).elim 0#u64 H) (small : E.val.length ≤ 2 ^ 32)
    (rows : List Std.Usize) (order : (rows.map (·.val)).Pairwise (· < ·)) (room : ∀ n ∈ rows, n.val < E.val.length) :
    ∃ t R, walk E hash rows [] (alloc.vec.Vec.new _) = ok (.Ok (),t,R) ∧ Kept E.val hash (rows.map (·.val)) t ∧
      ∀ f, Settled f E.val (rows.map (·.val)) ((pairs R).foldl (swap (value f)) E.val) := by
  have go : ∀ (ns : List Std.Usize) (done : List Nat) (t : Table) (R : alloc.vec.Vec (Std.Usize × Std.Usize)),
      (done ++ ns.map (·.val)).Pairwise (· < ·) → (∀ n ∈ ns, n.val < E.val.length) → Kept E.val hash done t → (∀ n ∈ ns, R.val.length ≤ n.val) →
      (∀ f, Settled f E.val done ((pairs R).foldl (swap (value f)) E.val)) →
      ∃ t' R', walk E hash ns t R = ok (.Ok (),t',R') ∧ Kept E.val hash (done ++ ns.map (·.val)) t' ∧
        ∀ f, Settled f E.val (done ++ ns.map (·.val)) ((pairs R').foldl (swap (value f)) E.val) := by
    intro ns
    induction ns with
    | nil => intro done t R _ _ k _ s; exact ⟨t,R,rfl,by simpa using k,by simpa using s⟩
    | cons n ns ih =>
      intro done t R order room k few s
      have parts := List.pairwise_append.mp order
      obtain ⟨t1,R1,run,k1,few1,s1⟩ := index_exact E hash H coded small n (room n (by simp)) t R done
        (fun x hx => parts.2.2 x hx n.val (by simp)) k (few n (by simp)) s
      have later := (List.pairwise_cons.mp parts.2.1).1
      obtain ⟨t2,R2,run',k2,s2⟩ := ih (done ++ [n.val]) t1 R1 (by simpa using order) (fun x hx => room x (by simp [hx])) k1
        (fun x hx => by have := later x.val (List.mem_map_of_mem hx); dsimp only at this; omega) s1
      refine ⟨t2,R2,?_,by simpa using k2,by simpa using s2⟩
      rw [walk,run]
      exact (Straight.pass rfl _).trans run'
  obtain ⟨t,R,run,k,s⟩ := go rows [] [] (alloc.vec.Vec.new _) (by simpa using order) room ⟨by simp,by simp,by simp⟩ (fun _ _ => Nat.zero_le _)
    (fun f => ⟨rfl,fun i => by simp [pairs]⟩)
  exact ⟨t,R,run,by simpa using k,by simpa using s⟩

#print axioms find_exact
#print axioms replace_exact
#print axioms same_exact
#print axioms index_exact
#print axioms walk_exact
end RepeatedPaths
