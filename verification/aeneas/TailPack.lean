import TailOrder

/-! Every name reads back from the packed table, and a shared ending is stored once. -/
open Aeneas Aeneas.Std Result ControlFlow bald_coff_tail_merge
namespace TailPack
open TailOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The text at an offset is a name, then NUL. -/
def Reads (s : Bytes) (o : Nat) (n : Bytes) : Prop := ∃ a b, s = a ++ (n ++ 0#u8 :: b) ∧ a.length = o

theorem Reads.append {s : Bytes} {o : Nat} {n : Bytes} (h : Reads s o n) (t : Bytes) : Reads (s ++ t) o n := by
  obtain ⟨a,b,rfl,len⟩ := h
  exact ⟨a,b ++ t,by simp,len⟩

theorem Reads.tail {s : Bytes} {o : Nat} {p n : Bytes} (h : Reads s o p) (suf : n <:+ p) :
    Reads s (o + p.length - n.length) n := by
  obtain ⟨a,b,rfl,len⟩ := h
  obtain ⟨q,rfl⟩ := suf
  exact ⟨a ++ q,b,by simp,by simp; omega⟩

theorem Reads.room {s : Bytes} {o : Nat} {n : Bytes} (h : Reads s o n) : o + n.length < s.length := by
  obtain ⟨a,b,rfl,len⟩ := h
  simp; omega

/-- What the names add to the table: nothing for a name which the last stored one ends with. -/
def emit (last : Bytes) : List Bytes → Bytes
  | [] => []
  | n :: ns => if n <:+ last then emit last ns else n ++ 0#u8 :: emit n ns

theorem ends (p n : Slice Std.U8) :
    core.slice.Slice.ends_with core.cmp.PartialEqU8 p n = ok (decide (n.val <:+ p.val)) := by
  unfold core.slice.Slice.ends_with
  by_cases h : n.length ≤ p.length
  · rw [ite_eq_left h,core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff,decide_eq_true_eq,
      List.suffix_iff_eq_drop,Slice.from_val]
  · rw [ite_eq_right h]
    congr 1
    refine (decide_eq_false fun s => h s.length_le).symm

theorem put (v : alloc.vec.Vec Std.U32) (i : Std.Usize) (h : i.val < v.val.length) :
    ∃ x, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v i = ok (x,v.set i) := by
  obtain ⟨⟨x,_⟩,run,_,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i h)
  exact ⟨x,by rw [alloc.vec.Vec.index_mut_slice_index]; exact run⟩

/-- Room for every name with its NUL. -/
def need : List Bytes → Nat
  | [] => 0
  | n :: ns => n.length + 1 + need ns

abbrev ident (e : Entry) : Nat := e.2.2.2.val

/-- The offset kept for an entry finds its name. -/
def Found (bytes s : Bytes) (offsets : List Std.U32) (e : Entry) : Prop :=
  ∃ o : Std.U32, offsets[ident e]? = some o ∧ Reads s o.val (text bytes e) ∧ (text bytes e ≠ [] → 4 ≤ o.val)

/-- One name. -/
theorem step (bytes : Slice Std.U8) (e : Entry) (es : List Entry) (iter : alloc.vec.into_iter.IntoIter Entry) (isi : iter.val = e :: es)
    (strings : alloc.vec.Vec Std.U8) (offsets : alloc.vec.Vec Std.U32) (last : Slice Std.U8) (start : Std.Usize)
    (inside : e.2.1.val + e.2.2.1.val ≤ bytes.val.length) (hid : ident e < offsets.val.length)
    (reads : Reads strings.val start.val last.val) (low : last.val ≠ [] → 4 ≤ start.val) (four : 4 ≤ strings.val.length)
    (fits : strings.val.length + ((text bytes.val e).length + 1) < 2 ^ 32)
    (space : strings.val.length + ((text bytes.val e).length + 1) ≤ Std.Usize.max) :
    ∃ (iter' : alloc.vec.into_iter.IntoIter Entry) (strings' : alloc.vec.Vec Std.U8) (offsets' : alloc.vec.Vec Std.U32)
        (last' : Slice Std.U8) (start' : Std.Usize) (o : Std.U32),
      pack_loop.body bytes iter strings offsets last start = ok (cont (iter',strings',offsets',last',start')) ∧
      iter'.val = es ∧ offsets'.val = offsets.val.set (ident e) o ∧
      Reads strings'.val o.val (text bytes.val e) ∧ (text bytes.val e ≠ [] → 4 ≤ o.val) ∧
      Reads strings'.val start'.val last'.val ∧ (last'.val ≠ [] → 4 ≤ start'.val) ∧
      last'.val = (if text bytes.val e <:+ last.val then last.val else text bytes.val e) ∧
      strings'.val = strings.val ++ (if text bytes.val e <:+ last.val then [] else text bytes.val e ++ [0#u8]) := by
  obtain ⟨word,source,length,id⟩ := e
  have cap : bytes.val.length ≤ Std.Usize.max := bytes.property
  simp only [ident] at inside hid
  obtain ⟨k,add,wadd,isk⟩ := Straight.plusSize (UScalar.cast .Usize source) (UScalar.cast .Usize length)
    (by rw [enlarge,enlarge]; omega)
  rw [enlarge,enlarge] at isk
  obtain ⟨nm,cut,isn⟩ := Stub.middle bytes (UScalar.cast .Usize source) k (by rw [enlarge]; omega) (by omega)
  have isn : nm.val = text bytes.val (word,source,length,id) := by
    rw [isn,enlarge,isk]; simp [text]
  obtain ⟨old,slot⟩ := put offsets (UScalar.cast .Usize id) (by rw [enlarge]; exact hid)
  let iter' : alloc.vec.into_iter.IntoIter Entry := .from es (by have := iter.property; rw [isi] at this; simp at this; omega)
  have isi' : iter'.val = es := by simp [iter']
  have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some (word,source,length,id),iter') := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rename_i h; rw [isi] at h; cases h
    · rename_i h; rw [isi] at h; cases h; rfl
  rw [← isn] at fits space ⊢
  have big := reads.room
  have store (o : Std.Usize) (small : o.val < 2 ^ 32) :
      (offsets.set (UScalar.cast .Usize id) (UScalar.cast .U32 o)).val = offsets.val.set (ident (word,source,length,id)) (UScalar.cast .U32 o) := by
    simp [ident,enlarge]
  by_cases suf : nm.val <:+ last.val
  · have shorter := suf.length_le
    obtain ⟨m,plus,wplus,ism⟩ := Straight.plusSize start (Slice.len last) (by simp; omega)
    have ism : m.val = start.val + last.val.length := by simpa using ism
    obtain ⟨o,minus,wminus,iso⟩ := Straight.minusSize m (Slice.len nm) (by simp; omega)
    have iso : o.val = start.val + last.val.length - nm.val.length := by rw [iso,ism]; simp
    have small : o.val < 2 ^ 32 := by omega
    refine ⟨iter',strings,_,last,start,UScalar.cast .U32 o,?_,isi',store o small,?_,?_,reads,low,?_,?_⟩
    · rw [pack_loop.body]
      refine (Straight.pass next _).trans ?_
      simp only [uncurry,lift,bind_ok,add,wadd]
      refine (Straight.pass cut _).trans ?_
      simp only [ends,bind_ok,suf,decide_true,ite_true,plus,wplus,minus,wminus]
      exact (Straight.pass slot _).trans rfl
    · rw [narrow o small,iso]; exact reads.tail suf
    · intro ne
      have : last.val ≠ [] := by rintro e; rw [e] at suf; exact ne (List.suffix_nil.mp suf)
      rw [narrow o small,iso]; have := low this; omega
    · rw [ite_eq_left suf]
    · rw [ite_eq_left suf,List.append_nil]
  · obtain ⟨s1,extend,iss1⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 strings nm (by intros; rfl) (by omega))
    obtain ⟨s2,push,iss2⟩ := Straight.result (alloc.vec.Vec.push_spec s1 0#u8 (by rw [iss1]; simp; omega))
    have iss2 : s2.val = strings.val ++ (nm.val ++ [0#u8]) := by rw [iss2,iss1]; simp
    have lens : (alloc.vec.Vec.len strings).val = strings.val.length := by simp
    have small : (alloc.vec.Vec.len strings).val < 2 ^ 32 := by omega
    have there : Reads s2.val strings.val.length nm.val := ⟨strings.val,[],by rw [iss2],rfl⟩
    refine ⟨iter',s2,_,nm,alloc.vec.Vec.len strings,UScalar.cast .U32 (alloc.vec.Vec.len strings),?_,isi',store _ small,?_,?_,?_,?_,?_,?_⟩
    · rw [pack_loop.body]
      refine (Straight.pass next _).trans ?_
      simp only [uncurry,lift,bind_ok,add,wadd]
      refine (Straight.pass cut _).trans ?_
      simp only [ends,bind_ok,suf,decide_false,Bool.false_eq_true,ite_false,extend,push]
      exact (Straight.pass slot _).trans rfl
    · rw [narrow _ small,lens]; exact there
    · intro _; rw [narrow _ small,lens]; exact four
    · rw [lens]; exact there
    · intro _; rw [lens]; exact four
    · rw [ite_eq_right suf]
    · rw [ite_eq_right suf,iss2]

/-- The whole walk, for any number of names. -/
theorem walk (bytes : Slice Std.U8) (es : List Entry) (iter : alloc.vec.into_iter.IntoIter Entry) (isi : iter.val = es)
    (strings : alloc.vec.Vec Std.U8) (offsets : alloc.vec.Vec Std.U32) (last : Slice Std.U8) (start : Std.Usize)
    (inside : ∀ e ∈ es, e.2.1.val + e.2.2.1.val ≤ bytes.val.length) (hid : ∀ e ∈ es, ident e < offsets.val.length)
    (own : (es.map ident).Nodup)
    (reads : Reads strings.val start.val last.val) (low : last.val ≠ [] → 4 ≤ start.val) (four : 4 ≤ strings.val.length)
    (fits : strings.val.length + need (es.map (text bytes.val)) < 2 ^ 32)
    (space : strings.val.length + need (es.map (text bytes.val)) ≤ Std.Usize.max) :
    ∃ (s : alloc.vec.Vec Std.U8) (o : alloc.vec.Vec Std.U32), pack_loop iter bytes strings offsets last start = ok (s,o) ∧
      s.val = strings.val ++ emit last.val (es.map (text bytes.val)) ∧ o.val.length = offsets.val.length ∧
      (∀ e ∈ es, Found bytes.val s.val o.val e) ∧ ∀ j, j ∉ es.map ident → o.val[j]? = offsets.val[j]? := by
  induction es generalizing iter strings offsets last start with
  | nil =>
    refine ⟨strings,offsets,?_,by simp [emit],rfl,by simp,fun _ _ => rfl⟩
    have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i h; rw [isi] at h; cases h
    have body : pack_loop.body bytes iter strings offsets last start = ok (done (strings,offsets)) := by
      rw [pack_loop.body]; exact (Straight.pass next _).trans rfl
    rw [pack_loop,loop.eq_def]
    simp only [body,bind_ok]
  | cons e es ih =>
    simp only [List.map_cons,need] at fits space
    obtain ⟨iter',strings',offsets',last',start',o,run,isi',iso,found,far,reads',low',isl,iss⟩ :=
      step bytes e es iter isi strings offsets last start (inside e (by simp)) (hid e (by simp)) reads low four (by omega) (by omega)
    have grow : strings'.val.length ≤ strings.val.length + ((text bytes.val e).length + 1) := by
      rw [iss]; split_ifs <;> simp
    rw [List.map_cons,List.nodup_cons] at own
    have len : offsets'.val.length = offsets.val.length := by rw [iso,List.length_set]
    obtain ⟨s,q,rest,iss',lenq,all,others⟩ := ih iter' isi' strings' offsets' last' start' (fun f m => inside f (by simp [m]))
      (fun f m => by rw [len]; exact hid f (by simp [m])) own.2 reads' low' (by rw [iss]; simp; omega) (by omega) (by omega)
    refine ⟨s,q,?_,?_,lenq.trans len,?_,?_⟩
    · rw [pack_loop,loop.eq_def]
      simp only [run,bind_ok]
      exact rest
    · rw [iss',iss,isl,List.map_cons,emit]; split_ifs <;> simp
    · intro f m
      rcases List.mem_cons.mp m with rfl | m
      · refine ⟨o,?_,?_,far⟩
        · rw [others _ own.1,iso,List.getElem?_set_self (hid f (by simp))]
        · rw [iss']; exact found.append _
      · exact all f m
    · intro j out
      simp only [List.map_cons,List.mem_cons,not_or] at out
      rw [others j out.2,iso,List.getElem?_set_ne (Ne.symm out.1)]

/-- Every name of any number reads back at its offset, after four bytes for the length. -/
theorem packed (bytes : Slice Std.U8) (names : alloc.vec.Vec Entry)
    (inside : ∀ e ∈ names.val, e.2.1.val + e.2.2.1.val ≤ bytes.val.length) (hid : ∀ e ∈ names.val, ident e < names.val.length)
    (own : (names.val.map ident).Nodup)
    (fits : 4 + need (names.val.map (text bytes.val)) < 2 ^ 32) (space : 4 + need (names.val.map (text bytes.val)) ≤ Std.Usize.max) :
    ∃ (s : alloc.vec.Vec Std.U8) (o : alloc.vec.Vec Std.U32), pack bytes names = ok (s,o) ∧
      s.val = List.replicate 4 0#u8 ++ emit [] (names.val.map (text bytes.val)) ∧ o.val.length = names.val.length ∧
      ∀ e ∈ names.val, Found bytes.val s.val o.val e := by
  obtain ⟨s0,resize,iss0⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8
    (alloc.vec.Vec.with_capacity Std.U8 (Slice.len bytes)) 4#usize 0#u8 rfl)
  have iss0 : s0.val = List.replicate 4 0#u8 := by rw [iss0]; rfl
  obtain ⟨o0,make,iso0,leno0⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 (alloc.vec.Vec.len names) rfl)
  have leno0 : o0.val.length = names.val.length := by rw [iso0]; simp
  have blank : (Array.to_slice (Std.Array.empty Std.U8)).val = [] := rfl
  obtain ⟨s,o,run,iss,leno,all,_⟩ := walk bytes names.val names rfl s0 o0 (Array.to_slice (Std.Array.empty Std.U8)) 0#usize
    inside (fun e m => by rw [leno0]; exact hid e m) own
    (by rw [iss0,blank]; exact ⟨[],List.replicate 3 0#u8,rfl,rfl⟩) (fun h => absurd blank h) (by rw [iss0]; simp)
    (by rw [iss0]; simpa using fits) (by rw [iss0]; simpa using space)
  refine ⟨s,o,?_,by rw [iss,iss0,blank],leno.trans leno0,all⟩
  rw [pack]
  refine (Straight.pass resize _).trans ?_
  refine (Straight.pass make _).trans ?_
  simp only [lift,bind_ok]
  exact (Straight.pass (show alloc.vec.IntoIteratorVec.into_iter names = ok names from rfl) _).trans run

/-- The names which no earlier name ends with. -/
def stored (seen : List Bytes) : List Bytes → List Bytes
  | [] => []
  | n :: ns => if ∃ m ∈ seen, n <:+ m then stored (n :: seen) ns else n :: stored (n :: seen) ns

/-- Between two names which start alike, all start alike. -/
theorem between (k n p : Bytes) (h : k <+: p) (kn : lex k n ≠ .gt) (np : lex n p ≠ .gt) : k <+: n := by
  induction k generalizing n p with
  | nil => exact List.nil_prefix
  | cons x k ih =>
    cases p with
    | nil => exact absurd h (by simp)
    | cons z p =>
      obtain ⟨rfl,rest⟩ := List.cons_prefix_cons.mp h
      cases n with
      | nil => exact absurd rfl kn
      | cons y n =>
        rw [lex] at kn np
        have : x.val = y.val := by
          rcases Nat.lt_trichotomy x.val y.val with c | c | c
          · rw [Nat.compare_eq_gt.mpr c] at np; exact absurd rfl np
          · exact c
          · rw [Nat.compare_eq_gt.mpr c] at kn; exact absurd rfl kn
        rw [this,same] at kn
        rw [this,same] at np
        exact List.cons_prefix_cons.mpr ⟨UScalar.eq_of_val_eq this,ih n p rest kn np⟩

/-- When names come in the order of `compare`, the table holds exactly the names which no earlier one ends with. -/
theorem shared (ns : List Bytes) (sorted : ns.Pairwise fun a b => lex b.reverse a.reverse ≠ .gt) :
    emit [] ns = (stored [[]] ns).flatMap (· ++ [0#u8]) := by
  suffices ∀ (ns : List Bytes) (last : Bytes) (seen : List Bytes), ns.Pairwise (fun a b => lex b.reverse a.reverse ≠ .gt) →
      last ∈ seen → (last = [] ∨ ∀ n ∈ ns, lex n.reverse last.reverse ≠ .gt) → (∀ m ∈ seen, ∀ n ∈ ns, n <:+ m → n <:+ last) →
      emit last ns = (stored seen ns).flatMap (· ++ [0#u8]) from
    this ns [] [[]] sorted (by simp) (.inl rfl) (by simp)
  clear sorted ns
  intro ns
  induction ns with
  | nil => intros; rfl
  | cons n ns ih =>
    intro last seen sorted mem after cover
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    have same_ : (∃ m ∈ seen, n <:+ m) ↔ n <:+ last :=
      ⟨fun ⟨m,h,s⟩ => cover m h n (by simp) s,fun s => ⟨last,mem,s⟩⟩
    rw [emit,stored]
    by_cases suf : n <:+ last
    · rw [ite_eq_left suf,ite_eq_left (same_.mpr suf)]
      refine ih last (n :: seen) sorted (by simp [mem]) (after.imp id fun h k m => h k (by simp [m])) ?_
      intro m h k hk s
      rcases List.mem_cons.mp h with rfl | h
      · exact s.trans suf
      · exact cover m h k (by simp [hk]) s
    · rw [ite_eq_right suf,ite_eq_right (fun h => suf (same_.mp h)),List.flatMap_cons,
        ← ih n (n :: seen) sorted (by simp) (.inr first) ?_]
      · simp
      · intro m h k hk s
        rcases List.mem_cons.mp h with rfl | h
        · exact s
        · have s := cover m h k (by simp [hk]) s
          rcases after with rfl | after
          · rw [List.suffix_nil.mp s]; exact List.nil_suffix
          · exact List.reverse_prefix.mp (between _ _ _ (List.reverse_prefix.mpr s) (first k hk) (after n (by simp)))

#print axioms packed
#print axioms shared

end TailPack
