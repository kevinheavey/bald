import MachoInputNumbers
import MachoReadNames
import MachoLinkBaldDylib

/-! Bald's reader of export tries. It walks the tree with a stack of its own. -/
open Aeneas Aeneas.Std Result bald_macho_dylib LinkBytes ParseRun ControlFlow bald_macho_export_trie
open Stub (field)
open CoreLink (getUnsigned findZero)
open MachoLink.Read (Exported readTerminal)
open MachoLink.Bald (Node Edges)
open MachoInput (upto uleb_ok unsigned_byte)
namespace MachoDylibTrie
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

theorem read_uleb_ok {b : Slice Std.U8} {p q : Std.Usize} {v} (h : read_uleb b p = ok (.Ok v,q)) :
    getUnsigned 64 (bytes b.val) p.val = .ok (v.val,q.val) ∧ p.val < q.val ∧ q.val ≤ b.val.length := by
  unfold read_uleb at h
  peel h with o e1
  have here : b.val[p.val]? = o := by rw [← same e1]; rfl
  have long (h : (do
      let (r,pos1) ← bald_macho_dylib.bald_binary_read.leb128.read_uleb128 b p
      let r1 ← core.result.Result.map_err read_uleb.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError r ()
      ok (r1,pos1)) = ok (.Ok v,q)) : getUnsigned 64 (bytes b.val) p.val = .ok (v.val,q.val) ∧ p.val < q.val ∧ q.val ≤ b.val.length := by
    two h with r pos1 e2
    peel h with r1 e3
    cases same h
    obtain rfl := mapped e3
    exact uleb_ok e2
  cases o with
  | none => exact long h
  | some byte =>
    try dsimp only at h
    rcases tested h with ⟨small,h⟩ | ⟨_,h⟩
    rotate_left
    · exact long h
    have lt := (List.getElem?_eq_some_iff.mp here).1
    peel h with p1 e2
    peel h with i e3
    cases same h
    have p1_ : q.val = p.val + 1 := by
      have : q.val = p.val + (1#usize : Std.Usize).val := by
        first
          | exact plus e2
          | exact wrapped (m := Slice.len b) e2 (by show _ + 1 ≤ b.val.length; omega)
      exact this
    have small : byte.val < 128 := small
    have v_ : v.val = byte.val := by
      rw [← same e3]
      show (BitVec.setWidth 64 byte.bv).toNat = byte.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans byte.bv.isLt (by decide))
    rw [unsigned_byte here,ite_eq_left small,ite_eq_left (by omega),v_,p1_]
    exact ⟨rfl,by omega,by omega⟩

/-- A number inside a part of the file is one of the file. -/
theorem unsigned_part (d : List Std.U8) (p n : Nat) : ∀ (bits q : Nat) {v q'}, getUnsigned bits (bytes (field d p n)) q = .ok (v,q') → getUnsigned bits (bytes d) (p+q) = .ok (v,p+q') := by
  intro bits
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro q v q' h
    cases here : (field d p n)[q]? with
    | none =>
      exfalso
      rw [CoreLink.getUnsigned_step] at h
      have : ¬q < (bytes (field d p n)).size := by simpa using here
      simp only [this,↓reduceDIte] at h
      cases h
    | some byte =>
      have there : d[p+q]? = some byte := by
        have := (List.getElem?_eq_some_iff.mp here).1
        rw [← here,Stub.field,List.getElem?_take_of_lt (by simp [Stub.field] at this; omega),List.getElem?_drop]
      rw [unsigned_byte here] at h
      rw [unsigned_byte there]
      split at h
      · rename_i small
        rw [ite_eq_left small]
        split at h
        · rename_i fits_; cases h; rw [ite_eq_left fits_]; rfl
        · cases h
      · rename_i big
        rw [ite_eq_right big]
        split at h
        · cases h
        · rename_i more
          rw [ite_eq_right more]
          split at h
          · rename_i e
            cases h
            rw [show p+q+1 = p+(q+1) by omega,ih (bits-7) (by omega) _ e]
          · cases h

/-! ## The name at a node -/

/-- Only the size and the flags matter. The Lean linker checks the rest too. -/
theorem terminal_ok {b : Slice Std.U8} {node after : Std.Usize} {flags text found start} (h : terminal b node = ok (.Ok (flags,after))) (lean : readTerminal (bytes b.val) node.val text = .ok (found,start)) :
    start = after.val ∧ (∀ f, flags = some f → ∃ e, found = some e ∧ e.flags = f.val ∧ e.name = text) ∧ (flags = none → found = none) := by
  unfold terminal at h
  two h with r node1 e1
  pass h with size e
  subst e
  obtain ⟨read,_,_⟩ := read_uleb_ok e1
  peel h with r1 e2
  peel h with r2 e3
  pass h with size1 e
  subst e
  have size_ := usize_ok ((mapped e3) ▸ e2)
  peel h with o total
  peel h with o1 inside
  peel h with r3 e4
  pass h with stop e
  subst e
  have e4 : o1 = some stop := by
    cases o1 with
    | none => cases same e4
    | some x => cases same e4; rfl
  subst e4
  have stop_ : stop.val = node1.val + size1.val ∧ stop.val ≤ b.val.length := by
    cases o with
    | none => simp [core.option.Option.filter] at inside
    | some x =>
      simp only [core.option.Option.filter] at inside
      peel inside with t test
      have test : t = decide (x.val ≤ b.val.length) := by
        simpa [terminal.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
          terminal.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,eq_comm] using test
      subst test
      split at inside
      · rename_i le
        cases same inside
        exact ⟨added total,by simpa using le⟩
      · cases same inside
  unfold readTerminal at lean
  rw [read] at lean
  replace lean := CoreLink.bind_ok.mp lean
  obtain ⟨_,shape,lean⟩ := lean
  cases shape
  dsimp only at lean
  rcases tested h with ⟨zero,h⟩ | ⟨more,h⟩
  · cases same h
    have : size.val = 0 := by rw [← size_,zero]; rfl
    rw [this] at lean
    cases lean
    exact ⟨by rw [stop_.1,size_,this]; rfl,fun f e => (by cases e),fun _ => rfl⟩
  · have more : size.val ≠ 0 := fun e => more (UScalar.eq_of_val_eq (by rw [size_,e]; rfl))
    simp only [beq_iff_eq,more,ite_false] at lean
    peel h with t cut
    two h with r4 c1 e5
    pass h with f e
    subst e
    two h with r5 c2 e6
    pass h with place e
    subst e
    peel h with r6 e7
    pass h with last e
    subst e
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with a e8; peel h with a e9; cases same h
    cases same h
    obtain ⟨_,_,t_⟩ := MachoInput.cut_ok cut
    have f_ := (read_uleb_ok e5).1
    rw [t_] at f_
    have f_ := unsigned_part _ _ _ _ _ f_
    replace lean := CoreLink.bind_ok.mp lean
    obtain ⟨_,shape,lean⟩ := lean
    rw [show node1.val + (0#usize : Std.Usize).val = node1.val from Nat.add_zero _] at f_
    rw [f_] at shape
    cases shape
    dsimp only at lean
    obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
    try dsimp only at lean
    -- Whatever follows, the Lean linker has these flags.
    have flags_ : ∃ e, found = some e ∧ e.flags = f.val ∧ e.name = text ∧ start = node1.val+size.val := by
      split at lean
      · obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
        obtain ⟨_,shape,lean⟩ := CoreLink.bind_ok.mp lean
        cases shape
        obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
        cases lean; exact ⟨_,rfl,rfl,rfl,rfl⟩
      split at lean
      · obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
        obtain ⟨_,shape,lean⟩ := CoreLink.bind_ok.mp lean
        cases shape
        obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
        cases lean; exact ⟨_,rfl,rfl,rfl,rfl⟩
      · obtain ⟨_,shape,lean⟩ := CoreLink.bind_ok.mp lean
        cases shape
        obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
        cases lean; exact ⟨_,rfl,rfl,rfl,rfl⟩
    obtain ⟨e,found_,fl,nm,start_⟩ := flags_
    exact ⟨by omega,fun f' h => (by cases h; exact ⟨e,found_,fl,nm⟩),fun e => (by cases e)⟩

/-! ## The lists of names -/

/-- Bald's lists have the names of these exports: all, the weak definitions, and the thread-local variables. -/
structure Lists (out : TrieNames) (es : List Exported) : Prop where
  all : out.all.val.map (fun v => bytes v.val) = es.map (·.name)
  weak : out.weak.val.map (fun v => bytes v.val) = (es.filter (·.flags.testBit 2)).map (·.name)
  tlv : out.tlv.val.map (fun v => bytes v.val) = (es.filter (·.flags % 4 = 1)).map (·.name)

theorem copy_ok {s : Slice Std.U8} {v} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  have := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
  rw [h] at this
  simp only [WP.spec_ok] at this
  rw [this]; rfl

theorem pushed {T : Type} {v w : alloc.vec.Vec T} {x : T} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← same h]; simp
  · exact (failed h).elim

theorem weak_bit (f : Std.U64) : ((f &&& bald_macho_types.EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION) != 0#u64) = f.val.testBit 2 := by
  have v : (f &&& bald_macho_types.EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION).val = (f.val.testBit 2).toNat * 2^2 := by
    rw [← Nat.and_two_pow,UScalar.val_and]
    unfold bald_macho_types.EXPORT_SYMBOL_FLAGS_WEAK_DEFINITION
    rfl
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,UScalar.eq_equiv,v]
  cases f.val.testBit 2 <;> decide

theorem tlv_bits (f : Std.U64) : (f &&& 3#u64) = 1#u64 ↔ f.val % 4 = 1 := by
  have v : (f &&& 3#u64).val = f.val % 2^2 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]; rfl
  rw [UScalar.eq_equiv,v]; rfl

theorem add_ok {out out' : TrieNames} {es : List Exported} {text : Slice Std.U8} {f} {e : Exported} (h : TrieNames.add out text f = ok out') (at_ : Lists out es)
    (name_ : e.name = bytes text.val) (flags : e.flags = f.val) : Lists out' (es ++ [e]) := by
  unfold TrieNames.add at h
  peel h with i e1
  cases same e1
  peel h with o1 e2
  peel h with i1 e3
  cases same e3
  peel h with o2 e4
  peel h with v e5
  peel h with v1 e6
  cases same h
  have w_ : o1.all = out.all ∧ o1.tlv = out.tlv ∧ o1.weak.val.map (fun v => bytes v.val) = ((es ++ [e]).filter (·.flags.testBit 2)).map (·.name) := by
    rw [weak_bit,← flags] at e2
    rcases tested e2 with ⟨yes,e2⟩ | ⟨no,e2⟩
    · peel e2 with a c
      peel e2 with a1 p
      cases same e2
      refine ⟨rfl,rfl,?_⟩
      dsimp only
      rw [pushed p,List.map_append,at_.weak,List.filter_append]
      simp [yes,copy_ok c,name_]
    · cases same e2
      refine ⟨rfl,rfl,?_⟩
      rw [at_.weak,List.filter_append]
      simp [no]
  have t_ : o2.all = o1.all ∧ o2.weak = o1.weak ∧ o2.tlv.val.map (fun v => bytes v.val) = ((es ++ [e]).filter (·.flags % 4 = 1)).map (·.name) := by
    rcases tested e4 with ⟨yes,e4⟩ | ⟨no,e4⟩
    · rw [tlv_bits,← flags] at yes
      peel e4 with a c
      peel e4 with a1 p
      cases same e4
      refine ⟨rfl,rfl,?_⟩
      dsimp only
      rw [pushed p,List.map_append,w_.2.1,at_.tlv,List.filter_append]
      simp [yes,copy_ok c,name_]
    · rw [tlv_bits,← flags] at no
      cases same e4
      refine ⟨rfl,rfl,?_⟩
      rw [w_.2.1,at_.tlv,List.filter_append]
      simp [no]
  refine ⟨?_,by dsimp only; rw [t_.2.1]; exact w_.2.2,t_.2.2⟩
  dsimp only
  rw [pushed e6,t_.1,w_.1,List.map_append,at_.all]
  simp [copy_ok e5,name_]

/-! ## The stack -/

/-- What is left to read below the frames, from the last one on, and how many nodes that is. -/
inductive Pile (b : ByteArray) : List Frame → List Std.U8 → Nat → List Exported → Prop
  | nil {text} : Pile b [] text 0 []
  | cons {f : Frame} {rest text k l o o'} (short : f.prefix_len.val ≤ text.length) (edges : Edges b f.cursor.val f.remaining.val (bytes (text.take f.prefix_len.val)) k o)
      (more : Pile b rest (text.take f.prefix_len.val) l o') : Pile b (f::rest) text (k+l) (o++o')

theorem Pile.longer {b : ByteArray} {l : List Frame} {text : List Std.U8} {n k o} (h : Pile b l (text.take n) k o) : Pile b l text k o := by
  cases h with
  | nil => exact .nil
  | @cons f rest _ k l o o' short edges more =>
    rw [List.length_take] at short
    rw [List.take_take,Nat.min_eq_left (by omega)] at edges more
    exact .cons (by omega) edges more

theorem memchr_ok {l : List Std.U8} {s : Slice Std.U8} {p : Nat} {o n} (h : memchr_1.memchr.memchr 0#u8 s = ok o) (some_ : o = some n) (s_ : s.val = l.drop p) (le : p ≤ l.length) :
    p+n.val < l.length ∧ findZero (bytes l) p l.length = p+n.val := by
  have h := same h
  rw [some_] at h
  split at h
  · rename_i lt
    have n_ : n.val = s.val.findIdx (· == 0#u8) := by
      cases h
      exact UScalar.ofNatCore_val_eq _
    have found := MachoInput.zero_found l (l.length-p) p (by omega)
    rw [show p+(l.length-p) = l.length by omega,show field l p (l.length-p) = s.val by rw [s_]; unfold field; exact List.take_of_length_le (by simp)] at found
    have long : (upto s.val).length = s.val.findIdx (· == 0#u8) := by
      unfold upto
      induction s.val with
      | nil => rfl
      | cons b l ih =>
        rw [List.takeWhile_cons,List.findIdx_cons]
        by_cases h : b = 0#u8 <;> simp [h]
        simpa using ih
    have top : s.val.length = l.length-p := by rw [s_]; simp
    have lt : s.val.findIdx (· == 0#u8) < s.val.length := lt
    exact ⟨by rw [n_]; omega,by rw [found,long,n_]⟩
  · cases h

theorem extended {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) : w.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · peel h with l e
    have := List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (fun _ _ => rfl)
    rw [e] at this
    simp only [WP.spec_ok] at this
    rw [← same h]
    simp [this.1]
  · exact (failed h).elim

theorem less_checked {a c : Std.U8} (h : a - 1#u8 = ok c) : c.val = a.val - 1 := by
  have total := UScalar.sub_equiv a 1#u8
  rw [h] at total
  simp at total
  omega

theorem less_wrapped {a c : Std.U8} (h : lift (Std.U8.wrapping_sub a 1#u8) = ok c) (le : 1 ≤ a.val) : c.val = a.val - 1 := by
  have high := a.hBounds
  rw [← same h]
  simp only [Std.U8.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
  rw [show a.val + (2^UScalarTy.U8.numBits - (1#u8 : Std.U8).val) = (a.val - 1) + 2^UScalarTy.U8.numBits by simp; omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem bare {T : Type} (s : Slice T) : (alloc.vec.Vec.mk s).val = s.val := rfl

/-- One round of `next_child`. -/
theorem round_ok {b : Slice Std.U8} {text : alloc.vec.Vec Std.U8} {p : alloc.vec.Vec Frame} {r} (h : next_child_loop.body b text p = ok r) :
    (p.val = [] ∧ r = done (.Ok none,p,text)) ∨ ∃ front f, p.val = front ++ [f] ∧ ((f.remaining.val = 0 ∧ ∃ p', r = cont p' ∧ p'.val = front) ∨
      (f.remaining.val ≠ 0 ∧ ∃ x p' text', r = done (x,p',text') ∧ ∀ o, x = .Ok o → ∃ child f', o = some child ∧ p'.val = front ++ [f'] ∧ f'.prefix_len = f.prefix_len ∧
        f'.remaining.val+1 = f.remaining.val ∧ findZero (bytes b.val) f.cursor.val b.val.length < b.val.length ∧
        getUnsigned 64 (bytes b.val) (findZero (bytes b.val) f.cursor.val b.val.length+1) = .ok (child.val,f'.cursor.val) ∧
        bytes text'.val = bytes (text.val.take f.prefix_len.val) ++ (bytes b.val).extract f.cursor.val (findZero (bytes b.val) f.cursor.val b.val.length) ∧
        (f.prefix_len.val ≤ text.val.length → text'.val.take f.prefix_len.val = text.val.take f.prefix_len.val))) := by
  unfold next_child_loop.body at h
  two h with s back e1
  cases same e1
  two h with o1 back1 e2
  cases same e2
  rcases List.eq_nil_or_concat p.val with whole | ⟨front,f,whole⟩
  · have : p.slice.val = [] := whole
    simp only [this,List.getLast?_nil] at h
    cases same h
    exact .inl ⟨whole,rfl⟩
  right
  rw [List.concat_eq_append] at whole
  refine ⟨front,f,whole,?_⟩
  have whole' : p.slice.val = front ++ [f] := whole
  simp only [whole',List.getLast?_append,List.getLast?_singleton,Option.some_or,List.length_append,List.length_singleton,Nat.add_sub_cancel] at h
  rcases tested h with ⟨more,h⟩ | ⟨done_,h⟩
  · right
    have more : f.remaining.val ≠ 0 := by
      intro e
      have : f.remaining = 0#u8 := UScalar.eq_of_val_eq e
      rw [this] at more; simp at more
    refine ⟨more,?_⟩
    peel h with t1 e3
    peel h with i e4
    peel h with s1 e5
    peel h with o2 e6
    peel h with r1 e7
    peel h with cf tried
    rcases branched.mp tried with ⟨n,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 e8; cases same h; exact ⟨_,_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
    peel h with i1 e8
    peel h with i2 e9
    two h with r2 i3 e10
    peel h with cf tried
    rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 e8; cases same h; exact ⟨_,_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
    peel h with r3 e11
    peel h with r4 e12
    peel h with cf tried
    rcases branched.mp tried with ⟨child,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 e8; cases same h; exact ⟨_,_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
    peel h with i4 e13
    peel h with s2 e14
    peel h with t2 e15
    cases same h
    refine ⟨_,_,_,rfl,fun o e => ?_⟩
    cases e
    have o2_ : o2 = some n := by
      cases o2 with
      | none => cases same e7
      | some x => cases same e7; rfl
    have s1_ : s1.val = b.val.drop f.cursor.val ∧ f.cursor.val ≤ b.val.length := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at e5
      split at e5
      · rename_i le
        cases same e5
        exact ⟨by simp,le⟩
      · exact (failed e5).elim
    obtain ⟨less,zero⟩ := memchr_ok e6 o2_ s1_.1 s1_.2
    have i2_ : i2.val = f.cursor.val+n.val+1 := by
      have a : i1.val = n.val + (1#usize : Std.Usize).val := by
        first
          | exact plus e8
          | exact wrapped (m := Slice.len b) e8 (by show _ + 1 ≤ b.val.length; omega)
      have a : i1.val = n.val+1 := a
      have : i2.val = f.cursor.val + i1.val := by
        first
          | exact plus e9
          | exact wrapped (m := Slice.len b) e9 (by show _ ≤ b.val.length; omega)
      omega
    have i4_ : i4.val = f.cursor.val+n.val := by
      first
        | exact plus e13
        | exact wrapped (m := Slice.len b) e13 (by show _ ≤ b.val.length; omega)
    obtain ⟨read,_,_⟩ := read_uleb_ok e10
    have child_ := usize_ok ((mapped e12) ▸ e11)
    obtain ⟨_,_,s2_⟩ := MachoInput.cut_ok e14
    have t1_ : t1.val = text.val.take f.prefix_len.val := by rw [← same e3]; simp
    have t2_ := extended e15
    rw [t1_] at t2_
    refine ⟨_,{f with cursor := i3,remaining := i},rfl,?_,rfl,?_,by rw [zero]; exact less,?_,?_,?_⟩
    · rw [bare]; simp
    · have : i.val = f.remaining.val - 1 := by first | exact less_checked e4 | exact less_wrapped e4 (by omega)
      show i.val+1 = _
      omega
    · rw [zero,← i2_,read,child_]
    · rw [t2_,bytes_append,s2_,zero,i4_,Nat.add_sub_cancel_left,LinkFields.bytes_extract]
    · intro short
      rw [t2_,List.take_append_of_le_length (by rw [List.length_take]; omega),List.take_take,Nat.min_self]
  · left
    two h with x p2 e3
    cases same e3
    cases same h
    have none_ : f.remaining.val = 0 := by
      rw [bne_iff_ne,not_not] at done_
      rw [done_]; rfl
    refine ⟨none_,_,rfl,?_⟩
    simp [bare]

theorem next_child_ok {b : Slice Std.U8} {pending pending' : alloc.vec.Vec Frame} {text text' : alloc.vec.Vec Std.U8} {r} (h : next_child b pending text = ok (.Ok r,pending',text')) :
    ∀ {k o}, Pile (bytes b.val) pending.val.reverse text.val k o → (r = none → o = []) ∧ ∀ child, r = some child →
      ∃ k1 k2 o1 o2, Node (bytes b.val) child.val (bytes text'.val) k1 o1 ∧ Pile (bytes b.val) pending'.val.reverse text'.val k2 o2 ∧ k = k1+k2 ∧ o = o1++o2 := by
  unfold next_child next_child_loop at h
  intro k o pile
  refine loop_ok (Inv := fun p : alloc.vec.Vec Frame => Pile (bytes b.val) p.val.reverse text.val k o) (left := fun p => p.val.length)
    (Post := fun z => ∀ r pending' text', z = (.Ok r,pending',text') → (r = none → o = []) ∧ ∀ child, r = some child →
      ∃ k1 k2 o1 o2, Node (bytes b.val) child.val (bytes text'.val) k1 o1 ∧ Pile (bytes b.val) pending'.val.reverse text'.val k2 o2 ∧ k = k1+k2 ∧ o = o1++o2) ?_ ?_ _ _ pile h _ _ _ rfl
  · intro p p' at_ step
    rcases round_ok step with ⟨_,no⟩ | ⟨front,f,whole,⟨zero,p2,same_,p2_⟩ | ⟨_,_,_,_,no,_⟩⟩
    · cases no
    · cases same_
      rw [whole,List.reverse_append] at at_
      rw [p2_,whole]
      refine ⟨?_,by simp⟩
      cases at_ with
      | cons short edges more =>
        rw [zero] at edges
        cases edges
        simpa using more.longer
    · cases no
  · intro p z at_ step r pending' text' shape
    subst shape
    rcases round_ok step with ⟨none_,same_⟩ | ⟨front,f,whole,⟨_,_,no,_⟩ | ⟨some_,x,p',t',same_,facts⟩⟩
    · cases same_
      rw [none_] at at_
      cases at_
      exact ⟨fun _ => rfl,fun _ e => (by cases e)⟩
    · cases no
    · cases same_
      obtain ⟨child,f',rfl,p_,len_,less,inside,read,text_,same_⟩ := facts _ rfl
      refine ⟨fun e => (by cases e),fun c e => ?_⟩
      cases e
      rw [whole,List.reverse_append] at at_
      cases at_ with
      | cons short edges more =>
        have same_ := same_ short
        obtain ⟨n,n_⟩ : ∃ n, f.remaining.val = n+1 := ⟨f.remaining.val-1,by omega⟩
        rw [n_] at edges
        cases edges with
        | cons inside' read' node rest =>
          have size_ : (bytes b.val).size = b.val.length := bytes_size _
          rw [size_] at inside' read' node
          rw [read] at read'
          cases read'
          refine ⟨_,_,_,_,by rw [text_]; exact node,?_,by rw [Nat.add_assoc],by rw [List.append_assoc]⟩
          rw [p_,List.reverse_append]
          refine .cons (f := f') ?_ ?_ ?_
          · have := congrArg List.length same_
            rw [len_]
            rw [List.length_take,List.length_take] at this
            omega
          · rw [len_,same_,show f'.remaining.val = n by omega]; exact rest
          · rw [len_,same_]; exact more

/-! ## The whole trie -/

/-- `loop_ok` with a number that the state doesn't show. -/
theorem loop_counts {α β : Type} {body : α → Result (ControlFlow α β)} (Inv : Nat → α → Prop) (Post : β → Prop)
    (goes : ∀ n x y, Inv n x → body x = ok (.cont y) → ∃ m < n, Inv m y) (stops : ∀ n x z, Inv n x → body x = ok (.done z) → Post z) :
    ∀ n x z, Inv n x → loop body x = ok z → Post z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x z inv run
    rw [loop] at run
    peel run with r step
    cases r with
    | cont y => obtain ⟨m,less,inv⟩ := goes n x y inv step; exact ih m less y z inv run
    | done y => obtain rfl := same run; exact stops n x _ inv step

/-- What was found, and what is still to come, are all the names in the file's order. -/
def Midway (b : Slice Std.U8) (es : List Exported) (n : Nat) (out : TrieNames) (pending : List Frame) (text : List Std.U8) (node : Nat) : Prop :=
  ∃ found k1 k2 o1 o2, Lists out found ∧ Node (bytes b.val) node (bytes text) k1 o1 ∧ Pile (bytes b.val) pending.reverse text k2 o2 ∧ n = k1+k2 ∧ es = found ++ (o1 ++ o2)

theorem step_ok {b : Slice Std.U8} {es n out visited expansion pending text node r} (at_ : Midway b es n out pending.val text.val node.val)
    (h : decode_loop.body b out visited expansion pending text node = ok r) :
    (∃ out' visited' expansion' pending' text' node' m, r = cont (out',visited',expansion',pending',text',node') ∧ m < n ∧ Midway b es m out' pending'.val text'.val node'.val) ∨
      ∃ x t, r = done (x,t) ∧ ∀ out', x = .Ok out' → Lists out' es := by
  obtain ⟨found,k1,k2,o1,o2,lists,tree,pile,rfl,rfl⟩ := at_
  unfold decode_loop.body at h
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with a e1; peel h with a e2; cases same h; exact .inr ⟨_,_,rfl,fun _ e => by cases e⟩
  two h with s back e1
  try dsimp only at h
  three h with r1 s2 x2 e2
  peel h with cf tried
  rcases branched.mp tried with ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · peel h with r2 e8; cases same h; exact .inr ⟨_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
  peel h with r2 e3
  peel h with cf tried
  rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · peel h with r2 e8; cases same h; exact .inr ⟨_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
  obtain ⟨flags,children⟩ := v
  try dsimp only at h
  two h with out1 visited1 e4
  cases tree with
  | @mk _ _ f start count k outs term number edges =>
  obtain ⟨start_,yes,no⟩ := terminal_ok e3 term
  have lists1 : Lists out1 (found ++ f.toList) := by
    cases flags with
    | none => cases same e4; rw [no rfl]; simpa using lists
    | some fl =>
      peel e4 with o' add
      cases same e4
      obtain ⟨e,rfl,a,c⟩ := yes _ rfl
      exact add_ok add lists (by rw [c]; unfold alloc.vec.Vec.deref; simp) a
  peel h with o e5
  peel h with r3 e6
  peel h with cf tried
  rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · peel h with r2 e8; cases same h; exact .inr ⟨_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
  have o_ : o = some v := by
    cases o with
    | none => cases same e6
    | some x => cases same e6; rfl
  have here : b.val[children.val]? = some v := by rw [← o_,← same e5]; rfl
  have count_ : count = v.val := by
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    have : field b.val children.val 1 = [v] := by
      unfold field
      rw [List.drop_eq_getElem_cons lt,at_]; rfl
    rw [MachoInput.field_num number,start_]
    unfold MachoInput.num
    rw [this]
    simp [Stub.unsigned]
  -- After the children of this node come those of the frames before it.
  have ends {pending0 : alloc.vec.Vec Frame} {k' o' r5 pending2 text2} (pile' : Pile (bytes b.val) pending0.val.reverse text.val k' o') (less : k' < k+1+k2) (all : outs ++ o2 = o')
      (run : next_child b pending0 text = ok (r5,pending2,text2)) (h : (do
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf4 with
        | .Continue val3 =>
          match val3 with
          | none => ok (done (.Ok out1,false))
          | some child => ok (cont (out1,visited1,x2,pending2,text2,child))
        | .Break residual => do
          let r6 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual TrieNames (core.convert.FromSame anyhow.Error) residual
          ok (done (r6,true))) = ok r) : (∃ out' visited' expansion' pending' text' node' m, r = cont (out',visited',expansion',pending',text',node') ∧ m < k+1+k2 ∧ Midway b (found ++ ((f.toList ++ outs) ++ o2)) m out' pending'.val text'.val node'.val) ∨
      ∃ x t, r = done (x,t) ∧ ∀ out', x = .Ok out' → Lists out' (found ++ ((f.toList ++ outs) ++ o2)) := by
    peel h with cf tried
    rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 e8; cases same h; exact .inr ⟨_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
    obtain ⟨last,more⟩ := next_child_ok run pile'
    cases v with
    | none =>
      cases same h
      refine .inr ⟨_,_,rfl,fun _ e => ?_⟩
      cases e
      rw [List.append_assoc,all,last rfl,List.append_nil]
      exact lists1
    | some child =>
      cases same h
      obtain ⟨a,c,oa,oc,tree,pile,k_,o_⟩ := more _ rfl
      exact .inl ⟨_,_,_,_,_,_,k',rfl,less,_,a,c,oa,oc,lists1,tree,pile,k_,by rw [List.append_assoc f.toList,all,o_,List.append_assoc]⟩
  rcases tested h with ⟨some_,h⟩ | ⟨none_,h⟩
  · peel h with r4 e7
    peel h with r5 e8
    peel h with cf tried
    rcases branched.mp tried with ⟨n32,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · peel h with r2 e8; cases same h; exact .inr ⟨_,_,rfl,fun o e => by subst e; exact (residual e8).elim⟩
    peel h with i2 e9
    peel h with p1 e10
    three h with r6 p2 t2 e11
    refine ends (pending0 := p1) (k' := k+k2) ?_ (by omega) rfl e11 h
    rw [pushed e10,List.reverse_append]
    refine .cons (f := ⟨i2,_,n32,v⟩) (Nat.le_refl _) ?_ ?_
    · have i2_ : i2.val = start+1 := by
        have lt := (List.getElem?_eq_some_iff.mp here).1
        have : i2.val = children.val + (1#usize : Std.Usize).val := by
          first
            | exact plus e9
            | exact wrapped (m := Slice.len b) e9 (by show _ + 1 ≤ b.val.length; omega)
        rw [this,start_]; rfl
      show Edges _ i2.val v.val (bytes (text.val.take text.val.length)) k outs
      rw [List.take_length,i2_,← count_]
      exact edges
    · show Pile _ _ (text.val.take text.val.length) _ _
      rw [List.take_length]
      exact pile
  · three h with r6 p2 t2 e11
    have : count = 0 := by
      rw [bne_iff_ne,not_not] at none_
      rw [count_,none_]; rfl
    subst this
    cases edges
    exact ends pile (by omega) rfl e11 h

theorem decode_ok {b : Slice Std.U8} {out} (h : decode b = ok (.Ok out)) {k es} (tree : Node (bytes b.val) 0 .empty k es) : Lists out es := by
  unfold decode at h
  peel h with out0 e1
  peel h with v e2
  peel h with i2 e3
  peel h with i3 e4
  peel h with i4 e5
  two h with r t run
  have r_ : r = .Ok out := by rcases tested h with ⟨_,h⟩ | ⟨_,h⟩ <;> exact same h
  subst r_
  unfold decode_loop at run
  refine loop_counts (Inv := fun n x => Midway b es n x.1 x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2.val) (Post := fun z => ∀ out', z.1 = .Ok out' → Lists out' es) ?_ ?_ (k+0) _ _ ?_ run _ rfl
  · rintro n ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ inv step
    rcases step_ok inv step with ⟨_,_,_,_,_,_,m,e,less,next⟩ | ⟨_,_,no,_⟩
    · cases e; exact ⟨m,less,next⟩
    · cases no
  · rintro n ⟨_,_,_,_,_,_⟩ z inv step
    rcases step_ok inv step with ⟨_,_,_,_,_,_,_,no,_⟩ | ⟨_,_,e,all⟩
    · cases no
    · cases e; exact all
  · refine ⟨[],k,0,es,[],?_,?_,.nil,rfl,by simp⟩
    · unfold TrieNames.Insts.CoreDefaultDefault.default at e1
      peel e1 with w e
      cases same e1
      cases same e
      exact ⟨rfl,rfl,rfl⟩
    · exact tree

#print axioms decode_ok
end MachoDylibTrie
