import PeImageRelocations
import Straight
import IteratorStream

/-! The steps that a PE section's relocations share. Each symbol keeps the steps of its first two relocation types, stamped
with the section's generation. Further types go to a map. -/
open Aeneas Aeneas.Std Result
namespace bald_pe_image_relocations
set_option linter.unusedSimpArgs false

abbrev Entry := Std.U16 × Std.U32

/-- What a symbol's pairs hold for a section: nothing if their stamp is another section's. -/
def known (p : relocations.Pairs) (g : Std.U32) : List Entry :=
  if p.generation = g then p.pairs.val.take p.filled.val else []

def Sound (p : relocations.Pairs) : Prop := p.filled.val ≤ 2

private theorem two (p : relocations.Pairs) : p.pairs.val.length = 2 := by simp

theorem find_exact (p : relocations.Pairs) (sound : Sound p) (g : Std.U32) (kind : Std.U16) :
    relocations.Pairs.find p g kind = ok (((known p g).find? (·.1 = kind)).map (·.2)) := by
  unfold relocations.Pairs.find known
  by_cases h : p.generation = g
  · have cast_ : (UScalar.cast .Usize p.filled).val = p.filled.val := by simp
    let part : Slice Entry := .from (p.pairs.val.take p.filled.val) (by simp; scalar_tac)
    have cut : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Entry)) p.pairs
        ⟨UScalar.cast .Usize p.filled⟩ = ok part := by
      have fits : UScalar.cast .Usize p.filled ≤ p.pairs.to_slice.length := by
        rw [cast_]
        exact Nat.le_trans sound (by simp)
      refine (show _ = core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ from rfl).trans ?_
      rw [core.slice.index.SliceIndexRangeToUsizeSlice.index,ite_eq_left fits]
      apply congrArg ok
      apply (Slice.eq_iff _ _).mpr
      simp [part,List.slice,cast_]
    obtain ⟨i,search⟩ := IteratorStream.find (core.iter.traits.iterator.IteratorSliceIter Entry)
      relocations.Pairs.find.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU16U32Bool kind (·.1 = kind)
      (fun _ => rfl) (IteratorStream.slice part)
    have held : part.val = p.pairs.val.take p.filled.val := by simp [part]
    rw [held] at search
    simp only [h,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,lift,cut,core.slice.Slice.iter,
      core.slice.iter.IteratorSliceIter.find,search,bind_ok,bind_tc_ok,uncurry]
    cases (p.pairs.val.take p.filled.val).find? (·.1 = kind) with
    | none => rfl
    | some e =>
      obtain ⟨a,b⟩ := e
      simp only [core.option.Option.map,relocations.Pairs.find.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1PairU16U32U32.call_once,
        bind_ok,bind_tc_ok,uncurry,Option.map_some]
  · simp [h]

theorem insert_exact (p : relocations.Pairs) (sound : Sound p) (g : Std.U32) (kind : Std.U16) (at_ : Std.U32) :
    ∃ q, relocations.Pairs.insert p g kind at_ = ok (decide ((known p g).length < 2),q) ∧ Sound q ∧ q.generation = g ∧
      known q g = (known p g ++ [(kind,at_)]).take 2 := by
  obtain ⟨n,nv,state⟩ : ∃ n : Std.U32, n.val = (known p g).length ∧
      (if p.generation != g then ok (g,0#u32) else ok (p.generation,p.filled) : Result (Std.U32 × Std.U32)) = ok (g,n) := by
    by_cases h : p.generation = g
    · exact ⟨p.filled,by simp only [known,h,ite_true,List.length_take,two]; have : p.filled.val ≤ 2 := sound; omega,by simp [h]⟩
    · exact ⟨0#u32,by simp [known,h],by simp [h]⟩
  have shown : known p g = p.pairs.val.take n.val := by
    by_cases h : p.generation = g
    · rw [nv]; simp only [known,h,ite_true,List.length_take,two]
      have : p.filled.val ≤ 2 := sound
      rw [Nat.min_eq_left this]
    · have : n.val = 0 := by rw [nv]; simp [known,h]
      simp [known,h,this]
  have le : n.val ≤ 2 := by
    have := congrArg List.length shown
    rw [List.length_take,two] at this; omega
  have cast_ : (UScalar.cast .Usize n).val = n.val := by simp
  have len := two p
  unfold relocations.Pairs.insert
  rw [state]
  by_cases room : n.val < 2
  · obtain ⟨m,a,a',mv⟩ := Straight.plus32 n 1#u32 (by change n.val + 1 ≤ _; exact Nat.le_trans (by omega : n.val + 1 ≤ 3) (by simp [U32.max,U32.numBits]))
    obtain ⟨x,y,xy⟩ := List.length_eq_two.mp len
    have sv : p.pairs.to_slice.val = p.pairs.val := by simp [Array.to_slice]
    have there : ∃ e, p.pairs.to_slice[UScalar.cast .Usize n]? = some e := by
      refine ⟨p.pairs.val[n.val],?_⟩
      change p.pairs.to_slice.val[(UScalar.cast .Usize n).val]? = _
      rw [sv,cast_]
      exact List.getElem?_eq_getElem (by omega)
    obtain ⟨e,there⟩ := there
    let out := p.pairs.to_slice.set_opt (UScalar.cast .Usize n) (some (kind,at_))
    have ov : (Array.from_slice p.pairs out).val = p.pairs.val.set_opt n.val (some (kind,at_)) := by
      rw [Array.from_slice_val _ _ (by simp [out,Slice.set_opt])]
      simp only [out,Slice.set_opt,Slice.from_val,sv,cast_]
    refine ⟨⟨g,m,Array.from_slice p.pairs out⟩,?_,?_,rfl,?_⟩
    · rw [decide_eq_true (by omega : (known p g).length < 2)]
      simp only [lift,bind_ok,bind_tc_ok,uncurry,Array.to_slice_mut,core.slice.Slice.get_mut,there,a,a']
      rfl
    · change m.val ≤ 2; rw [mv]; change n.val + 1 ≤ 2; omega
    · have mv' : m.val = n.val + 1 := mv
      rw [shown]
      simp only [known,ite_true,ov,mv',xy]
      have cases_ : n.val = 0 ∨ n.val = 1 := by omega
      rcases cases_ with z | z <;> simp [z,List.set_opt]
  · have full : n.val = 2 := by omega
    have none_ : p.pairs.to_slice[UScalar.cast .Usize n]? = none := by
      change p.pairs.to_slice.val[(UScalar.cast .Usize n).val]? = _
      rw [cast_]
      exact List.getElem?_eq_none (by simp [Array.to_slice,full])
    have keep : ∀ (l : List Entry) (i : Nat), l.set_opt i none = l := by
      intro l
      induction l with
      | nil => intro i; rfl
      | cons x l ih => intro i; simp only [List.set_opt,Option.getD_none,ih]; split <;> rfl
    let out := p.pairs.to_slice.set_opt (UScalar.cast .Usize n) none
    have ov : (Array.from_slice p.pairs out).val = p.pairs.val := by
      rw [Array.from_slice_val _ _ (by simp [out,Slice.set_opt])]
      simp only [out,Slice.set_opt,Slice.from_val,keep]
      simp [Array.to_slice]
    refine ⟨⟨g,n,Array.from_slice p.pairs out⟩,?_,le,rfl,?_⟩
    · rw [decide_eq_false (by omega : ¬ (known p g).length < 2)]
      simp only [lift,bind_ok,bind_tc_ok,uncurry,Array.to_slice_mut,core.slice.Slice.get_mut,none_]
      rfl
    · rw [shown,full]
      simp only [known,ite_true,ov,full]
      rw [List.take_append_of_le_length (by rw [List.length_take,two]; omega),List.take_take,Nat.min_self]

/-- Every stamp is this generation's or an older one's. -/
def Fresh (s : relocations.Slots) : Prop := ∀ p ∈ s.pairs.val, Sound p ∧ p.generation.val ≤ s.generation.val

private theorem default_pairs : ∃ d, relocations.Pairs.Insts.CoreDefaultDefault.default = ok d ∧ d.generation = 0#u32 ∧ Sound d := by
  obtain ⟨a,run⟩ : ∃ a, core.default.DefaultArray.default 2#usize
      (Pair.Insts.CoreDefaultDefault core.default.DefaultU16 core.default.DefaultU32) = ok a := by
    simp only [core.default.DefaultArray.default,Pair.Insts.CoreDefaultDefault.default,core.default.DefaultU16,
      core.default.DefaultU32,bind_ok,bind_tc_ok,lift]
    exact ⟨_,rfl⟩
  refine ⟨⟨0#u32,0#u32,a⟩,?_,rfl,by simp [Sound]⟩
  simp only [relocations.Pairs.Insts.CoreDefaultDefault.default,run,bind_ok,bind_tc_ok]
  rfl

/-- A new section starts with no steps, even after the 32-bit generation wraps, and has room for every symbol. -/
theorem start_exact (s : relocations.Slots) (symbols : Std.Usize) (fresh : Fresh s) :
    ∃ g t, relocations.Slots.start s symbols = ok (g,t) ∧ g ≠ 0#u32 ∧ t.generation = g ∧ Fresh t ∧
      t.steps.val = [] ∧ t.fasts.val = [] ∧ t.pairs.val.length = max s.pairs.val.length symbols.val ∧
      ∀ p ∈ t.pairs.val, known p g = [] := by
  obtain ⟨d,dr,dg,ds⟩ := default_pairs
  have zero : (0#u32 : Std.U32).val = 0 := rfl
  obtain ⟨v,grown,len,held⟩ : ∃ v, (if alloc.vec.Vec.len s.pairs < symbols then do
        let p ← relocations.Pairs.Insts.CoreDefaultDefault.default
        alloc.vec.Vec.resize relocations.Pairs.Insts.CoreCloneClone s.pairs symbols p
      else ok s.pairs) = ok v ∧ v.val.length = max s.pairs.val.length symbols.val ∧
      ∀ p ∈ v.val, p ∈ s.pairs.val ∨ p = d := by
    have ll : (alloc.vec.Vec.len s.pairs).val = s.pairs.val.length := by simp
    by_cases h : alloc.vec.Vec.len s.pairs < symbols
    · have h' : s.pairs.val.length < symbols.val := by rw [← ll]; exact h
      obtain ⟨v,run,vv⟩ := Straight.result
        (alloc.vec.Vec.resize_spec relocations.Pairs.Insts.CoreCloneClone s.pairs symbols d rfl)
      refine ⟨v,by simp only [h,ite_true,dr,run,bind_ok,bind_tc_ok],?_,?_⟩
      · rw [vv]; simp [List.resize]; omega
      · intro p hp
        rw [vv] at hp
        simp only [List.resize,ge_iff_le,Nat.zero_le,ite_true,List.mem_append] at hp
        rcases hp with h | h
        · exact .inl (List.mem_of_mem_take h)
        · exact .inr (List.eq_of_mem_replicate h)
    · have h' : ¬ s.pairs.val.length < symbols.val := by rw [← ll]; exact h
      exact ⟨s.pairs,by simp only [h,ite_false],by omega,fun p hp => .inl hp⟩
  rw [dr] at grown
  simp only [bind_ok,bind_tc_ok] at grown
  obtain ⟨a,ra,av⟩ := Straight.result (alloc.vec.Vec.clear_spec s.steps)
  obtain ⟨b,rb,bv⟩ := Straight.result (alloc.vec.Vec.clear_spec s.fasts)
  have next : (core.num.U32.wrapping_add s.generation 1#u32).val = (s.generation.val + 1) % 2 ^ 32 := by
    simp [core.num.U32.wrapping_add,U32.size,U32.numBits]
  have top : s.generation.val < 2 ^ 32 := s.generation.bv.isLt
  unfold relocations.Slots.start
  by_cases wraps : core.num.U32.wrapping_add s.generation 1#u32 = 0#u32
  · obtain ⟨f,rf,_,fv⟩ := Straight.result (core.slice.Slice.fill.spec relocations.Pairs.Insts.CoreCloneClone
      (alloc.vec.Vec.deref_mut v).1 d (by simp [relocations.Pairs.Insts.CoreCloneClone.clone]))
    have dv : (alloc.vec.Vec.deref_mut v).1.val = v.val := rfl
    have fl : f.val = List.replicate v.val.length d := by rw [fv]; congr 1
    let w := (alloc.vec.Vec.deref_mut v).2 f
    have wv : w.val = f.val := rfl
    have all : ∀ p ∈ w.val, p = d := fun p hp => by rw [wv,fl] at hp; exact List.eq_of_mem_replicate hp
    refine ⟨1#u32,⟨1#u32,w,a,b⟩,?_,by decide,rfl,?_,av,bv,by rw [wv,fl,List.length_replicate,len],?_⟩
    · simp only [grown,dr,lift,bind_ok,bind_tc_ok,uncurry,ra,rb]
      rw [ite_eq_left wraps]
      simp only [dr,lift,bind_ok,bind_tc_ok,uncurry,rf]
      rfl
    · intro p hp
      rw [all p hp]
      exact ⟨ds,by rw [dg]; exact Nat.zero_le _⟩
    · intro p hp
      rw [all p hp,known,dg]
      rfl
  · have ne : (core.num.U32.wrapping_add s.generation 1#u32).val ≠ 0 := fun z => wraps (UScalar.eq_of_val_eq z)
    have up : (core.num.U32.wrapping_add s.generation 1#u32).val = s.generation.val + 1 := by omega
    have old : ∀ p ∈ v.val, Sound p ∧ p.generation.val ≤ s.generation.val := by
      intro p hp
      rcases held p hp with h | rfl
      · exact fresh p h
      · exact ⟨ds,by rw [dg]; exact Nat.zero_le _⟩
    refine ⟨core.num.U32.wrapping_add s.generation 1#u32,⟨_,v,a,b⟩,?_,wraps,rfl,?_,av,bv,len,?_⟩
    · simp only [grown,dr,lift,bind_ok,bind_tc_ok,uncurry,ra,rb]
      rw [ite_eq_right wraps]
      rfl
    · intro p hp
      have := old p hp
      exact ⟨this.1,by change _ ≤ (core.num.U32.wrapping_add s.generation 1#u32).val; omega⟩
    · intro p hp
      have := (old p hp).2
      rw [known,ite_eq_right (fun e => by rw [e] at this; omega)]

/-- A symbol with one step in section 3. -/
private def one : relocations.Pairs := ⟨3#u32,1#u32,Array.make 2#usize [(5#u16,123#u32),(0#u16,0#u32)]⟩
private theorem one_sound : Sound one := by simp [Sound,one]
private theorem one_known : known one 3#u32 = [(5#u16,123#u32)] := by simp [known,one,Array.make]

/-- The step is found, a second one goes next to it, and the next section starts with neither. -/
theorem shared_steps : relocations.Pairs.find one 3#u32 5#u16 = ok (some 123#u32) ∧
    (∃ q, relocations.Pairs.insert one 3#u32 7#u16 9#u32 = ok (true,q) ∧ known q 3#u32 = [(5#u16,123#u32),(7#u16,9#u32)]) ∧
    ∃ g t, relocations.Slots.start ⟨3#u32,.from [one] (by simp; scalar_tac),alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ 2#usize = ok (g,t) ∧
      t.pairs.val.length = 2 ∧ ∀ p ∈ t.pairs.val, known p g = [] := by
  refine ⟨?_,?_,?_⟩
  · rw [find_exact one one_sound,one_known]; rfl
  · obtain ⟨q,run,_,_,is⟩ := insert_exact one one_sound 3#u32 7#u16 9#u32
    rw [one_known] at run is
    exact ⟨q,run,is⟩
  · have fresh : Fresh ⟨3#u32,.from [one] (by simp; scalar_tac),alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ := by
      intro p mem
      obtain rfl : p = one := by simpa using mem
      exact ⟨one_sound,by simp [one]⟩
    obtain ⟨g,t,run,_,_,_,_,_,len,none_⟩ := start_exact _ 2#usize fresh
    exact ⟨g,t,run,by simpa using len,none_⟩

#print axioms find_exact
#print axioms insert_exact
#print axioms start_exact
#print axioms shared_steps
end bald_pe_image_relocations
