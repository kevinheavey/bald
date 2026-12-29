import ImportArranged
import RunPacking
import AlignUp

/-! **An import table that joins another section.** Its lookup tables may have to move by four bytes to stay aligned, and everything behind them moves along. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open PartialLoop (bound returns)
open ParseRun (same)
open ImportSizes ImportGroups ImportPlaces ImportArranged
namespace ImportMoved
set_option linter.unusedSimpArgs false

theorem moved_ok {offset old new v : Std.U64} (ran : moved offset old new = ok v) (after : old.val ≤ offset.val) (small : offset.val < 2^62) (small' : new.val < 2^62) :
    v.val = offset.val-old.val+new.val := by
  obtain ⟨z,p1,p2,sum⟩ := Straight.plus64 offset new (by simp [Std.U64.max,Std.U64.numBits]; omega)
  obtain ⟨u,q1,q2,left_⟩ := Straight.minus64 z old (by omega)
  unfold moved at ran
  simp only [p1,p2,q1,q2,lift,bind_ok,bind_tc_ok] at ran
  rw [← same ran]
  omega

private theorem up_ok {a w b : Std.U64} (power : w.val = 4 ∨ w.val = 8) (small : a.val < 2^63) (ran : bald_arithmetic.align_up_pow2 a w = ok b) :
    a.val ≤ b.val ∧ b.val < a.val+w.val := by
  have pow : AlignUp.Power w := (AlignUp.power_iff w).mp (by rcases power with e | e <;> rw [e]; exact ⟨2,rfl⟩; exact ⟨3,rfl⟩)
  obtain ⟨m,p1,p2,v⟩ := Straight.minus64 w 1#u64 (by simp; omega)
  obtain ⟨y,q1,q2,u⟩ := Straight.plus64 a m (by simp [Std.U64.max,Std.U64.numBits] at v ⊢; omega)
  have mask := AlignUp.masked (x := a) pow (by simpa using v) u
  unfold bald_arithmetic.align_up_pow2 at ran
  have two := (AlignUp.power_iff w).mpr pow
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,two,decide_true,massert,ite_true,p1,p2,lift,bind_ok,bind_tc_ok,
    core.num.U64.wrapping_add,q2] at ran
  obtain ⟨one,_,two⟩ := RunPacking.up_spec pow.pos a.val
  have is : b.val = RunPacking.up w.val a.val := by
    rw [← mask,← q2]
    cases same ran
    rfl
  omega

/-- `q` is `p` with its hint and name moved. -/
def Along (old new : Nat) (p q : ImportPlan) : Prop :=
  q.name = p.name ∧ q.hint = p.hint ∧ q.by_ordinal = p.by_ordinal ∧ (p.by_ordinal = false → q.hint_name_off.val = p.hint_name_off.val-old+new)

/-- What moves is behind `old`. -/
def Behind (old : Nat) (p : ImportPlan) : Prop := p.by_ordinal = false → old ≤ p.hint_name_off.val ∧ p.hint_name_off.val < 2^62

theorem hints_ok {s : Slice ImportPlan} {old new : Std.U64} {back} (behind : ∀ p ∈ s.val, Behind old.val p) (small : new.val < 2^62)
    (ran : DllPlan.move_tables_loop ⟨s,0⟩ (fun im => im) old new = ok back) : List.Forall₂ (Along old.val new.val) s.val back.slice.val := by
  unfold DllPlan.move_tables_loop at ran
  refine returns (fun st => ∃ done, MutWalk.Walk s st.1 st.2 done ∧ List.Forall₂ (Along old.val new.val) (s.val.take done.length) done)
    (fun r => List.Forall₂ (Along old.val new.val) s.val r.slice.val) ?_ ⟨[],MutWalk.starts s,by simp⟩ ran
  rintro ⟨it,back⟩ r ⟨done_,walk,so_far⟩ ran
  dsimp only at walk so_far
  unfold DllPlan.move_tables_loop.body at ran
  obtain ⟨⟨o,it',put⟩,took,ran⟩ := bound ran
  rcases MutWalk.next_ok walk took with ⟨rfl,over,all⟩ | ⟨p,rfl,here,next⟩
  · cases same ran
    dsimp only
    rw [all,List.drop_of_length_le over,List.append_nil]
    rwa [List.take_of_length_le over] at so_far
  · have grown {q : ImportPlan} (h : Along old.val new.val p q) :
        List.Forall₂ (Along old.val new.val) (s.val.take (done_ ++ [q]).length) (done_ ++ [q]) := by
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
      rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem lt,is]
      exact List.rel_append so_far (.cons h .nil)
    rcases ParseRun.tested (c := p.by_ordinal = true) ran with ⟨ord,ran⟩ | ⟨ord,ran⟩
    · cases same ran
      exact ⟨_,next _,grown ⟨rfl,rfl,rfl,fun h => by rw [ord] at h; cases h⟩⟩
    · obtain ⟨v,at_,ran⟩ := bound ran
      cases same ran
      have ord : p.by_ordinal = false := by simpa using ord
      obtain ⟨after,low⟩ := behind p (List.mem_of_getElem? here) ord
      exact ⟨_,next _,grown ⟨rfl,rfl,rfl,fun _ => moved_ok at_ after low small⟩⟩

/-- `e` is `d` with its tables and texts moved. -/
structure Carried (old new : Nat) (d e : DllPlan) : Prop where
  row : e.descriptor_off = d.descriptor_off
  called : e.name = d.name
  ilt : e.ilt_off.val = d.ilt_off.val-old+new
  iat : e.iat_off.val = d.iat_off.val-old+new
  text : e.name_rva_off.val = d.name_rva_off.val-old+new
  imports : List.Forall₂ (Along old new) d.imports.val e.imports.val

/-- All of a library's tables and texts are behind `old`. -/
structure Follows (old : Nat) (d : DllPlan) : Prop where
  ilt : old ≤ d.ilt_off.val ∧ d.ilt_off.val < 2^62
  iat : old ≤ d.iat_off.val ∧ d.iat_off.val < 2^62
  text : old ≤ d.name_rva_off.val ∧ d.name_rva_off.val < 2^62
  imports : ∀ p ∈ d.imports.val, Behind old p

theorem library_ok {d e : DllPlan} {old new : Std.U64} (follows : Follows old.val d) (small : new.val < 2^62) (ran : DllPlan.move_tables d false old new = ok e) :
    Carried old.val new.val d e := by
  unfold DllPlan.move_tables at ran
  obtain ⟨a,ilt,ran⟩ := bound ran
  obtain ⟨b,iat,ran⟩ := bound ran
  simp only [Bool.false_eq_true,ite_false] at iat
  obtain ⟨c,text,ran⟩ := bound ran
  obtain ⟨⟨it,back⟩,into,ran⟩ := bound ran
  cases same into
  obtain ⟨im,looped,ran⟩ := bound ran
  cases same ran
  exact ⟨rfl,rfl,moved_ok ilt follows.ilt.1 follows.ilt.2 small,moved_ok iat follows.iat.1 follows.iat.2 small,moved_ok text follows.text.1 follows.text.2 small,
    hints_ok follows.imports small looped⟩

private theorem libraries_ok {s : Slice DllPlan} {old new : Std.U64} {back} (follows : ∀ d ∈ s.val, Follows old.val d) (small : new.val < 2^62)
    (ran : Idata.align_tables_loop ⟨s,0⟩ (fun im => im) false old new = ok back) : List.Forall₂ (Carried old.val new.val) s.val back.slice.val := by
  unfold Idata.align_tables_loop at ran
  refine returns (fun st => ∃ done, MutWalk.Walk s st.1 st.2 done ∧ List.Forall₂ (Carried old.val new.val) (s.val.take done.length) done)
    (fun r => List.Forall₂ (Carried old.val new.val) s.val r.slice.val) ?_ ⟨[],MutWalk.starts s,by simp⟩ ran
  rintro ⟨it,back⟩ r ⟨done_,walk,so_far⟩ ran
  dsimp only at walk so_far
  unfold Idata.align_tables_loop.body at ran
  obtain ⟨⟨o,it',put⟩,took,ran⟩ := bound ran
  rcases MutWalk.next_ok walk took with ⟨rfl,over,all⟩ | ⟨p,rfl,here,next⟩
  · cases same ran
    dsimp only
    rw [all,List.drop_of_length_le over,List.append_nil]
    rwa [List.take_of_length_le over] at so_far
  · obtain ⟨e,turned,ran⟩ := bound ran
    cases same ran
    refine ⟨_,next _,?_⟩
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem lt,is]
    exact List.rel_append so_far (.cons (library_ok (follows p (List.mem_of_getElem? here)) small turned) .nil)

theorem hinted {old new : Nat} {ps qs : List ImportPlan} (h : List.Forall₂ (Along old new) ps qs) : ∀ {a b : Nat}, old ≤ a → Hinted a ps b →
    Hinted (a-old+new) qs (b-old+new) := by
  induction h with
  | nil => rintro a b _ h; unfold Hinted at h ⊢; rw [h]
  | cons one _ ih =>
    intro a b le h
    obtain ⟨name_,_,ord,off⟩ := one
    unfold Hinted at h ⊢
    rw [ord]
    split at h
    · rename_i is
      rw [ite_eq_left is]
      exact ih le h
    · rename_i is
      obtain ⟨at_,c,room_,rest⟩ := h
      rw [ite_eq_right is]
      refine ⟨by rw [off (by simpa using is),at_],c-old+new,by rw [name_]; omega,ih (by omega) rest⟩

theorem strung {old new : Nat} {ds es : List DllPlan} (h : List.Forall₂ (Carried old new) ds es) : ∀ {a b : Nat}, old ≤ a → Strung a ds b →
    Strung (a-old+new) es (b-old+new) := by
  induction h with
  | nil => rintro a b _ h; unfold Strung at h ⊢; rw [h]
  | @cons d e ds es one _ ih =>
    intro a b le h
    unfold Strung at h ⊢
    obtain ⟨at_,rest⟩ := h
    refine ⟨by rw [one.text,at_],?_⟩
    have := ih (a := a+d.name.bytes.val.length+1) (by omega) rest
    rw [one.called,show a-old+new+d.name.bytes.val.length+1 = a+d.name.bytes.val.length+1-old+new by omega]
    exact this

private theorem hints_behind {old : Nat} : ∀ {ps : List ImportPlan} {a b : Nat}, old ≤ a → b < 2^62 → Hinted a ps b → ∀ p ∈ ps, Behind old p
  | [], _, _, _, _, _ => by simp
  | p :: ps, a, b, le, small, h => by
    have whole := h.le
    unfold Hinted at h
    intro q mem ord
    split at h
    · rename_i is
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [is] at ord; cases ord
      · exact hints_behind le small h q mem ord
    · obtain ⟨at_,c,room_,rest⟩ := h
      rcases List.mem_cons.mp mem with rfl | mem
      · have := rest.le; omega
      · exact hints_behind (by omega) small rest q mem ord

private theorem strung_behind {old : Nat} : ∀ {ds : List DllPlan} {a b : Nat}, old ≤ a → b < 2^62 → Strung a ds b →
    a ≤ b ∧ ∀ d ∈ ds, old ≤ d.name_rva_off.val ∧ d.name_rva_off.val < 2^62
  | [], _, _, _, _, h => ⟨Nat.le_of_eq h,by simp⟩
  | d :: ds, a, b, le, small, h => by
    unfold Strung at h
    obtain ⟨at_,rest⟩ := h
    obtain ⟨le',each⟩ := strung_behind (old := old) (by omega) small rest
    refine ⟨by omega,fun e mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · exact each e mem

/-- **Where the tables are after the move.** The directory stays, and the rest is still arranged as planned. -/
theorem aligned_ok {t t' : Idata} {base w : Std.U64} {size ilt iat : Nat} {gs : List Library} (h : Arranged 0 size ilt iat w.val gs t)
    (rows : size ≤ ilt) (tables : ilt+room w.val gs ≤ iat) (wide : Idata.entry_width t = ok w) (power : w.val = 4 ∨ w.val = 8)
    (small : t.size.val < 2^61) (low : base.val < 2^61) (ran : Idata.align_tables t base = ok t') :
    t'.entry = t.entry ∧ ∃ ilt' iat' : Nat, size ≤ ilt' ∧ ilt'+room w.val gs ≤ iat' ∧ Arranged 0 size ilt' iat' w.val gs t' := by
  have stays : t.entry = t.entry ∧ ∃ ilt' iat' : Nat, size ≤ ilt' ∧ ilt'+room w.val gs ≤ iat' ∧ Arranged 0 size ilt' iat' w.val gs t :=
    ⟨rfl,_,_,rows,tables,h⟩
  unfold Idata.align_tables at ran
  obtain ⟨o,first_,ran⟩ := bound ran
  have view : (alloc.vec.Vec.deref t.dlls).val = t.dlls.val := PeBytes.viewed _
  have first_ : t.dlls.val[0]? = o := by
    rw [← view,← same first_]
    generalize (alloc.vec.Vec.deref t.dlls).val = l
    cases l <;> rfl
  cases o with
  | none => cases same ran; exact stays
  | some d =>
  obtain ⟨g,here,fits⟩ : ∃ g : Library, gs[0]? = some g ∧ Placed 0 ilt iat w.val gs 0 g d := by
    have lt : 0 < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp first_).1
    obtain ⟨e,there,fits⟩ := h.placed 0 _ (List.getElem?_eq_getElem lt)
    cases first_.symm.trans there
    exact ⟨_,List.getElem?_eq_getElem lt,fits⟩
  have old_ : d.ilt_off.val = ilt := by rw [fits.ilt]; simp [room]
  obtain ⟨f1,f2,g1,g2,g3,hints,strings⟩ := h.texts
  have le1 := hints.le
  obtain ⟨le2,names_⟩ := strung_behind (old := ilt) (by omega) (by omega) strings
  have hints_ := hints_behind (old := ilt) (by omega) (by omega) hints
  have dir_ := h.directory
  have extent := h.extent
  -- The new place of the first lookup table.
  obtain ⟨x1,a1,a2,v1⟩ := Straight.plus64 base t.dir_off (by simp [Std.U64.max,Std.U64.numBits]; omega)
  obtain ⟨x2,b1,b2,v2⟩ := Straight.plus64 x1 t.dir_size (by simp [Std.U64.max,Std.U64.numBits]; omega)
  simp only [a1,a2,b1,b2,lift,bind_ok,bind_tc_ok,wide] at ran
  obtain ⟨x3,up,ran⟩ := bound ran
  have up := up_ok power (by omega) up
  obtain ⟨new,c1,c2,v3⟩ := Straight.minus64 x3 base (by omega)
  simp only [c1,c2,lift,bind_ok,bind_tc_ok] at ran
  split at ran
  · cases same ran; exact stays
  obtain ⟨sz,s1,ran⟩ := bound ran
  obtain ⟨io,s2,ran⟩ := bound ran
  simp only [h.whole,Bool.false_eq_true,ite_false] at s2 ran
  obtain ⟨⟨it,back⟩,into,ran⟩ := bound ran
  cases same into
  obtain ⟨im,looped,ran⟩ := bound ran
  cases same ran
  have origin {k : Nat} {d : DllPlan} (at_ : t.dlls.val[k]? = some d) : ∃ g : Library, gs[k]? = some g ∧ Placed 0 ilt iat w.val gs k g d := by
    have lt : k < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨e,there,fits⟩ := h.placed k _ (List.getElem?_eq_getElem lt)
    cases at_.symm.trans there
    exact ⟨_,List.getElem?_eq_getElem lt,fits⟩
  have part (k : Nat) : room w.val (gs.take k) ≤ room w.val gs := by
    conv_rhs => rw [← List.take_append_drop k gs,room_append]
    omega
  have small' : new.val < 2^62 := by omega
  have start := h.slots_from
  have carried := libraries_ok (old := d.ilt_off) (new := new) (fun e mem => by
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨g,_,fits⟩ := origin at_
    have := part k
    refine ⟨?_,?_,by rw [old_]; exact names_ e mem,fun p hp => by rw [old_]; exact hints_ p (List.mem_flatMap.mpr ⟨e,mem,hp⟩)⟩
    · rw [fits.ilt,old_]; omega
    · rw [fits.iat,old_]; omega) small' looped
  have io_ := moved_ok s2 (by omega) (by omega) small'
  have sz_ := moved_ok s1 (by omega) (by omega) small'
  rw [old_] at carried io_ sz_
  refine ⟨rfl,new.val,iat-ilt+new.val,by omega,by omega,?_⟩
  have flat : List.Forall₂ (Along ilt new.val) (t.dlls.val.flatMap fun d => d.imports.val) (im.slice.val.flatMap fun d => d.imports.val) := by
    clear * - carried
    change List.Forall₂ (Carried ilt new.val) t.dlls.val _ at carried
    generalize t.dlls.val = xs at carried
    generalize im.slice.val = ys at carried
    induction carried with
    | nil => exact .nil
    | cons one _ ih => simp only [List.flatMap_cons]; exact List.rel_append one.imports ih
  refine ⟨h.directory,h.extent,rfl,by dsimp only; rw [io_,start],h.slots_size,?_,fun j g at_ => ?_,
    ⟨f1-ilt+new.val,f2-ilt+new.val,by omega,by omega,by omega,hinted flat (by omega) hints,?_⟩,h.slots⟩
  · exact carried.length_eq.symm.trans h.count
  · obtain ⟨e,there,fits⟩ := h.placed j g at_
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp there
    have lt' : j < im.slice.val.length := carried.length_eq ▸ lt
    have one := carried.get lt lt'
    simp only [List.get_eq_getElem] at one
    change Carried _ _ t.dlls.val[j] _ at one
    rw [is] at one
    refine ⟨_,List.getElem?_eq_getElem lt',by rw [one.called]; exact fits.called,by rw [one.row]; exact fits.row,by rw [one.ilt,fits.ilt]; omega,
      by rw [one.iat,fits.iat]; omega,?_⟩
    have copies := fits.imports
    have along := one.imports
    clear * - copies along
    generalize g.2.val = ns at copies
    generalize e.imports.val = bs at copies along
    generalize im.slice.val[j].imports.val = cs at along
    induction copies generalizing cs with
    | nil => cases along; exact .nil
    | cons one _ ih =>
      cases along with
      | cons a rest => exact .cons ⟨a.1.trans one.called,a.2.1.trans one.hint,a.2.2.1.trans one.ordinal⟩ (ih _ rest)
  · have := strung carried (by omega) strings
    rw [← sz_] at this
    exact this

#print axioms aligned_ok
#print axioms moved_ok
#print axioms hints_ok
#print axioms hinted
#print axioms strung
#print axioms library_ok
end ImportMoved
