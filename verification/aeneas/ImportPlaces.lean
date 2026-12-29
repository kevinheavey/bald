import ImportGroups
import MapLooks
import AlignUp

/-! Where Bald's import planner puts slots, hints and names. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open std.collections.hash.map (HashMap)
open PartialLoop (bound returns next_element pushed)
open ParseRun (same branched)
open MapLooks (look)
open ImportSizes ImportGroups
namespace ImportPlaces
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Name := bstr.bstring.BString

theorem same_name {a b : Name} : a = b ↔ a.bytes.val = b.bytes.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases a; cases b
    congr 1
    exact alloc.vec.Vec.ext _ _ h

instance : DecidableEq Name := fun _ _ => decidable_of_iff _ same_name.symm

private theorem name_eq (a b : Name) : bstr.bstring.BString.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  change bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq a b = _
  unfold bstr.bstring.BString.Insts.CoreCmpPartialEqBString.eq
  have whole (v : alloc.vec.Vec Std.U8) : ∃ w, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v () = ok w ∧ w.val = v.val :=
    ⟨v.slice,by simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFullSlice.index,bind_ok],rfl⟩
  obtain ⟨x,one,xv⟩ := whole a.bytes
  obtain ⟨y,two,yv⟩ := whole b.bytes
  simp only [bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,bind_ok,one,two]
  rw [core.slice.cmp.PartialEqSlice.eq_u8,xv,yv]
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) := List.map_injective_iff.mpr fun x y h => by scalar_tac
  rw [ok.injEq]
  exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff,same_name])

private theorem name_clone (a : Name) : bstr.bstring.BString.Insts.CoreCloneClone.clone a = ok a := by
  obtain ⟨s,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := a.bytes.slice) (fun _ _ => rfl))
  subst e
  simp [bstr.bstring.BString.Insts.CoreCloneClone.clone,alloc.vec.CloneVec.clone,run]

/-- Storing a value for a name. -/
theorem insert_ok {V S H : Type} {hash : core.hash.Hash Name} {build : core.hash.BuildHasher S H} {m m' : HashMap Name V} {k : Name} {v : V} {old}
    (ran : bald_pe_import.std.collections.hash.map.HashMap.insert bstr.bstring.BString.Insts.CoreCmpEq hash build m k v = ok (old,m')) (q : Name) :
    look m' q = if q = k then some v else look m q := by
  unfold bald_pe_import.std.collections.hash.map.HashMap.insert at ran
  rw [MapLooks.found _ _ _ (name_eq k),bind_ok] at ran
  simp only [MapLooks.filtered _ k (name_eq k),bind_tc_ok,bind_ok] at ran
  cases same ran
  refine (MapLooks.look_push ⟨m.entries.filter fun e => decide (k ≠ e.1)⟩ k q v).trans ?_
  rw [MapLooks.look_without]
  split <;> rfl

/-! ## The imports of one library -/

/-- An import as the plan has it. -/
structure Copies (n : Needed) (p : ImportPlan) : Prop where
  called : p.name = n.name
  hint : p.hint = n.hint
  ordinal : p.by_ordinal = n.by_ordinal

/-- Hints and names one after another from `a` to `b`, each with its two bytes in front and a zero behind. -/
def Hinted : Nat → List ImportPlan → Nat → Prop
  | a, [], b => a = b
  | a, p :: ps, b => if p.by_ordinal then Hinted a ps b else p.hint_name_off.val = a ∧ ∃ c, a+p.name.bytes.val.length+3 ≤ c ∧ Hinted c ps b

theorem Hinted.le : ∀ {ps : List ImportPlan} {a b : Nat}, Hinted a ps b → a ≤ b
  | [], _, _, h => Nat.le_of_eq h
  | p :: _, _, _, h => by
    unfold Hinted at h
    split at h
    · exact h.le
    · obtain ⟨_,c,le,rest⟩ := h
      have := rest.le
      omega

theorem Hinted.append : ∀ {ps qs : List ImportPlan} {a b c : Nat}, Hinted a ps b → Hinted b qs c → Hinted a (ps ++ qs) c
  | [], _, _, _, _, h, k => by cases h; exact k
  | p :: _, _, _, _, _, h, k => by
    unfold Hinted at h
    rw [List.cons_append]
    unfold Hinted
    split
    · rename_i is
      rw [ite_eq_left is] at h
      exact h.append k
    · rename_i is
      rw [ite_eq_right is] at h
      obtain ⟨at_,d,le,rest⟩ := h
      exact ⟨at_,d,le,rest.append k⟩

/-- A name that fits in memory. -/
def Short (n : Name) : Prop := n.bytes.val.length < 2^62

private theorem up_ok {a w : Nat} (pos : 0 < w) : a ≤ RunPacking.up w a ∧ RunPacking.up w a < a+w ∧ w ∣ RunPacking.up w a := by
  obtain ⟨one,two,three⟩ := RunPacking.up_spec pos a
  exact ⟨one,three,Nat.dvd_of_mod_eq_zero two⟩

theorem align_ok {a b w : Std.U64} (ran : align_up a w = ok (.Ok b)) : a.val ≤ b.val ∧ b.val < a.val+w.val ∧ w.val ∣ b.val := by
  unfold align_up at ran
  obtain ⟨o,up,ran⟩ := bound ran
  have := layout ran
  subst this
  have found : (some b).map UScalar.val = if w.val.isPowerOfTwo ∧ a.val+(w.val-1) < 2^64 then some (RunPacking.up w.val a.val) else none := by
    unfold bald_arithmetic.checked_align_up_pow2 bald_arithmetic.Pow2Alignment.new at up
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,decide_eq_true_eq] at up
    by_cases pow : w.val.isPowerOfTwo
    · have h := (AlignUp.power_iff w).mp pow
      obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 w 1#u64 (by have := h.pos; scalar_tac)
      replace mv : m.val = w.val-1 := by scalar_tac
      have value := AlignUp.checked (x := a) h mv
      unfold bald_arithmetic.Pow2Alignment.checked_align_up bald_arithmetic.Pow2Alignment.align_down at up
      simp only [pow,ite_true,bind_ok,sub,wrap,lift] at up
      simp only [pow,true_and]
      rw [← value]
      cases sum : Std.U64.checked_add a m with
      | none => rw [sum] at up; cases same up
      | some x => rw [sum] at up; rw [← same up]; rfl
    · simp only [pow,ite_false,bind_ok] at up
      cases same up
  split at found
  · rename_i h
    have pos : 0 < w.val := Nat.pos_of_ne_zero fun h0 => by
      have := (AlignUp.power_iff w).mp h.1
      have := this.pos
      omega
    have is := Option.some.inj found
    rw [is]
    exact up_ok pos
  · cases found

theorem imports_ok {ns : Slice Needed} {w slot text text' : Std.U64} {m m' : HashMap Name Std.U64} {ps}
    (short : ∀ n ∈ ns.val, Short n.name) (apart : ns.val.Pairwise fun a b => a.symbol ≠ b.symbol)
    (ran : place_imports ns w slot text m = ok (.Ok ps,text',m')) : List.Forall₂ Copies ns.val ps.val ∧ Hinted text.val ps.val text'.val ∧
      (∀ (k : Nat) (n : Needed), ns.val[k]? = some n → ∃ v, look m' n.symbol = some v ∧ v.val = slot.val+k*w.val) ∧
      ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look m' q = look m q := by
  unfold place_imports at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold place_imports_loop at ran
  refine returns (fun s => s.1.slice = ns ∧ s.1.i ≤ ns.val.length ∧ s.2.1.val = slot.val+s.1.i*w.val ∧ List.Forall₂ Copies (ns.val.take s.1.i) s.2.2.2.2.val ∧
      Hinted text.val s.2.2.2.2.val s.2.2.1.val ∧
      (∀ (k : Nat) (n : Needed), k < s.1.i → ns.val[k]? = some n → ∃ v, look s.2.2.2.1 n.symbol = some v ∧ v.val = slot.val+k*w.val) ∧
      ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look s.2.2.2.1 q = look m q)
    (fun r => ∀ ps, r.1 = .Ok ps → List.Forall₂ Copies ns.val ps.val ∧ Hinted text.val ps.val r.2.1.val ∧
      (∀ (k : Nat) (n : Needed), ns.val[k]? = some n → ∃ v, look r.2.2 n.symbol = some v ∧ v.val = slot.val+k*w.val) ∧
      ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look r.2.2 q = look m q) ?_ ?_ ran ps rfl
  case refine_2 =>
    exact ⟨rfl,by simp,by simp,by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity,Hinted],by simp,fun _ _ => rfl⟩
  rintro ⟨it,sl,tx,m1,done_⟩ r ⟨whole,within,slot_,copies,hinted,slots,others⟩ ran
  dsimp only at whole within slot_ copies hinted slots others
  unfold place_imports_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    rintro ps ⟨⟩
    have over := (stop rfl).1
    rw [whole] at over
    rw [List.take_of_length_le over] at copies
    exact ⟨copies,hinted,fun k n at_ => slots k n (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_,others⟩
  | some n =>
    obtain ⟨here,more⟩ := go n rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have mem : n ∈ ns.val := List.mem_of_getElem? here
    obtain ⟨_,e,ran⟩ := bound ran
    cases same ((name_clone _).symm.trans e)
    obtain ⟨⟨old,m2⟩,stored,ran⟩ := bound ran
    have has := insert_ok stored
    obtain ⟨r1,one,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨sl',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    have next {p : ImportPlan} {tx' : Std.U64} {done' : alloc.vec.Vec ImportPlan} (copy : Copies n p) (hint : Hinted tx.val [p] tx'.val)
        (put : done'.val = done_.val ++ [p]) : it'.slice = ns ∧ it'.i ≤ ns.val.length ∧ sl'.val = slot.val+it'.i*w.val ∧
        List.Forall₂ Copies (ns.val.take it'.i) done'.val ∧ Hinted text.val done'.val tx'.val ∧
        (∀ (k : Nat) (n : Needed), k < it'.i → ns.val[k]? = some n → ∃ v, look m2 n.symbol = some v ∧ v.val = slot.val+k*w.val) ∧
        ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look m2 q = look m q := by
      refine ⟨same_.trans whole,by rw [more]; exact lt,by rw [add_ok one,slot_,more]; ring,?_,by rw [put]; exact hinted.append hint,
        fun k n' small at_ => ?_,fun q no => ?_⟩
      · rw [more,List.take_succ_eq_append_getElem lt,is,put]
        exact List.rel_append copies (.cons copy .nil)
      · rw [has]
        by_cases last : k = it.i
        · subst last
          cases Option.some.inj (here.symm.trans at_)
          exact ⟨sl,by simp,slot_⟩
        · have more : it'.i = it.i+1 := more
          have small : k < it.i := by omega
          obtain ⟨lt',is'⟩ := List.getElem?_eq_some_iff.mp at_
          have differ : n'.symbol ≠ n.symbol := by
            rw [← is,← is']
            exact List.pairwise_iff_getElem.mp apart k it.i lt' lt small
          rw [ite_eq_right differ]
          exact slots k n' small at_
      · rw [has,ite_eq_right fun h => no n mem h.symm]
        exact others q no
    dsimp only at ran
    by_cases ord : n.by_ordinal = true
    · rw [ite_eq_left ord] at ran
      obtain ⟨_,e,ran⟩ := bound ran
      cases same ((name_clone _).symm.trans e)
      obtain ⟨done',push,ran⟩ := bound ran
      cases same ran
      exact next ⟨rfl,rfl,rfl⟩ (by simp [Hinted,ord]) (pushed _ push)
    · rw [ite_eq_right ord] at ran
      obtain ⟨_,e,ran⟩ := bound ran
      cases same e
      obtain ⟨i,wide,ran⟩ := bound ran
      obtain ⟨j,plus,ran⟩ := bound ran
      obtain ⟨r2,two,ran⟩ := bound ran
      obtain ⟨cf,go2,ran⟩ := bound ran
      obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
      case inr =>
        obtain ⟨_,back,ran⟩ := bound ran
        cases same ran
        rintro t rfl
        exact (ParseRun.residual back).elim
      obtain ⟨r3,three,ran⟩ := bound ran
      obtain ⟨cf,go3,ran⟩ := bound ran
      obtain ⟨tx',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go3
      case inr =>
        obtain ⟨_,back,ran⟩ := bound ran
        cases same ran
        rintro t rfl
        exact (ParseRun.residual back).elim
      obtain ⟨_,e,ran⟩ := bound ran
      cases same ((name_clone _).symm.trans e)
      obtain ⟨done',push,ran⟩ := bound ran
      cases same ran
      have len : j.val = n.name.bytes.val.length+3 := by
        have three : (3#u64 : Std.U64).val = 3 := rfl
        have wide : i.val = n.name.bytes.val.length := by rw [← same wide,ParseRun.widened64]; rfl
        have := short n mem
        unfold Short at this
        have sum : PartialLoop.Sum i 3#u64 j := by first | exact .inl plus | exact .inr (same plus)
        rw [sum.val (by omega),wide,three]
      have up := align_ok three
      have sum := add_ok two
      exact next ⟨rfl,rfl,rfl⟩ (by
        simp only [Hinted,ord,Bool.false_eq_true,ite_false]
        exact ⟨trivial,tx'.val,by omega,rfl⟩) (pushed _ push)

/-! ## All libraries -/

/-- Strings with their zeros one after another, from `a` to `b`. -/
def Strung : Nat → List DllPlan → Nat → Prop
  | a, [], b => a = b
  | a, d :: ds, b => d.name_rva_off.val = a ∧ Strung (a+d.name.bytes.val.length+1) ds b

/-- A library as the plan has it, but not where its name is. -/
structure Placed (dir ilt iat w : Nat) (gs : List Library) (j : Nat) (g : Library) (d : DllPlan) : Prop where
  called : d.name.bytes.val = g.1.val
  row : d.descriptor_off.val = dir+20*j
  ilt : d.ilt_off.val = ilt+room w (gs.take j)
  iat : d.iat_off.val = iat+room w (gs.take j)
  imports : List.Forall₂ Copies g.2.val d.imports.val

/-- `d` is `e` with a place for the name. -/
def Moved (e d : DllPlan) : Prop := d.descriptor_off = e.descriptor_off ∧ d.name = e.name ∧ d.ilt_off = e.ilt_off ∧ d.iat_off = e.iat_off ∧ d.imports = e.imports

theorem Placed.moved {dir ilt iat w gs j g e d} (h : Placed dir ilt iat w gs j g e) (m : Moved e d) : Placed dir ilt iat w gs j g d := by
  obtain ⟨a,b,c,x,y⟩ := m
  exact ⟨b ▸ h.called,a ▸ h.row,c ▸ h.ilt,x ▸ h.iat,y ▸ h.imports⟩

theorem names_ok {ds : Slice DllPlan} {text last : Std.U64} {out} (short : ∀ d ∈ ds.val, Short d.name) (ran : place_dll_names ds text = ok (.Ok last,out)) :
    List.Forall₂ Moved ds.val out.val ∧ Strung text.val out.val last.val := by
  unfold place_dll_names at ran
  obtain ⟨⟨it,put⟩,e,ran⟩ := bound ran
  cases same e
  obtain ⟨⟨r,back⟩,looped,ran⟩ := bound ran
  cases same ran
  change List.Forall₂ Moved ds.val back.slice.val ∧ Strung text.val back.slice.val last.val
  unfold place_dll_names_loop at looped
  refine returns (fun s => ∃ done, MutWalk.Walk ds s.1 s.2.1 done ∧ List.Forall₂ Moved (ds.val.take done.length) done ∧ Strung text.val done s.2.2.val)
    (fun r => ∀ last, r.1 = .Ok last → List.Forall₂ Moved ds.val r.2.slice.val ∧ Strung text.val r.2.slice.val last.val) ?_
    ?_ looped last rfl
  case refine_2 => exact ⟨[],MutWalk.starts ds,by simp,rfl⟩
  rintro ⟨it,back,tx⟩ r ⟨done_,walk,moved,strung⟩ ran
  dsimp only at walk moved strung
  unfold place_dll_names_loop.body at ran
  obtain ⟨⟨o,it',put⟩,took,ran⟩ := bound ran
  rcases MutWalk.next_ok walk took with ⟨rfl,over,all⟩ | ⟨d,rfl,here,next⟩
  · cases same ran
    rintro last ⟨⟩
    dsimp only
    rw [all,List.drop_of_length_le over,List.append_nil]
    rw [List.take_of_length_le over] at moved
    exact ⟨moved,strung⟩
  · obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨i,wide,ran⟩ := bound ran
    obtain ⟨j,plus,ran⟩ := bound ran
    obtain ⟨r1,one,ran⟩ := bound ran
    obtain ⟨cf,go,ran⟩ := bound ran
    obtain ⟨tx',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      obtain ⟨_,back_,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back_).elim
    cases same ran
    have len : j.val = d.name.bytes.val.length+1 := by
      have one : (1#u64 : Std.U64).val = 1 := rfl
      have wide : i.val = d.name.bytes.val.length := by rw [← same wide,ParseRun.widened64]; rfl
      have := short d (List.mem_of_getElem? here)
      unfold Short at this
      have sum : PartialLoop.Sum i 1#u64 j := by first | exact .inl plus | exact .inr (same plus)
      rw [sum.val (by omega),wide,one]
    have more : ∀ {l : List DllPlan} {a b : Nat} {d : DllPlan}, Strung a l b → d.name_rva_off.val = b → Strung a (l ++ [d]) (b+d.name.bytes.val.length+1) := by
      intro l
      induction l with
      | nil => rintro a b d rfl h; exact ⟨h,rfl⟩
      | cons x l ih => rintro a b d ⟨h,k⟩ e; exact ⟨h,ih k e⟩
    refine ⟨_,next _,?_,?_⟩
    · rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem lt,is]
      exact List.rel_append moved (.cons ⟨rfl,rfl,rfl,rfl,rfl⟩ .nil)
    · dsimp only
      rw [add_ok one,len]
      exact more (d := {d with name_rva_off := tx}) strung rfl

#print axioms insert_ok
#print axioms align_ok
#print axioms imports_ok
#print axioms names_ok
end ImportPlaces
