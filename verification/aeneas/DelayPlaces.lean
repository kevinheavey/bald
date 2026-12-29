import MapLooks
import MutWalk
import AlignUp
import RunPacking
import DelayWrites

/-! Where Bald's planner of delayed imports puts slots, thunks, hints and names. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_delay_import
open std.collections.hash.map (HashMap)
open bald_pe_import (Needed)
open PartialLoop (bound returns next_element pushed)
open ParseRun (same branched)
open MapLooks (look)
open DelayStore (width)
namespace DelayPlaces
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Name := bstr.bstring.BString

/-- A library with its imports. -/
abbrev Library := bstr.bstr.BStr × alloc.vec.Vec Needed

/-! ## Numbers -/

theorem sum_val {a b c : Std.U64} (ran : write.sum a b = ok (.Ok c)) : c.val = a.val+b.val := by
  obtain ⟨r,run,is⟩ := DelayStore.sum_ok a b
  cases same (run.symm.trans ran)
  exact is c rfl

theorem product_val {a b c : Std.U64} (ran : place.product a b = ok (.Ok c)) : c.val = a.val*b.val := by
  unfold place.product at ran
  obtain ⟨o,run,ran⟩ := bound ran
  have := U64.checked_mul_bv_spec a b
  rw [same run] at this
  cases o with
  | none => cases same ran
  | some v => cases same ran; exact this.2.1

/-- A table of `n` words and eight zero bytes. -/
theorem size_ok {n : Std.Usize} {w c : Std.U64} (ran : place.table_size n w = ok (.Ok c)) : c.val = n.val*w.val+8 := by
  unfold place.table_size at ran
  obtain ⟨i,wide,ran⟩ := bound ran
  obtain ⟨r,mul,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · rw [sum_val ran,product_val mul,← same wide,ParseRun.widened64]
    rfl
  · exact (ParseRun.residual ran).elim

/-- What the tables of some libraries take. -/
def room (w : Nat) (l : List Library) : Nat := (l.map fun g => g.2.val.length*w+8).sum

theorem room_append {w : Nat} {l m : List Library} : room w (l ++ m) = room w l+room w m := by simp [room]

theorem tables_ok {groups : Slice Library} {w total : Std.U64} (ran : place.tables_size groups w = ok (.Ok total)) : total.val = room w.val groups.val := by
  unfold place.tables_size at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold place.tables_size_loop at ran
  refine returns (fun s => s.1.slice = groups ∧ s.1.i ≤ groups.val.length ∧ s.2.val = room w.val (groups.val.take s.1.i))
    (fun r => ∀ t, r = .Ok t → t.val = room w.val groups.val) ?_ ⟨rfl,by simp,by simp [room]⟩ ran total rfl
  rintro ⟨it,size⟩ r ⟨whole,within,so_far⟩ ran
  dsimp only at whole within so_far
  unfold place.tables_size_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    rintro t ⟨⟩
    have := (stop rfl).1
    rw [whole] at this
    rwa [List.take_of_length_le this] at so_far
  | some g =>
    obtain ⟨here,more⟩ := go g rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨r1,one,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    obtain ⟨r2,two,ran⟩ := bound ran
    obtain ⟨cf,go2,ran⟩ := bound ran
    obtain ⟨u,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    cases same ran
    refine ⟨same_.trans whole,by dsimp only; rw [more]; exact lt,?_⟩
    dsimp only
    rw [sum_val two,size_ok one,so_far,more,List.take_succ_eq_append_getElem lt,room_append,is]
    simp [room]

/-- The directory has a row for each library and an empty one. -/
theorem directory_ok {n c : Std.U64} (ran : place.directory_size n = ok (.Ok c)) : c.val = if n.val = 0 then 0 else 32*n.val+32 := by
  unfold place.directory_size at ran
  split at ran
  · rename_i zero
    cases same ran
    simp [zero]
  · rename_i some_
    obtain ⟨r,add,ran⟩ := bound ran
    obtain ⟨cf,go,ran⟩ := bound ran
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · have one : (1#u64 : Std.U64).val = 1 := rfl
      have rows : (32#u64 : Std.U64).val = 32 := rfl
      have : n.val ≠ 0 := fun h => some_ (by scalar_tac)
      rw [product_val ran,sum_val add,ite_eq_right this,one,rows]
      omega
    · exact (ParseRun.residual ran).elim

/-! ## Names as keys -/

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
    (ran : bald_pe_delay_import.std.collections.hash.map.HashMap.insert bstr.bstring.BString.Insts.CoreCmpEq hash build m k v = ok (old,m')) (q : Name) :
    look m' q = if q = k then some v else look m q := by
  unfold bald_pe_delay_import.std.collections.hash.map.HashMap.insert at ran
  rw [MapLooks.found _ _ _ (name_eq k),bind_ok] at ran
  simp only [MapLooks.filtered _ k (name_eq k),bind_tc_ok,bind_ok] at ran
  cases same ran
  refine (MapLooks.look_push ⟨m.entries.filter fun e => decide (k ≠ e.1)⟩ k q v).trans ?_
  rw [MapLooks.look_without]
  split <;> rfl

/-! ## Hints and thunks -/

/-- An import as the plan has it. -/
structure Copies (n : Needed) (p : Import) : Prop where
  called : p.name = n.name
  hint : p.hint = n.hint
  ordinal : p.by_ordinal = n.by_ordinal

/-- Hints and names one after another from `a` to `b`, each with its two bytes in front and a zero behind. -/
def Hinted : Nat → List Import → Nat → Prop
  | a, [], b => a = b
  | a, p :: ps, b => ∃ c, a ≤ c ∧ (p.by_ordinal = false → p.hint_name_off.val = a ∧ a+p.name.bytes.val.length+3 ≤ c) ∧ Hinted c ps b

/-- Thunks of `size` bytes in order, from `a` to `b`. -/
def Coded (size : Nat) : Nat → List Import → Nat → Prop
  | a, [], b => a = b
  | a, p :: ps, b => a ≤ p.thunk.val ∧ Coded size (p.thunk.val+size) ps b

theorem Hinted.append : ∀ {ps qs : List Import} {a b c : Nat}, Hinted a ps b → Hinted b qs c → Hinted a (ps ++ qs) c
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, ⟨c,le,own,rest⟩, k => ⟨c,le,own,rest.append k⟩

theorem Coded.append {size : Nat} : ∀ {ps qs : List Import} {a b c : Nat}, Coded size a ps b → Coded size b qs c → Coded size a (ps ++ qs) c
  | [], _, _, _, _, h, k => by cases h; exact k
  | _ :: _, _, _, _, _, ⟨le,rest⟩, k => ⟨le,rest.append k⟩

/-- Its length fits in memory. -/
def Short (n : Name) : Prop := n.bytes.val.length < 2^62

theorem name_ok {a b : Std.U64} {n : Needed} (short : Short n.name) (ran : place.after_name a n = ok (.Ok b)) :
    a.val ≤ b.val ∧ (n.by_ordinal = false → a.val+n.name.bytes.val.length+3 ≤ b.val) := by
  unfold place.after_name at ran
  split at ran
  · rename_i ord
    cases same ran
    exact ⟨Nat.le_refl _,fun h => by rw [ord] at h; cases h⟩
  · obtain ⟨_,e,ran⟩ := bound ran
    cases same e
    obtain ⟨i,wide,ran⟩ := bound ran
    have wide : i.val = n.name.bytes.val.length := by rw [← same wide,ParseRun.widened64]; rfl
    unfold Short at short
    obtain ⟨j,half,ran⟩ := bound ran
    have half : j.val = i.val/2 := by
      obtain ⟨z,run,e⟩ := UScalar.div_spec i (y := 2#u64) (by decide)
      rw [run] at half
      cases same half
      exact e
    obtain ⟨k,plus,ran⟩ := bound ran
    have two : (2#u64 : Std.U64).val = 2 := rfl
    have plus : k.val = j.val+2 := by
      have sum : PartialLoop.Sum j 2#u64 k := by first | exact .inl plus | exact .inr (same plus)
      rw [sum.val (by omega),two]
    obtain ⟨m,twice,ran⟩ := bound ran
    have twice : m.val = k.val*2 := by
      first
      | exact (ParseRun.times twice).trans (by rw [two])
      | rw [← same twice]
        simp only [core.num.U64.wrapping_mul_val_eq,U64.wrapping_mul_val_eq,two,U64.size]
        rw [Nat.mod_eq_of_lt (by rw [UScalar.size_UScalarTyU64,U64.size_def]; simp only [U64.numBits,UScalarTy.numBits]; omega)]
    have := sum_val ran
    exact ⟨by omega,fun _ => by omega⟩

theorem thunk_ok {a b : Std.U64} {guard : Bool} (ran : place.thunk_place a guard = ok (.Ok b)) : a.val ≤ b.val := by
  unfold place.thunk_place at ran
  split at ran
  · obtain ⟨o,up,ran⟩ := bound ran
    have found : o.map UScalar.val = if a.val+15 < 2^64 then some (RunPacking.up 16 a.val) else none := by
      have pow : (16#u64 : Std.U64).val.isPowerOfTwo := ⟨4,rfl⟩
      have h := (AlignUp.power_iff 16#u64).mp pow
      obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 16#u64 1#u64 (by decide)
      have value := AlignUp.checked (x := a) h mv
      unfold bald_arithmetic.checked_align_up_pow2 bald_arithmetic.Pow2Alignment.new at up
      simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,decide_eq_true_eq] at up
      unfold bald_arithmetic.Pow2Alignment.checked_align_up bald_arithmetic.Pow2Alignment.align_down at up
      simp only [pow,ite_true,bind_ok,sub,wrap,lift] at up
      refine Eq.trans ?_ value
      cases sum : Std.U64.checked_add a m with
      | none => rw [sum] at up; cases same up; rfl
      | some x => rw [sum] at up; rw [← same up]; rfl
    cases o with
    | none => cases same ran
    | some v =>
      cases same ran
      split at found
      · have := Option.some.inj found
        rw [this]
        exact (RunPacking.up_spec (by decide) _).1
      · cases found
  · cases same ran
    exact Nat.le_refl _

/-- The size of a thunk. -/
def thunkSize : Machine → Nat | .I386 => 10 | .Amd64 | .Arm64 => 12

theorem thunk_size_ok {m : Machine} {v : Std.U64} (ran : place.thunk_size m = ok v) : v.val = thunkSize m := by
  unfold place.thunk_size at ran
  cases m <;> cases same ran <;> rfl

theorem width_val {m : Machine} {v : Std.U64} (ran : write.width m = ok v) : v.val = width m := by
  obtain ⟨w,run,is⟩ := DelayStore.width_ok m
  cases same (run.symm.trans ran)
  exact is

/-! ## The imports of one library -/

theorem imports_ok {ns : Slice Needed} {m : Machine} {guard : Bool} {slot : Std.U64} {p p' : place.Placed} {es}
    (short : ∀ n ∈ ns.val, Short n.name) (apart : ns.val.Pairwise fun a b => a.symbol ≠ b.symbol)
    (ran : place.place_imports ns m guard slot p = ok (.Ok es,p')) : List.Forall₂ Copies ns.val es.val ∧ Hinted p.names.val es.val p'.names.val ∧
      Coded (thunkSize m) p.code.val es.val p'.code.val ∧
      (∀ (k : Nat) (n : Needed), ns.val[k]? = some n → ∃ v, look p'.slots n.symbol = some v ∧ v.val = slot.val+k*width m) ∧
      ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look p'.slots q = look p.slots q := by
  unfold place.place_imports at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  unfold place.place_imports_loop at ran
  refine returns (fun s => s.1.slice = ns ∧ s.1.i ≤ ns.val.length ∧ s.2.1.val = slot.val+s.1.i*width m ∧ List.Forall₂ Copies (ns.val.take s.1.i) s.2.2.2.val ∧
      Hinted p.names.val s.2.2.2.val s.2.2.1.names.val ∧ Coded (thunkSize m) p.code.val s.2.2.2.val s.2.2.1.code.val ∧
      (∀ (k : Nat) (n : Needed), k < s.1.i → ns.val[k]? = some n → ∃ v, look s.2.2.1.slots n.symbol = some v ∧ v.val = slot.val+k*width m) ∧
      ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look s.2.2.1.slots q = look p.slots q)
    (fun r => ∀ es, r.1 = .Ok es → List.Forall₂ Copies ns.val es.val ∧ Hinted p.names.val es.val r.2.names.val ∧
      Coded (thunkSize m) p.code.val es.val r.2.code.val ∧
      (∀ (k : Nat) (n : Needed), ns.val[k]? = some n → ∃ v, look r.2.slots n.symbol = some v ∧ v.val = slot.val+k*width m) ∧
      ∀ q, (∀ n ∈ ns.val, n.symbol ≠ q) → look r.2.slots q = look p.slots q) ?_ ?_ ran es rfl
  case refine_2 =>
    exact ⟨rfl,by simp,by simp,by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity,Hinted],
      by simp [alloc.vec.Vec.with_capacity,Coded],by simp,fun _ _ => rfl⟩
  rintro ⟨it,sl,p1,done_⟩ r ⟨whole,within,slot_,copies,hinted,coded,slots,others⟩ ran
  dsimp only at whole within slot_ copies hinted coded slots others
  unfold place.place_imports_loop.body at ran
  obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
  obtain ⟨same_,stop,go⟩ := next_element _ took
  cases o with
  | none =>
    cases same ran
    rintro ps ⟨⟩
    have over := (stop rfl).1
    rw [whole] at over
    rw [List.take_of_length_le over] at copies
    exact ⟨copies,hinted,coded,fun k n at_ => slots k n (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 over) at_,others⟩
  | some n =>
    obtain ⟨here,more⟩ := go n rfl
    rw [whole] at here
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have mem : n ∈ ns.val := List.mem_of_getElem? here
    obtain ⟨_,e,ran⟩ := bound ran
    cases same ((name_clone _).symm.trans e)
    obtain ⟨⟨old,m2⟩,stored,ran⟩ := bound ran
    have has := insert_ok stored
    obtain ⟨w,wide,ran⟩ := bound ran
    have wide := width_val wide
    obtain ⟨r1,one,ran⟩ := bound ran
    obtain ⟨cf,go1,ran⟩ := bound ran
    obtain ⟨sl',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    obtain ⟨r2,two,ran⟩ := bound ran
    obtain ⟨cf,go2,ran⟩ := bound ran
    obtain ⟨names',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go2
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    obtain ⟨r3,three,ran⟩ := bound ran
    obtain ⟨cf,go3,ran⟩ := bound ran
    obtain ⟨thunk,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go3
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    obtain ⟨⟨old',m3⟩,_,ran⟩ := bound ran
    obtain ⟨ts,sized,ran⟩ := bound ran
    obtain ⟨r4,four,ran⟩ := bound ran
    obtain ⟨cf,go4,ran⟩ := bound ran
    obtain ⟨code',rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go4
    case inr =>
      obtain ⟨_,back,ran⟩ := bound ran
      cases same ran
      rintro t rfl
      exact (ParseRun.residual back).elim
    obtain ⟨_,e,ran⟩ := bound ran
    cases same ((name_clone _).symm.trans e)
    obtain ⟨done',push,ran⟩ := bound ran
    cases same ran
    have put := pushed _ push
    obtain ⟨le,own⟩ := name_ok (short n mem) two
    refine ⟨same_.trans whole,by dsimp only; rw [more]; exact lt,by dsimp only; rw [sum_val one,slot_,more,wide]; ring,?_,?_,?_,fun k n' small at_ => ?_,fun q no => ?_⟩
    · dsimp only
      rw [more,List.take_succ_eq_append_getElem lt,is,put]
      exact List.rel_append copies (.cons ⟨rfl,rfl,rfl⟩ .nil)
    · dsimp only
      rw [put]
      exact hinted.append ⟨_,le,fun h => ⟨rfl,own h⟩,rfl⟩
    · dsimp only
      rw [put]
      exact coded.append ⟨thunk_ok three,by rw [sum_val four,thunk_size_ok sized]; rfl⟩
    · dsimp only at small ⊢
      rw [has]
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
    · dsimp only
      rw [has,ite_eq_right fun h => no n mem h.symm]
      exact others q no

/-! ## The names of the libraries -/

/-- Strings with their zeros one after another, from `a` to `b`. -/
def Strung : Nat → List Dll → Nat → Prop
  | a, [], b => a = b
  | a, d :: ds, b => d.name_off.val = a ∧ Strung (a+d.name.bytes.val.length+1) ds b

/-- `d` is `e` with a place for the name. -/
def Moved (e d : Dll) : Prop := ∃ at_, d = {e with name_off := at_}

theorem names_ok {ds : Slice Dll} {text last : Std.U64} {out} (short : ∀ d ∈ ds.val, Short d.name) (ran : place.place_dll_names ds text = ok (.Ok last,out)) :
    List.Forall₂ Moved ds.val out.val ∧ Strung text.val out.val last.val := by
  unfold place.place_dll_names at ran
  obtain ⟨⟨it,put⟩,e,ran⟩ := bound ran
  cases same e
  obtain ⟨⟨r,back⟩,looped,ran⟩ := bound ran
  cases same ran
  change List.Forall₂ Moved ds.val back.slice.val ∧ Strung text.val back.slice.val last.val
  unfold place.place_dll_names_loop at looped
  refine returns (fun s => ∃ done, MutWalk.Walk ds s.1 s.2.1 done ∧ List.Forall₂ Moved (ds.val.take done.length) done ∧ Strung text.val done s.2.2.val)
    (fun r => ∀ last, r.1 = .Ok last → List.Forall₂ Moved ds.val r.2.slice.val ∧ Strung text.val r.2.slice.val last.val) ?_
    ?_ looped last rfl
  case refine_2 => exact ⟨[],MutWalk.starts ds,by simp,rfl⟩
  rintro ⟨it,back,tx⟩ r ⟨done_,walk,moved,strung⟩ ran
  dsimp only at walk moved strung
  unfold place.place_dll_names_loop.body at ran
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
    have more : ∀ {l : List Dll} {a b : Nat} {d : Dll}, Strung a l b → d.name_off.val = b → Strung a (l ++ [d]) (b+d.name.bytes.val.length+1) := by
      intro l
      induction l with
      | nil => rintro a b d rfl h; exact ⟨h,rfl⟩
      | cons x l ih => rintro a b d ⟨h,k⟩ e; exact ⟨h,ih k e⟩
    refine ⟨_,next _,?_,?_⟩
    · rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem lt,is]
      exact List.rel_append moved (.cons ⟨_,rfl⟩ .nil)
    · dsimp only
      rw [sum_val one,len]
      exact more (d := {d with name_off := tx}) strung rfl

#print axioms imports_ok
#print axioms names_ok
#print axioms tables_ok
#print axioms directory_ok
#print axioms size_ok
#print axioms name_ok
end DelayPlaces
