import WasmPatchLoop
import WasmLinkStores
import EachMut

/-! The addresses that start-up code stores into data, as `Records.target` has them. -/
open Aeneas Aeneas.Std Result bald_wasm_patch WasmLink.Meaning
namespace WasmPatch
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] {p : Patcher} {object : Nat → Nat} {bases : stores.Bases}

/-- What `Bases` and the patcher's tables say of a loader. -/
def loader (p : Patcher) (b : stores.Bases) : Loader where
  given t := (find (global p.dynamic_got (key t))).map (·.val)
  memory := b.memory.val
  table := b.table.val
  moves t := decide (t.1 = b.own.val) || (symbol? p t).any fun x => decide (x.2.flags.val &&& 0x200 = 0 ∧ x.2.flags.val &&& 0x10 = 0)
  wide := b.memory64

def computed : bald_wasm_shared.shared.Address → Computed
  | .Absolute n => .absolute n.val
  | .BasePlus g n => .plus g.val n.val
  | .GotPlus g n => .given g.val n.val

/-- A sum that wraps, cut to the bits of an address. -/
theorem cut {wide : Bool} (top : WasmField.Limit wide p.address_limit) (v : Std.U64) (a : Std.I64) :
    (core.num.U64.wrapping_add v (IScalar.hcast .U64 a) &&& p.address_limit).val = (records p object).low ((v.val : Int)+a.val) := by
  have bits : ∃ n ≤ 64, p.address_limit.val = 2^n-1 := by
    unfold WasmField.Limit at top
    cases wide <;> simp at top
    · exact ⟨32,by decide,top⟩
    · exact ⟨64,by decide,top⟩
  obtain ⟨n,le,top⟩ := bits
  have pos := Nat.two_pow_pos n
  rw [UScalar.val_and,top,Nat.and_two_pow_sub_one_eq_mod]
  unfold Records.low
  have limit : (records p object).limit+1 = 2^n := by show p.address_limit.val+1 = _; omega
  rw [show (((records p object).limit : Int)+1) = 2^n by exact_mod_cast limit]
  have cast : ((IScalar.hcast .U64 a).val : Int) = a.val % 2^64 := by
    rw [IScalar.hcast_val_eq]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have sum : ((core.num.U64.wrapping_add v (IScalar.hcast .U64 a)).val : Int) = ((v.val : Int)+a.val) % 2^64 := by
    rw [core.num.U64.wrapping_add_val_eq]
    push_cast
    rw [cast,show ((UScalar.size .U64 : Nat) : Int) = 2^64 by simp [U64.size,U64.numBits],Int.add_emod_emod]
    norm_num
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt pos))]
  push_cast
  rw [sum]
  exact Int.emod_emod_of_dvd _ (by exact_mod_cast Nat.pow_dvd_pow 2 le)

omit [Calls σ] in
private theorem none_same {t : Key} {o : Option Std.U32} (h : global p.dynamic_got t = ok o) : (loader p bases).given (row t) = o.map (·.val) := by
  simp [loader,find_ok h]

private theorem copied {α : Type} {i : core.marker.Copy α} {o o' : Option α} (h : core.option.Option.copied i o = ok o') : o' = o := by
  cases o <;> simp [core.option.Option.copied] at h <;> exact h.symm

theorem direct_ok {t : Key} {v : Std.U64} {a : FunctionAddress} (h : Patcher.direct_function p v = ok (.Ok a)) :
    ((records p object).stub v.val = true ∧ a = .Null) ∨ ((records p object).stub v.val = false ∧ ∃ n, a = .Slot n ∧ (records p object).slot (row t) v.val = some n.val) := by
  unfold Patcher.direct_function at h
  obtain ⟨b,hb,h⟩ := bind_ok_ex h
  rw [stub_ok hb]
  unfold FunctionAddress.direct at h
  split at h
  next yes => cases fine h; exact .inl ⟨yes,rfl⟩
  next no =>
    obtain ⟨o,ho,h⟩ := bind_ok_ex h
    obtain ⟨o1,ho1,h⟩ := bind_ok_ex h
    cases context_ok _ h
    refine .inr ⟨by simpa using no,?_⟩
    change Patcher.direct_function.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once (p.table_ids,v) () = ok o at ho
    unfold Patcher.direct_function.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once at ho
    obtain ⟨o2,ho2,ho⟩ := bind_ok_ex ho
    cases copied ho
    cases o with
    | none => simp [core.option.Option.map] at ho1
    | some n =>
      refine ⟨n,by simpa [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleU64FunctionAddress.call_once,FunctionAddress.Slot.constructor] using ho1.symm,?_⟩
      simp [records,find_ok ho2]

/-- **The address of a symbol**, as `target_address` returns it. -/
theorem target_ok {t : Key} {n : Std.I64} {a} {wide : Bool} (top : WasmField.Limit wide p.address_limit) (run : stores.Patcher.target_address p bases t n = ok (.Ok a)) :
    (records p object).target (loader p bases) (row t) n.val = some (computed a) := by
  have zero (v : Std.I64) : (IScalar.hcast .U64 v &&& p.address_limit).val = (records p object).low v.val := by
    have := cut (object := object) top 0#u64 v
    have same : core.num.U64.wrapping_add 0#u64 (IScalar.hcast .U64 v) = IScalar.hcast .U64 v := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_add_val_eq]
      have := (IScalar.hcast .U64 v : Std.U64).hBounds
      simp only [show (0#u64 : Std.U64).val = 0 from rfl,Nat.zero_add]
      exact Nat.mod_eq_of_lt (by simpa only [UScalar.size] using this)
    rw [same] at this
    rw [this]
    congr 1
    exact Int.zero_add _
  have null : (core.num.U64.wrapping_add 0#u64 (IScalar.hcast .U64 n) &&& p.address_limit).val = (records p object).low n.val := by
    rw [cut (object := object) top]
    exact congrArg _ (Int.zero_add _)
  unfold stores.Patcher.target_address at run
  obtain ⟨o,ho,run⟩ := bind_ok_ex run
  have given := none_same (bases := bases) ho
  unfold Records.target
  rw [given]
  cases o with
  | some g =>
    simp only [lift,Std.bind_ok] at run
    cases fine run
    simp only [Option.map_some,computed,zero]
  | none =>
  simp only [Option.map_none]
  obtain ⟨o1,ho1,run⟩ := bind_ok_ex run
  obtain ⟨value,hv,run⟩ := bind_ok_ex run
  cases copied hv
  rw [value_of ho1]
  obtain ⟨os,hos,run⟩ := bind_ok_ex run
  have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos
  subst this
  obtain ⟨i,i1⟩ := t
  simp only [uncurry] at run
  obtain ⟨o2,ho2,run⟩ := bind_ok_ex run
  obtain ⟨s,hs,run⟩ := bind_ok_ex run
  have objectAt := at_ok ho2
  have symbolAt := at_ok hs
  rw [symbol_ok (t := (i,i1)) objectAt symbolAt]
  split at run
  next k =>
    rw [ite_eq_left (show (resolved o2 s).func = true by simp [resolved,k])]
    cases o1 with
    | none =>
      simp only [lift,Std.bind_ok] at run
      cases fine run
      simp only [Option.map_none,computed,null]
    | some v =>
      simp only [Option.map_some]
      obtain ⟨r,hr,run⟩ := bind_ok_ex run
      cases r with
      | Err e => simp only [branch_err,Std.bind_ok] at run; exact (residual _ _ run).elim
      | Ok f =>
      simp only [branch_ok,Std.bind_ok] at run
      rcases direct_ok (object := object) (t := (i,i1)) hr with ⟨yes,rfl⟩ | ⟨no,m,rfl,slot⟩
      · rw [ite_eq_left yes]
        simp only [FunctionAddress.relative,Std.bind_ok,uncurry,lift] at run
        cases fine run
        simp only [computed,null]
      · rw [ite_eq_right (by simp [no]),slot]
        simp only [FunctionAddress.relative,Std.bind_ok,uncurry,lift] at run
        cases fine run
        simp only [Option.map_some,computed,cut (object := object) top,loader]
  next k =>
    rw [ite_eq_right (show ¬ (resolved o2 s).func = true by simpa [resolved,UScalar.eq_equiv] using k)]
    obtain ⟨moves,hm,run⟩ := bind_ok_ex run
    have moving : (loader p bases).moves (row (i,i1)) = moves := by
      have here : symbol? p (row (i,i1)) = some (o2,s) := by simp [symbol?,row,objectAt,symbolAt]
      simp only [loader,here,Option.any_some]
      split at hm
      next own => cases ok_inj hm; simp [row,own]
      next own =>
        have own : (row (i,i1)).1 ≠ bases.own.val := fun e => own (UScalar.eq_of_val_eq e)
        obtain ⟨b,hb,hm⟩ := bind_ok_ex hm
        cases absolute_ok hb
        split at hm
        next yes => cases ok_inj hm; simp [own,of_decide_eq_true yes]
        next no =>
          obtain ⟨b1,hb1,hm⟩ := bind_ok_ex hm
          cases undefined_ok hb1
          cases ok_inj hm
          have no : s.flags.val &&& 0x200 = 0 := by simpa using no
          simp [own,no]
    obtain ⟨g,hg,run1⟩ := bind_ok_ex run
    obtain ⟨r,hr,run2⟩ := bind_ok_ex run1
    cases r with
    | Err e => simp only [branch_err,Std.bind_ok] at run2; exact (residual _ _ run2).elim
    | Ok v =>
    cases context_ok _ hr
    simp only [branch_ok,Std.bind_ok,lift] at run2
    clear run run1
    simp only [Option.map_some,moving]
    unfold core.bool.Bool.then_some at hg
    clear moving hm
    cases moves with
    | true =>
      cases ok_inj hg
      cases fine run2
      simp only [ite_true,computed,cut (object := object) top,loader]
    | false =>
      cases ok_inj hg
      cases fine run2
      simp only [Bool.false_eq_true,ite_false,computed,cut (object := object) top]

#print axioms target_ok
/-! ### One field -/

/-- Where the symbol of a field leads. -/
def goal (p : Patcher) (object : Nat → Nat) (oi : Std.Usize) (r : Reloc) : WasmLink.Meaning.Row := (records p object).resolve (oi.val,r.index.val)

def isLate (p : Patcher) (object : Nat → Nat) (b : stores.Bases) (oi : Std.Usize) (r : Reloc) : Bool :=
  (records p object).late (loader p b) (goal p object oi r) r.kind.val

private theorem mapped {r : core.result.Result bald_wasm_shared.shared.Address anyhow.Error} {o}
    (h : core.result.Result.map (P.Insts.CoreOpsFunctionFnOnceTupleTOption bald_wasm_shared.shared.Address) r core.option.Option.Some.constructor = ok (.Ok o)) :
    ∃ a, r = .Ok a ∧ o = some a := by
  cases r with
  | Err e => simp [core.result.Result.map] at h
  | Ok a =>
    refine ⟨a,rfl,?_⟩
    simpa [core.result.Result.map,core.option.Option.Some.constructor,core.option.Option.Some.constructor.call_once,eq_comm] using h

/-- **A field that isn't up to the patcher alone gets its address.** -/
theorem wanted_ok {oi : Std.Usize} {r : Reloc} {o} {wide : Bool} (top : WasmField.Limit wide p.address_limit)
    (run : stores.Patcher.stored p bases oi r = ok (.Ok o)) :
    if isLate p object bases oi r then [16,19].contains r.kind.val = bases.memory64 ∧
      ∃ a, o = some a ∧ (records p object).target (loader p bases) (goal p object oi r) r.addend.val = some (computed a)
    else o = none := by
  unfold stores.Patcher.stored at run
  obtain ⟨b,hb,run1⟩ := bind_ok_ex run
  have kind : b = [2,5,16,19].contains r.kind.val := by
    rw [List.contains_eq_mem]
    generalize r.kind = k at hb
    types hb
  subst kind
  unfold isLate Records.late
  split at run1
  next known =>
    rw [known,Bool.true_and]
    obtain ⟨i,hi,run2⟩ := bind_ok_ex run1
    obtain ⟨t,ht,run3⟩ := bind_ok_ex run2
    have goes : goal p object oi r = row t := by
      have wideI : (UScalar.cast .Usize r.index).val = r.index.val := by simp
      have is : i = UScalar.cast .Usize r.index := by
        simpa [bald_wasm_object.object.Reloc.impl.index,lift,eq_comm] using hi
      subst is
      have : key (oi.val,r.index.val) = (oi,UScalar.cast .Usize r.index) := by
        rw [← wideI]; exact key_row (oi,UScalar.cast .Usize r.index)
      simp [goal,records,this,ht]
    rw [goes]
    obtain ⟨pic,hp,run4⟩ := bind_ok_ex run3
    rw [pic_ok (object := object) hp]
    have finish : (do
        let b2 : Bool ← (match r.kind with | 16#uscalar => ok true | 19#uscalar => ok true | _ => ok false)
        let b3 ← anyhow.__private.not Bool.Insts.Anyhow__privateNotBool (b2 = bases.memory64)
        if b3 then
          let a ← core.fmt.Arguments.from_str (toStr "dynamic data relocation width does not match memory width")
          let error ← anyhow.__private.format_err a
          ok (core.result.Result.Err error)
        else
          let r1 ← stores.Patcher.target_address p bases t r.addend
          core.result.Result.map (P.Insts.CoreOpsFunctionFnOnceTupleTOption bald_wasm_shared.shared.Address) r1 core.option.Option.Some.constructor :
          Result (core.result.Result (Option bald_wasm_shared.shared.Address) anyhow.Error)) = ok (.Ok o) →
        [16,19].contains r.kind.val = bases.memory64 ∧ ∃ a, o = some a ∧ (records p object).target (loader p bases) (row t) r.addend.val = some (computed a) := by
      intro h
      obtain ⟨b2,h2,h⟩ := bind_ok_ex h
      have size : b2 = [16,19].contains r.kind.val := by
        rw [List.contains_eq_mem]
        generalize r.kind = k at h2
        types h2
      subst size
      obtain ⟨b3,h3,h⟩ := bind_ok_ex h
      cases not_ok h3
      split at h
      · obtain ⟨_,_,h⟩ := bind_ok_ex h
        obtain ⟨_,_,h⟩ := bind_ok_ex h
        exact (not_err h).elim
      next same =>
        obtain ⟨r1,h1,h⟩ := bind_ok_ex h
        obtain ⟨a,rfl,is⟩ := mapped h
        exact ⟨by simpa using same,a,is,target_ok top h1⟩
    cases pic with
    | true =>
      simp only [ite_true] at run4
      rw [ite_eq_left (by simp)]
      exact finish run4
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run4
      obtain ⟨given,hg,run5⟩ := bind_ok_ex run4
      have there : ((loader p bases).given (row t)).isSome = given := by
        have := dynamic_ok (object := object) hg
        simpa [records,loader] using this
      rw [there,Bool.false_or]
      split at run5
      next yes => rw [ite_eq_left yes]; exact finish run5
      next no => rw [ite_eq_right no]; exact (fine run5).symm
  next other =>
    rw [ite_eq_right (by simp only [Bool.and_eq_true,not_and]; exact fun h => absurd h other)]
    exact (fine run1).symm

/-! ### One segment -/

/-- The store for one field of segment `di`: its address, and the address to put there. -/
def rowOf (p : Patcher) (object : Nat → Nat) (b : stores.Bases) (oi di : Std.Usize) (r : Reloc) : Option (Nat × Computed) :=
  if isLate p object b oi r then
    ((records p object).address oi.val di.val).bind fun n => ((records p object).target (loader p b) (goal p object oi r) r.addend.val).map (n+r.offset.val,·)
  else none

def view (x : Std.U64 × bald_wasm_shared.shared.Address) : Nat × Computed := (x.1.val,computed x.2)

/-- Every field of `l` that needs it has a store, and has the width of an address. -/
def Served (p : Patcher) (object : Nat → Nat) (b : stores.Bases) (oi di : Std.Usize) (l : List Reloc) : Prop :=
  ∀ r ∈ l, isLate p object b oi r = true → [16,19].contains r.kind.val = b.memory64 ∧ (rowOf p object b oi di r).isSome = true

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val++[x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← ok_inj h]; simp
  · simp at h

theorem gathered {oi di : Std.Usize} {wide : Bool} (top : WasmField.Limit wide p.address_limit) (l : List Reloc) :
    ∀ {it} {out out'}, left it = l →
      stores.Patcher.stores_of_loop p p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end bases oi di out it = ok (.Ok (),out') →
      out'.val.map view = out.val.map view++l.filterMap (rowOf p object bases oi di) ∧ Served p object bases oi di l := by
  unfold stores.Patcher.stores_of_loop
  induction l with
  | nil =>
    intro it out out' items run
    rw [unroll] at run
    obtain ⟨x,hx,run1⟩ := bind_ok_ex run
    simp only [stores.Patcher.stores_of_loop.body] at hx
    obtain ⟨⟨o,it'⟩,hn,hx1⟩ := bind_ok_ex hx
    rcases next_ok hn with ⟨rfl,_⟩ | ⟨r,_,e⟩
    · simp only [uncurry] at hx1
      cases ok_inj hx1
      cases ok_inj run1
      exact ⟨by simp,nofun⟩
    · rw [items] at e; cases e
  | cons r l ih =>
    intro it out out' items run
    rw [unroll] at run
    obtain ⟨x,hx,run1⟩ := bind_ok_ex run
    simp only [stores.Patcher.stores_of_loop.body] at hx
    obtain ⟨⟨o,it'⟩,hn,hx1⟩ := bind_ok_ex hx
    rcases next_ok hn with ⟨_,e⟩ | ⟨r',rfl,e⟩
    · rw [items] at e; cases e
    rw [items] at e
    obtain ⟨rfl,rest⟩ := List.cons.inj e
    simp only [uncurry] at hx1
    obtain ⟨q,hq,hx2⟩ := bind_ok_ex hx1
    cases q with
    | Err e =>
      simp only [branch_err,Std.bind_ok,passes] at hx2
      cases ok_inj hx2
      cases ok_inj run1
    | Ok o =>
    simp only [branch_ok,Std.bind_ok] at hx2
    have want := wanted_ok (object := object) top hq
    cases o with
    | none =>
      cases ok_inj hx2
      obtain ⟨rows,served⟩ := ih rest.symm run1
      have no : isLate p object bases oi r = false := by
        cases h : isLate p object bases oi r with
        | false => rfl
        | true => rw [h] at want; obtain ⟨_,_,e,_⟩ := want; cases e
      refine ⟨by rw [rows,List.filterMap_cons_none (by simp [rowOf,no])],fun x hx late => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [no] at late; cases late
      · exact served x hx late
    | some a =>
      have yes : isLate p object bases oi r = true := by
        cases h : isLate p object bases oi r with
        | true => rfl
        | false => rw [h] at want; cases want
      rw [yes,ite_eq_left rfl] at want
      obtain ⟨width,a',e,target⟩ := want
      cases e
      obtain ⟨q,hp,hx3⟩ := bind_ok_ex hx2
      cases q with
      | Err e =>
        simp only [branch_err,Std.bind_ok,passes] at hx3
        cases ok_inj hx3
        cases ok_inj run1
      | Ok v =>
      simp only [branch_ok,Std.bind_ok] at hx3
      obtain ⟨out1,push,hx4⟩ := bind_ok_ex hx3
      cases ok_inj hx4
      obtain ⟨rows,served⟩ := ih rest.symm run1
      obtain ⟨d,n,e,address,sum⟩ := place_ok (object := object) hp
      cases e
      have row_ : rowOf p object bases oi di r = some (view (v,a)) := by
        simp [rowOf,yes,address,target,view,sum]
      refine ⟨by rw [rows,pushed push,List.filterMap_cons_some row_]; simp,fun x hx late => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨width,by rw [row_]; rfl⟩
      · exact served x hx late

/-! ### All data -/

/-- A segment and its relocations. -/
def chunk? (p : Patcher) (k : Key) : Option (bald_wasm_object.object.Chunk × List Reloc) := do
  let o ← p.inputs.objects.val[k.1.val]?
  let c ← o.data.val[k.2.val]?
  return (c,← fields o c)

/-- Whether each thread has a copy of a segment. -/
def own (p : Patcher) (object : Nat → Nat) (k : Key) : Bool :=
  ((p.inputs.objects.val[k.1.val]?).bind (·.data.val[k.2.val]?)).any (·.tls) && (records p object).threads

def rowsOf (p : Patcher) (object : Nat → Nat) (b : stores.Bases) (k : Key) : List (Nat × Computed) :=
  (((chunk? p k).map (·.2)).getD []).filterMap (rowOf p object b k.1 k.2)

theorem next_row {α : Type} (s : Slice α) (i : Nat) : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ =
    match s.val[i]? with
    | some x => ok (some x,⟨s,i+1⟩)
    | none => ok (none,⟨s,i⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases lt : i < s.val.length
  · rw [List.getElem?_eq_getElem lt,dite_eq_left (show i < s.len.val by simpa using lt)]
    rfl
  · rw [List.getElem?_eq_none (by omega),dite_eq_right (show ¬i < s.len.val by simpa using lt)]

theorem minus {x y z : Std.U64} (h : x - y = ok z ∨ lift (Std.U64.wrapping_sub x y) = ok z) (low : y.val ≤ x.val) : z.val = x.val-y.val := by
  rcases h with h | h
  · have := UScalar.sub_equiv x y
    rw [h] at this
    have := this.2.1
    omega
  · rw [← ok_inj h,U64.wrapping_sub_val_eq,show UScalar.size .U64 = 2^64 by simp [U64.size,U64.numBits]]
    have a : x.val < 2^64 := by simpa using x.hBounds
    have b : y.val < 2^64 := by simpa using y.hBounds
    omega

open PartialLoop EachMut in
/-- Thread-locals count from the start of their block. -/
theorem shifted {base : Std.U64} (s : Slice (Std.U64 × bald_wasm_shared.shared.Address)) (room : ∀ x ∈ s.val, base.val ≤ x.1.val) :
    Gives (stores.Patcher.stores_loop0_loop0 ⟨s,0⟩ (fun x => x) base) fun r =>
      (r.2 r.1).slice.val.map view = s.val.map fun x => ((view x).1-base.val,(view x).2) := by
  unfold stores.Patcher.stores_loop0_loop0
  refine Gives.loops (fun x => x.1.slice = s ∧ x.1.i ≤ s.val.length ∧ ∃ out, out.map view = (s.val.take x.1.i).map (fun x => ((view x).1-base.val,(view x).2)) ∧
    Ahead x.2 x.1.i s.val.length out) ?_ ⟨rfl,Nat.zero_le _,[],by simp,Ahead.start _⟩
  rintro ⟨⟨s',i⟩,back⟩ ⟨rfl,le,out,made,returns⟩
  dsimp only at made le returns ⊢
  unfold stores.Patcher.stores_loop0_loop0.body
  rw [next_mut]
  cases here : s'.val[i]? with
  | none =>
    have past : s'.val.length ≤ i := List.getElem?_eq_none_iff.mp here
    simp only [Std.bind_ok,uncurry]
    refine Gives.ret ?_
    simp only
    rw [returns ⟨s',i⟩ rfl]
    rw [List.take_of_length_le past] at made
    simpa [List.drop_eq_nil_of_le past] using made
  | some a =>
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    obtain ⟨place,a'⟩ := a
    simp only [Std.bind_ok,uncurry]
    refine Gives.step fun place1 diff => Gives.ret ⟨rfl,lt,out++[(place1,a')],?_,returns.more lt _⟩
    have low : base.val ≤ place.val := room (place,a') (List.mem_of_getElem? here)
    have value : place1.val = place.val-base.val := by first | exact minus (.inl diff) low | exact minus (.inr diff) low
    rw [List.take_succ_eq_append_getElem lt,at_,List.map_append,List.map_append,made]
    simp [view,value]

/-- **The stores of all data** that is thread-local or not, in order. -/
theorem stores_ok {data : Slice Key} {local_ : Bool} {out : alloc.vec.Vec (Std.U64 × bald_wasm_shared.shared.Address)} {wide : Bool}
    (top : WasmField.Limit wide p.address_limit) (run : stores.Patcher.stores p bases data local_ = ok (.Ok out))
    (room : local_ = true → ∀ k ∈ data.val, own p object k = true → ∀ x ∈ rowsOf p object bases k, p.tls_base.val ≤ x.1) :
    out.val.map view = ((data.val.filter fun k => own p object k == local_).flatMap (rowsOf p object bases)).map
        (fun x => if local_ then (x.1-p.tls_base.val,x.2) else x) ∧
      ∀ k ∈ data.val, own p object k = local_ → ∃ c l, chunk? p k = some (c,l) ∧ Served p object bases k.1 k.2 l := by
  have go : ∀ (n i : Nat) (acc : alloc.vec.Vec (Std.U64 × bald_wasm_shared.shared.Address)), data.val.length-i = n →
      (∀ x ∈ acc.val, local_ = true → p.tls_base.val ≤ x.1.val) →
      stores.Patcher.stores_loop0 p ⟨data,i⟩ p.address_limit p.tls_base p.tls_debug p.weak_start p.weak_end bases local_ acc = ok (.Ok out) →
      out.val.map view = (acc.val.map view++((data.val.drop i).filter fun k => own p object k == local_).flatMap (rowsOf p object bases)).map
        (fun x => if local_ then (x.1-p.tls_base.val,x.2) else x) ∧
      ∀ k ∈ data.val.drop i, own p object k = local_ → ∃ c l, chunk? p k = some (c,l) ∧ Served p object bases k.1 k.2 l := by
    intro n
    unfold stores.Patcher.stores_loop0
    induction n with
    | zero =>
      intro i acc left_ low run
      have past : data.val.length ≤ i := by omega
      rw [unroll] at run
      obtain ⟨x,hx,run1⟩ := bind_ok_ex run
      simp only [stores.Patcher.stores_loop0.body,next_row,List.getElem?_eq_none past,Std.bind_ok,uncurry] at hx
      rw [List.drop_eq_nil_of_le past]
      refine ⟨?_,nofun⟩
      simp only [List.filter_nil,List.flatMap_nil,List.append_nil]
      cases local_ with
      | false =>
        simp only [Bool.false_eq_true,ite_false] at hx
        cases ok_inj hx
        cases fine run1
        simp
      | true =>
        simp only [ite_true] at hx
        obtain ⟨⟨it,back⟩,hi,hx1⟩ := bind_ok_ex hx
        cases ok_inj hi
        simp only [uncurry] at hx1
        obtain ⟨⟨im,back'⟩,hs,hx2⟩ := bind_ok_ex hx1
        cases ok_inj hx2
        cases fine run1
        have := shifted acc.slice (fun x hx => low x hx rfl) _ hs
        simp only [ite_true,List.map_map]
        exact this
    | succ n ih =>
      intro i acc left_ low run
      have lt : i < data.val.length := by omega
      rw [unroll] at run
      obtain ⟨x,hx,run1⟩ := bind_ok_ex run
      rw [List.drop_eq_getElem_cons lt]
      have here : data.val[i]? = some data.val[i] := List.getElem?_eq_getElem lt
      have member : data.val[i] ∈ data.val := List.getElem_mem lt
      generalize data.val[i] = k at here member ⊢
      obtain ⟨oi,di⟩ := k
      simp only [stores.Patcher.stores_loop0.body,next_row,here,Std.bind_ok,uncurry] at hx
      obtain ⟨os,hos,hx1⟩ := bind_ok_ex hx
      have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos
      subst this
      obtain ⟨o,ho,hx2⟩ := bind_ok_ex hx1
      obtain ⟨c,hc,hx3⟩ := bind_ok_ex hx2
      obtain ⟨b,hb,hx4⟩ := bind_ok_ex hx3
      have objectAt := at_ok ho
      have chunkAt := at_ok hc
      have is : own p object (oi,di) = b := by
        simp only [own,objectAt,Option.bind_some,chunkAt,Option.any_some]
        split at hb
        next yes => rw [yes,Bool.true_and]; exact threads_ok hb
        next no => rw [← ok_inj hb]; simp [Bool.eq_false_iff.mpr no]
      split at hx4
      next same =>
        obtain ⟨⟨r,acc1⟩,hs,hx5⟩ := bind_ok_ex hx4
        cases r with
        | Err e =>
          simp only [uncurry,branch_err,Std.bind_ok,passes] at hx5
          cases ok_inj hx5
          cases ok_inj run1
        | Ok u =>
        simp only [uncurry,branch_ok,Std.bind_ok] at hx5
        cases ok_inj hx5
        unfold stores.Patcher.stores_of at hs
        obtain ⟨os,hos',hs1⟩ := bind_ok_ex hs
        have : os = p.inputs.objects := by simpa [bald_wasm_object.numbering.FinalInputs.impl.objects,eq_comm] using hos'
        subst this
        obtain ⟨o',ho',hs2⟩ := bind_ok_ex hs1
        cases objectAt.symm.trans (at_ok ho')
        obtain ⟨c',hc',hs3⟩ := bind_ok_ex hs2
        cases chunkAt.symm.trans (at_ok hc')
        obtain ⟨rs,hr,hs4⟩ := bind_ok_ex hs3
        obtain ⟨it,hit,hs5⟩ := bind_ok_ex hs4
        have : it = rs := by
          simpa [bald_wasm_object.object.relocations.Relocs.Insts.CoreIterTraitsCollectIntoIteratorRelocIter.into_iter,eq_comm] using hit
        subst this
        have list : fields o c = some (left it) := by simp [fields,hr]
        have chunk : chunk? p (oi,di) = some (c,left it) := by simp [chunk?,objectAt,chunkAt,list]
        obtain ⟨rows,served⟩ := gathered (object := object) top (left it) rfl hs5
        have mine : rowsOf p object bases (oi,di) = (left it).filterMap (rowOf p object bases oi di) := by simp [rowsOf,chunk]
        have yes : own p object (oi,di) = local_ := is.trans same
        have low1 : ∀ x ∈ acc1.val, local_ = true → p.tls_base.val ≤ x.1.val := by
          intro x hx loc
          have : view x ∈ acc1.val.map view := List.mem_map_of_mem hx
          rw [rows] at this
          rcases List.mem_append.mp this with m | m
          · obtain ⟨y,hy,e⟩ := List.mem_map.mp m
            have := low y hy loc
            rw [show x.1.val = y.1.val from (congrArg Prod.fst e).symm]; exact this
          · exact room loc _ member (yes.trans loc) _ (mine ▸ m)
        obtain ⟨all,each⟩ := ih (i+1) acc1 (by omega) low1 run1
        refine ⟨?_,fun k' hk loc => ?_⟩
        · rw [all,rows,List.filter_cons_of_pos (by simp [yes]),List.flatMap_cons,mine,List.append_assoc]
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨c,left it,chunk,served⟩
          · exact each k' hk loc
      next other =>
        cases ok_inj hx4
        have no : own p object (oi,di) ≠ local_ := fun e => other (is.symm.trans e)
        obtain ⟨all,each⟩ := ih (i+1) acc (by omega) low run1
        refine ⟨?_,fun k' hk loc => ?_⟩
        · rw [all,List.filter_cons_of_neg (by simpa using no)]
        · rcases List.mem_cons.mp hk with rfl | hk
          · exact absurd loc no
          · exact each k' hk loc
  unfold stores.Patcher.stores at run
  obtain ⟨it,hi,run1⟩ := bind_ok_ex run
  have : it = ⟨data,0⟩ := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,eq_comm] using hi
  subst this
  have := go _ 0 _ rfl (by simp) run1
  simpa using this

/-! ### What the claim makes of them -/

/-- Segment `k` of Bald's is segment `s` of file `f`, at address `n`. -/
structure Stands (p : Patcher) (object : Nat → Nat) (l : Link) (im : Image) (k : Key) (f s n : Nat) (fixups : List WasmLink.Fixup) : Prop where
  file : object f = k.1.val
  segment : s = k.2.val
  placed : im.at (.data f s 0) = some n
  address : (records p object).address k.1.val k.2.val = some n
  relocs : ∀ c rs, chunk? p k = some (c,rs) → rs.map fixup = fixups
  threads : own p object k = (l.options.shared && l.threadLocal (.data f s 0))

/-- `data` has the kept segments of the files, and nothing else with relocations. -/
structure Segments (p : Patcher) (object : Nat → Nat) (l : Link) (im : Image) (data : List Key) : Prop where
  all : ∀ f s n info bytes fixups, im.at (.data f s 0) = some n → l.segment? f s = some (info,bytes,fixups) → ∃ k ∈ data, Stands p object l im k f s n fixups
  only_ : ∀ k ∈ data, rowsOf p object bases k ≠ [] → ∃ f s n info bytes fixups, l.segment? f s = some (info,bytes,fixups) ∧ Stands p object l im k f s n fixups

variable {l : Link} {im : Image} {data : Slice Key} {o1 o2 : alloc.vec.Vec (Std.U64 × bald_wasm_shared.shared.Address)} {wide : Bool}

private theorem row_in {k : Key} {c rs} (chunk : chunk? p k = some (c,rs)) {r : Reloc} (mem : r ∈ rs) {x} (is : rowOf p object bases k.1 k.2 r = some x) :
    x ∈ rowsOf p object bases k := by
  unfold rowsOf
  rw [chunk]
  exact List.mem_filterMap.mpr ⟨r,mem,is⟩

/-- **Every address that the claim leaves to start-up code is listed** (`Listed`), those of thread-locals in the second list. -/
theorem listed_ok (top : WasmField.Limit wide p.address_limit) (segments : Segments (bases := bases) p object l im data.val)
    (others : stores.Patcher.stores p bases data false = ok (.Ok o1)) (locals : l.options.shared = true → stores.Patcher.stores p bases data true = ok (.Ok o2))
    (block : p.tls_base.val = im.threadBase)
    (inside : ∀ k ∈ data.val, own p object k = true → ∀ x ∈ rowsOf p object bases k, p.tls_base.val ≤ x.1) :
    Listed (records p object) (loader p bases) l im (o1.val.map view) (o2.val.map view) := by
  intro f s n info bytes fixups fx i at_ seg mem target late
  obtain ⟨k,hk,stands⟩ := segments.all f s n info bytes fixups at_ seg
  have serve : ∀ {local_ o}, stores.Patcher.stores p bases data local_ = ok (.Ok o) → own p object k = local_ →
      [16,19].contains fx.kind = bases.memory64 ∧ ∃ v, (records p object).target (loader p bases) ((records p object).at_ f i) fx.addend = some v ∧
        ((if local_ then n+fx.offset-p.tls_base.val else n+fx.offset),v) ∈ o.val.map view := by
    intro local_ o run mine
    obtain ⟨list,each⟩ := stores_ok (object := object) top run (fun e k' hk' h => inside k' hk' h)
    obtain ⟨c,rs,chunk,served⟩ := each k hk mine
    rw [← stands.relocs c rs chunk] at mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    have plain : r.kind.val ≠ 6 ∧ i = r.index.val := by
      unfold fixup at target
      dsimp only at target
      split at target
      · cases target
      · next h => exact ⟨h,(by injection target with e; exact e.symm)⟩
    obtain ⟨_,rfl⟩ := plain
    have goes : goal p object k.1 r = (records p object).at_ f r.index.val := by
      unfold goal Records.at_
      rw [show (records p object).object f = k.1.val from stands.file]
    have isLate_ : isLate p object bases k.1 r = true := by unfold isLate; rw [goes]; exact late
    obtain ⟨width,row_⟩ := served r hr isLate_
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp row_
    have there := row_in chunk hr hx
    unfold rowOf at hx
    rw [isLate_,ite_eq_left rfl,stands.address,goes] at hx
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hx
    refine ⟨width,v,hv,?_⟩
    rw [list]
    refine List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨k,List.mem_filter.mpr ⟨hk,by simp [mine]⟩,there⟩,?_⟩
    cases local_ <;> rfl
  have which := stands.threads
  by_cases h : l.options.shared = true ∧ l.threadLocal (.data f s 0) = true
  · rw [h.1,h.2] at which
    obtain ⟨width,v,hv,there⟩ := serve (locals h.1) which
    refine ⟨width,v,hv,?_⟩
    split
    · rw [← block]; simpa using there
    · next no => exact absurd h no
  · have no : own p object k = false := by
      rw [which]
      cases a : l.options.shared <;> cases b : l.threadLocal (.data f s 0) <;> first | rfl | exact absurd ⟨a,b⟩ h
    obtain ⟨width,v,hv,there⟩ := serve others no
    refine ⟨width,v,hv,?_⟩
    split
    · next yes => exact absurd yes h
    · simpa using there

/-- **The relocator stores only where the claim lets it** (`Relocates.stored`). -/
theorem others_ok {out : WasmLink.Module} {look} {used : Nat → WasmLink.Fixup → Prop} (top : WasmField.Limit wide p.address_limit)
    (segments : Segments (bases := bases) p object l im data.val) (others : stores.Patcher.stores p bases data false = ok (.Ok o1))
    (fits : (loader p bases).Fits (records p object) l out im look used) (tables : (records p object).Fits l out im used)
    (claims : ∀ f s n info bytes fixups fx, im.at (.data f s 0) = some n → l.segment? f s = some (info,bytes,fixups) → fx ∈ fixups →
      used f fx ∧ ∃ c, l.claim im f (some n) fx = .ok c) :
    ∀ x ∈ o1.val.map view, l.StoredIn im x.1 := by
  intro x hx
  obtain ⟨list,each⟩ := stores_ok (object := object) top others nofun
  rw [list] at hx
  simp only [Bool.false_eq_true,ite_false,List.map_id'] at hx
  obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨hk,mine⟩ := List.mem_filter.mp hk
  obtain ⟨f,s,n,info,bytes,fixups,seg,stands⟩ := segments.only_ k hk (List.ne_nil_of_mem mem)
  obtain ⟨c,rs,chunk,_⟩ := each k hk (by simpa using mine)
  unfold rowsOf at mem
  rw [chunk] at mem
  obtain ⟨r,hr,row_⟩ := List.mem_filterMap.mp mem
  unfold rowOf at row_
  split at row_
  next late =>
    rw [stands.address] at row_
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp row_
    have there : fixup r ∈ fixups := by rw [← stands.relocs c rs chunk]; exact List.mem_map_of_mem hr
    obtain ⟨mine_,cl,claim⟩ := claims f s n info bytes fixups _ stands.placed seg there
    have goes : goal p object k.1 r = (records p object).at_ f r.index.val := by
      unfold goal Records.at_
      rw [show (records p object).object f = k.1.val from stands.file]
    have plain : r.kind.val ≠ 6 := by
      intro six
      unfold isLate Records.late at late
      rw [six] at late
      cases late
    unfold isLate at late
    rw [goes] at late
    have := fits.late tables mine_ (i := r.index.val) (by simp [fixup,plain]) late claim
    exact ⟨f,s,0,n,info,bytes,fixups,fixup r,cl,stands.placed,seg,there,claim,this⟩
  · cases row_

/-! ### Their places -/

private theorem whole_order {b : Bytes} : ∀ {fs : List WasmLink.Fixup} {n : Nat}, Whole b n fs →
    (∀ fx ∈ fs, n ≤ fx.offset ∧ fx.offset < b.length) ∧ fs.Pairwise (·.offset < ·.offset)
  | [], _, _ => ⟨nofun,.nil⟩
  | fx::rest, n, h => by
    obtain ⟨r,_,_,_,rule,_,le,inside,_,more⟩ := h
    have pos : 0 < r.field.width := by unfold WasmLink.Field.width; split <;> decide
    obtain ⟨each,order⟩ := whole_order more
    refine ⟨fun x hx => ?_,.cons (fun x hx => by have := (each x hx).1; omega) order⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le,by omega⟩
    · have := each x hx; exact ⟨by omega,this.2⟩

/-- **No two stores share a place** (`Relocates.apart`), as fields of a segment are apart, and so are segments. -/
theorem apart_ok (top : WasmField.Limit wide p.address_limit) (segments : Segments (bases := bases) p object l im data.val) (once : data.val.Nodup)
    {local_ : Bool} {o : alloc.vec.Vec (Std.U64 × bald_wasm_shared.shared.Address)} (run : stores.Patcher.stores p bases data local_ = ok (.Ok o))
    (inside : local_ = true → ∀ k ∈ data.val, own p object k = true → ∀ x ∈ rowsOf p object bases k, p.tls_base.val ≤ x.1)
    (apart : ∀ t u a b x y, im.at t = some a → im.at u = some b → t ≠ u → l.span? t a = some x → l.span? u b = some y → Apart x y)
    -- Strings have no relocations, and a file's fields are in order.
    (fields_ : ∀ f s info bytes fixups, l.segment? f s = some (info,bytes,fixups) → (fixups ≠ [] → WasmLink.Meaning.Segment.strings info = false) ∧
      ∃ b : Bytes, b.length = bytes.size ∧ Whole b 0 fixups) :
    (o.val.map view).Pairwise (·.1 ≠ ·.1) := by
  obtain ⟨list,each⟩ := stores_ok (object := object) top run inside
  -- Where the rows of a segment are.
  have where_ : ∀ k ∈ data.val, own p object k = local_ → (rowsOf p object bases k).Pairwise (·.1 ≠ ·.1) ∧ ∀ x ∈ rowsOf p object bases k,
      ∃ f s n y, im.at (.data f s 0) = some n ∧ object f = k.1.val ∧ s = k.2.val ∧ l.span? (.data f s 0) n = some y ∧ y.shared = false ∧ y.start ≤ x.1 ∧ x.1 < y.start+y.size := by
    intro k hk mine
    by_cases none_ : rowsOf p object bases k = []
    · rw [none_]; exact ⟨.nil,nofun⟩
    obtain ⟨f,s,n,info,bytes,fixups,seg,stands⟩ := segments.only_ k hk none_
    obtain ⟨c,rs,chunk,_⟩ := each k hk mine
    have same := stands.relocs c rs chunk
    obtain ⟨plain,b,size,whole⟩ := fields_ f s info bytes fixups seg
    obtain ⟨room,order⟩ := whole_order whole
    have rows : rowsOf p object bases k = rs.filterMap (rowOf p object bases k.1 k.2) := by simp [rowsOf,chunk]
    have at_ : ∀ {r x}, rowOf p object bases k.1 k.2 r = some x → x.1 = n+r.offset.val := by
      intro r x h
      unfold rowOf at h
      split at h
      · rw [stands.address] at h
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      · cases h
    constructor
    · rw [rows]
      rw [← same] at order
      refine List.Pairwise.filterMap _ (fun a b lt x hx y hy => ?_) (List.pairwise_map.mp order)
      rw [at_ hx,at_ hy]
      have : a.offset.val < b.offset.val := lt
      omega
    · intro x hx
      rw [rows] at hx
      obtain ⟨r,hr,h⟩ := List.mem_filterMap.mp hx
      have mem : fixup r ∈ fixups := by rw [← same]; exact List.mem_map_of_mem hr
      have low := (room _ mem).2
      have no := plain (List.ne_nil_of_mem mem)
      refine ⟨f,s,n,⟨some (.data f s 0),n,bytes.size,false⟩,stands.placed,stands.file,stands.segment,?_,rfl,?_,?_⟩
      · simp [Link.span?,seg,no,pieceSize]
      · rw [at_ h]; exact Nat.le_add_right _ _
      · rw [at_ h]
        have : (fixup r).offset = r.offset.val := rfl
        simp only
        omega
  have all : ((data.val.filter fun k => own p object k == local_).flatMap (rowsOf p object bases)).Pairwise (·.1 ≠ ·.1) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun k hk => ?_,(once.filter _).imp_of_mem fun {a b} ha hb ne x hx y hy e => ?_⟩
    · obtain ⟨hk,mine⟩ := List.mem_filter.mp hk
      exact (where_ k hk (by simpa using mine)).1
    · obtain ⟨ha,ma⟩ := List.mem_filter.mp ha
      obtain ⟨hb,mb⟩ := List.mem_filter.mp hb
      obtain ⟨f,s,n,u,at1,file1,seg1,span1,shared1,lo1,hi1⟩ := (where_ a ha (by simpa using ma)).2 x hx
      obtain ⟨g,t,m,v,at2,file2,seg2,span2,_,lo2,hi2⟩ := (where_ b hb (by simpa using mb)).2 y hy
      by_cases same : (Thing.data f s 0) = .data g t 0
      · cases same
        exact ne (Prod.ext (UScalar.eq_of_val_eq (file1.symm.trans file2)) (UScalar.eq_of_val_eq (seg1.symm.trans seg2)))
      · rcases apart _ _ _ _ _ _ at1 at2 same span1 span2 with h | h | h | h | h
        · omega
        · omega
        · omega
        · omega
        · rw [shared1] at h; cases h.1
  rw [list,List.pairwise_map]
  refine all.imp_of_mem fun {a b} ha hb ne => ?_
  cases loc : local_ with
  | false => simpa using ne
  | true =>
    simp only [ite_true]
    have low : ∀ x, x ∈ (data.val.filter fun k => own p object k == local_).flatMap (rowsOf p object bases) → p.tls_base.val ≤ x.1 := by
      intro x hx
      obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp hx
      obtain ⟨hk,mine⟩ := List.mem_filter.mp hk
      exact inside loc k hk (by rw [loc] at mine; simpa using mine) x mem
    have := low a ha
    have := low b hb
    omega

#print axioms wanted_ok
#print axioms gathered
#print axioms stores_ok
#print axioms listed_ok
#print axioms others_ok
#print axioms apart_ok
end WasmPatch
