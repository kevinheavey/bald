import WasmParseSteps
import WasmParseValue
import WasmTypeMerge

/-! The function types that Bald reads from a file. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_types LinkBytes
open CoreLink (Get Codec)
open WasmParse WasmTypeGroups WasmTypeMerge WasmTypeKeys
open WasmValues (value Packed)
namespace WasmTypeRead
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A count is within its limit. -/
theorem count_reads (limit : Std.U32) (r : Reader) :
    Meets r Codec.u32.get (Gives fun v n => v.val = n ∧ n ≤ limit.val) Fails (bald_wasm_rec_types.count limit r) := by
  opened
  refine Meets.whole ?_
  refine Meets.then (count_meets r) ?_ (by
    rintro _ ⟨e,s,rfl⟩
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩)
  rintro _ r1 _ same ⟨n,rfl,rfl,stop⟩
  obtain ⟨a,sub,wsub,-⟩ := Straight.minusSize _ _ stop
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  by_cases few : n ≤ limit
  · simp only [few,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
    refine Meets.as ?_ (Straight.pass rfl _)
    first
      | refine Meets.as ?_ (Straight.pass sub _)
      | refine Meets.as ?_ (Straight.pass (congrArg ok wsub) _)
    refine Meets.as ?_ (Straight.pass (not_ok _) _)
    by_cases there : UScalar.cast .Usize n ≤ a
    · simp only [there,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
      refine Meets.as (Meets.pure ?_) (Straight.pass rfl _)
      exact ⟨_,rfl,index_val n,few⟩
    · simp only [there,decide_false,Bool.not_false,ite_true]
      exact Meets.stop ⟨_,quit rfl,_,_,rfl⟩
  · simp only [few,decide_false,Bool.not_false,ite_true]
    exact Meets.stop ⟨_,quit rfl,_,_,rfl⟩

/-- `v` has the types `ws` after those of `before`. -/
def Holding (before : List Std.U32) (ws : List WasmLink.ValType) (v : alloc.vec.Vec Std.U32) : Prop :=
  ∃ new, v.val = before ++ new ∧ new.map value = ws ∧ ∀ x ∈ new, Packed x

theorem Holding.push {before ws} {v v' : alloc.vec.Vec Std.U32} (h : Holding before ws v) {x : Std.U32} {w : WasmLink.ValType} (is : value x = w)
    (packed : Packed x) (next : v'.val = v.val ++ [x]) : Holding before (ws++[w]) v' := by
  obtain ⟨new,e,m,all_⟩ := h
  refine ⟨new++[x],by rw [next,e,List.append_assoc],by simp [m,is],?_⟩
  intro y mem
  rcases List.mem_append.mp mem with m | m
  · exact all_ y m
  · rw [List.mem_singleton.mp m]; exact packed

theorem Holding.length {before ws} {v : alloc.vec.Vec Std.U32} (h : Holding before ws v) : v.val.length = before.length + ws.length := by
  obtain ⟨new,e,rfl,-⟩ := h
  rw [e]; simp

/-- What the reader makes of a function type. -/
def Typed (s : bald_wasm_rec_types.SubType) (t : WasmLink.FuncType) : Prop := ∃ f, s = alone f ∧ Good f ∧ func f = t

/-- The codec of function types, step by step. -/
theorem func_get : WasmLink.Tables.funcType.get = Get.byte >>= fun c => if c = 0x60 then
    Codec.u32.get >>= fun n => WasmLink.Tables.valType.get.many n #[] >>= fun ps =>
    Codec.u32.get >>= fun m => WasmLink.Tables.valType.get.many m #[] >>= fun rs => pure ⟨ps.toList,rs.toList⟩
    else Get.fail "unsupported form of type" := by
  funext b p
  simp only [WasmLink.Tables.funcType,Codec.choice,Codec.byte,Bind.bind]
  cases h : Get.byte b p with
  | error e => rfl
  | ok x =>
    obtain ⟨c,q⟩ := x
    by_cases is : c = 0x60
    · subst is
      dsimp only
      simp only [reduceIte,Codec.map,Codec.pair,Codec.list,Codec.vec,Bind.bind]
      cases Codec.u32.get b q with
      | error e => rfl
      | ok x =>
        obtain ⟨n,q⟩ := x
        dsimp only
        cases WasmLink.Tables.valType.get.many n #[] b q with
        | error e => rfl
        | ok x =>
          obtain ⟨ps,q⟩ := x
          simp only [Pure.pure]
          cases Codec.u32.get b q with
          | error e => rfl
          | ok x =>
            obtain ⟨m,q⟩ := x
            dsimp only
            cases WasmLink.Tables.valType.get.many m #[] b q <;> rfl
    · refine Eq.trans (b := Get.fail "unsupported form of type" b q) ?_ (congrFun (congrFun (ite_eq_right is) b) q).symm
      dsimp only
      split
      · contradiction
      · rfl

/-- One turn of a loop over value types. `Aeneas` has one for each kind of list. -/
macro "value_turn" lo:ident hi:term:max lt:ident v:ident r:ident inv:term:max room:term:max halt:term:max : tactic => `(tactic| (
  opened
  obtain ⟨j,next,jv⟩ := next_some $lo $hi $lt
  refine Meets.as ?_ (Straight.pass next _)
  refine Meets.whole (g := WasmLink.Tables.valType.get) ?_
  refine Meets.bind (value_meets $r) ?_ $halt
  intro a r1 w same1 isa
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  obtain ⟨v',push,pv⟩ := pushes $v a $room
  exact (Meets.pure ⟨j,v',rfl,jv,by simpa [List.append_assoc] using Holding.push $inv isa.1 isa.2.1 pv⟩).as (Straight.pass push _)))

theorem subtype_reads (r : Reader) : Meets r WasmLink.Tables.funcType.get (Gives Typed) Fails (bald_wasm_rec_types.subtype r) := by
  have many : ∀ n ≤ 2000, n < Std.Usize.max := fun n h => by scalar_tac
  rw [func_get]
  opened
  refine Meets.bind (byte_reads r).meets ?_ (by quits)
  intro k r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  by_cases is : raw k = 0x60
  swap
  · rw [ite_eq_right is]; exact Meets.fail
  rw [ite_eq_left is]
  obtain rfl : k = 0x60#u8 := raw_inj (b := 0x60#u8) is
  refine Meets.as ?_ (Straight.pass rfl _)
  refine Meets.as ?_ (ite_eq_right Bool.false_ne_true)
  refine Meets.bind (count_reads 1000#u32 r1) ?_ (by quits)
  rintro n r2 _ same2 ⟨rfl,few⟩
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  opened
  refine loop_then (fun (lo : Std.Usize) (r : Reader) (v : alloc.vec.Vec Std.U32) => ((⟨lo,n⟩ : core.ops.range.Range Std.Usize),r,v)) (·.val) n.val
    (fun ws v _ => Holding [] ws v) ?_ ?_ n.val 0#usize #[] (alloc.vec.Vec.with_capacity Std.U32 n) r2 (by simp) rfl ⟨[],rfl,rfl,by simp⟩
  · intro lo found v r lt len inv
    have room := inv.length
    value_turn lo n lt v r inv (many _ (by simp at room few ⊢; omega)) (by
      intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
  · intro lo ps v r stop size inv
    opened
    refine Meets.as ?_ (Straight.pass (next_none lo n stop) _)
    refine Meets.bind (count_reads 1000#u32 r) ?_ (by
      intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro m r3 _ same3 ⟨rfl,few'⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    have front := inv.length
    refine Meets.then (good := fun x r' (rs : Array WasmLink.ValType) => ∃ v', x = (r',v',none) ∧ rs.size = m.val ∧ Holding [] (ps.toList ++ rs.toList) v')
      (bad := fun x => ∃ r v e, x = (r,v,some (.Err e))) ?_ ?_ ?_
    · opened
      refine Meets.weaken (loop_meets (g := WasmLink.Tables.valType.get)
        (fun (lo : Std.Usize) (r : Reader) (v : alloc.vec.Vec Std.U32) => ((⟨lo,m⟩ : core.ops.range.Range Std.Usize),r,v)) (·.val) m.val
        (fun v r => (r,v,none)) (fun rs v _ => Holding [] (ps.toList ++ rs) v) ?_ ?_ m.val 0#usize #[] v r3 (by simp) rfl (by simpa using inv)) ?_
      · intro lo found v r lt len inv
        have room := inv.length
        value_turn lo m lt v r inv (many _ (by simp at room few few' size ⊢; omega)) (by
          intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,_,rfl⟩)
      · intro lo v r h
        opened
        exact Straight.pass (next_none lo m h) _
      · rintro w q read
        exact ⟨w,read,fun x r' ⟨v',e,k,is⟩ => ⟨v',e,k,is⟩⟩
    · rintro _ r4 rs same4 ⟨v',rfl,size',held⟩
      obtain ⟨new,e,tys,packed⟩ := held
      refine Meets.as (Meets.pure ?_) (Straight.pass rfl _)
      have e : v'.val = new := e
      have long : new.length = n.val + m.val := by
        have := congrArg List.length tys
        simp at this; omega
      have small : (1000#u32 : Std.U32).val = 1000 := rfl
      rw [small] at few few'
      refine ⟨_,rfl,_,rfl,_,rfl,⟨few,?_,?_,?_⟩,?_⟩
      · show n.val ≤ v'.val.length; rw [e]; omega
      · show v'.val.length ≤ n.val + 1000; rw [e]; omega
      · show ∀ x ∈ v'.val, _; rw [e]; exact packed
      · show (⟨(v'.val.take n.val).map value,(v'.val.drop n.val).map value⟩ : WasmLink.FuncType) = _
        rw [e,List.map_take,List.map_drop,tys]
        simp [← size]
    · rintro _ ⟨r,v,e,rfl⟩
      exact ⟨_,rfl,_,rfl,_,_,rfl⟩

/-! ### Groups -/

/-- A group of one function type. -/
def Lone (x : alloc.vec.Vec bald_wasm_rec_types.SubType × Bool) (t : WasmLink.FuncType) : Prop := ∃ f, x.1.val = [alone f] ∧ Good f ∧ func f = t

theorem group_reads (r : Reader) : Meets r WasmLink.Tables.funcType.get (Gives Lone) Fails (bald_wasm_rec_types.read_group r) := by
  intro w q read
  have first : ∃ c, r.bytes.val[r.pos.val]? = some c ∧ c ≠ 0x4e#u8 := by
    rw [func_get] at read
    obtain ⟨c,_,one,rest⟩ := WasmLink.Parse.get_bind.1 read
    have is : c = 0x60 := Decidable.byContradiction fun no => by rw [ite_eq_right no] at rest; exact absurd rest WasmLink.Parse.get_fail
    unfold Get.byte at one
    split at one
    swap
    · cases one
    next lt =>
    cases one
    have lt' : r.pos.val < r.bytes.val.length := by simpa [size_input] using lt
    refine ⟨r.bytes.val[r.pos.val],List.getElem?_eq_getElem lt',fun e => ?_⟩
    have : (input r)[r.pos.val] = raw r.bytes.val[r.pos.val] := by simp [input,bytes,ByteArray.getElem_eq_getElem_data]
    rw [this,e] at is
    exact absurd is (by decide)
  revert w q
  show Meets r _ _ _ _
  obtain ⟨c,here,no⟩ := first
  opened
  have there : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok (some c) := by
    simp [core.slice.Slice.get,here]
  refine Meets.as ?_ (Straight.pass there _)
  have plain : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) (some c) (some 78#u8) = ok false := by
    simp [core.option.PartialEqOption.eq,no]
  refine Meets.as ?_ ((Straight.pass plain _).trans (ite_eq_right Bool.false_ne_true))
  opened
  rw [loop.eq_def]
  refine Meets.whole ?_
  refine Meets.then (good := fun x r' t => ∃ v b, x = cont (⟨1#usize,1#usize⟩,r'.bytes,r'.pos,v,b) ∧ Lone (v,b) t)
    (bad := fun x => ∃ y, x = done y ∧ Fails y) ?_ ?_ ?_
  · opened
    obtain ⟨j,next,jv⟩ := next_some 0#usize 1#usize (by decide)
    obtain rfl : j = 1#usize := UScalar.eq_of_val_eq jv
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.whole ?_
    refine Meets.bind (subtype_reads r) ?_ (by
      intro e s; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r1 _ same ⟨f,rfl,good,rfl⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only [alone]
    refine Meets.skip (P := fun x => ∃ b, x = (r1,⟨1#usize,1#usize⟩,.Func f,b)) ?_ ?_
    · refine Ran.then (P := fun x => ∃ b, x = (.Func f,b)) (Ran.then (P := (· = ⟨f.values,0⟩)) ⟨_,rfl,rfl⟩ ?_) ?_
      · rintro _ rfl
        refine Ran.then (any_ran (Q := fun _ => False) ?_ _) ?_
        · intro x
          opened
          repeat' split
          all_goals exact ⟨_,Straight.pass rfl _,rfl,False.elim⟩
        · rintro ⟨b,_⟩ -
          exact ⟨_,rfl,b,rfl⟩
      · rintro _ ⟨b,rfl⟩
        exact ⟨_,rfl,b,rfl⟩
    · rintro _ ⟨b,rfl⟩
      obtain ⟨v,push,pv⟩ := pushes (alloc.vec.Vec.with_capacity bald_wasm_rec_types.SubType 1#usize) (alone f) (by show 0 < _; scalar_tac)
      exact (Meets.pure ⟨v,_,rfl,f,pv,good,rfl⟩).as (Straight.pass push _)
  · rintro _ r1 t same ⟨v,b,rfl,is⟩
    dsimp only
    rw [loop.eq_def]
    refine Meets.as (Meets.pure ?_) (Straight.pass (?_ : _ = ok (done (.Ok (v,b),r1))) _)
    · exact ⟨_,rfl,is⟩
    · opened
      exact Straight.pass (next_none 1#usize 1#usize (by decide)) _
  · rintro _ ⟨y,rfl,no⟩
    exact ⟨y,rfl,no⟩

/-! ### The section -/

/-- Each type refers only to earlier ones. LLVM's refer to none. The Lean linker reads other types too, but refuses to use one that names another. -/
def Backward (ws : List WasmLink.FuncType) : Prop := ∀ (i : Nat) t, ws[i]? = some t → ∀ j ∈ refs (all t), j < i

/-- What Bald holds of a file's types. -/
structure Kept (t : types.InputTypes) (ws : List WasmLink.FuncType) : Prop where
  reads : Reads t ws
  positions : t.positions.val.map (fun p => (p.1.val,p.2.val)) = (List.range ws.length).map (·,0)

theorem Kept.length {t : types.InputTypes} {ws : List WasmLink.FuncType} (h : Kept t ws) : t.positions.val.length = ws.length := by
  simpa using congrArg List.length h.positions

theorem Kept.push {t t' : types.InputTypes} {ws : List WasmLink.FuncType} (h : Kept t ws) {g : types.Group} {w : WasmLink.FuncType} (holds : Holds g ws.length w)
    (groups : t'.groups.val = t.groups.val ++ [g]) {a b : Std.Usize} (at_ : a.val = t.groups.val.length) (zero : b.val = 0) (positions : t'.positions.val = t.positions.val ++ [(a,b)]) :
    Kept t' (ws ++ [w]) := by
  refine ⟨⟨by rw [groups]; simp [h.reads.1],fun i g' t' hg ht => ?_⟩,?_⟩
  · rw [groups,List.getElem?_append] at hg
    rw [List.getElem?_append] at ht
    rw [h.reads.1] at hg
    split at hg
    · next lt => rw [ite_eq_left lt] at ht; exact h.reads.2 i g' t' hg ht
    · next ge =>
      rw [ite_eq_right ge] at ht
      have : i = ws.length := by
        have := (List.getElem?_eq_some_iff.mp ht).1
        simp at this; omega
      subst this
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hg ht
      rw [← hg,← ht]; exact holds
  · rw [positions,List.map_append,h.positions]
    simp [List.range_succ,at_,zero,h.reads.1]

theorem types_read (t0 : types.InputTypes) (none_ : t0.groups.val = [] ∧ t0.positions.val = []) (s : Slice Std.U8) (ws : Array WasmLink.FuncType) (q : Nat)
    (read : WasmLink.Tables.funcType.vec.get (LinkBytes.bytes s.val) 0 = .ok (ws,q)) (back : Backward ws.toList) :
    Ran (fun x => x.1 = .Ok () → Kept x.2 ws.toList) (types.InputTypes.read t0 s) := by
  obtain ⟨n,p,first,read⟩ := WasmLink.Parse.get_bind.1 read
  opened
  refine Ran.then (P := (· = ⟨s,0#usize⟩)) ⟨_,rfl,rfl⟩ ?_
  rintro _ rfl
  obtain ⟨_,run,⟨r1,same,place,n,rfl,rfl⟩ | ⟨e,r1,rfl⟩⟩ := (u32_reads ⟨s,0#usize⟩).meets n p first
  swap
  · exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),nofun⟩
  refine Ran.then ⟨_,run,rfl⟩ ?_
  rintro _ rfl
  refine Ran.then ⟨_,rfl,rfl⟩ ?_
  rintro _ rfl
  dsimp only
  have size : ws.toList.length = n.val := by
    obtain ⟨rest,e,len⟩ := many_grows read
    rw [e]; simpa using len
  opened
  refine loop_ran (g := WasmLink.Tables.funcType.get) (fun (lo : Std.U32) (r : Reader) (t : types.InputTypes) => ((⟨lo,n⟩ : core.ops.range.Range Std.U32),t,r)) (·.val) n.val ws
    (fun k t => Kept t (ws.toList.take k)) ?_ ?_ n.val 0#u32 #[] t0 r1 q (by simp) rfl ?_ (by rw [input,same,place]; exact read)
  · intro lo t r w q lt inv here one
    opened
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    refine Ran.step next ?_
    obtain ⟨_,run',⟨r',same',place',⟨members,modern⟩,rfl,f,lone,good,rfl⟩ | ⟨e,r',rfl⟩⟩ := group_reads r w q one
    swap
    · exact ⟨_,(Straight.pass run' _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)),.inr ⟨_,rfl,nofun⟩⟩
    refine Ran.step run' (Ran.step rfl ?_)
    dsimp only at lone ⊢
    have inside : lo.val < ws.toList.length := by simpa using (Array.getElem?_eq_some_iff.mp here).1
    have count : t.positions.val.length = lo.val := by rw [inv.length]; simp; simp at inside; omega
    have small := t.positions.property
    obtain ⟨i3,add,wadd,-⟩ := Straight.plusSize (alloc.vec.Vec.len t.positions) (alloc.vec.Vec.len members) (by
      show t.positions.val.length + members.val.length ≤ _
      have := n.hBounds
      rw [lone,count]; simp; scalar_tac)
    refine Ran.step rfl ?_
    first
      | refine Ran.step add ?_
      | refine Ran.step (congrArg ok wadd) ?_
    refine Ran.step (not_ok _) ?_
    by_cases few : i3 ≤ 1000000#usize
    swap
    · simp only [few,decide_false,Bool.not_false,ite_true]
      exact ⟨_,quit rfl,.inr ⟨_,rfl,nofun⟩⟩
    simp only [few,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
    refine Ran.then (P := fun x => ∃ v, x = (v,r'.bytes,r'.pos) ∧ v.val = t.positions.val ++ [(alloc.vec.Vec.len t.groups,0#usize)]) ?_ ?_
    · opened
      have one_ : alloc.vec.Vec.len members = 1#usize := UScalar.eq_of_val_eq (by show members.val.length = 1; rw [lone]; rfl)
      obtain ⟨j,next,jv⟩ := next_some 0#usize 1#usize (by decide)
      obtain rfl : j = 1#usize := UScalar.eq_of_val_eq jv
      obtain ⟨v,push,pv⟩ := pushes t.positions (alloc.vec.Vec.len t.groups,0#usize) (by rw [count]; have := n.hBounds; scalar_tac)
      rw [one_,loop.eq_def]
      refine Ran.step ((Straight.pass next _).trans (Straight.pass push _)) ?_
      dsimp only
      rw [loop.eq_def]
      refine Ran.step (Straight.pass (next_none 1#usize 1#usize (by decide)) _) ?_
      exact ⟨_,rfl,v,rfl,pv⟩
    rintro _ ⟨v,rfl,pv⟩
    have start : (UScalar.cast .U32 (alloc.vec.Vec.len t.positions)).val = lo.val := by
      rw [UScalar.cast_val_eq]
      show t.positions.val.length % 2^32 = _
      rw [count]; exact Nat.mod_eq_of_lt lo.hBounds
    obtain ⟨g,made,holds⟩ := group_new_holds (UScalar.cast .U32 (alloc.vec.Vec.len t.positions)) members f lone good (by
      rw [start]; exact back lo.val (func f) (by simpa using here))
    refine Ran.step made (Ran.step rfl ?_)
    dsimp only
    obtain ⟨gs,push,pg⟩ := pushes t.groups g (by rw [inv.reads.1,← inv.length,count]; have := n.hBounds; scalar_tac)
    refine Ran.step push ⟨_,rfl,.inl ⟨j,_,r',rfl,jv,?_,same',place'⟩⟩
    rw [List.take_add_one,show ws.toList[lo.val]? = some (func f) by simpa using here]
    refine inv.push ?_ pg rfl rfl pv
    rw [← inv.length,count,← start]; exact holds
  · intro lo t r stop inv
    opened
    refine Ran.step (next32_none lo n stop) ?_
    refine Ran.then (P := fun _ => True) ⟨_,rfl,trivial⟩ ?_
    rintro ended -
    refine Ran.step (not_ok _) ?_
    cases ended with
    | false => exact ⟨_,quit rfl,_,rfl,nofun⟩
    | true =>
    refine Ran.step rfl ?_
    refine Ran.then (any_ran (Q := fun g => ∃ f, g.members.val = [alone f]) ?_ _) ?_
    · intro g
      opened
      refine Ran.step rfl ?_
      refine Ran.then (any_ran (Q := fun s => s.parent = none) ?_ _) ?_
      · intro s
        opened
        exact ⟨_,rfl,rfl,fun e => by rw [e]; rfl⟩
      · rintro ⟨b,_⟩ no
        refine ⟨_,rfl,rfl,fun ⟨f,e⟩ => no fun s mem => ?_⟩
        rw [deref_val,e] at mem
        rw [List.mem_singleton.mp mem]; rfl
    · rintro ⟨b,_⟩ no
      have : b = false := no fun g mem => by
        obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
        rw [deref_val] at lt
        obtain ⟨f,e,-⟩ := (inv.reads.2 i _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem (inv.reads.1 ▸ lt))).member
        exact ⟨f,by simpa [deref_val] using e⟩
      subst this
      exact ⟨_,rfl,_,rfl,fun _ => by rwa [← size,List.take_length] at inv⟩
  · refine ⟨⟨by simp [none_.1],by simp [none_.1]⟩,by simp [none_.2]⟩

private theorem merge_backward : ∀ (ts : List WasmLink.FuncType) (s s' : WasmLink.Tables.Interned) (places out : Array Nat),
    WasmLink.Tables.mergeFile s places ts = .ok (s',out) → ∀ (i : Nat) t, ts[i]? = some t → ∀ j ∈ refs (all t), j < places.size + i := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _ i t h; cases h
  | cons u ts ih =>
    intro s s' places out merged i t h j mem
    simp only [WasmLink.Tables.mergeFile,Bind.bind,Except.bind] at merged
    split at merged
    · cases merged
    next v renamed =>
    cases i with
    | zero =>
      cases h
      obtain ⟨js,found,-⟩ := rename_shape _ _ _ renamed
      have : places[j]? ∈ js.map some := found ▸ List.mem_map_of_mem (f := (places[·]?)) mem
      obtain ⟨k,-,e⟩ := List.mem_map.mp this
      simpa using (Array.getElem?_eq_some_iff.mp e.symm).1
    | succ i => simpa [Nat.add_comm,Nat.add_left_comm] using ih _ _ _ _ merged i t h j mem

/-- If `mergeFile` takes the types of a file, each refers only to earlier ones. -/
theorem merged_backward {ws : List WasmLink.FuncType} {s s' : WasmLink.Tables.Interned} {out : Array Nat} (merged : WasmLink.Tables.mergeFile s #[] ws = .ok (s',out)) :
    Backward ws := fun i t h j mem => by simpa using merge_backward ws s s' #[] out merged i t h j mem

/-- **`function` gives the type that has the number** in the file, and refuses a number that has none. -/
theorem function_reads {t : types.InputTypes} {ws : List WasmLink.FuncType} (h : Kept t ws) (i : Std.U32) :
    Ran (fun x => match ws[i.val]? with | some w => ∃ f, x = .Ok f ∧ Good f ∧ func f = w | none => ∃ e, x = .Err e) (types.InputTypes.function t i) := by
  have at_ : t.positions.val[i.val]?.map (fun p => (p.1.val,p.2.val)) = (ws[i.val]?).map fun _ => (i.val,0) := by
    rw [← List.getElem?_map,h.positions,List.getElem?_map]
    by_cases lt : i.val < ws.length
    · simp [List.getElem?_range lt,lt]
    · simp [lt]
  opened
  refine Ran.step rfl ?_
  have get_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Std.Usize × Std.Usize)) (alloc.vec.Vec.deref t.positions) (UScalar.cast .Usize i) =
      ok t.positions.val[i.val]? := by
    simp [core.slice.Slice.get,index_val,deref_val]
  refine Ran.step get_ ?_
  cases found : ws[i.val]? with
  | none =>
    rw [found] at at_
    rw [Option.map_eq_none_iff.mp at_]
    exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans (passed _)),_,rfl⟩
  | some w =>
    rw [found] at at_
    obtain ⟨⟨a,b⟩,e,same⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨av,bv⟩ := Prod.mk.inj same
    rw [e]
    refine Ran.step rfl (Ran.step rfl ?_)
    dsimp only at av bv ⊢
    have lt : a.val < t.groups.val.length := by rw [av,h.reads.1]; exact (List.getElem?_eq_some_iff.mp found).1
    have holds := h.reads.2 a.val _ w (List.getElem?_eq_getElem lt) (by rw [av]; exact found)
    obtain ⟨f,lone,good,is⟩ := holds.member
    obtain ⟨g,one,gv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec t.groups a lt)
    have lt' : b.val < g.members.val.length := by rw [gv,lone,bv]; simp
    obtain ⟨m,two,mv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec g.members b lt')
    have mv : m = alone f := by
      rw [mv]
      simp only [bv]
      subst gv
      simp only [lone,List.getElem_cons_zero]
    refine Ran.step ((alloc.vec.Vec.index_slice_index _ _).trans one) (Ran.step ((alloc.vec.Vec.index_slice_index _ _).trans two) ?_)
    rw [mv]
    exact ⟨_,rfl,f,rfl,good,is⟩

#print axioms subtype_reads
#print axioms group_reads
#print axioms types_read
#print axioms function_reads
end WasmTypeRead
