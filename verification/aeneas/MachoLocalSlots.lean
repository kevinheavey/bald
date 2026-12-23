import MachoSlotRuns

/-! Which object owns which slots of the image, as runs of neighbouring slots. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_incr_slots_state.local_slots
namespace MachoSlotRuns
set_option linter.unusedSimpArgs false

/-- An owner, a number of slots and the first one. Slots have eight bytes. -/
structure Run where
  owner : Nat
  count : Nat
  start : Nat
  deriving DecidableEq

def run (r : Octets) : Run :=
  ⟨Stub.unsigned (Stub.field r 0 4),Stub.unsigned (Stub.field r 4 4),Stub.unsigned (Stub.field r 8 8)⟩

/-- The run goes on with this slot, and there is room to count it. -/
def Run.Continues (r : Run) (s : LocalSlot) : Prop :=
  r.owner = s.object.val ∧ r.start + 8 * r.count = s.slot.val ∧ r.count + 1 < 2 ^ 32

instance (r : Run) (s : LocalSlot) : Decidable (r.Continues s) := by unfold Run.Continues; infer_instance

theorem extended_exact (row : Slice Std.U8) (slot : LocalSlot) (size : row.val.length = 0 ∨ row.val.length = 16) :
    ∃ r, extended row slot = ok r ∧ r.map (·.val) =
      if row.val.length = 16 ∧ (run row.val).Continues slot then some ((run row.val).count + 1) else none := by
  unfold extended
  rcases size with none_ | full
  · exact ⟨none,by simp [core.slice.Slice.is_empty,none_],by simp [none_]⟩
  · obtain ⟨s0,a0,cut0,copy0,is0⟩ := front row 4#usize (by rw [full]; decide)
    obtain ⟨s1,a1,cut1,copy1,is1⟩ := piece row 4#usize 8#usize 4#usize rfl (by rw [full]; decide)
    obtain ⟨s2,a2,cut2,copy2,is2⟩ := piece row 8#usize 16#usize 8#usize rfl (by rw [full]; decide)
    have empty : core.slice.Slice.is_empty row = ok false := by simp [core.slice.Slice.is_empty,full]
    have owner := Stub.word32 a0
    have count := Stub.word32 a1
    have start := Stub.word64 a2
    rw [is0] at owner; rw [is1] at count; rw [is2] at start
    have fold : run row.val = ⟨(core.num.U32.from_le_bytes a0).val,(core.num.U32.from_le_bytes a1).val,(core.num.U64.from_le_bytes a2).val⟩ := by
      rw [owner,count,start]; rfl
    rw [fold]
    simp only [empty,cut0,copy0,cut1,copy1,cut2,copy2,bind_ok,lift,core.result.Result.unwrap,Bool.false_eq_true,ite_false,full,true_and]
    generalize core.num.U32.from_le_bytes a0 = o
    generalize core.num.U32.from_le_bytes a1 = c
    generalize core.num.U64.from_le_bytes a2 = b
    have cv : (core.convert.num.FromU64U32.from c).val = c.val := by simp
    obtain ⟨z,mul,wmul,zv⟩ := Straight.times64 (core.convert.num.FromU64U32.from c) 8#u64 (by have := c.hBounds; scalar_tac)
    have zv : z.val = c.val * 8 := by rw [zv,cv]; rfl
    simp only [Run.Continues,mul,wmul,bind_ok]
    have same : o = slot.object ↔ o.val = slot.object.val := UScalar.eq_equiv ..
    have equal (x y : Std.U64) : core.option.PartialEqOption.eq core.cmp.PartialEqU64 (some x) (some y) = ok (decide (x = y)) := by
      simp [core.option.PartialEqOption.eq]
    by_cases owns : o = slot.object
    · simp only [owns,ite_true,true_and]
      rcases Stub.add b z with ⟨over,big⟩ | ⟨e,sum,ev,-⟩
      · have : ¬ b.val + 8 * c.val = slot.slot.val := by have := slot.slot.hBounds; scalar_tac
        exact ⟨none,by simp [over,core.option.PartialEqOption.eq],by simp [this]⟩
      · by_cases next : e = slot.slot
        · have : b.val + 8 * c.val = slot.slot.val := by rw [← next,ev]; omega
          have inc := U32.checked_add_bv_spec c 1#u32
          refine ⟨U32.checked_add c 1#u32,by simp [sum,equal,next],?_⟩
          cases a : U32.checked_add c 1#u32 with
          | none =>
            rw [a] at inc
            have : Std.U32.max < c.val + 1 := inc
            rw [ite_eq_right (by scalar_tac)]; rfl
          | some n =>
            rw [a] at inc
            have nv : n.val = c.val + 1 := inc.2.1
            have : c.val + 1 ≤ Std.U32.max := inc.1
            rw [ite_eq_left ⟨by assumption,by scalar_tac⟩,Option.map_some,nv]
        · have : ¬ b.val + 8 * c.val = slot.slot.val := fun h => next (UScalar.eq_of_val_eq (by omega))
          exact ⟨none,by simp [sum,equal,next],by simp [this]⟩
    · exact ⟨none,by simp [owns],by simp [show ¬ o.val = slot.object.val from fun h => owns (same.mpr h)]⟩

/-- The runs in a table. -/
def runs (l : Octets) : List Run := (rows l).map run

/-- Each slot with its owner. -/
def owned (l : Octets) : List (Nat × Nat) := (runs l).flatMap fun r => (List.range r.count).map fun i => (r.owner,r.start + 8 * i)

theorem runs_append {a b : Octets} (n : Nat) (h : a.length = 16 * n) : runs (a ++ b) = runs a ++ runs b := by
  rw [runs,rows_append n h,List.map_append]; rfl

theorem runs_one {a : Octets} (h : a.length = 16) : runs a = [run a] := by rw [runs,rows_one h]; rfl

/-- The three fields of a row. -/
theorem run_fields {o c b : Octets} (ho : o.length = 4) (hc : c.length = 4) (hb : b.length = 8) :
    run (o ++ (c ++ b)) = ⟨Stub.unsigned o,Stub.unsigned c,Stub.unsigned b⟩ := by
  have whole (l : Octets) (n : Nat) (h : l.length = n) : Stub.field l 0 n = l := by
    rw [Stub.field,List.drop_zero,List.take_of_length_le (by omega)]
  simp only [run,Run.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · rw [field_left (by omega),whole o 4 ho]
  · rw [field_right (by omega),field_left (by omega),ho,Nat.sub_self,whole c 4 hc]
  · rw [field_right (by omega),field_right (by omega),ho,hc,whole b 8 hb]

/-- A slot joins the last run exactly if it continues it. Otherwise it starts a run. -/
theorem push_exact (table : LocalSlots) (slot : LocalSlot) (n : Nat) (whole : table.val.length = 16 * n)
    (room : table.val.length + 16 ≤ Std.Usize.max) : ∃ r, LocalSlots.push table slot = ok r ∧
      runs r.val = (match (runs table.val).getLast? with
        | some last => if last.Continues slot then (runs table.val).dropLast ++ [{last with count := last.count + 1}]
            else runs table.val ++ [⟨slot.object.val,1,slot.slot.val⟩]
        | none => [⟨slot.object.val,1,slot.slot.val⟩]) := by
  have capacity := table.property
  -- The bytes before the last row, and the last row.
  let a := table.val.take (16 * (n-1))
  let b := table.val.drop (16 * (n-1))
  have cut : table.val = a ++ b := (List.take_append_drop _ _).symm
  have al : a.length = 16 * (n-1) := by simp only [a,List.length_take]; omega
  have bl : b.length = if n = 0 then 0 else 16 := by simp only [b,List.length_drop]; split_ifs <;> omega
  obtain ⟨last,sat,lv⟩ : ∃ last : Std.Usize, core.num.Usize.saturating_sub (alloc.vec.Vec.len table) WIDTH = last ∧ last.val = 16 * (n-1) := by
    refine ⟨_,rfl,?_⟩
    have width : WIDTH.val = 16 := by simp [WIDTH]
    have len : (alloc.vec.Vec.len table).val = table.val.length := by simp
    have small : table.val.length < 2 ^ Std.UScalarTy.Usize.numBits := by rw [← len]; exact (alloc.vec.Vec.len table).hBounds
    change (BitVec.ofNat _ ((alloc.vec.Vec.len table).val - WIDTH.val)).toNat = _
    rw [BitVec.toNat_ofNat,len,width,Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨tail,index,tv⟩ : ∃ tail : Slice Std.U8, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) table {start := last} = ok tail ∧
      tail.val = b := by
    obtain ⟨r,go,is⟩ := Stub.tail table.slice last (by change last.val ≤ table.val.length; omega)
    exact ⟨r,go,by rw [is,lv]; rfl⟩
  obtain ⟨more,ext,mv⟩ := extended_exact tail slot (by rw [tv,bl]; split_ifs <;> simp)
  rw [tv] at mv
  unfold LocalSlots.push
  simp only [sat,index,ext,lift,bind_ok]
  cases more with
  | none =>
    obtain ⟨o4,ov⟩ := bytes32 slot.object
    obtain ⟨c4,cv⟩ := bytes32 1#u32
    obtain ⟨b8,bv⟩ := bytes64 slot.slot
    obtain ⟨v1,go1,is1⟩ := push table (Array.to_slice (core.num.U32.to_le_bytes slot.object)) (by omega)
    obtain ⟨v2,go2,is2⟩ := push v1 (Array.to_slice (core.num.U32.to_le_bytes 1#u32)) (by rw [is1,List.length_append]; omega)
    obtain ⟨v3,go3,is3⟩ := push v2 (Array.to_slice (core.num.U64.to_le_bytes slot.slot)) (by
      rw [is2,is1,List.length_append,List.length_append]; omega)
    refine ⟨v3,by simp only [go1,go2,go3,bind_ok],?_⟩
    have new : runs v3.val = runs table.val ++ [⟨slot.object.val,1,slot.slot.val⟩] := by
      have one := (runs_one (by rw [List.length_append,List.length_append,o4,c4,b8])).trans (congrArg ([·]) (run_fields o4 c4 b8))
      rw [is3,is2,is1,List.append_assoc,List.append_assoc,runs_append n whole,one,ov,cv,bv]
      rfl
    rw [new]
    by_cases zero : n = 0
    · have : table.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this,runs,rows_short (l := [])]
    · have full : b.length = 16 := by rw [bl,ite_eq_right zero]
      have split : runs table.val = runs a ++ [run b] := by rw [cut,runs_append _ al,runs_one full]
      have no : ¬ (run b).Continues slot := fun h => by rw [ite_eq_left ⟨full,h⟩] at mv; simp at mv
      rw [split]
      simp [no]
  | some more =>
    have both : b.length = 16 ∧ (run b).Continues slot := by
      by_contra no
      rw [ite_eq_right no] at mv; simp at mv
    obtain ⟨full,yes⟩ := both
    rw [ite_eq_left ⟨full,yes⟩] at mv
    have mv : more.val = (run b).count + 1 := by simpa using mv
    have some_ : n ≠ 0 := fun h => by rw [bl,ite_eq_left h] at full; omega
    obtain ⟨m4,mval⟩ := bytes32 more
    obtain ⟨i,add4,wadd4,iv⟩ := Straight.plusSize last 4#usize (by change _ + 4 ≤ _; omega)
    obtain ⟨j,add8,wadd8,jv⟩ := Straight.plusSize last 8#usize (by change _ + 8 ≤ _; omega)
    have iv : i.val = last.val + 4 := iv
    have jv : j.val = last.val + 8 := jv
    obtain ⟨s,back,go,copy,put⟩ := store table (Array.to_slice (core.num.U32.to_le_bytes more)) i j (by omega) (by omega)
    refine ⟨back (Array.to_slice (core.num.U32.to_le_bytes more)),by simp only [add4,wadd4,add8,wadd8,go,copy,bind_ok,uncurry],?_⟩
    have split : runs table.val = runs a ++ [run b] := by rw [cut,runs_append _ al,runs_one full]
    have before : table.val.take i.val = a ++ b.take 4 := by
      rw [cut,List.take_append,al,List.take_of_length_le (by omega)]; congr 2; omega
    have after : table.val.drop j.val = b.drop 8 := by
      rw [cut,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]; congr 1; omega
    have ends : b.take 4 = Stub.field b 0 4 ∧ b.drop 8 = Stub.field b 8 8 := by
      refine ⟨by simp [Stub.field],?_⟩
      rw [Stub.field,List.take_of_length_le (by simp; omega)]
    have t4 : (b.take 4).length = 4 := by rw [List.length_take]; omega
    have d8 : (b.drop 8).length = 8 := by rw [List.length_drop]; omega
    have one := (runs_one (by rw [List.length_append,List.length_append,t4,m4,d8])).trans (congrArg ([·]) (run_fields t4 m4 d8))
    rw [put,before,after,List.append_assoc,runs_append _ al,one,mval,mv,split]
    rw [List.getLast?_concat]
    simp only [yes,ite_true,List.dropLast_concat,ends.1,ends.2]
    rfl

/-- A slot of the run after the last one that it counts goes to the end of the list of owners. -/
theorem push_owned (table : LocalSlots) (slot : LocalSlot) (n : Nat) (whole : table.val.length = 16 * n)
    (room : table.val.length + 16 ≤ Std.Usize.max) : ∃ r, LocalSlots.push table slot = ok r ∧
      owned r.val = owned table.val ++ [(slot.object.val,slot.slot.val)] := by
  obtain ⟨r,go,is⟩ := push_exact table slot n whole room
  refine ⟨r,go,?_⟩
  unfold owned
  rw [is]
  cases h : (runs table.val).getLast? with
  | none =>
    have : runs table.val = [] := List.getLast?_eq_none_iff.mp h
    simp [this]
  | some last =>
    have cut : runs table.val = (runs table.val).dropLast ++ [last] := by
      obtain ⟨l,e⟩ := List.getLast?_eq_some_iff.mp h
      rw [e]; simp
    simp only
    split_ifs with yes
    · obtain ⟨owns,next,-⟩ := yes
      conv_rhs => rw [cut]
      simp [List.range_succ,owns,next]
    · simp

/-- What the loop keeps: the rows that `keep` accepts among those read, then the unread ones. -/
private theorem retain_loop {F : Type} (fn : core.ops.function.FnMut F Std.U32 Bool) (f : F) (keep : Nat → Bool)
    (stable : ∀ o, fn.call_mut f o = ok (keep o.val,f)) (l : Octets) (n : Nat) (whole : l.length = 16 * n) :
    ∀ (left k m : Nat) (table : LocalSlots) (from_ to_ : Std.Usize), k + left = n → m ≤ k → from_.val = 16 * k → to_.val = 16 * m →
      table.val.length = l.length → table.val.drop (16 * k) = l.drop (16 * k) →
      runs (table.val.take (16 * m)) = (runs (l.take (16 * k))).filter (fun r => keep r.owner) →
      ∃ r e, LocalSlots.retain_owners_loop fn table f from_ to_ = ok (r,e) ∧ e.val ≤ r.val.length ∧
        runs (r.val.take e.val) = (runs l).filter fun r => keep r.owner
  | 0, k, m, table, from_, to_, all, le, fv, tv, len, rest, kept => by
    refine ⟨table,to_,?_,by omega,by rw [tv,kept,List.take_of_length_le (by omega)]⟩
    unfold LocalSlots.retain_owners_loop
    rw [loop.eq_def]
    have : ¬ from_ < alloc.vec.Vec.len table := by
      change ¬ from_.val < (alloc.vec.Vec.len table).val
      have : (alloc.vec.Vec.len table).val = table.val.length := by simp
      omega
    simp [LocalSlots.retain_owners_loop.body,this]
  | left+1, k, m, table, from_, to_, all, le, fv, tv, len, rest, kept => by
    have capacity := table.property
    have more : from_ < alloc.vec.Vec.len table := by
      change from_.val < (alloc.vec.Vec.len table).val
      have : (alloc.vec.Vec.len table).val = table.val.length := by simp
      omega
    have width : WIDTH = 16#usize := by simp only [WIDTH]
    obtain ⟨next,add,wadd,nv⟩ := Straight.plusSize from_ 16#usize (by change _ + 16 ≤ _; omega)
    obtain ⟨after,add',wadd',av⟩ := Straight.plusSize to_ 16#usize (by change _ + 16 ≤ _; omega)
    have nv : next.val = from_.val + 16 := nv
    have av : after.val = to_.val + 16 := av
    obtain ⟨s,row,cut,copy,rv⟩ := piece table.slice from_ next 16#usize nv.symm (by change next.val ≤ table.val.length; omega)
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) table {start := from_, «end» := next} = ok s := cut
    have rv : row.val = (l.drop (16 * k)).take 16 := by
      rw [rv,← rest]; change Stub.field table.val _ 16 = _; rw [Stub.field,fv]
    have rl : row.val.length = 16 := by simp
    obtain ⟨s',a,cut',copy',iv⟩ := front row.to_slice 4#usize (by simp [Array.to_slice])
    have cut' : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row
        {«end» := 4#usize} = ok s' := cut'
    have owner : (core.num.U32.from_le_bytes a).val = (run row.val).owner := by
      rw [Stub.word32 a,iv]; simp [run,Array.to_slice]
    have read : l.take (16 * (k+1)) = l.take (16 * k) ++ row.val := by
      rw [rv,Nat.mul_add,List.take_add]
    have rows_ : runs (l.take (16 * (k+1))) = runs (l.take (16 * k)) ++ [run row.val] := by
      rw [read,runs_append k (by rw [List.length_take]; omega),runs_one rl]
    have unread : table.val.drop (16 * (k+1)) = l.drop (16 * (k+1)) := by
      rw [Nat.mul_add,← List.drop_drop,← List.drop_drop,rest]
    unfold LocalSlots.retain_owners_loop
    rw [loop.eq_def]
    by_cases wanted : keep (run row.val).owner = true
    · obtain ⟨w,back,go,over,put⟩ := store table row.to_slice to_ after (by simp [Array.to_slice]; omega) (by omega)
      have put : (back row.to_slice).val = table.val.take to_.val ++ (row.val ++ table.val.drop after.val) := by
        rw [put]; simp [Array.to_slice]
      have step : LocalSlots.retain_owners_loop.body fn table f from_ to_ = ok (cont (back row.to_slice,f,next,after)) := by
        simp only [LocalSlots.retain_owners_loop.body,more,ite_true,width,add,wadd,cut,copy,cut',copy',bind_ok,lift,
          core.result.Result.unwrap,stable,owner,uncurry,wanted,add',wadd',go,over]
      simp only [step,bind_ok]
      refine retain_loop fn f keep stable l n whole left (k+1) (m+1) (back row.to_slice) next after (by omega) (by omega)
        (by omega) (by omega) ?_ ?_ ?_
      · rw [put,List.length_append,List.length_append,List.length_take,List.length_drop]; omega
      · rw [put,← List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by simp; omega),List.nil_append,List.drop_drop,← unread]
        congr 1; simp; omega
      · have : (back row.to_slice).val.take (16 * (m+1)) = table.val.take (16 * m) ++ row.val := by
          rw [put,← List.append_assoc,List.take_left' (by simp; omega),tv]
        rw [this,runs_append m (by rw [List.length_take]; omega),runs_one rl,kept,rows_,List.filter_append]
        simp [wanted]
    · have step : LocalSlots.retain_owners_loop.body fn table f from_ to_ = ok (cont (table,f,next,to_)) := by
        simp only [LocalSlots.retain_owners_loop.body,more,ite_true,width,add,wadd,cut,copy,cut',copy',bind_ok,lift,
          core.result.Result.unwrap,stable,owner,uncurry,wanted,Bool.false_eq_true,ite_false]
      simp only [step,bind_ok]
      refine retain_loop fn f keep stable l n whole left (k+1) m table next to_ (by omega) (by omega)
        (by omega) tv len unread ?_
      rw [kept,rows_,List.filter_append]
      simp [wanted]

/-- The runs of the accepted owners stay, in order and unchanged. -/
theorem retain_exact {F : Type} (fn : core.ops.function.FnMut F Std.U32 Bool) (f : F) (keep : Nat → Bool)
    (stable : ∀ o, fn.call_mut f o = ok (keep o.val,f)) (table : LocalSlots) (n : Nat) (whole : table.val.length = 16 * n) :
    ∃ r, LocalSlots.retain_owners fn table f = ok r ∧ runs r.val = (runs table.val).filter fun r => keep r.owner := by
  obtain ⟨r,e,go,le,is⟩ := retain_loop fn f keep stable table.val n whole n 0 0 table 0#usize 0#usize (by omega) (Nat.le_refl _)
    rfl rfl rfl rfl (by simp [runs,rows_short (l := [])])
  unfold LocalSlots.retain_owners
  exact ⟨.from (r.val.take e.val) (by rw [List.length_take]; exact (min_le_right _ _).trans r.property),
    by simp [go,alloc.vec.Vec.truncate],by simpa using is⟩

#print axioms push_exact
#print axioms push_owned
#print axioms retain_exact
end MachoSlotRuns
