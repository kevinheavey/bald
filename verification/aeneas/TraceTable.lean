import TraceSteps

/-! Bald reads the tables for stack traces as the claim's reader does. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps
open SystemLink (Machine)
namespace TraceTable
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

theorem v3_index : V3_INDEX = 16#usize := by unfold V3_INDEX; rfl
theorem v3_attr : V3_ATTR = 5#usize := by unfold V3_ATTR; rfl

/-- The claim's numbers of a target are Bald's. -/
theorem read_num {m : Machine} {r : Reader} (same : m.format.big = r.big_endian) (p n : Nat) : m.read (file r) p n = num r p n := by
  simp [Machine.read,num,Relr.Elf.Format.number,same]

/-- The part of a section up to `stop`. -/
structure Cut (rows r : Reader) (stop : Nat) : Prop where
  bytes : rows.bytes.val = r.bytes.val.take stop
  order : rows.big_endian = r.big_endian
  inside : stop ≤ (file r).size

namespace Cut
variable {rows r : Reader} {stop : Nat}

theorem size (c : Cut rows r stop) : (file rows).size = stop := by
  have := c.inside; rw [file_size] at this ⊢; rw [c.bytes,List.length_take]; omega

theorem byte (c : Cut rows r stop) {p : Nat} (h : p < stop) : Relr.Elf.bytes (file rows) p = Relr.Elf.bytes (file r) p := by
  have all := c.inside; have few := c.size
  rw [file_size] at all few
  rw [file,file,byte_at _ _ (by omega),byte_at _ _ (by omega)]
  simp [c.bytes]

theorem number (c : Cut rows r stop) {p n : Nat} (h : p+n ≤ stop) : num rows p n = num r p n := by
  have all := c.inside; have few := c.size
  rw [file_size] at all few
  have piece : Stub.field rows.bytes.val p n = Stub.field r.bytes.val p n := by
    simp only [Stub.field,c.bytes,List.drop_take,List.take_take]; rw [Nat.min_eq_left (by omega)]
  unfold num Relr.Elf.Format.number
  rw [c.order]
  split
  · rw [file,file,big_unsigned _ _ _ _ (by omega),big_unsigned _ _ _ _ (by omega),piece]
  · rw [file,file,LinkFields.number_unsigned _ _ _ (by omega),LinkFields.number_unsigned _ _ _ (by omega),piece]

theorem steps (c : Cut rows r stop) (w : Nat) : ∀ n p, SystemLink.Traces.stepsEnd (file rows) w stop n p = SystemLink.Traces.stepsEnd (file r) w stop n p := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    simp only [SystemLink.Traces.stepsEnd]
    by_cases h : p+w < stop
    · simp only [c.byte h,ih]
    · simp [h,guard]
end Cut

/-- After `?` in a loop. -/
theorem asked {α ε β σ : Type} {r : core.result.Result α ε}
    {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result (ControlFlow σ (core.result.Result β String))}
    {c : ControlFlow σ (core.result.Result β String)} (ran : (core.result.Result.Insts.CoreOpsTry.branch r >>= k) = ok c)
    (stop : ∀ e, k (.Break e) = ok c → ∃ e, c = .done (.Err e)) :
    (∃ e, c = .done (.Err e)) ∨ ∃ v, r = .Ok v ∧ k (.Continue v) = ok c := by
  cases r with
  | Ok v => exact .inr ⟨v,rfl,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran⟩
  | Err e => exact .inl (stop _ (by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran))

theorem broken {F β σ : Type} {f : core.convert.From String F} {e : core.result.Result Never F} {c : ControlFlow σ (core.result.Result β String)}
    (ran : (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β f e >>= fun r => ok (.done r)) = ok c) :
    ∃ e, c = .done (.Err e) := by
  obtain ⟨r,from_,ran⟩ := bound ran
  cases r with
  | Ok x => exact absurd from_ residual_err
  | Err e => exact ⟨e,(ok_inj ran).symm⟩

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val++[x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

/-- What Bald keeps of a row. Version 3 has five bytes in front of the steps, which belong to them for Bald. -/
structure Fits (front : Nat) (f : Fde) (w : SystemLink.Traces.Row) : Prop where
  site : w.site = f.at.val
  count : w.count = f.num_fres.val
  first : w.first = f.fres.val+front
  length : w.length+front = f.fre_len.val

/-- A step whose result is known. -/
theorem peel {α β : Type} {m : Result α} {x : α} {f : α → Result β} {y : β} (run : m = ok x) (ran : (m >>= f) = ok y) : f x = ok y := by
  rw [run] at ran; simpa using ran

/-- A calculation, which is one of these two with and without overflow checks. -/
macro "take " r:ident " as " s:ident w:ident : tactic =>
  `(tactic| first | replace $r := peel $s $r | replace $r := peel (congrArg ok $w) $r)

theorem four : (4#usize : Std.Usize).val = 4 := rfl
theorem eight : (8#usize : Std.Usize).val = 8 := rfl
theorem twelve : (12#usize : Std.Usize).val = 12 := rfl
theorem sixteen : (16#usize : Std.Usize).val = 16 := rfl
theorem twenty : (20#usize : Std.Usize).val = 20 := rfl

theorem unsigned_lt (l : List Std.U8) : Stub.unsigned l < 256^l.length := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons b l ih =>
    have := b.hBounds
    simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]
    have : b.val < 256 := by scalar_tac
    omega

theorem num_lt {r : Reader} {p n : Nat} (h : p+n ≤ (file r).size) : num r p n < 256^n := by
  rw [file_size] at h
  have long : (Stub.field r.bytes.val p n).length = n := by simp [Stub.field]; omega
  unfold num Relr.Elf.Format.number
  split
  · rw [file,big_unsigned _ _ _ _ h]
    simpa [long] using unsigned_lt (Stub.field r.bytes.val p n).reverse
  · rw [file,LinkFields.number_unsigned _ _ _ h]
    simpa [long] using unsigned_lt (Stub.field r.bytes.val p n)

/-- A call that can fail, and what it says if it doesn't. -/
macro "ask " r:ident : tactic => `(tactic| (
  obtain ⟨o,got,rest⟩ := bound $r
  clear $r; rename' rest => $r
  rcases asked $r fun _ => broken with no | ⟨v,is,rest⟩
  · exact .inl no
  subst is; clear $r; rename' rest => $r))

/-- One round over the rows of a table of version 2. -/
theorem round2 {m : Machine} {r rows : Reader} (same : m.format.big = r.big_endian) (room : (file r).size+2^40 ≤ Std.Usize.max)
    {fdes_at fres_at stop start i n : Std.Usize} (cut : Cut rows r stop.val) (low : fres_at.val ≤ stop.val) (at_ : i.val < n.val)
    (fit : fdes_at.val+n.val*20 ≤ fres_at.val) {fdes : alloc.vec.Vec Fde} {c}
    (ran : table_loop0.body 20#usize r r.big_endian start fdes_at fres_at stop rows.bytes rows.big_endian ⟨i,n⟩ fdes = ok c) :
    (∃ e, c = .done (.Err e)) ∨ ∃ (next : Std.Usize) (all : alloc.vec.Vec Fde) (f : Fde) (w : SystemLink.Traces.Row), next.val = i.val+1 ∧ c = .cont (⟨next,n⟩,all) ∧
      all.val = fdes.val++[f] ∧ SystemLink.Traces.row m (file r) 2 fdes_at.val fres_at.val stop.val i.val = some w ∧ Fits 0 f w := by
  obtain ⟨next,nv,step⟩ := LoopRounds.number i n at_
  have inside := cut.inside
  have small : i.val*20+20 ≤ n.val*20 := by omega
  unfold table_loop0.body at ran
  replace ran := peel step ran
  obtain ⟨i1,s1,w1,v1⟩ := Straight.timesSize i 20#usize (by scalar_tac)
  rw [twenty] at v1
  obtain ⟨a,s2,w2,v2⟩ := Straight.plusSize fdes_at i1 (by omega)
  obtain ⟨b,s3,w3,v3⟩ := Straight.plusSize a 20#usize (by rw [twenty]; omega)
  take ran as s1 w1
  take ran as s2 w2
  take ran as s3 w3
  obtain ⟨o,_,rest⟩ := bound ran
  obtain ⟨o1,_,rest⟩ := bound rest
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨_,_,rest⟩
  · exact .inl no
  clear ran; rename' rest => ran
  dsimp only at ran
  rw [v3_index,ite_eq_right (by decide)] at ran
  obtain ⟨c8,s4,w4,v4⟩ := Straight.plusSize a 8#usize (by rw [eight]; omega)
  rw [eight] at v4
  take ran as s4 w4
  obtain ⟨o,got8,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨far,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨fit8,val8⟩ := u32_ok (r := r) (by omega) got8
  have far_lt := num_lt fit8
  obtain ⟨first,s5,w5,v5⟩ := Straight.plusSize fres_at far (by omega)
  take ran as s5 w5
  obtain ⟨c12,s6,w6,v6⟩ := Straight.plusSize a 12#usize (by rw [twelve]; omega)
  rw [twelve] at v6
  take ran as s6 w6
  obtain ⟨o,got12,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨count,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨fit12,val12⟩ := u32_ok (r := r) (by omega) got12
  have count_lt := num_lt fit12
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨c16,s7,w7,v7⟩ := Straight.plusSize a 16#usize (by rw [sixteen]; omega)
  rw [sixteen] at v7
  take ran as s7 w7
  obtain ⟨o,got16,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨info,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨fit16,val16⟩ := u8_ok (r := r) (by omega) got16
  obtain ⟨o,sized,rest⟩ := bound ran
  clear ran; rename' rest => ran
  cases o with
  | none =>
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨e,_,ran⟩ := bound ran
    exact .inl ⟨e,(ok_inj ran).symm⟩
  | some width =>
  have wide := width_ok sized
  obtain ⟨o,walked,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨last,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  dsimp only at ran
  split at ran
  · obtain ⟨e,_,ran⟩ := bound ran
    exact .inl ⟨e,(ok_inj ran).symm⟩
  rename_i ends
  have ends : last.val ≤ stop.val := by scalar_tac
  obtain ⟨front,steps⟩ := rows_end_ok (rows := rows) (stop := stop.val) (by omega) (by rw [cut.size]; omega) (by rw [cut.size]; omega) ends walked
  obtain ⟨long,s8,w8,v8⟩ := Straight.minusSize last first front
  obtain ⟨_,_,rest⟩ := bound ran
  clear ran; rename' rest => ran
  take ran as s8 w8
  obtain ⟨all,push,rest⟩ := bound ran
  rw [cut.steps] at steps
  have counted : (UScalar.cast .U32 count).val = count.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [val12]; exact count_lt)
  rw [counted] at steps
  suffices ∃ w, SystemLink.Traces.row m (file r) 2 fdes_at.val fres_at.val stop.val i.val = some w ∧ w.site = a.val ∧ w.count = count.val ∧
      w.first = first.val ∧ w.length = last.val-first.val by
    obtain ⟨w,reads,e1,e2,e3,e4⟩ := this
    exact .inr ⟨next,all,_,w,nv,(ok_inj rest).symm,pushed push,reads,e1,e2.trans counted.symm,e3,e4.trans v8.symm⟩
  have place : fdes_at.val+i.val*SystemLink.Traces.stride 2 = a.val := by rw [v2,v1]; rfl
  have a8 : num r (a.val+8) 4 = far.val := by rw [← v4,val8]
  have a12 : num r (a.val+12) 4 = count.val := by rw [← v6,val12]
  have a16 : Relr.Elf.bytes (file r) (a.val+16) = info.val := by rw [← v7,val16]
  unfold SystemLink.Traces.row
  rcases wide with ⟨e,w⟩ | ⟨e,w⟩ | ⟨e,w⟩ <;> rw [w] at steps <;>
    simp [place,read_num same,a8,a12,a16,← v5,e,steps]

theorem five : (5#usize : Std.Usize).val = 5 := rfl
theorem two : (2#usize : Std.Usize).val = 2 := rfl

/-- One round over the rows of a table of version 3. -/
theorem round3 {m : Machine} {r rows : Reader} (same : m.format.big = r.big_endian) (room : (file r).size+2^40 ≤ Std.Usize.max)
    {fdes_at fres_at stop start i n : Std.Usize} (cut : Cut rows r stop.val) (low : fres_at.val ≤ stop.val) (at_ : i.val < n.val)
    (fit : fdes_at.val+n.val*16 ≤ fres_at.val) {fdes : alloc.vec.Vec Fde} {c}
    (ran : table_loop0.body 16#usize r r.big_endian start fdes_at fres_at stop rows.bytes rows.big_endian ⟨i,n⟩ fdes = ok c) :
    (∃ e, c = .done (.Err e)) ∨ ∃ (next : Std.Usize) (all : alloc.vec.Vec Fde) (f : Fde) (w : SystemLink.Traces.Row), next.val = i.val+1 ∧ c = .cont (⟨next,n⟩,all) ∧
      all.val = fdes.val++[f] ∧ SystemLink.Traces.row m (file r) 3 fdes_at.val fres_at.val stop.val i.val = some w ∧ Fits 5 f w := by
  obtain ⟨next,nv,step⟩ := LoopRounds.number i n at_
  have inside := cut.inside
  have small : i.val*16+16 ≤ n.val*16 := by omega
  unfold table_loop0.body at ran
  replace ran := peel step ran
  obtain ⟨i1,s1,w1,v1⟩ := Straight.timesSize i 16#usize (by scalar_tac)
  rw [sixteen] at v1
  obtain ⟨a,s2,w2,v2⟩ := Straight.plusSize fdes_at i1 (by omega)
  obtain ⟨b,s3,w3,v3⟩ := Straight.plusSize a 16#usize (by rw [sixteen]; omega)
  take ran as s1 w1
  take ran as s2 w2
  take ran as s3 w3
  obtain ⟨o,_,rest⟩ := bound ran
  obtain ⟨o1,_,rest⟩ := bound rest
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨_,_,rest⟩
  · exact .inl no
  clear ran; rename' rest => ran
  dsimp only at ran
  rw [v3_index,ite_eq_left rfl] at ran
  obtain ⟨c12,s4,w4,v4⟩ := Straight.plusSize a 12#usize (by rw [twelve]; omega)
  rw [twelve] at v4
  take ran as s4 w4
  obtain ⟨o,got12,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨far,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨fit12,val12⟩ := u32_ok (r := r) (by omega) got12
  have far_lt := num_lt fit12
  obtain ⟨block,s5,w5,v5⟩ := Straight.plusSize fres_at far (by omega)
  take ran as s5 w5
  obtain ⟨o,got,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨_,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨front5,_⟩ := number_ok (r := rows) (by rw [five]; omega) got
  rw [five,cut.size] at front5
  obtain ⟨o,got0,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨count,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨_,val0⟩ := u16_ok (r := rows) (by omega) got0
  rw [cut.number (by omega)] at val0
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨c2,s6,w6,v6⟩ := Straight.plusSize block 2#usize (by rw [two]; omega)
  rw [two] at v6
  take ran as s6 w6
  obtain ⟨o,got2,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨info,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  obtain ⟨_,val2⟩ := u8_ok (r := rows) (by omega) got2
  rw [cut.byte (by omega)] at val2
  rw [v3_attr] at ran
  obtain ⟨first,s7,w7,v7⟩ := Straight.plusSize block 5#usize (by rw [five]; omega)
  rw [five] at v7
  take ran as s7 w7
  obtain ⟨o,sized,rest⟩ := bound ran
  clear ran; rename' rest => ran
  cases o with
  | none =>
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨e,_,ran⟩ := bound ran
    exact .inl ⟨e,(ok_inj ran).symm⟩
  | some width =>
  have wide := width_ok sized
  obtain ⟨o,walked,rest⟩ := bound ran
  clear ran; rename' rest => ran
  rcases asked ran fun _ => broken with no | ⟨last,is,rest⟩
  · exact .inl no
  subst is; clear ran; rename' rest => ran
  dsimp only at ran
  split at ran
  · obtain ⟨e,_,ran⟩ := bound ran
    exact .inl ⟨e,(ok_inj ran).symm⟩
  rename_i ends
  have ends : last.val ≤ stop.val := by scalar_tac
  obtain ⟨front,steps⟩ := rows_end_ok (rows := rows) (stop := stop.val) (by omega) (by rw [cut.size]; omega) (by rw [cut.size]; omega) ends walked
  obtain ⟨long,s8,w8,v8⟩ := Straight.minusSize last block (by omega)
  obtain ⟨_,_,rest⟩ := bound ran
  clear ran; rename' rest => ran
  take ran as s8 w8
  obtain ⟨all,push,rest⟩ := bound ran
  rw [cut.steps] at steps
  have counted : (core.convert.num.FromU32U16.from count).val = count.val := by simp
  rw [counted] at steps
  suffices ∃ w, SystemLink.Traces.row m (file r) 3 fdes_at.val fres_at.val stop.val i.val = some w ∧ w.site = a.val ∧ w.count = count.val ∧
      w.first = first.val ∧ w.length = last.val-first.val by
    obtain ⟨w,reads,e1,e2,e3,e4⟩ := this
    exact .inr ⟨next,all,_,w,nv,(ok_inj rest).symm,pushed push,reads,e1,e2.trans counted.symm,e3.trans v7,by rw [e4]; dsimp only; omega⟩
  have place : fdes_at.val+i.val*SystemLink.Traces.stride 3 = a.val := by rw [v2,v1]; rfl
  have a12 : num r (a.val+12) 4 = far.val := by rw [← v4,val12]
  have a2 : Relr.Elf.bytes (file r) (block.val+2) = info.val := by rw [← v6,val2]
  have within : first.val ≤ stop.val := by omega
  unfold SystemLink.Traces.row
  rcases wide with ⟨e,w⟩ | ⟨e,w⟩ | ⟨e,w⟩ <;> rw [w] at steps <;>
    simp [place,read_num same,a12,a2,← v5,← val0,← v7,within,guard,e,steps]

/-- Bytes of a row in the index, and in front of its steps. -/
def Shape (version : Nat) (stride : Std.Usize) (front : Nat) : Prop := version = 2 ∧ stride = 20#usize ∧ front = 0 ∨ version = 3 ∧ stride = 16#usize ∧ front = 5

/-- One round over the rows of either version. -/
theorem round_ok {m : Machine} {r rows : Reader} (same : m.format.big = r.big_endian) (room : (file r).size+2^40 ≤ Std.Usize.max)
    {version front : Nat} {stride : Std.Usize} (shape : Shape version stride front)
    {fdes_at fres_at stop start i n : Std.Usize} (cut : Cut rows r stop.val) (low : fres_at.val ≤ stop.val) (at_ : i.val < n.val)
    (fit : fdes_at.val+n.val*stride.val ≤ fres_at.val) {fdes : alloc.vec.Vec Fde} {c}
    (ran : table_loop0.body stride r r.big_endian start fdes_at fres_at stop rows.bytes rows.big_endian ⟨i,n⟩ fdes = ok c) :
    (∃ e, c = .done (.Err e)) ∨ ∃ (next : Std.Usize) (all : alloc.vec.Vec Fde) (f : Fde) (w : SystemLink.Traces.Row), next.val = i.val+1 ∧ c = .cont (⟨next,n⟩,all) ∧
      all.val = fdes.val++[f] ∧ SystemLink.Traces.row m (file r) version fdes_at.val fres_at.val stop.val i.val = some w ∧ Fits front f w := by
  rcases shape with ⟨e1,e2,e3⟩ | ⟨e1,e2,e3⟩ <;> subst e1 e2 e3
  · exact round2 same room cut low at_ fit ran
  · exact round3 same room cut low at_ fit ran

theorem second (b : Std.U8) : (b &&& 2#u8 != 0#u8) = (b.val/2%2 == 1) := by
  have all : ∀ x : BitVec 8, (x &&& 2#8 != 0#8) = (x.toNat/2%2 == 1) := by decide
  have one := all b.bv
  rw [show b.val = b.bv.toNat from rfl,← one]
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
  rfl

/-- What follows the last row. -/
theorem end_ok {r rows : Reader} (room : (file r).size+2^40 ≤ Std.Usize.max) {stride fdes_at fres_at stop start i n : Std.Usize}
    (at_ : ¬i.val < n.val) (near : start.val ≤ (file r).size) {fdes : alloc.vec.Vec Fde} {c}
    (ran : table_loop0.body stride r r.big_endian start fdes_at fres_at stop rows.bytes rows.big_endian ⟨i,n⟩ fdes = ok c) :
    (∃ e, c = .done (.Err e)) ∨ ∃ t : Table, c = .done (.Ok (t,stop)) ∧ t.fdes = fdes ∧
      t.abi.val.map (·.val) = [Relr.Elf.bytes (file r) (start.val+4),Relr.Elf.bytes (file r) (start.val+5),Relr.Elf.bytes (file r) (start.val+6)] ∧
      t.frame_pointer = (Relr.Elf.bytes (file r) (start.val+3)/2%2 == 1) := by
  unfold table_loop0.body at ran
  replace ran := peel (LoopRounds.noNumber i n at_) ran
  have six : (6#usize : Std.Usize).val = 6 := rfl
  have three : (3#usize : Std.Usize).val = 3 := rfl
  obtain ⟨c4,s4,w4,v4⟩ := Straight.plusSize start 4#usize (by rw [four]; omega)
  obtain ⟨c5,s5,w5,v5⟩ := Straight.plusSize start 5#usize (by rw [five]; omega)
  obtain ⟨c6,s6,w6,v6⟩ := Straight.plusSize start 6#usize (by rw [six]; omega)
  obtain ⟨c3,s3,w3,v3⟩ := Straight.plusSize start 3#usize (by rw [three]; omega)
  rw [four] at v4; rw [five] at v5; rw [six] at v6; rw [three] at v3
  take ran as s4 w4
  obtain ⟨o,got4,rest⟩ := bound ran
  rcases asked rest fun _ => broken with no | ⟨b4,is,ran⟩
  · exact .inl no
  subst is
  take ran as s5 w5
  obtain ⟨o,got5,rest⟩ := bound ran
  rcases asked rest fun _ => broken with no | ⟨b5,is,ran⟩
  · exact .inl no
  subst is
  take ran as s6 w6
  obtain ⟨o,got6,rest⟩ := bound ran
  rcases asked rest fun _ => broken with no | ⟨b6,is,ran⟩
  · exact .inl no
  subst is
  take ran as s3 w3
  obtain ⟨o,got3,rest⟩ := bound ran
  rcases asked rest fun _ => broken with no | ⟨b3,is,ran⟩
  · exact .inl no
  subst is
  replace ran := peel (m := lift _) rfl ran
  obtain ⟨_,e4⟩ := u8_ok (r := r) (by omega) got4
  obtain ⟨_,e5⟩ := u8_ok (r := r) (by omega) got5
  obtain ⟨_,e6⟩ := u8_ok (r := r) (by omega) got6
  obtain ⟨_,e3⟩ := u8_ok (r := r) (by omega) got3
  refine .inr ⟨_,(ok_inj ran).symm,rfl,by simp [Array.make,← v4,← v5,← v6,e4,e5,e6],?_⟩
  rw [← v3,← e3]
  have flag : F_FRAME_POINTER = 2#u8 := by unfold F_FRAME_POINTER; rfl
  dsimp only
  rw [flag,second]

/-- The rows of a table from one on. -/
theorem loop_ok {m : Machine} {r rows : Reader} (same : m.format.big = r.big_endian) (room : (file r).size+2^40 ≤ Std.Usize.max)
    {version front : Nat} {stride : Std.Usize} (shape : Shape version stride front)
    {fdes_at fres_at stop start n : Std.Usize} (cut : Cut rows r stop.val) (low : fres_at.val ≤ stop.val) (near : start.val ≤ (file r).size)
    (fit : fdes_at.val+n.val*stride.val ≤ fres_at.val) {t : Table} {e : Std.Usize} :
    ∀ (k : Nat) (i : Std.Usize) (fdes : alloc.vec.Vec Fde), n.val = i.val+k →
      loop (fun (x : core.ops.range.Range Std.Usize × alloc.vec.Vec Fde) =>
        table_loop0.body stride r r.big_endian start fdes_at fres_at stop rows.bytes rows.big_endian x.1 x.2) (⟨i,n⟩,fdes) = ok (.Ok (t,e)) →
      e = stop ∧ t.abi.val.map (·.val) = [Relr.Elf.bytes (file r) (start.val+4),Relr.Elf.bytes (file r) (start.val+5),Relr.Elf.bytes (file r) (start.val+6)] ∧
      t.frame_pointer = (Relr.Elf.bytes (file r) (start.val+3)/2%2 == 1) ∧
      ∃ (fs : List Fde) (ws : List SystemLink.Traces.Row), t.fdes.val = fdes.val++fs ∧ List.Forall₂ (Fits front) fs ws ∧
        (List.range' i.val k).mapM (SystemLink.Traces.row m (file r) version fdes_at.val fres_at.val stop.val) = some ws := by
  intro k
  induction k with
  | zero =>
    intro i fdes count ran
    rcases round ran with body | ⟨⟨it,all⟩,body,rest⟩ <;> rcases end_ok room (by omega) near body with ⟨_,no⟩ | ⟨u,is,f,a,p⟩
    · cases no
    · cases is
      exact ⟨rfl,a,p,[],[],by simp [f],.nil,rfl⟩
    · cases no
    · cases is
  | succ k ih =>
    intro i fdes count ran
    rcases round ran with body | ⟨⟨it,all⟩,body,rest⟩ <;>
      rcases round_ok same room shape cut low (by omega) fit body with ⟨_,no⟩ | ⟨next,all',f,w,nv,is,more,reads,fits⟩
    · cases no
    · cases is
    · cases no
    · cases is
      obtain ⟨a1,a2,a3,fs,ws,b1,b2,b3⟩ := ih next all (by omega) rest
      refine ⟨a1,a2,a3,f::fs,w::ws,by rw [b1,more]; simp,.cons fits b2,?_⟩
      rw [List.range'_succ,List.mapM_cons,reads,← nv,b3]; rfl

theorem loops : @table_loop1 = @table_loop0 := rfl

theorem fourth (b : Std.U8) (h : ¬(b &&& 4#u8) = 0#u8) : b.val/4%2 = 1 := by
  have all : ∀ x : BitVec 8, x &&& 4#8 = 0#8 ∨ x.toNat/4%2 = 1 := by decide
  rcases all b.bv with zero | one
  · exact absurd ((UScalar.eq_equiv_bv_eq _ _).mpr zero) h
  · exact one

/-- The rows of a table follow each other between its header and its end. -/
structure Spots (p : Nat) (w : SystemLink.Traces.Table) : Prop where
  low : ∀ r ∈ w.rows, p+28 ≤ r.site
  high : ∀ r ∈ w.rows, r.site < w.stop
  order : w.rows.Pairwise (·.site < ·.site)
  long : p+28 ≤ w.stop

theorem row_site {m : Machine} {b : ByteArray} {version index steps stop i : Nat} {w : SystemLink.Traces.Row}
    (reads : SystemLink.Traces.row m b version index steps stop i = some w) : w.site = index+i*SystemLink.Traces.stride version := by
  have last : ∀ {α : Type} {o : Option α} {f : α → SystemLink.Traces.Row}, (o >>= fun x => some (f x)) = some w → ∃ x, w = f x := by
    intro α o f h
    obtain ⟨x,_,is⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨x,(Option.some.inj is).symm⟩
  unfold SystemLink.Traces.row at reads
  dsimp only at reads
  split at reads
  · obtain ⟨_,_,reads⟩ := Option.bind_eq_some_iff.mp reads
    obtain ⟨_,_,reads⟩ := Option.bind_eq_some_iff.mp reads
    split at reads <;> obtain ⟨_,_,reads⟩ := Option.bind_eq_some_iff.mp reads <;> obtain ⟨_,is⟩ := last reads <;> rw [is]
  · obtain ⟨_,_,reads⟩ := Option.bind_eq_some_iff.mp reads
    split at reads <;> obtain ⟨_,_,reads⟩ := Option.bind_eq_some_iff.mp reads <;> obtain ⟨_,is⟩ := last reads <;> rw [is]

theorem rows_sites {m : Machine} {b : ByteArray} {version index steps stop : Nat} : ∀ (n a : Nat) (ws : List SystemLink.Traces.Row),
    (List.range' a n).mapM (SystemLink.Traces.row m b version index steps stop) = some ws →
    ws.map (·.site) = (List.range' a n).map fun i => index+i*SystemLink.Traces.stride version := by
  intro n
  induction n with
  | zero => intro a ws reads; cases reads; rfl
  | succ n ih =>
    intro a ws reads
    rw [List.range'_succ,List.mapM_cons] at reads
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reads
    obtain ⟨w,one,rest,more,is⟩ := reads
    rw [← is,List.map_cons,ih _ _ more,row_site one,List.range'_succ,List.map_cons]

theorem spots_ok {m : Machine} {b : ByteArray} {version index steps stop p n : Nat} {w : SystemLink.Traces.Table} (at_ : p+28 ≤ index)
    (to_ : steps ≤ stop) (is : w.stop = stop) (apart : index+n*SystemLink.Traces.stride version ≤ steps)
    (reads : (List.range' 0 n).mapM (SystemLink.Traces.row m b version index steps stop) = some w.rows) : Spots p w := by
  have sites := rows_sites n 0 w.rows reads
  have pos : 0 < SystemLink.Traces.stride version := by unfold SystemLink.Traces.stride; split <;> decide
  have each : ∀ r ∈ w.rows, ∃ i < n, r.site = index+i*SystemLink.Traces.stride version := by
    intro r mem
    have : r.site ∈ w.rows.map (·.site) := List.mem_map_of_mem mem
    rw [sites] at this
    obtain ⟨i,own,is⟩ := List.mem_map.mp this
    exact ⟨i,by simpa using own,is.symm⟩
  refine ⟨fun r mem => ?_,fun r mem => ?_,?_,by omega⟩
  · obtain ⟨i,_,is⟩ := each r mem; omega
  · obtain ⟨i,lt,is⟩ := each r mem
    have := Nat.mul_le_mul_right (SystemLink.Traces.stride version) (show i+1 ≤ n from lt)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  · have : (w.rows.map (·.site)).Pairwise (· < ·) := by
      rw [sites,List.pairwise_map]
      refine (List.pairwise_lt_range' (s := 0) (n := n)).imp fun {a b} lt => ?_
      have := Nat.mul_lt_mul_of_pos_right lt pos
      omega
    exact List.pairwise_map.mp this

/-- What the claim's reader finds in a table with these numbers. -/
theorem claimed {m : Machine} {b : ByteArray} {p version count index steps stop top : Nat} {rows : List SystemLink.Traces.Row}
    (whole : p+28 ≤ top) (within : top ≤ b.size) (magic : m.read b p 2 = 0xdee2) (kind : Relr.Elf.bytes b (p+2) = version) (mix : version = 2 ∨ version = 3)
    (fields : version = 3 → Relr.Elf.bytes b (p+3)/4%2 = 1)
    (at_ : index = p+28+Relr.Elf.bytes b (p+7)+m.read b (p+20) 4) (from_ : steps = p+28+Relr.Elf.bytes b (p+7)+m.read b (p+24) 4)
    (to_ : stop = steps+m.read b (p+16) 4) (counted : m.read b (p+8) 4 = count)
    (inside : stop ≤ top) (apart : index+count*SystemLink.Traces.stride version ≤ steps)
    (read : (List.range' 0 count).mapM (SystemLink.Traces.row m b version index steps stop) = some rows) :
    SystemLink.Traces.table m b p top = some ⟨version,[Relr.Elf.bytes b (p+4),Relr.Elf.bytes b (p+5),Relr.Elf.bytes b (p+6)],
      Relr.Elf.bytes b (p+3)/2%2 == 1,Relr.Elf.bytes b (p+3)%2 == 1,Relr.Elf.bytes b (p+3)/4%2 == 1,rows,stop⟩ := by
  unfold SystemLink.Traces.table
  have known : (version == 2 || version == 3 && Relr.Elf.bytes b (p+3)/4%2 == 1) = true := by
    rcases mix with e | e
    · simp [e]
    · simp [e,fields e]
  rw [← List.range_eq_range'] at read
  simp only [SystemLink.Traces.header,kind,magic,counted,← at_,← from_,← to_,known,read]
  simp [guard,whole,within,inside,apart]

/-- The end of the index, unless it's too far for an address. -/
theorem index_end {c w f last : Std.Usize} {o1 o2 : Option Std.Usize} {α : Type} {a : α} (product : lift (Usize.checked_mul c w) = ok o1)
    (sum_ : core.option.Option.and_then (table.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize w) o1 f = ok o2)
    (is : core.option.Option.ok_or o2 a = ok (.Ok last)) : last.val = f.val+c.val*w.val := by
  cases ok_inj product
  have times := Usize.checked_mul_bv_spec c w
  cases h : Usize.checked_mul c w with
  | none => rw [h] at sum_; simp [core.option.Option.and_then] at sum_; subst sum_; simp [core.option.Option.ok_or] at is
  | some z =>
    rw [h] at sum_ times
    have plus := Usize.checked_add_bv_spec f z
    simp [core.option.Option.and_then,table.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once] at sum_
    subst sum_
    cases g : Usize.checked_add f z with
    | none => rw [g] at is; simp [core.option.Option.ok_or] at is
    | some y => rw [g] at is plus; simp [core.option.Option.ok_or] at is; subst is; rw [plus.2.1,times.2.1]

theorem cut_ok {r : Reader} {stop : Std.Usize} {part : Slice Std.U8} (inside : stop.val ≤ (file r).size)
    (cutting : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) r.bytes ⟨stop⟩ = ok part) :
    Cut ⟨part,r.big_endian⟩ r stop.val := by
  refine ⟨?_,rfl,inside⟩
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cutting
  split at cutting
  · cases ok_inj cutting; simp [List.slice]
  · simp at cutting

set_option maxHeartbeats 1600000 in
/-- Bald and the claim's reader find the same table at a place of a section. -/
theorem table_ok {m : Machine} {r : Reader} (same : m.format.big = r.big_endian) (room : (file r).size+2^40 ≤ Std.Usize.max)
    {version front : Nat} {stride start e : Std.Usize} {t : Table} (shape : Shape version stride front) (near : start.val ≤ (file r).size)
    (ran : table stride r start = ok (.Ok (t,e))) :
    ∃ w, SystemLink.Traces.table m (file r) start.val (file r).size = some w ∧ w.version = version ∧ w.stop = e.val ∧ w.abi = t.abi.val.map (·.val) ∧
      w.pointers = t.frame_pointer ∧ List.Forall₂ (Fits front) t.fdes.val w.rows ∧ Spots start.val w := by
  unfold table at ran
  rw [loops] at ran
  obtain ⟨o,got0,rest⟩ := bound ran
  obtain ⟨magic,is,ran⟩ := tried rest fun _ => residual_err
  subst is
  obtain ⟨fit0,val0⟩ := u16_ok (r := r) (by omega) got0
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,ran⟩ := bound ran
    cases ok_inj ran
  rename_i known
  have known : magic.val = 0xdee2 := by
    have : magic = MAGIC := UScalar.eq_of_val_eq (by simpa using known)
    rw [this]; unfold MAGIC; rfl
  obtain ⟨c2,s1,w1,v1⟩ := Straight.plusSize start 2#usize (by rw [two]; omega)
  rw [two] at v1
  take ran as s1 w1
  obtain ⟨o,got2,rest⟩ := bound ran
  obtain ⟨number,is,ran⟩ := tried rest fun _ => residual_err
  subst is
  obtain ⟨fit2,val2⟩ := u8_ok (r := r) (by omega) got2
  obtain ⟨expected,wants,rest⟩ := bound ran
  clear ran; rename' rest => ran
  have twentyeight : HEADER.val = 28 := by unfold HEADER; rfl
  have seven : (7#usize : Std.Usize).val = 7 := rfl
  have three : (3#usize : Std.Usize).val = 3 := rfl
  have twentyfour : (24#usize : Std.Usize).val = 24 := rfl
  split at ran
  · exfalso
    split at ran
    · obtain ⟨b,_,ran⟩ := bound ran
      split at ran
      · obtain ⟨_,_,ran⟩ := bound ran
        cases ok_inj ran
      · obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        obtain ⟨_,_,ran⟩ := bound ran
        cases ok_inj ran
    · obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      cases ok_inj ran
  rename_i fits
  have fits : number = expected := UScalar.eq_of_val_eq (by simpa using fits)
  have right : number.val = version := by
    rw [fits]
    rcases shape with ⟨e1,e2,_⟩ | ⟨e1,e2,_⟩ <;> subst e1 e2 <;> rw [v3_index] at wants
    · rw [ite_eq_right (by decide)] at wants; rw [← ok_inj wants]; unfold VERSION_2; rfl
    · rw [ite_eq_left rfl] at wants; rw [← ok_inj wants]; unfold VERSION_3; rfl
  have flagged : version = 3 → Relr.Elf.bytes (file r) (start.val+3)/4%2 = 1 := by
    intro three_
    rcases shape with ⟨e1,_⟩ | ⟨_,e2,_⟩
    · omega
    subst e2
    rw [v3_index,ite_eq_left rfl] at ran
    obtain ⟨c3,s3,w3,v3⟩ := Straight.plusSize start 3#usize (by rw [three]; omega)
    rw [three] at v3
    take ran as s3 w3
    obtain ⟨o,got3,rest⟩ := bound ran
    obtain ⟨flags,is,ran⟩ := tried rest fun _ => residual_err
    subst is
    obtain ⟨_,val3⟩ := u8_ok (r := r) (by omega) got3
    replace ran := peel (m := lift _) rfl ran
    split at ran
    · obtain ⟨_,_,ran⟩ := bound ran
      cases ok_inj ran
    rename_i set_
    rw [← v3,← val3]
    exact fourth flags (by rwa [show F_FUNC_START_PCREL = 4#u8 by unfold F_FUNC_START_PCREL; rfl] at set_)
  obtain ⟨c28,s4,w4,v4⟩ := Straight.plusSize start HEADER (by rw [twentyeight]; omega)
  obtain ⟨c7,s5,w5,v5⟩ := Straight.plusSize start 7#usize (by rw [seven]; omega)
  obtain ⟨c20,s6,w6,v6⟩ := Straight.plusSize start 20#usize (by rw [twenty]; omega)
  obtain ⟨c24,s7,w7,v7⟩ := Straight.plusSize start 24#usize (by rw [twentyfour]; omega)
  obtain ⟨c16,s8,w8,v8⟩ := Straight.plusSize start 16#usize (by rw [sixteen]; omega)
  obtain ⟨c8,s9,w9,v9⟩ := Straight.plusSize start 8#usize (by rw [eight]; omega)
  rw [twentyeight] at v4; rw [seven] at v5; rw [twenty] at v6; rw [twentyfour] at v7; rw [sixteen] at v8; rw [eight] at v9
  rcases shape with ⟨e1,e2,e3⟩ | ⟨e1,e2,e3⟩
  case' inr =>
    have shape : Shape version stride front := .inr ⟨e1,e2,e3⟩
    rw [v3_index,ite_eq_left e2] at ran
    obtain ⟨c3,s3,w3,v3⟩ := Straight.plusSize start 3#usize (by rw [three]; omega)
    take ran as s3 w3
    obtain ⟨o,_,rest⟩ := bound ran
    clear ran
    obtain ⟨flags,is,ran⟩ := tried rest fun _ => residual_err
    clear rest
    replace ran := peel (m := lift _) rfl ran
    rw [ite_eq_right (by intro no; rw [ite_eq_left no] at ran; obtain ⟨_,_,ran⟩ := bound ran; cases ok_inj ran)] at ran
  case' inl =>
    have shape : Shape version stride front := .inl ⟨e1,e2,e3⟩
    rw [v3_index,ite_eq_right (by rw [e2]; decide)] at ran
  all_goals
    take ran as s4 w4
    take ran as s5 w5
    obtain ⟨o,got7,rest⟩ := bound ran
    clear ran
    obtain ⟨extra,is,ran⟩ := tried rest fun _ => residual_err
    subst is; clear rest
    obtain ⟨_,val7⟩ := u8_ok (r := r) (by omega) got7
    replace ran := peel (m := lift _) rfl ran
    have extra_lt : extra.val < 256 := by scalar_tac
    have cast : (core.convert.num.FromUsizeU8.from extra).val = extra.val := by simp
    obtain ⟨body,s10,w10,v10⟩ := Straight.plusSize c28 (core.convert.num.FromUsizeU8.from extra) (by rw [cast]; omega)
    rw [cast] at v10
    take ran as s10 w10
    take ran as s6 w6
    obtain ⟨o,got,rest⟩ := bound ran
    clear ran
    obtain ⟨near_,is,ran⟩ := tried rest fun _ => residual_err
    subst is; clear rest
    obtain ⟨fit20,val20⟩ := u32_ok (r := r) (by omega) got
    have lt20 := num_lt fit20
    obtain ⟨fdes_at,s11,w11,v11⟩ := Straight.plusSize body near_ (by omega)
    take ran as s11 w11
    take ran as s7 w7
    obtain ⟨o,got,rest⟩ := bound ran
    clear ran
    obtain ⟨far,is,ran⟩ := tried rest fun _ => residual_err
    subst is; clear rest
    obtain ⟨fit24,val24⟩ := u32_ok (r := r) (by omega) got
    have lt24 := num_lt fit24
    obtain ⟨fres_at,s12,w12,v12⟩ := Straight.plusSize body far (by omega)
    take ran as s12 w12
    take ran as s8 w8
    obtain ⟨o,got,rest⟩ := bound ran
    clear ran
    obtain ⟨long,is,ran⟩ := tried rest fun _ => residual_err
    subst is; clear rest
    obtain ⟨fit16,val16⟩ := u32_ok (r := r) (by omega) got
    have lt16 := num_lt fit16
    obtain ⟨stop,s13,w13,v13⟩ := Straight.plusSize fres_at long (by omega)
    take ran as s13 w13
    split at ran
    · obtain ⟨_,_,ran⟩ := bound ran
      cases ok_inj ran
    rename_i inside
    have inside : stop.val ≤ (file r).size := by
      rw [file_size]
      have : (Slice.len r.bytes).val = r.bytes.val.length := by simp
      scalar_tac
    take ran as s9 w9
    obtain ⟨o,got,rest⟩ := bound ran
    clear ran
    obtain ⟨count,is,ran⟩ := tried rest fun _ => residual_err
    subst is; clear rest
    obtain ⟨fit8,val8⟩ := u32_ok (r := r) (by omega) got
    have lt8 := num_lt fit8
    obtain ⟨o1,sum_,rest⟩ := bound ran
    clear ran
    obtain ⟨o2,plus_,rest'⟩ := bound rest
    clear rest
    obtain ⟨o3,given,rest⟩ := bound rest'
    clear rest'
    obtain ⟨last,is,ran⟩ := tried rest fun _ => residual_err
    subst is; clear rest
    have ends : last.val = fdes_at.val+count.val*stride.val := index_end sum_ plus_ given
    dsimp only at ran
    split at ran
    · obtain ⟨_,_,ran⟩ := bound ran
      cases ok_inj ran
    rename_i apart
    have apart : fdes_at.val+count.val*stride.val ≤ fres_at.val := by rw [← ends]; scalar_tac
    obtain ⟨part,cutting,rest⟩ := bound ran
    clear ran
    have cut : Cut ⟨part,r.big_endian⟩ r stop.val := cut_ok inside cutting
    unfold table_loop0 at rest
    obtain ⟨a1,a2,a3,fs,ws,b1,b2,b3⟩ := loop_ok (rows := ⟨part,r.big_endian⟩) same room shape cut (by omega) near apart count.val 0#usize _ (by simp) rest
    have mix : version = 2 ∨ version = 3 := by rcases shape with h | h <;> simp [h.1]
    have strides : stride.val = SystemLink.Traces.stride version := by rcases shape with h | h <;> rw [h.1,h.2.1] <;> rfl
    refine ⟨_,claimed (m := m) (count := count.val) (rows := ws) (by omega) (Nat.le_refl _) (by rw [read_num same,← val0,known]) (by rw [← v1,← val2,right]) mix flagged
      (index := fdes_at.val) (steps := fres_at.val) (stop := stop.val) ?_ ?_ ?_ ?_ inside (by rw [← strides]; exact apart) b3,rfl,?_,a2.symm,a3.symm,by rw [b1]; exact b2,
        spots_ok (index := fdes_at.val) (steps := fres_at.val) (stop := stop.val) (by omega) (by omega) rfl (by rw [← strides]; exact apart) b3⟩
    · rw [read_num same,← v6,← val20,← v5,← val7]; omega
    · rw [read_num same,← v7,← val24,← v5,← val7]; omega
    · rw [read_num same,← v8,← val16]; omega
    · rw [read_num same,← v9,← val8]
    · rw [a1]

#print axioms table_ok
end TraceTable
