import CfiLeb

/-! Where a CFI program sets the location to an address, for any program. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_rewrite CfiLeb
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace CfiWalk

/-- An operand of a call frame instruction: so many bytes, an address, a LEB128 number, or a block after its size. -/
inductive Operand where
  | fixed (n : Nat)
  | address
  | leb
  | block

/-- The operands of each instruction (DWARF 5, table 7.29, and the GNU ones). The three with high bits set hold their first operand. -/
def operands : Nat → Option (List Operand)
  | 0x40 | 0xc0 => some []
  | 0x80 => some [.leb]
  | 0x00 | 0x0a | 0x0b | 0x2c | 0x2d => some []
  | 0x01 => some [.address]
  | 0x02 => some [.fixed 1]
  | 0x03 => some [.fixed 2]
  | 0x04 => some [.fixed 4]
  | 0x1d => some [.fixed 8]
  | 0x06 | 0x07 | 0x08 | 0x0d | 0x0e | 0x13 | 0x2e => some [.leb]
  | 0x05 | 0x09 | 0x0c | 0x11 | 0x12 | 0x14 | 0x15 | 0x2f => some [.leb,.leb]
  | 0x17 | 0x18 => some [.leb,.leb,.leb]
  | 0x0f => some [.block]
  | 0x10 | 0x16 => some [.leb,.block]
  | _ => none

def primary (op : Nat) : Nat := if op / 64 = 0 then op else op / 64 * 64

/-- The addresses among the operands from `at_`, and the end of the operands. -/
def pass (l : List Std.U8) (width : Nat) : List Operand → Nat → List Nat × Except Kind Nat
  | [],at_ => ([],.ok at_)
  | .fixed n :: r,at_ => pass l width r (at_ + n)
  | .address :: r,at_ => (at_ :: (pass l width r (at_ + width)).1,(pass l width r (at_ + width)).2)
  | .leb :: r,at_ =>
    match uleb l at_ with
    | .error k => ([],.error k)
    | .ok (_,e) => pass l width r e
  | .block :: r,at_ =>
    match uleb l at_ with
    | .error k => ([],.error k)
    | .ok (n,e) => if e + n < 2 ^ bits then pass l width r (e + n) else ([],.error .missing)

/-- The addresses in the program from `at_`, and what is wrong with it. An operand can start with an address that the program cuts short. -/
def program (l : List Std.U8) (width : Nat) : Nat → Nat → List Nat × Option Kind
  | 0,_ => ([],none)
  | fuel + 1,at_ =>
    match l[at_]? with
    | none => ([],none)
    | some op =>
      match operands (primary op.val) with
      | none => ([],some (.opcode op))
      | some r =>
        match pass l width r (at_ + 1) with
        | (fs,.error k) => (fs,some k)
        | (fs,.ok e) => if l.length < e then (fs,some .invalid) else (fs ++ (program l width fuel e).1,(program l width fuel e).2)

private theorem max : 2 ^ bits = Std.Usize.max + 1 := by
  unfold bits
  rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h]

private theorem block_exact (bytes : Slice Std.U8) (at_ : Std.Usize) (width : Nat) : ∃ r, cfi.block bytes at_ = ok r ∧
    Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width [.block] at_.val).2 r := by
  obtain ⟨r,q,run,is⟩ := leb_exact bytes at_
  unfold cfi.block pass
  simp only [run,bind_ok,uncurry]
  cases u : uleb bytes.val at_.val with
  | error k =>
    rw [u] at is
    cases r with
    | Ok _ => exact is.elim
    | Err f => exact ⟨.Err f,by simp only [stops,raises,bind_ok],is⟩
  | ok p =>
    obtain ⟨n,e⟩ := p
    rw [u] at is
    cases r with
    | Err _ => exact is.elim
    | Ok x =>
      obtain ⟨isx,isq⟩ : x.val = n ∧ q.val = e := is
      have add := Std.Usize.checked_add_bv_spec q x
      have m := max
      simp only [goes,bind_ok,lift]
      cases h : Std.Usize.checked_add q x with
      | none =>
        rw [h] at add
        simp only at add
        refine ⟨_,rfl,?_⟩
        rw [ite_eq_right (by omega)]
        rfl
      | some z =>
        rw [h] at add
        simp only at add
        refine ⟨.Ok z,rfl,?_⟩
        rw [ite_eq_left (by have : z.val ≤ Std.Usize.max := by scalar_tac
                            omega)]
        change z.val = e + n
        omega

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem lebs_exact (bytes : Slice Std.U8) (at_ count : Std.Usize) (width : Nat) : ∃ r, cfi.lebs bytes at_ count = ok r ∧
    Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width (List.replicate count.val .leb) at_.val).2 r := by
  unfold cfi.lebs
  suffices go : ∀ (n : Nat) (i a : Std.Usize), i.val + n = count.val → ∃ r, cfi.lebs_loop ⟨i,count⟩ bytes a = ok r ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width (List.replicate n .leb) a.val).2 r from go count.val 0#usize at_ (by simp)
  intro n
  induction n with
  | zero =>
    intro i a at_end
    refine ⟨.Ok a,?_,rfl⟩
    rw [cfi.lebs_loop,loop.eq_def]
    simp only [cfi.lebs_loop.body,stop i count (by omega),bind_ok,uncurry]
  | succ n ih =>
    intro i a left
    obtain ⟨j,isj,next⟩ := advance i count (by omega)
    obtain ⟨r,q,run,is⟩ := leb_exact bytes a
    rw [List.replicate_succ,pass]
    cases u : uleb bytes.val a.val with
    | error k =>
      rw [u] at is
      cases r with
      | Ok _ => exact is.elim
      | Err f =>
        refine ⟨.Err f,?_,is⟩
        rw [cfi.lebs_loop,loop.eq_def]
        simp only [cfi.lebs_loop.body,next,run,stops,raises,bind_ok,uncurry]
    | ok p =>
      obtain ⟨m,e⟩ := p
      rw [u] at is
      cases r with
      | Err _ => exact is.elim
      | Ok x =>
        obtain ⟨-,isq⟩ : x.val = m ∧ q.val = e := is
        obtain ⟨r,rest,is⟩ := ih j q (by omega)
        refine ⟨r,?_,by rw [← isq]; exact is⟩
        rw [cfi.lebs_loop,again (y := (⟨j,count⟩,q)) (by simp only [cfi.lebs_loop.body,next,run,goes,bind_ok,uncurry])]
        exact rest

private theorem no_address (l : List Std.U8) (width : Nat) (n at_ : Nat) (r : List Operand) (h : ∀ b, (pass l width r b).1 = []) :
    (pass l width (List.replicate n .leb ++ r) at_).1 = [] := by
  induction n generalizing at_ with
  | zero => exact h at_
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,pass]
    cases uleb l at_ with
    | error k => rfl
    | ok p => exact ih p.2

private theorem high (op : Std.U8) : (op &&& 192#u8).val = op.val / 64 * 64 := by
  have all : ∀ b : BitVec 8, (b &&& 192#8).toNat = b.toNat / 64 * 64 := by decide +kernel
  exact all op.bv

private theorem unknown (op : Std.U8) : operands op.val = none ∨ op ∈ [0#u8,64#u8,192#u8,10#u8,11#u8,44#u8,45#u8,1#u8,2#u8,3#u8,4#u8,29#u8,128#u8,6#u8,7#u8,8#u8,13#u8,14#u8,19#u8,46#u8,5#u8,9#u8,12#u8,17#u8,18#u8,20#u8,21#u8,47#u8,23#u8,24#u8,15#u8,16#u8,22#u8] := by
  have all : ∀ b : BitVec 8, (operands b.toNat).isNone = true ∨ b ∈ [0#8,64#8,192#8,10#8,11#8,44#8,45#8,1#8,2#8,3#8,4#8,29#8,128#8,6#8,7#8,8#8,13#8,14#8,19#8,46#8,5#8,9#8,12#8,17#8,18#8,20#8,21#8,47#8,23#8,24#8,15#8,16#8,22#8] := by decide +kernel
  rcases all op.bv with h | h
  · exact .inl (Option.isNone_iff_eq_none.mp h)
  · right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    simp only [UScalar.eq_equiv_bv_eq]
    exact h

/-- One instruction is passed as its operands say, and its address is noted even if the program ends inside it. -/
theorem instruction_exact (bytes : Slice Std.U8) (at_ width : Std.Usize) (fields : alloc.vec.Vec Std.Usize) (op : Std.U8) (here : bytes.val[at_.val]? = some op)
    (small : width.val ≤ 8) (room : bytes.val.length + 8 ≤ Std.Usize.max) (few : fields.val.length < Std.Usize.max) :
    ∃ r v, cfi.instruction bytes at_ width fields = ok (r,v) ∧
      match operands (primary op.val) with
      | none => v = fields ∧ ∃ f, r = .Err f ∧ kind f = .opcode op
      | some ops => v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val ops (at_.val + 1)).1 ∧
          Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val ops (at_.val + 1)).2 r := by
  have lt : at_.val < bytes.val.length := (List.getElem?_eq_some_iff.mp here).1
  have get : Slice.index_usize bytes at_ = ok op := by
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq,here]
  unfold cfi.instruction
  simp only [get,bind_ok]
  obtain ⟨a,add,wadd,isa⟩ := Straight.plusSize at_ 1#usize (by change at_.val + 1 ≤ _; omega)
  have isa : a.val = at_.val + 1 := isa
  rw [← isa]
  obtain ⟨op1,pick,is1⟩ : ∃ op1 : Std.U8, (if (op &&& 192#u8) != 0#u8 then ok (op &&& 192#u8) else ok op : Result Std.U8) = ok op1 ∧
      op1.val = primary op.val := by
    have h := high op
    by_cases z : (op &&& 192#u8) = 0#u8
    · refine ⟨op,by simp [z],?_⟩
      have : (op &&& 192#u8).val = 0 := by rw [z]; rfl
      rw [primary,ite_eq_left (by omega)]
    · refine ⟨op &&& 192#u8,by simp [z],?_⟩
      have : (op &&& 192#u8).val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      rw [primary,ite_eq_right (by omega),h]
  rw [← is1]
  simp only [add,wadd,lift,pick,bind_ok]
  have done_ (r : core.result.Result Std.Usize Failure) (ops : List Operand) (none_ : (pass bytes.val width.val ops a.val).1 = [])
      (is : Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val ops a.val).2 r) :
      ∃ r' v, (ok (r,fields) : Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r',v) ∧
        v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val ops a.val).1 ∧
        Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val ops a.val).2 r' := ⟨r,fields,rfl,by rw [none_,List.append_nil],is⟩
  have move (n : Std.Usize) (le : n.val ≤ 8) : ∃ z : Std.Usize, a + n = ok z ∧ Std.Usize.wrapping_add a n = z ∧ z.val = a.val + n.val :=
    Straight.plusSize a n (by omega)
  have empty_ : pass bytes.val width.val [] a.val = ([],.ok a.val) := rfl
  have fixed (n : Std.Usize) (le : n.val ≤ 8) : ∃ r v, (do let z ← a + n; ok (core.result.Result.Ok z,fields) :
        Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val [.fixed n.val] a.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val [.fixed n.val] a.val).2 r := by
    obtain ⟨z,run,_,isz⟩ := move n le
    exact ⟨.Ok z,fields,by simp only [run,bind_ok],by simp [pass],isz⟩
  have fixed_ (n : Std.Usize) (le : n.val ≤ 8) : ∃ r v, (ok (core.result.Result.Ok (Std.Usize.wrapping_add a n),fields) :
        Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val [.fixed n.val] a.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val [.fixed n.val] a.val).2 r := by
    obtain ⟨z,_,run,isz⟩ := move n le
    exact ⟨.Ok z,fields,by rw [run],by simp [pass],isz⟩
  have lebs (n : Std.Usize) : ∃ r v, (do let r ← cfi.lebs bytes a n; ok (r,fields) :
        Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val (List.replicate n.val .leb) a.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val (List.replicate n.val .leb) a.val).2 r := by
    obtain ⟨r,run,is⟩ := lebs_exact bytes a n width.val
    have none_ := no_address bytes.val width.val n.val a.val [] (fun _ => rfl)
    rw [List.append_nil] at none_
    exact ⟨r,fields,by simp only [run,bind_ok],by rw [none_,List.append_nil],is⟩
  have no_block (b : Nat) : (pass bytes.val width.val [.block] b).1 = [] := by
    rw [pass]
    cases uleb bytes.val b with
    | error k => rfl
    | ok p => simp only; split <;> rfl
  have block (b : Std.Usize) : ∃ r v, (do let r ← cfi.block bytes b; ok (r,fields) :
        Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val [.block] b.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val [.block] b.val).2 r := by
    obtain ⟨r,run,is⟩ := block_exact bytes b width.val
    exact ⟨r,fields,by simp only [run,bind_ok],by rw [no_block,List.append_nil],is⟩
  have pair : ∃ r v, (do
        let r ← cfi.lebs bytes a 1#usize
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r1 ← cfi.block bytes val
          ok (r1, fields)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize (core.convert.FromSame Failure) residual
          ok (r1, fields) : Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val [.leb,.block] a.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val [.leb,.block] a.val).2 r := by
    obtain ⟨r,run,is⟩ := lebs_exact bytes a 1#usize width.val
    have one : List.replicate (1#usize : Std.Usize).val Operand.leb = [.leb] := by simp
    rw [one] at is
    simp only [run,bind_ok]
    rw [pass] at is ⊢
    cases u : uleb bytes.val a.val with
    | error k =>
      rw [u] at is
      cases r with
      | Ok _ => exact is.elim
      | Err f => exact ⟨.Err f,fields,by simp only [stops,raises,bind_ok],by simp,is⟩
    | ok p =>
      rw [u] at is
      cases r with
      | Err _ => exact is.elim
      | Ok x =>
        have isx : x.val = p.2 := is
        simp only [goes,bind_ok]
        rw [← isx]
        exact block x
  have address : ∃ r v, (do
        let fields1 ← alloc.vec.Vec.push fields a
        let i1 ← a + width
        ok (core.result.Result.Ok i1, fields1) : Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) = ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val [.address] a.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val [.address] a.val).2 r := by
    obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec fields a few)
    obtain ⟨z,run,_,isz⟩ := move width small
    exact ⟨.Ok z,w,by simp only [push,run,bind_ok],by rw [isw]; simp [pass],isz⟩
  have address_ : ∃ r v, (do
        let fields1 ← alloc.vec.Vec.push fields a
        ok (core.result.Result.Ok (Std.Usize.wrapping_add a width), fields1) : Result (core.result.Result Std.Usize Failure × alloc.vec.Vec Std.Usize)) =
          ok (r,v) ∧
      v.val.map (·.val) = fields.val.map (·.val) ++ (pass bytes.val width.val [.address] a.val).1 ∧
      Gives (fun a (x : Std.Usize) => x.val = a) (pass bytes.val width.val [.address] a.val).2 r := by
    obtain ⟨w,push,isw⟩ := Straight.result (alloc.vec.Vec.push_spec fields a few)
    obtain ⟨z,_,run,isz⟩ := move width small
    exact ⟨.Ok z,w,by simp only [push,run,bind_ok],by rw [isw]; simp [pass],isz⟩
  have one : List.replicate (1#usize : Std.Usize).val Operand.leb = [.leb] := by simp
  have two : List.replicate (2#usize : Std.Usize).val Operand.leb = [.leb,.leb] := by simp [List.replicate]
  have three : List.replicate (3#usize : Std.Usize).val Operand.leb = [.leb,.leb,.leb] := by simp [List.replicate]
  have l1 := lebs 1#usize
  have l2 := lebs 2#usize
  have l3 := lebs 3#usize
  rw [one] at l1
  rw [two] at l2
  rw [three] at l3
  have nothing := done_ (.Ok a) [] rfl rfl
  split
  all_goals try first
    | exact nothing
    | exact address
    | exact address_
    | exact l1
    | exact l2
    | exact l3
    | exact block a
    | exact pair
    | exact fixed 1#usize (by simp)
    | exact fixed 2#usize (by simp)
    | exact fixed 4#usize (by simp)
    | exact fixed 8#usize (by simp)
    | exact fixed_ 1#usize (by simp)
    | exact fixed_ 2#usize (by simp)
    | exact fixed_ 4#usize (by simp)
    | exact fixed_ 8#usize (by simp)
  have none_ : operands op1.val = none := by
    rcases unknown op1 with h | h
    · exact h
    exfalso
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      solve_by_elim
  rw [none_]
  exact ⟨.Err (.Opcode op),fields,rfl,rfl,_,rfl,rfl⟩

private theorem pass_after (l : List Std.U8) (width : Nat) : ∀ (r : List Operand) (at_ e : Nat), (pass l width r at_).2 = .ok e → at_ ≤ e := by
  have leb (at_ : Nat) (p : Nat × Nat) (h : uleb l at_ = .ok p) : at_ ≤ p.2 := by
    unfold uleb at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h; simp only; omega
      · cases h
  intro r
  induction r with
  | nil => intro at_ e h; cases h; exact Nat.le_refl _
  | cons o r ih =>
    intro at_ e h
    cases o with
    | fixed n => have := ih _ _ h; omega
    | address => have := ih _ _ h; omega
    | leb =>
      rw [pass] at h
      cases u : uleb l at_ with
      | error k => rw [u] at h; cases h
      | ok p => rw [u] at h; have := ih _ _ h; have := leb _ _ u; omega
    | block =>
      rw [pass] at h
      cases u : uleb l at_ with
      | error k => rw [u] at h; cases h
      | ok p =>
        rw [u] at h
        simp only at h
        split at h
        · have := ih _ _ h; have := leb _ _ u; omega
        · cases h

private theorem few_addresses (n : Nat) (ops : List Operand) (h : operands n = some ops) (l : List Std.U8) (width at_ : Nat) :
    (pass l width ops at_).1.length ≤ 1 := by
  have none_ (k at_ : Nat) (r : List Operand) (h : ∀ b, (pass l width r b).1 = []) : (pass l width (List.replicate k .leb ++ r) at_).1.length ≤ 1 := by
    rw [no_address l width k at_ r h]; simp
  have nil_ (b : Nat) : (pass l width [] b).1 = [] := rfl
  have block (b : Nat) : (pass l width [.block] b).1 = [] := by
    rw [pass]
    cases uleb l b with
    | error k => rfl
    | ok p => simp only; split <;> rfl
  unfold operands at h
  split at h <;> cases h <;> first
    | exact none_ 0 at_ [] nil_
    | exact none_ 1 at_ [] nil_
    | exact none_ 2 at_ [] nil_
    | exact none_ 3 at_ [] nil_
    | exact none_ 0 at_ [.block] block
    | exact none_ 1 at_ [.block] block
    | simp [pass]

/-- The addresses of a whole program, or what is wrong with it. -/
theorem offsets_exact (bytes : Slice Std.U8) (at_ width : Std.Usize) (inside : at_.val ≤ bytes.val.length) (small : width.val ≤ 8)
    (room : bytes.val.length + 8 ≤ Std.Usize.max) : ∃ r, cfi.offsets bytes at_ width = ok r ∧
      match program bytes.val width.val (bytes.val.length - at_.val) at_.val with
      | (fs,none) => ∃ v, r = .Ok v ∧ v.val.map (·.val) = fs
      | (_,some k) => ∃ f, r = .Err f ∧ kind f = k := by
  have go : ∀ (n : Nat) (a : Std.Usize) (fields : alloc.vec.Vec Std.Usize), bytes.val.length - a.val ≤ n → a.val ≤ bytes.val.length →
      fields.val.length ≤ a.val → ∃ r v, cfi.walk_loop bytes a width fields = ok (r,v) ∧
        v.val.map (·.val) = fields.val.map (·.val) ++ (program bytes.val width.val n a.val).1 ∧
        match (program bytes.val width.val n a.val).2 with
        | none => r = .Ok ()
        | some k => ∃ f, r = .Err f ∧ kind f = k := by
    intro n
    induction n with
    | zero =>
      intro a fields left le _
      refine ⟨.Ok (),fields,?_,by simp [program],rfl⟩
      rw [cfi.walk_loop,loop.eq_def]
      have : ¬ a < Slice.len bytes := by change ¬ a.val < _; rw [Slice.len_val]; change ¬ a.val < bytes.val.length; omega
      simp only [cfi.walk_loop.body,this,ite_false,bind_ok]
    | succ n ih =>
      intro a fields left le count
      by_cases lt : a.val < bytes.val.length
      swap
      · refine ⟨.Ok (),fields,?_,?_,?_⟩
        · rw [cfi.walk_loop,loop.eq_def]
          have : ¬ a < Slice.len bytes := by change ¬ a.val < _; rw [Slice.len_val]; exact lt
          simp only [cfi.walk_loop.body,this,ite_false,bind_ok]
        · simp [program,List.getElem?_eq_none (Nat.le_of_not_lt lt)]
        · simp [program,List.getElem?_eq_none (Nat.le_of_not_lt lt)]
      have here : a < Slice.len bytes := by change a.val < _; rw [Slice.len_val]; exact lt
      obtain ⟨r,v,run,is⟩ := instruction_exact bytes a width fields _ (List.getElem?_eq_getElem lt) small room (by omega)
      rw [program,List.getElem?_eq_getElem lt]
      simp only
      generalize bytes.val[a.val] = op at is
      cases ops : operands (primary op.val) with
      | none =>
        rw [ops] at is
        obtain ⟨rfl,f,rfl,k⟩ := is
        refine ⟨.Err f,v,?_,by simp,f,rfl,k⟩
        rw [cfi.walk_loop,loop.eq_def]
        simp only [cfi.walk_loop.body,here,ite_true,run,bind_ok,uncurry,stops,raises]
      | some ops' =>
        rw [ops] at is
        obtain ⟨isv,is⟩ := is
        have few := few_addresses _ _ ops bytes.val width.val (a.val + 1)
        have after := pass_after bytes.val width.val ops' (a.val + 1)
        simp only
        generalize pass bytes.val width.val ops' (a.val + 1) = p at isv is few after
        obtain ⟨fs,e⟩ := p
        cases e with
        | error k =>
          cases r with
          | Ok _ => exact is.elim
          | Err f =>
            refine ⟨.Err f,v,?_,isv,f,rfl,is⟩
            rw [cfi.walk_loop,loop.eq_def]
            simp only [cfi.walk_loop.body,here,ite_true,run,bind_ok,uncurry,stops,raises]
        | ok e =>
          cases r with
          | Err _ => exact is.elim
          | Ok x =>
            have isx : x.val = e := is
            have after := after e rfl
            simp only
            by_cases past : bytes.val.length < e
            · have past' : x > Slice.len bytes := by change (Slice.len bytes).val < x.val; rw [Slice.len_val,isx]; exact past
              rw [ite_eq_left past]
              refine ⟨.Err (.Invalid (toStr "eh_frame: truncated CFI instruction")),v,?_,isv,_,rfl,?_⟩
              · rw [cfi.walk_loop,loop.eq_def]
                simp only [cfi.walk_loop.body,here,ite_true,run,bind_ok,uncurry,goes,past']
              · rfl
            · have past' : ¬ x > Slice.len bytes := by change ¬ (Slice.len bytes).val < x.val; rw [Slice.len_val,isx]; exact past
              rw [ite_eq_right past]
              have longer := congrArg List.length isv
              simp only [List.length_map,List.length_append] at longer
              obtain ⟨r,w,rest,isw,said⟩ := ih x v (by omega) (by omega) (by simp only at few; omega)
              rw [isx] at isw said
              refine ⟨r,w,?_,by rw [isw,isv,List.append_assoc],said⟩
              rw [cfi.walk_loop,again (y := (x,v)) (by
                simp only [cfi.walk_loop.body,here,ite_true,run,bind_ok,uncurry,goes,past',ite_false])]
              exact rest
  obtain ⟨r,v,run,isv,said⟩ := go (bytes.val.length - at_.val) at_ (alloc.vec.Vec.new Std.Usize) (Nat.le_refl _) inside (by simp)
  unfold cfi.offsets cfi.walk
  simp only [run,bind_ok,uncurry]
  generalize program bytes.val width.val (bytes.val.length - at_.val) at_.val = p at isv said
  obtain ⟨fs,e⟩ := p
  cases e with
  | none =>
    simp only at said
    subst said
    exact ⟨.Ok v,by simp only [goes,bind_ok],v,rfl,by simpa using isv⟩
  | some k =>
    obtain ⟨f,rfl,isf⟩ := said
    exact ⟨.Err f,by simp only [stops,raises,bind_ok],f,rfl,isf⟩

#print axioms instruction_exact
#print axioms offsets_exact
end CfiWalk
