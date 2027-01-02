import ReturnsReader

/-! Bounds and termination of the short-table reader, including fallback. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr Rela)
open bald_input_relocations bald_reloc_records
open bald_input_relocation_rows.short (ShortRows)
open bald_elf_crel (CrelTable CompactDecode)
variable {σ : Type} [Foreign σ] [Calls σ]

namespace ShortTables

private theorem prefix_mut {T : Type} {s : Slice T} {n : Std.Usize} :
    Yields (core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := n })
        fun p => ∀ x, p.1 = some x → x.val.length = n.val := by
  simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  split
  · rename_i room
    refine Yields.value fun x is => ?_
    cases is
    simp [List.slice,Nat.min_eq_left room]
  · exact Yields.value nofun

private theorem shift_amount :
    ∃ n, 1#usize <<< 24#i32 = ok (n : Std.Usize) ∧ lift (Std.Usize.wrapping_shl 1#usize (IScalar.hcast .U32 24#i32)) = ok n ∧ n.val = 2^24 := by
  have large : 24 < UScalarTy.Usize.numBits := by
    change 24 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h|h <;> omega
  refine ⟨_,Straight.shl 1#usize 24#i32 ⟨by decide,large⟩,?_,first_range.2⟩
  apply congrArg ok
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  exact congrArg (1#usize : Std.Usize).bv.shiftLeft (Nat.mod_eq_of_lt large)

set_option linter.unusedSimpArgs false in
private theorem append_returns {s c n v cap symbols size}
    (parsed : CrelTable.parse s = ok (.Ok c)) (counted : CrelTable.count c = ok n) (few : n.val < 256) :
    Returns (ShortRows.append v cap symbols c size) := by
  have head := head_of parsed
  have limit := (bald_elf_crel.table_ok head).2.1
  unfold ShortRows.append
  obtain ⟨lim,shift,wrap,eq⟩ := shift_amount
  simp only [shift,wrap]
  refine step value fun u h => ?_
  cases same h
  split
  · exact value
  rename_i small
  have room : v.rows.val.length < 2^24 := by
    change ¬ (alloc.vec.Vec.len v.rows) ≥ lim at small
    rw [← eq];scalar_tac
  refine step ⟨_,rfl⟩ fun mu _ => step ⟨_,rfl⟩ fun scratch _ => ?_
  obtain ⟨out,_⟩ := scratch
  dsimp only [Std.uncurry]
  refine step ⟨n,counted⟩ fun n' second => ?_
  cases same (counted.symm.trans second)
  obtain ⟨⟨o,back⟩,cut,lens⟩ := prefix_mut (s := out) (n := n)
  refine step ⟨_,cut⟩ fun p is => ?_
  cases same (cut.symm.trans is)
  dsimp only [Std.uncurry]
  cases o with
  | none =>
    refine step ⟨_,rfl⟩ fun r h => ?_
    cases same h
    exact step ⟨_,rfl⟩ fun _ _ => value
  | some buf =>
    refine step ⟨_,rfl⟩ fun r h => ?_
    cases same h
    dsimp only [Std.uncurry]
    have right := lens buf rfl
    rw [bald_elf_crel.sized limit counted rfl] at right
    refine step (bald_elf_crel.compact_yields head right).returns fun res read => ?_
    obtain ⟨r,b⟩ := res
    dsimp only [Std.uncurry]
    cases r with
    | Err e =>
      refine step ⟨_,rfl⟩ fun r h => ?_
      cases same h
      refine step ⟨_,rfl⟩ fun r h => ?_
      cases same h
      exact step ⟨_,rfl⟩ fun _ _ => value
    | Ok cd =>
      cases cd with
      | NeedsFull =>
        refine step ⟨_,rfl⟩ fun r h => ?_
        cases same h
        refine step ⟨_,rfl⟩ fun r h => ?_
        cases same h
        exact value
      | Complete ir =>
        obtain ⟨t,dec,_,_,pairs⟩ := bald_elf_crel.compact_ok head read
        obtain ⟨_,w,k,tag,len⟩ := bald_elf_crel.decode_counts dec
        have header := (bald_elf_crel.table_ok head).2.2
        cases Except.ok.inj (header.symm.trans tag)
        have length : ir.rows.val.length = n.val := by rw [pairs.length_eq,len,bald_elf_crel.sized limit counted rfl]
        refine step ⟨_,rfl⟩ fun x h => ?_
        cases same h
        refine step ⟨_,rfl⟩ fun x h => ?_
        cases same h
        dsimp only
        split
        · exact value
        split
        · exact value
        have reserved : (if alloc.vec.Vec.len v.rows = 0#usize then
            alloc.vec.Vec.reserve_exact alloc.alloc.Global v.rows cap else ok v.rows) = ok v.rows := by split <;> rfl
        refine step ⟨_,reserved⟩ fun w same_ => ?_
        cases same (reserved.symm.trans same_)
        have fits : v.rows.val.length + ir.rows.val.length ≤ Std.Usize.max := by scalar_tac
        obtain ⟨a,extended,_⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec
          CompactRela.Insts.CoreCloneClone v.rows ir.rows (fun _ _ => rfl) fits)
        exact step ⟨a,extended⟩ fun _ _ => value


set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The extra reservation is a hint, bounded regardless of the file size. -/
private theorem reserve_returns : Returns short.RESERVATION_LIMIT := by
  unfold short.RESERVATION_LIMIT
  first
  | exact ⟨_,Straight.shl 1#usize 20#i32 ⟨by decide,by
      change 20 < System.Platform.numBits
      rcases System.Platform.numBits_eq with h|h <;> omega⟩⟩
  | exact value

private theorem lifted (x : Std.U32) : Returns (x <<< LENGTH_SHIFT) := by
  change Returns (UScalar.shiftLeft_UScalar _ _)
  simp [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,LENGTH_SHIFT]
  exact value

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [Calls σ] in
/-- The optimized read always returns. It charges only rows actually
decoded and at most one row per byte of input. -/
theorem read_yields {q : Inputs (σ := σ)} {t n} {f : Found} {l : Later (σ := σ)}
    (room : Roomy n f l) (few : q.data.val.length ≤ n) :
    Yields (short.read q t f l) fun r => Grown n f l (r.2.2,r.2.1) := by
  have plain : Grown n f l (l,f) := ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  unfold short.read
  refine Yields.either (fun _ => ?_) fun _ => .value plain
  refine Yields.either (fun _ => ?_) fun _ => .value plain
  refine Yields.either (fun _ => .value plain) fun _ => ?_
  refine Yields.either (fun _ => .value plain) fun _ => ?_
  refine Yields.next sliced fun o _ cut => ?_
  cases o with
  | none => known; known; exact .value plain
  | some s =>
  known
  have length := (cut s rfl).trans few
  refine Yields.step (by called) fun r parsed => ?_
  cases r with
  | Err e => known; known; known; exact .value plain
  | Ok c =>
  known
  known
  refine Yields.step (by called) fun count counted => ?_
  refine Yields.either (fun _ => .value plain) fun _ => ?_
  known
  refine Yields.either (fun _ => .value plain) fun small => ?_
  have bound : count.val < 256 := by
    have last : (UScalar.cast .Usize core.num.U8.MAX).val = 255 := by simp [core.num.U8.MAX,U8.rMax]
    scalar_tac
  refine Yields.step (by called) fun o _ => ?_
  refine Yields.either (fun _ => .value plain) fun _ => ?_
  known
  refine Yields.step reserve_returns fun hint _ => ?_
  known
  refine Yields.step (append_returns parsed counted bound) fun p app => ?_
  obtain ⟨o,w⟩ := p
  dsimp only [Std.uncurry]
  have decoded := append_spec app
  cases o with
  | none =>
    known;known
    exact .value ⟨Nat.le_add_right _ _,Nat.le_succ _,Nat.le_succ _,room.other⟩
  | some start =>
    known
    obtain ⟨_,_,buf,ir,tail,read,_⟩ := decoded
    have head := head_of parsed
    obtain ⟨table,dec,_,_,_⟩ := bald_elf_crel.compact_ok head read
    obtain ⟨bytes,w,k,tag,len⟩ := bald_elf_crel.decode_counts dec
    obtain ⟨_,wider,header⟩ := bald_elf_crel.table_ok head
    cases Except.ok.inj (header.symm.trans tag)
    rw [LinkBytes.bytes_size] at bytes
    have atMost : count.val ≤ n := by rw [bald_elf_crel.sized wider counted rfl,← len]; exact bytes.trans length
    refine Yields.next (by sums (show f.alloc_rela_count.val + count.val ≤ Std.Usize.max by have := room.rows; omega)) fun j _ sum => ?_
    known
    refine Yields.step (by first | exact lifted _ | exact value) fun _ _ => ?_
    known;known
    exact .value ⟨by dsimp only;omega,Nat.le_succ _,Nat.le_succ _,room.other⟩

#print axioms read_yields

variable [QuietTables σ] [Quiet σ]

theorem stored_short {lld} {q : Inputs (σ := σ)} {n}
    {f : Found} {l : Later (σ := σ)} {t : bald_input_relocations.Table} {v : Std.Usize}
    {slots : Slice Std.U32} {tables : Storage}
    (scanned : Loaded t.target_header → t.graph_source = true)
    (x86 : q.machine = 62#u16) (wide : Wide q.data)
    (room : Roomy n f l) (few : q.data.val.length ≤ n)
    (vacant : slots.val[v.val]? = some 0#u32) (free : f.stored.val < tables.val.length) :
    Yields (do
      let (o,f2,l2) ← short.read q t f l
      match o with
      | none => do
          let (r,later1,found1) ← crel_table lld q t f2 l2
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val => do
            let (tables1,i,slots1) ← install tables found1.stored slots v val
            ok (core.result.Result.Ok (),tables1,later1,slots1,{ found1 with stored := i })
          | core.ops.control_flow.ControlFlow.Break left => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame anyhow.Error) left
            ok (r1,tables,later1,slots,found1)
      | some k => do
        let s ← Slice.update slots v k
        ok (core.result.Result.Ok (),tables,l2,s,f2)) (bald_input_parse.Read n tables slots f l) := by
  refine Yields.next (read_yields room few) fun p read grown => ?_
  obtain ⟨o,f2,l2⟩ := p
  have spec := read_spec read
  dsimp only [Std.uncurry] at grown ⊢
  cases o with
  | none =>
    obtain ⟨ef,el⟩ := spec
    subst f2 l2
    exact stored_yields (crel_table_keeps scanned) (crel_table_yields x86 wide room few) vacant free
  | some k =>
    obtain ⟨_,_,_,_,same_,_⟩ := spec
    refine Yields.step (store_returns (List.getElem?_eq_some_iff.mp vacant).1) fun s put => ?_
    refine Yields.value ⟨grown,rfl,?_,?_,?_⟩
    · simp [show s.val = _ from (slot_ok put).2]
    · dsimp only
      rw [same_]
      exact Nat.le_succ _
    · dsimp only
      rw [same_]
      exact id

#print axioms stored_short

end ShortTables
end bald_input_parse
