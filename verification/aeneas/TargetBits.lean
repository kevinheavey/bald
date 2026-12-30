import DenseRank
import MarkPeel
import ScanFrames

/-! The symbols of a file that edges refer to, in the order of its bitmap. The table of targets has a
row for each of them. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open ScanFrames (split round indexed next_)
namespace TargetBits
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The symbols of one word of the bitmap. -/
def row (i : Nat) (w : Std.U64) : List Nat := (Wasm.Marks.hot w.bv).map (64 * i + ·)

/-- The symbols of the words from number `i` on. -/
def rows : Nat → List Std.U64 → List Nat
  | _,[] => []
  | i,w::ws => row i w ++ rows (i+1) ws

/-- What a cursor still has to give. -/
def rest (c : targets.Referenced) : List Nat :=
  row c.index.val c.bits ++ rows (c.index.val+1) (c.words.val.drop (c.index.val+1))

/-- The cursor stays inside the bitmap. -/
def Inside (c : targets.Referenced) : Prop := c.index.val < c.words.val.length ∨ c.index.val = 0

theorem none_ : Wasm.Marks.hot (0#u64 : Std.U64).bv = [] := Wasm.Marks.cold

theorem new_exact (words : Slice Std.U64) : ∃ c, targets.Referenced.new words = ok c ∧ c.words = words ∧ Inside c ∧ rest c = rows 0 words.val := by
  cases w : words.val with
  | nil =>
    refine ⟨⟨words,0#usize,0#u64⟩,?_,rfl,.inr rfl,?_⟩
    · simp [targets.Referenced.new,core.slice.Slice.first,w,core.option.Option.copied,lift]
    · simp only [rest,w,rows,row,none_,List.map_nil,List.drop_nil,List.append_nil]
  | cons a more =>
    refine ⟨⟨words,0#usize,a⟩,?_,rfl,.inr rfl,?_⟩
    · simp [targets.Referenced.new,core.slice.Slice.first,w,core.option.Option.copied,lift]
    · simp [rest,w,rows]

theorem lowest (b d : BitVec 64) (positive : 1 ≤ b.toNat) (is : d.toNat = b.toNat - 1) : b &&& d = Wasm.Marks.clear b := by
  have less : d = b - 1 := by
    apply BitVec.eq_of_toNat_eq
    have wide := b.isLt
    rw [is,BitVec.toNat_sub]
    have one_ : (1 : BitVec 64).toNat = 1 := rfl
    rw [one_]
    omega
  rw [less]; rfl

theorem next_exact {c c' : targets.Referenced} {o : Option Std.Usize} (inside : Inside c) (small : 64 * c.words.val.length ≤ Std.Usize.max)
    (run : targets.Referenced.next c = ok (o,c')) :
    c'.words = c.words ∧ Inside c' ∧ o.map (·.val) = (rest c).head? ∧ rest c' = (rest c).tail := by
  obtain ⟨words,index,bits⟩ := c
  unfold targets.Referenced.next at run
  obtain ⟨⟨o1,i1,b1⟩,found,run⟩ := split run
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  suffices ∀ (n : Nat) (index i1 : Std.Usize) (bits b1 : Std.U64) (o : Option Std.Usize), words.val.length - index.val = n →
      Inside ⟨words,index,bits⟩ → targets.Referenced.next_loop words index bits = ok (o,i1,b1) →
      Inside ⟨words,i1,b1⟩ ∧ o.map (·.val) = (rest ⟨words,index,bits⟩).head? ∧ rest ⟨words,i1,b1⟩ = (rest ⟨words,index,bits⟩).tail from
    ⟨rfl,this _ index i1 bits b1 o1 rfl inside found⟩
  replace small : 64 * words.val.length ≤ Std.Usize.max := small
  clear run inside found index bits b1 i1 o1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro index i1 bits b1 o left inside run
  unfold targets.Referenced.next_loop at run
  have size : (Slice.len words).val = words.val.length := by simp
  have limit : words.val.length ≤ Std.Usize.max := words.property
  have four : 4 ≤ Std.Usize.max := by scalar_tac
  have low : index.val < Std.Usize.max := by
    rcases inside with h | h <;> (dsimp only at h; omega)
  by_cases zero : bits = 0#u64
  · obtain ⟨up,plus,wrap,value⟩ := next_ index low
    have empty : row index.val bits = [] := by rw [zero,row,none_]; rfl
    by_cases last : words.val.length ≤ index.val + 1
    · have body : targets.Referenced.next_loop.body words index bits = ok (.done (none,index,bits)) := by
        simp only [targets.Referenced.next_loop.body,zero,ite_true,plus,wrap,lift,bind_ok,ge_iff_le,UScalar.le_equiv,size,value,last]
      rw [LoopRounds.last (by exact body)] at run
      simp only [ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      have nothing : rest ⟨words,index,bits⟩ = [] := by
        simp only [rest,empty,List.nil_append,List.drop_eq_nil_of_le last,rows]
      exact ⟨inside,by rw [nothing]; rfl,by rw [nothing]; rfl⟩
    · have there : up.val < words.val.length := by omega
      have body : targets.Referenced.next_loop.body words index bits = ok (.cont (up,words.val[up.val])) := by
        simp only [targets.Referenced.next_loop.body,zero,ite_true,plus,wrap,lift,bind_ok,ge_iff_le,UScalar.le_equiv,size,value,last,
          ite_false,SymbolEdge.read _ _ there]
      rw [LoopRounds.more (by exact body)] at run
      have same : rest ⟨words,index,bits⟩ = rest ⟨words,up,words.val[up.val]⟩ := by
        simp only [rest,empty,List.nil_append,← value]
        rw [List.drop_eq_getElem_cons there]
        rfl
      rw [same]
      exact ih _ (by omega) up i1 _ b1 o rfl (.inl there) (by unfold targets.Referenced.next_loop; exact run)
  · have nz : bits.bv ≠ 0 := fun h => zero ((UScalar.eq_equiv_bv_eq _ _).mpr h)
    have positive : 1 ≤ bits.val := by
      rcases Nat.eq_zero_or_pos bits.val with h | h
      · exact absurd (UScalar.eq_of_val_eq h) zero
      · exact h
    have first := Wasm.Marks.scalarFirst bits nz
    have bit : Wasm.Marks.first bits.bv < 64 := ((Wasm.Marks.mem _ _).mp (Wasm.Marks.picked nz)).1
    have here : index.val < words.val.length ∨ index.val = 0 := inside
    have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    have room : 64 * index.val + 63 ≤ Std.Usize.max := by
      rcases here with h | h <;> omega
    obtain ⟨down,minus,wminus,dv⟩ := Straight.minus64 bits 1#u64 (by simpa using positive)
    obtain ⟨t,times,wtimes,tv⟩ := Straight.timesSize index 64#usize (by simp; omega)
    have tv : t.val = index.val * 64 := tv
    obtain ⟨sum,add,wadd,sv⟩ := Straight.plusSize t (UScalar.cast .Usize (core.num.U64.trailing_zeros bits)) (by rw [first]; omega)
    have body : targets.Referenced.next_loop.body words index bits = ok (.done (some sum,index,bits &&& down)) := by
      simp only [targets.Referenced.next_loop.body,zero,ite_false,minus,wminus,times,wtimes,add,wadd,lift,bind_ok]
    rw [LoopRounds.last (by exact body)] at run
    simp only [ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    have cleared : (bits &&& down).bv = Wasm.Marks.clear bits.bv := by
      exact lowest bits.bv down.bv positive dv
    have peeled : row index.val bits = (64 * index.val + Wasm.Marks.first bits.bv) :: row index.val (bits &&& down) := by
      simp only [row,Wasm.Marks.peel nz,cleared,List.map_cons]
    refine ⟨inside,?_,?_⟩
    · simp only [rest,peeled,List.cons_append,List.head?_cons,Option.map_some,sv,tv,first]
      congr 1; omega
    · simp only [rest,peeled,List.cons_append,List.tail_cons]

/-- These are the symbols whose bit is set. -/
theorem bits_exact (words : List Std.U64) : rows 0 words = (List.range (64 * words.length)).filter (DenseRank.bit words) := by
  suffices ∀ (ws : List Std.U64) (i : Nat), rows i ws = ((List.range (64 * ws.length)).filter (DenseRank.bit ws)).map (64 * i + ·) by
    simpa using this words 0
  intro ws
  induction ws with
  | nil => intro i; simp [rows]
  | cons w ws ih =>
    intro i
    rw [rows,ih,List.length_cons,show 64 * (ws.length + 1) = 64 + 64 * ws.length by omega,List.range_add,List.filter_append,List.map_append]
    have first : row i w = ((List.range 64).filter (DenseRank.bit (w :: ws))).map (64 * i + ·) := by
      unfold row Wasm.Marks.hot
      refine congrArg (List.map (64 * i + ·)) (List.filter_congr fun j mem => ?_)
      have hj := List.mem_range.mp mem
      simp [DenseRank.bit,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj]
    rw [first]
    congr 1
    rw [List.filter_map,List.map_map]
    have same : (DenseRank.bit (w :: ws)) ∘ (64 + ·) = DenseRank.bit ws := by
      funext j
      simp [DenseRank.bit,Nat.add_div_left,Nat.add_mod_left]
    rw [same]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    omega

#print axioms new_exact
#print axioms next_exact
#print axioms bits_exact
end TargetBits
