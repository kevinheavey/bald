import LinkKeyTable

/-! A range assigned by the table splitter can start at any word.
The whole index reads this range at its original word positions.
All counts below are over the source bytes, including the partial word. -/
open Aeneas Aeneas.Std Result Wasm.Marks
namespace LinkReference.Keys
set_option maxHeartbeats 4000000

theorem cell_at {gs : List Group} {i n : Nat} (inside : i < gs.length) (small : n < 64) :
    (cells gs)[i*64+n]? = (flags gs[i])[n]? ∧
    pop ((cells gs).take (i*64+n)) =
      pop (cells (gs.take i)) + pop ((flags gs[i]).take n) := by
  have len : (cells (gs.take i)).length = i*64 := by
    rw [cell_length,List.length_take,Nat.min_eq_left inside.le]
  have split : cells gs = cells (gs.take i) ++ (flags gs[i] ++ cells (gs.drop (i+1))) := by
    rw [cells,cells,cells,← List.flatMap_cons,← List.drop_eq_getElem_cons inside,
      ← List.flatMap_append,List.take_append_drop]
  have ok : n < (flags gs[i]).length := by rw [flags_length]; exact small
  rw [split,← len,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getElem?_append_left ok,List.take_add,List.take_append_length,List.drop_append_length,
    List.take_append_of_le_length ok.le,pop_append]
  exact ⟨rfl,rfl⟩

/-- The two disjoint slices of the shard are viewed in the full tables. -/
structure Window (all : Table) (origin : Nat) (part : Table) : Prop where
  bases : ∀ i, i < part.bases.val.length → all.bases.val[origin+i]? = part.bases.val[i]?
  words : ∀ i, i < part.words.val.length → all.words.val[origin+i]? = part.words.val[i]?

theorem whole (t : Table) : Window t 0 t := by constructor <;> simp

def Covers (gs : Groups) (origin : Nat) (k : Std.Usize) :=
  origin * 64 < k.val ∧ k.val ≤ origin * 64 + (cells gs.val).length

def slot (origin : Nat) (k : Std.Usize) := k.val - 1 - origin * 64

def dense (seed : Nat) (gs : Groups) (origin : Nat) (k : Std.Usize) :=
  seed + pop ((cells gs.val).take (slot origin k))

variable {gs : Groups} {origin seed : Nat} {all part : Table} {k : Std.Usize}

private theorem locate (inside : Covers gs origin k) :
    ∃ i, i < gs.val.length ∧ word k = origin+i ∧ slot origin k = i*64 + offset k := by
  unfold Covers at inside
  rw [cell_length] at inside
  refine ⟨word k - origin,?_⟩
  unfold word slot offset
  omega

theorem decoded {g : Group} :
    offset k ∈ hot (bitmap g).bv ↔ (flags g)[offset k]? = some true := by
  have small := offset_lt k
  have len : offset k < (flags g).length := by rw [flags_length]; exact small
  rw [mem,and_iff_right small,bitmap]
  change (packed (flags g)).getLsbD (offset k) = true ↔ _
  rw [bit_of_packed _ _ small]
  simp [List.getD_eq_getElem?_getD,len]

theorem dense_lt (fit : Built gs seed part) (origin : Nat) (k : Std.Usize) :
    dense seed gs origin k < 2^32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (pop_take ..) seed) fit.fit

theorem resident (fit : Built gs seed part) (view : Window all origin part)
    (inside : Covers gs origin k) (on : (cells gs.val)[slot origin k]? = some true) :
    Present all k (narrow (dense seed gs origin k)) := by
  obtain ⟨i,lt,atWord,atBit⟩ := locate inside
  obtain ⟨read,rank⟩ := cell_at lt (offset_lt k)
  have nz := inside.1
  refine ⟨by omega,baseAt seed gs i,bitmap gs.val[i],?_,?_,?_,?_⟩
  · rw [atWord,view.bases i (by rw [fit.bases]; exact lt),fit.first i lt]
  · rw [atWord,view.words i (by rw [fit.words]; exact lt),fit.bits i lt]
    simp [bitsAt,lt]
  · rw [decoded,← read,← atBit,on]
  · rw [narrow_val (dense_lt fit origin k),base_val fit.fit,prior_eq _ (offset_lt k),dense,atBit,
      rank,start,add_assoc]

theorem vacant (fit : Built gs seed part) (view : Window all origin part)
    (inside : Covers gs origin k) (off : (cells gs.val)[slot origin k]? ≠ some true) :
    Absent all k := by
  obtain ⟨i,lt,atWord,atBit⟩ := locate inside
  right
  intro bits h
  rw [atWord,view.words i (by rw [fit.words]; exact lt),fit.bits i lt] at h
  have eq : bitmap gs.val[i] = bits := by simpa [bitsAt,lt] using h
  rw [← eq,decoded,← (cell_at lt (offset_lt k)).1,← atBit]
  exact off

theorem from_cells {base initial key : Std.U32}
    (fit : Built gs (base.val + initial.val) part) (view : Window all origin part)
    (small : key.val < 2^31) (inside : Covers gs origin (UScalar.cast .Usize key))
    (on : (cells gs.val)[slot origin (UScalar.cast .Usize key)]? = some true) :
    Numbered all ⟨base,.keyed key⟩
      (narrow (dense (base.val + initial.val) gs origin (UScalar.cast .Usize key))) := by
  refine ⟨small,?_,resident fit view inside on⟩
  rw [narrow_val (dense_lt fit ..)]
  exact (Nat.le_add_right base.val initial.val).trans (Nat.le_add_right _ _)

/-- A single run of both loops serves every subsequent file occurrence
and by-name lookup in the range. For an absent name the caller only
performs the optional lookup. -/
theorem indexed (valid : ∀ g ∈ gs.val, BinaryWord g)
    (initial base : Std.U32) (fit : base.val + initial.val + pop (cells gs.val) < 2^32)
    (bases : Bases) (words : Bits) (bl : bases.val.length = gs.val.length)
    (wl : words.val.length = gs.val.length) :
    ∃ count t, build gs bases words initial base = ok (count,t) ∧
      count.val = initial.val + pop (cells gs.val) ∧
      ∀ table first, Window table first t → ∀ key : Std.U32, key.val < 2^31 →
        let k := UScalar.cast .Usize key
        let o : Occurrence := ⟨base,.keyed key⟩
        let id := narrow (dense (base.val + initial.val) gs first k)
        Covers gs first k →
        if (cells gs.val)[slot first k]? = some true then
          Numbered table o id ∧ publish table o = ok id ∧ lookup table o = ok (some id)
        else lookup table o = ok none := by
  obtain ⟨count,t,call,endVal,fit⟩ := built valid initial base fit bases words bl wl
  refine ⟨count,t,call,endVal,?_⟩
  intro table first view key small k o id inside
  split
  · rename_i on
    have num := from_cells fit view small inside on
    exact ⟨num,agreement num⟩
  · rename_i off
    exact missing (vacant fit view inside off)

end LinkReference.Keys
