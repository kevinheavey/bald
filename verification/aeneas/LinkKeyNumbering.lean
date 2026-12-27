import LinkKeyCount
import LinkKeyRebase
import LinkSlotWrites

/-! Build both slices from arbitrary old contents. The initial count
allows another range owned by this shard to have been visited first. -/
open Aeneas Aeneas.Std Result ControlFlow KeyBitmap LinkReference.Slots
namespace LinkReference.Keys
set_option maxHeartbeats 5000000

abbrev Groups := Slice Group
abbrev Bases := Slice Std.U32
abbrev Bits := Slice Std.U64

def narrow (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

theorem narrow_val {n : Nat} (fit : n < 2^32) : (narrow n).val = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fit)

def baseAt (seed : Nat) (gs : Groups) (i : Nat) := narrow (start seed gs.val i)

def bitsAt (gs : Groups) (i : Nat) := (gs.val[i]?.map bitmap).getD 0#u64

theorem base_val {seed : Nat} {gs : Groups} (fit : seed + pop (cells gs.val) < 2^32) (i : Nat) :
    (baseAt seed gs i).val = start seed gs.val i :=
  narrow_val (Nat.lt_of_le_of_lt (start_le ..) fit)

theorem following (i : Std.Usize) (space : i.val < Std.Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j,inc,h⟩ := returned (UScalar.add_spec (x := i) (y := 1#usize)
    (by rw [UScalar.max_USize_eq]; exact space))
  exact ⟨j,inc,h⟩

theorem changed {α : Type} (s : Slice α) (i : Std.Usize) (x : α) (ok : i.val < s.val.length) :
    s.update i x = Result.ok (s.set i x) := by
  obtain ⟨a,call,rfl⟩ := returned (Slice.update_spec s i x ok)
  exact call

variable {gs : Groups} {seed : Nat}

private theorem advance (valid : ∀ g ∈ gs.val, BinaryWord g)
    (fit : seed + pop (cells gs.val) < 2^32)
    (bases : Bases) (bits : Bits) (bl : bases.val.length = gs.val.length)
    (wl : bits.val.length = gs.val.length)
    {i j : Std.Usize} (inside : i.val < gs.val.length) (inc : i + 1#usize = ok j) :
    number_keys_loop.body gs bases bits (baseAt seed gs i.val) i =
      ok (cont (bases.set i (baseAt seed gs i.val),bits.set i (bitsAt gs i.val),
        baseAt seed gs (i.val+1),j)) := by
  have read : Slice.index_usize gs i = ok gs.val[i.val] := by simp [Slice.index_usize,inside]
  have value : bitsAt gs i.val = bitmap gs.val[i.val] := by simp [bitsAt,inside]
  have packed : pack_word gs.val[i.val] = ok (bitsAt gs i.val) := by
    rw [value]
    exact packed_word (valid _ (List.getElem_mem inside))
  have sum : baseAt seed gs i.val + core.num.U64.count_ones (bitsAt gs i.val) =
      ok (baseAt seed gs (i.val+1)) := by
    apply add
    rw [base_val fit,base_val fit,value,population,step _ _ inside]
  have lt : i < Slice.len gs := by simpa using inside
  rw [number_keys_loop.body,ite_eq_left lt,read,bind_ok,packed,bind_ok,
    changed bases i _ (by omega),bind_ok,changed bits i _ (by omega),bind_ok,lift,bind_ok]
  simp only [bothLiftAdd sum,bothInc inc,bind_ok]

private theorem loop_numbers (valid : ∀ g ∈ gs.val, BinaryWord g)
    (fit : seed + pop (cells gs.val) < 2^32)
    (i : Std.Usize) (n : Nat) (count : i.val + n = gs.val.length)
    (bases : Bases) (bits : Bits) (bl : bases.val.length = gs.val.length)
    (wl : bits.val.length = gs.val.length) :
    ∃ b w, number_keys_loop gs bases bits (baseAt seed gs i.val) i =
        ok (narrow (seed + pop (cells gs.val)),b,w) ∧
      Written bases b i.val (baseAt seed gs) ∧ Written bits w i.val (bitsAt gs) := by
  induction n generalizing i bases bits with
  | zero =>
    have last : i.val = gs.val.length := by omega
    refine ⟨bases,bits,?_,by rw [last,← bl]; exact Written.done ..,by rw [last,← wl]; exact Written.done ..⟩
    unfold number_keys_loop
    rw [loop.eq_1]
    simp [number_keys_loop.body,last,baseAt,start]
  | succ n ih =>
    have inside : i.val < gs.val.length := by omega
    obtain ⟨j,inc,hj⟩ := following i (inside.trans_le gs.property)
    obtain ⟨b,w,tail,bc,wc⟩ := ih j (by omega) (bases.set i (baseAt seed gs i.val))
      (bits.set i (bitsAt gs i.val)) (by simpa using bl) (by simpa using wl)
    rw [hj] at bc wc tail
    refine ⟨b,w,?_,Written.store (by omega) bc,Written.store (by omega) wc⟩
    unfold number_keys_loop
    rw [loop.eq_1]
    simp only [advance valid fit bases bits bl wl inside inc,bind_ok]
    exact tail

theorem numbered (valid : ∀ g ∈ gs.val, BinaryWord g)
    (initial : Std.U32) (fit : initial.val + pop (cells gs.val) < 2^32)
    (bases : Bases) (bits : Bits) (bl : bases.val.length = gs.val.length)
    (wl : bits.val.length = gs.val.length) :
    ∃ count b w, number_keys gs bases bits initial = ok (count,b,w) ∧
      count.val = initial.val + pop (cells gs.val) ∧
      Written bases b 0 (baseAt initial.val gs) ∧ Written bits w 0 (bitsAt gs) := by
  obtain ⟨b,w,run,bc,wc⟩ := loop_numbers valid fit 0#usize gs.val.length (by simp) bases bits bl wl
  have first : baseAt initial.val gs (0#usize).val = initial := by
    apply UScalar.eq_of_val_eq
    rw [base_val fit]
    simp [start,cells]
  rw [first] at run
  exact ⟨_,b,w,run,narrow_val fit,bc,wc⟩

end LinkReference.Keys
