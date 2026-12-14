import RelrCold

/-!
Inverse direction for the residual RELA loop. Given the wire bytes of
a representable relative table, the actual range iterator checks every
type and produces the same ordered list of actions.
-/
namespace Relr.Elf.Cold

open Store Dual Mixed

private def explicitAction (r : Nat × Nat) := Action.mk r.1 (some r.2)

private theorem split_word {b : ByteArray} {o n x : Nat} {tail : List Nat}
    (h : read (bytes b) o (8+n) = octets 8 x ++ tail) (fit : x < 256^8) :
    number b o 8 = x ∧ read (bytes b) (o+8) n = tail := by
  have split : read (bytes b) o (8+n) =
      read (bytes b) o 8 ++ read (bytes b) (o+8) n := by
    simp [Store.read,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]
  rw [split] at h
  have len : (octets 8 x).length = 8 := word_size 8 x false
  have hd := congrArg (List.take 8) h
  have tl := congrArg (List.drop 8) h
  rw [List.take_left' (read_length _ _ _),List.take_left' len] at hd
  rw [List.drop_left' (read_length _ _ _),List.drop_left' len] at tl
  refine ⟨?_,tl⟩
  rw [number,hd]
  have inv := readSerialized 8 false [x] (by simp [fit])
  simpa [serialize,readWords,order,List.take_of_length_le (Nat.le_of_eq len)] using inv

private def readRow (b : ByteArray) (t : Table) (i : Nat) (a : List Action) :
    Except String (ForInStep (List Action)) := do
  let p := t.offset + i*24
  need (number b (p+8) 8 == 8) "unsupported residual relocation"
  return .yield (Action.mk (number b p 8) (some (number b (p+16) 8)) :: a)

private theorem iterate (b : ByteArray) (t : Table) (xs : Rows) (i n : Nat)
    (a : List Action) (endAt : i+xs.length=n)
    (data : read (bytes b) (t.offset+i*24) (24*xs.length) = encodeRela xs)
    (bounded : Representable xs) :
    Std.Range.forIn.loop (readRow b t) xs.length i n 1 a =
      .ok ((xs.map explicitAction).reverse ++ a) := by
  induction xs generalizing i a with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at endAt
    rw [List.length_nil,Std.Range.forIn.loop.eq_1,if_pos (by omega)]
    rfl
  | cons x xs ih =>
    have valid := List.forall_mem_cons.mp bounded
    have len : 24*(x::xs).length = 8+(8+(8+24*xs.length)) := by
      rw [List.length_cons]; omega
    rw [len] at data
    change read (bytes b) (t.offset+i*24) _ =
      octets 8 x.1 ++ (octets 8 8 ++ (octets 8 x.2 ++ encodeRela xs)) at data
    obtain ⟨place,more⟩ := split_word data valid.1.1
    obtain ⟨kind,rest⟩ := split_word more (by decide)
    obtain ⟨value,tail⟩ := split_word rest valid.1.2
    rw [show t.offset+i*24+8+8+8 = t.offset + (i+1)*24 by omega] at tail
    have step : readRow b t i a = .ok (.yield (explicitAction x :: a)) := by
      change number b (t.offset+i*24+16) 8 = x.2 at value
      simp only [readRow,place,kind,value]
      rfl
    rw [List.length_cons] at endAt ⊢
    rw [Std.Range.forIn.loop.eq_2,if_neg (by omega),step]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (i+1) _ (by omega) tail valid.2

theorem unpacked_exact {b : ByteArray} {t : Table} {xs : Rows}
    (data : payload b (some t) = encodeRela xs) (bounded : Representable xs) :
    unpacked b 8 t = .ok (xs.map fun r => Action.mk r.1 (some r.2)) := by
  have size := congrArg List.length data
  simp only [payload,read_length,rela_size] at size
  have loop := iterate b t xs 0 xs.length [] (Nat.zero_add _) (by
    simp only [Nat.zero_mul,Nat.add_zero,← size];exact data) bounded
  have len : t.size / 24 = xs.length := by omega
  change (Std.Range.forIn.loop (readRow b t) (t.size/24) 0 (t.size/24) 1 [] >>= fun ys =>
    pure ys.reverse) = _
  rw [len,loop,List.append_nil]
  change Except.ok ((xs.map explicitAction).reverse.reverse) = _
  rw [List.reverse_reverse]
  rfl

end Relr.Elf.Cold
