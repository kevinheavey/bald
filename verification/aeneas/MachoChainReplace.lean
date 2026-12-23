import MachoChainRead

/-! The table that a patch makes: the records are new, the names grow, and the
segments stay. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoLink.Tables.Chain (Import importSize)
open MachoOctets (octets step)
open bald_macho_chain_encoding bald_macho_chain_encoding.imports
namespace MachoChainWhole
open MachoChainRecord MachoChainTable MachoChainImports
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem upto {s r : Slice Std.U8} {n : Std.Usize}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := n } = ok r) :
    r.val = s.val.take n.val := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index _ s = _ at run
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at run
  split at run
  · obtain rfl : _ = r := by simpa using run
    simp [List.slice,Slice.drop]
  · simp at run

private theorem since {s r : Slice Std.U8} {n : Std.Usize}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := n } = ok r) :
    r.val = s.val.drop n.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ s = _ at run
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at run
  split at run
  · obtain rfl : _ = r := by simpa using run
    simp [List.slice,Slice.drop]
  · simp at run

private theorem between {s r : Slice Std.U8} {m n : Std.Usize}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := m, «end» := n } = ok r) :
    r.val = (s.val.take n.val).drop m.val := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index _ s = _ at run
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at run
  split at run
  · obtain rfl : _ = r := by simpa using run
    simp [List.slice,Slice.drop,List.drop_take]
  · simp at run

/-- What `replace_imports` does once it knows where the names go. -/
private def replace (table1 : Slice Std.U8) (at_ symbols b : Std.Usize) (f : ImportFormat) (rows : Slice ImportRow)
    (names : Slice Std.U8) : Result (Option Buffer) := do
  let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) table1 { «end» := 12#usize }
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new Std.U8) s
  let out2 ← table.put_fields out1 (Array.to_slice (Array.make 3#usize
    [UScalar.cast .U32 b,UScalar.cast .U32 (Slice.len rows),code f]))
  let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) table1 { start := 24#usize, «end» := at_ }
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let out4 ← table.put_imports out3 f rows
  let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) table1 { start := symbols }
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s3
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 names
  let n ← core.num.Usize.next_multiple_of (alloc.vec.Vec.len out6) 8#usize
  let out7 ← alloc.vec.Vec.resize core.clone.CloneU8 out6 n 0#u8
  ok (some out7)

/-- `replace_imports` gives a table with the same segments, the records of the
given imports, and the old names and padding before the new names. -/
theorem replace_imports {table1 : Slice Std.U8} {at_ symbols : Std.Usize} {f : ImportFormat} {rows : Slice ImportRow}
    {names : Slice Std.U8} {out : Buffer} {named : List Import} {k count : Nat} {starts m old : List UInt8}
    (was : octets table1.val = laid k count starts m old) (place : at_.val = 32 + starts.length)
    (pool : symbols.val = 32 + starts.length + m.length) (low : starts.length < 2 ^ 31) (small : rows.val.length ≤ 2 ^ 24)
    (all : List.Forall₂ (fun row i => Says row i ∧ Holds (kind f) row.name_offset.val i) rows.val named)
    (run : table.replace_imports table1 at_ symbols f rows names = ok (some out)) :
    ∃ m', importBytes (kind f) (places rows.val named) = .ok m' ∧
      octets out.val = laid (kind f) rows.val.length starts m'
        (old ++ pad (32+starts.length+m.length+old.length) ++ octets names.val) := by
  have rows_ : (Slice.len rows).val = rows.val.length := by simp
  obtain ⟨w1,w2⟩ := width_run f
  obtain ⟨r1,r2⟩ := raw_run f
  have w3 : importSize (kind f) ≤ 16 := by rcases known f with h | h | h <;> simp [h,importSize]
  have w4 : importSize (kind f) * rows.val.length ≤ 16 * 2 ^ 24 := Nat.mul_le_mul w3 (by omega)
  obtain ⟨⟨p,p1,p2⟩,p3⟩ := product (a := size_ f) (b := Slice.len rows) (by rw [w2,rows_]; omega)
  rw [w2,rows_] at p2 p3
  obtain ⟨b,hb,run⟩ : ∃ b : Std.Usize, b.val = 32 + starts.length + importSize (kind f) * rows.val.length ∧
      replace table1 at_ symbols b f rows names = ok (some out) := by
    unfold table.replace_imports at run
    first
      | (obtain ⟨⟨b,b1,b2⟩,_⟩ := sum (a := at_) (b := p) (by omega)
         simp only [w1,p1,b1,bind_ok,lift] at run
         split at run
         · simp at run
         obtain ⟨_,_,run⟩ := step run
         obtain ⟨_,_,run⟩ := step run
         obtain ⟨_,_,run⟩ := step run
         obtain ⟨_,_,run⟩ := step run
         simp only [r1,bind_ok] at run
         exact ⟨b,by omega,by simpa [replace,alloc.vec.Vec.with_capacity] using run⟩)
      | (obtain ⟨_,b3⟩ := sum (a := at_) (b := Std.Usize.wrapping_mul (size_ f) (Slice.len rows)) (by omega)
         simp only [w1,bind_ok,lift] at run
         split at run
         · simp at run
         obtain ⟨_,_,run⟩ := step run
         simp only [r1,bind_ok] at run
         exact ⟨_,b3.trans (by omega),by simpa [replace,alloc.vec.Vec.with_capacity] using run⟩)
  unfold replace at run
  obtain ⟨s1,h1,run⟩ := step run
  obtain ⟨o1,h2,run⟩ := step run
  obtain ⟨o2,h3,run⟩ := step run
  obtain ⟨s2,h4,run⟩ := step run
  obtain ⟨o3,h5,run⟩ := step run
  obtain ⟨o4,h6,run⟩ := step run
  obtain ⟨s3,h7,run⟩ := step run
  obtain ⟨o5,h8,run⟩ := step run
  obtain ⟨o6,h9,run⟩ := step run
  obtain ⟨n,h10,run⟩ := step run
  obtain ⟨o7,h11,run⟩ := step run
  obtain rfl : o7 = out := by simpa using run
  have cut : octets table1.val = raw [(4,0),(4,32),(4,32+starts.length)] ++
      (raw [(4,32+starts.length+m.length),(4,count),(4,k)] ++ ((raw [(4,0),(4,0)] ++ starts) ++
        (m ++ (old ++ pad (32+starts.length+m.length+old.length))))) := by
    rw [was,laid]; simp [raw]
  have t1 : octets s1.val = raw [(4,0),(4,32),(4,32+starts.length)] := by
    rw [upto h1,octets,List.map_take]
    change (octets table1.val).take 12 = _
    rw [cut]; exact List.take_left' (by simp [raw])
  have t2 : octets s2.val = raw [(4,0),(4,0)] ++ starts := by
    rw [between h4,octets,List.map_drop,List.map_take,place]
    change ((octets table1.val).take (32+starts.length)).drop 24 = _
    rw [cut,← List.append_assoc,← List.append_assoc,List.take_left' (by simp [raw]; omega),]
    exact List.drop_left' (by simp [raw])
  have t3 : octets s3.val = old ++ pad (32+starts.length+m.length+old.length) := by
    rw [since h7,octets,List.map_drop,pool]
    change (octets table1.val).drop _ = _
    rw [cut,← List.append_assoc,← List.append_assoc,← List.append_assoc]
    exact List.drop_left' (by simp [raw]; omega)
  have cast_ {x : Std.Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  have listed : (Array.to_slice (Array.make 3#usize [UScalar.cast .U32 b,UScalar.cast .U32 (Slice.len rows),code f])).val =
      [UScalar.cast .U32 b,UScalar.cast .U32 (Slice.len rows),code f] := rfl
  have e3 := put_fields h3
  rw [listed] at e3
  simp only [List.map_cons,List.map_nil,cast_ (x := b) (by omega),cast_ (x := Slice.len rows) (by omega),hb,rows_,r2] at e3
  have e2 : octets o1.val = octets s1.val := by rw [append h2]; rfl
  have e5 : octets o3.val = octets o2.val ++ octets s2.val := by rw [append h5]; simp
  have l3 : o3.val.length = 32 + starts.length := by
    have := congrArg List.length e5
    rw [e3,e2,t1,t2] at this
    simpa [raw,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using this
  have room := b.hBounds
  obtain ⟨m',made,e6⟩ := put_imports all (by
    have : b.val ≤ Std.Usize.max := by scalar_tac
    omega) h6
  have pairs : (places rows.val named).length = rows.val.length := by simp [places,all.length_eq]
  have lm := importBytes_length (known f) made
  rw [pairs] at lm
  have e8 : octets o5.val = octets o4.val ++ octets s3.val := by rw [append h8]; simp
  have e9 : octets o6.val = octets o5.val ++ octets names.val := by rw [append h9]; simp
  refine ⟨m',made,?_⟩
  have all_ : octets o6.val = raw [(4,0),(4,32),(4,32+starts.length),(4,32+starts.length+m'.length),(4,rows.val.length),
      (4,kind f),(4,0),(4,0)] ++ starts ++ m' ++ (old ++ pad (32+starts.length+m.length+old.length) ++ octets names.val) := by
    rw [e9,e8,e6,e5,e3,e2,t1,t2,t3,lm]
    simp [raw]
  have long := congrArg List.length all_
  rw [padded h10 h11,all_,laid]
  congr 2
  simp only [octets,List.length_map,List.length_append,raw_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at long ⊢
  omega

#print axioms replace_imports

end MachoChainWhole
