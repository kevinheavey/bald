import MergeWide
import MergeEnds

/-! A large string section is cut between two strings, so that several workers
can scan it. Their fragments together are a scan of the whole section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_parts
variable {σ : Type} [Foreign σ]

/-- These ranges cover the bytes from s to e, and each ends with a NUL. -/
def Adjoin (data : List Std.U8) : Nat → List (Nat × Nat) → Nat → Prop
  | s, [], e => s = e
  | s, p :: ps, e => p.1 = s ∧ p.1 < p.2 ∧ p.2 ≤ data.length ∧ data[p.2 - 1]? = some 0#u8 ∧ Adjoin data p.2 ps e

theorem Adjoin.push {data : List Std.U8} {t : Nat} (some_ : ∀ {s : Nat}, s < t → t ≤ data.length ∧ data[t - 1]? = some 0#u8) :
    ∀ {ps : List (Nat × Nat)} {s m : Nat}, Adjoin data s ps m → m < t → Adjoin data s (ps ++ [(m,t)]) t
  | [], s, m, h, lt => by
    obtain rfl : s = m := h
    exact ⟨rfl,lt,(some_ lt).1,(some_ lt).2,rfl⟩
  | _ :: ps, _, _, h, lt => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,Adjoin.push some_ h.2.2.2.2 lt⟩

def span (r : core.ops.range.Range Std.Usize) : Nat × Nat := (r.start.val,r.end.val)

theorem cut_sound (strings : Slice Std.U8) (part : Std.Usize) (some_ : 0 < part.val)
    (room : strings.val.length + part.val ≤ Std.Usize.max)
    (ends : strings.val ≠ [] → strings.val[strings.val.length - 1]? = some 0#u8) :
    Ends (cut strings part) fun ps => Adjoin strings.val 0 (ps.val.map span) strings.val.length := by
  unfold cut
  obtain ⟨n,quotient,vn⟩ := UScalar.div_spec (Slice.len strings) (y := part) (by omega)
  have less : n.val ≤ strings.val.length := by rw [vn]; simpa using Nat.div_le_self strings.val.length part.val
  refine Ends.step (mid := fun q => q = n) ⟨n,quotient,rfl⟩ fun q eq => ?_
  subst eq
  obtain ⟨n1,added,wrapped,_⟩ := Straight.plusSize q 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  simp only [added,wrapped,lift,bind_ok]
  unfold cut_loop
  refine Ends.loops (fun x : alloc.vec.Vec (core.ops.range.Range Std.Usize) × Std.Usize => x.2.val ≤ strings.val.length ∧
      Adjoin strings.val 0 (x.1.val.map span) x.2.val ∧ x.1.val.length ≤ x.2.val) (fun x => strings.val.length - x.2.val) ?_
    ⟨Nat.zero_le _,by simp [alloc.vec.Vec.with_capacity,Adjoin],by simp [alloc.vec.Vec.with_capacity]⟩
  rintro ⟨parts,start⟩ ⟨inside,runs,few⟩
  dsimp only at inside runs few ⊢
  unfold cut_loop.body
  dsimp only
  split
  swap
  · rename_i past
    refine Ends.ret ?_
    have : start.val = strings.val.length := by
      have : ¬start.val < strings.val.length := by simpa [UScalar.lt_equiv] using past
      omega
    dsimp only
    rw [← this]
    exact runs
  rename_i before
  have before : start.val < strings.val.length := by simpa [UScalar.lt_equiv] using before
  obtain ⟨from_,run,wraps,sum⟩ := Straight.plusSize start part (by omega)
  simp only [run,wraps,lift,bind_ok]
  have done_ (e : Std.Usize) (lt : start.val < e.val) (le : e.val ≤ strings.val.length) (nul : strings.val[e.val - 1]? = some 0#u8) :
      ∀ w, alloc.vec.Vec.push parts ⟨start,e⟩ = ok w → (e.val ≤ strings.val.length ∧ Adjoin strings.val 0 (w.val.map span) e.val ∧
        w.val.length ≤ e.val) ∧ strings.val.length - e.val < strings.val.length - start.val := by
    intro w put_
    refine ⟨⟨le,?_,?_⟩,by omega⟩
    · rw [pushed w put_,List.map_append]
      exact Adjoin.push (fun _ => ⟨le,nul⟩) runs lt
    · rw [pushed w put_,List.length_append]
      simp only [List.length_cons,List.length_nil]
      omega
  have fits : parts.val.length < Std.Usize.max := by omega
  have last : strings.val ≠ [] := by intro h; rw [h] at before; simp at before
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases near : from_.val ≤ strings.length
  swap
  · simp only [near,ite_false,bind_ok,core.option.Option.and_then,core.option.Option.map_or]
    exact (push_returns fits).step fun w put_ => Ends.ret (done_ strings.len (by simpa using before) (by simp) (by simpa using ends last) w put_)
  simp only [near,ite_true,bind_ok,core.option.Option.and_then,cut.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8OptionUsize.call_once,memchr_1.memchr.memchr]
  have rest : (strings.drop from_).val = strings.val.drop from_.val := by simp [Slice.drop]
  generalize strings.drop from_ = after at rest ⊢
  by_cases hit : after.val.findIdx (· == 0#u8) < after.val.length
  swap
  · simp only [hit,_root_.dite_false,bind_ok,core.option.Option.map_or]
    exact (push_returns fits).step fun w put_ => Ends.ret (done_ strings.len (by simpa using before) (by simp) (by simpa using ends last) w put_)
  simp only [hit,_root_.dite_true,bind_ok,core.option.Option.map_or]
  generalize pos : Usize.ofNatCore (after.val.findIdx (· == 0#u8)) _ = nul
  have pos : nul.val = after.val.findIdx (· == 0#u8) := by rw [← pos]; rfl
  have zero : after.val[nul.val]? = some 0#u8 := by
    rw [pos,List.getElem?_eq_getElem hit]
    have := List.findIdx_getElem (w := hit)
    simpa using this
  rw [← pos] at hit
  have long : after.val.length = strings.val.length - from_.val := by rw [rest,List.length_drop]
  obtain ⟨b,run2,wraps2,sum2⟩ := Straight.plusSize from_ nul (by omega)
  obtain ⟨c,run3,wraps3,sum3⟩ := Straight.plusSize b 1#usize (by have : (1#usize : Std.Usize).val = 1 := rfl; omega)
  have call : cut.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once (start,part) nul = ok c := by
    unfold cut.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
    dsimp only [uncurry]
    simp only [run,wraps,run2,wraps2,run3,wraps3,lift,bind_ok]
  simp only [call,bind_ok]
  have one : (1#usize : Std.Usize).val = 1 := rfl
  refine (push_returns fits).step fun w put_ => Ends.ret (done_ c (by omega) (by omega) ?_ w put_)
  rw [rest,List.getElem?_drop] at zero
  rw [show c.val - 1 = from_.val + nul.val by omega]
  exact zero

theorem start_join (a b : List FragStage) : ∀ k, startOf (a ++ b) (a.length + k) = startOf a a.length + startOf b k
  | 0 => by rw [Nat.add_zero,start_append a b _ (le_refl _)]; rfl
  | k+1 => by
    rw [← Nat.add_assoc]
    simp only [startOf]
    rw [start_join a b k,List.getElem?_append_right (by omega),show a.length + k - a.length = k by omega]
    omega

/-- A scan of the next bytes goes on where this one ends. -/
theorem join {data : List Std.U8} {hash2 : Bool} {a b : List FragStage} {s n : Nat} (inside : s + n ≤ data.length)
    (one : Cut data true 1 hash2 a s) (two : Cut ((data.drop s).take n) true 1 hash2 b n) : Cut data true 1 hash2 (a ++ b) (s + n) := by
  refine ⟨by rw [List.length_append,start_join,one.total,two.total],fun k f at_ => ?_⟩
  by_cases lt : k < a.length
  · rw [List.getElem?_append_left lt] at at_
    rw [start_append a b k (by omega)]
    exact one.pieces k f at_
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp lt)
  rw [List.getElem?_append_right (by omega),show a.length + j - a.length = j by omega] at at_
  rw [start_join,one.total]
  obtain ⟨piece,hashed⟩ := two.pieces j f at_
  have fits := piece.inside
  rw [List.length_take,List.length_drop] at fits
  have same (i : Nat) (lt : i < n) : ((data.drop s).take n)[i]? = data[s + i]? := by
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
  have zero (i : Nat) (lt : i < n) : zeroAt ((data.drop s).take n) 1 i ↔ zeroAt data 1 (s + i) := by
    unfold zeroAt
    refine forall₂_congr fun j small => ?_
    rw [same _ (by omega),Nat.add_assoc]
  have some_ := piece.some_
  have shape := piece.shape
  rw [ite_eq_left rfl] at shape
  refine ⟨⟨some_,by omega,Nat.mod_one _,Nat.mod_one _,?_⟩,?_⟩
  · rw [ite_eq_left rfl]
    refine ⟨?_,fun i lo hi _ bad => ?_⟩
    · have := (zero _ (by omega)).mp shape.1
      rwa [show s + startOf b j + f.len.val - 1 = s + (startOf b j + f.len.val - 1) by omega]
    · refine shape.2 (i - s) (by omega) (by omega) (Nat.mod_one _) ((zero _ (by omega)).mpr ?_)
      rwa [show s + (i - s) = i by omega]
  · have : ((data.drop s).take n |>.drop (startOf b j)).take f.len.val = (data.drop (s + startOf b j)).take f.len.val := by
      rw [List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left (by omega)]
    rwa [this] at hashed

/-- The scans of all parts, one after another, are a scan of the section. -/
theorem whole {data : List Std.U8} {hash2 : Bool} : ∀ {ps : List (Nat × Nat)} {scans : List (List FragStage)} {a : List FragStage} {s e : Nat},
    Adjoin data s ps e → List.Forall₂ (fun p st => Cut ((data.drop p.1).take (p.2 - p.1)) true 1 hash2 st (p.2 - p.1)) ps scans →
    Cut data true 1 hash2 a s → Cut data true 1 hash2 (a ++ scans.flatten) e
  | [], _, a, s, e, runs, .nil, h => by
    obtain rfl : s = e := runs
    simpa using h
  | p :: ps, _, a, s, e, runs, .cons (l₂ := scans) (b := st) one rest, h => by
    obtain ⟨rfl,lt,le,_,runs⟩ := runs
    have := join (by omega) h one
    rw [show p.1 + (p.2 - p.1) = p.2 by omega] at this
    rw [List.flatten_cons,← List.append_assoc]
    exact whole runs rest this

/-- Each part may be scanned as a section is (`split_sound`), since it ends with a NUL. -/
theorem part_ends {data : List Std.U8} : ∀ {ps : List (Nat × Nat)} {s e : Nat}, Adjoin data s ps e → ∀ p ∈ ps,
    0 < ((data.drop p.1).take (p.2 - p.1)).length ∧
      zeroAt ((data.drop p.1).take (p.2 - p.1)) 1 (((data.drop p.1).take (p.2 - p.1)).length - 1)
  | q :: ps, s, e, runs, p, mp => by
    obtain ⟨_,lt,le,nul,runs⟩ := runs
    rcases List.mem_cons.mp mp with rfl | mp
    · have len : ((data.drop p.1).take (p.2 - p.1)).length = p.2 - p.1 := by rw [List.length_take,List.length_drop]; omega
      refine ⟨by omega,fun j small => ?_⟩
      rw [len,List.getElem?_take_of_lt (by omega),List.getElem?_drop,show p.1 + (p.2 - p.1 - 1 + j) = p.2 - 1 by omega]
      exact nul
    · exact part_ends runs p mp

#print axioms cut_sound
#print axioms whole
#print axioms part_ends
end bald_layout_bin_merge_dedup
