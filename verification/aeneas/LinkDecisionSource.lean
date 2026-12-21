import LinkDecisionPolicy
import LinkFieldProgram

/-! Realize each captured section by typed input and output slices,
a file span and an explicit window table. Only fields read on this
path are constrained. The dispatcher theorem also applies to other
representations, including regular windows and nonzero body offsets. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result Relr.Elf
open PatchPolicy.bald_input_patch_spans

theorem before {old host} : memory (Field.buffer old host) = bytes old := by
  rw [← Field.buffer_bytes (b := old) (fits := host)]
  funext i
  simp only [memory,octets,Field.memory,List.getElem?_map]

private def region (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

private theorem extent {n : Nat} (fits : n ≤ Std.Usize.max) : (region n).val = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.Usize_numBits_eq,h] at fits <;> omega

private def encode (r : Window) : PatchWindow := ⟨index r.start,index r.stop⟩

private theorem decode {ws : List Window} {n pos} (lim : n ≤ Std.Usize.max)
    (checked : valid n pos ws) :
    (ws.map encode).map (fun w => Window.mk w.start.val w.end.val) = ws := by
  induction ws generalizing pos with
  | nil => rfl
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
    rw [List.map_cons,List.map_cons,ih checked.2]
    simp only [encode,value (show w.start ≤ Std.Usize.max by omega),
      value (show w.stop ≤ Std.Usize.max by omega)]

private theorem input {xs : List Nat} {small} (oct : ∀ x ∈ xs, x < 256) :
    octets (Slice.from (xs.map Field.byte) small) = xs := by
  simp only [octets,Slice.from_val,List.map_map]
  apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
  intro x mem
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (oct _ mem)]

theorem realize {old : ByteArray} (host : old.size ≤ Std.Usize.max)
    {s : Decision.Source} (size : s.copy.base + s.copy.input.length ≤ old.size)
    (sorted : valid s.copy.input.length 0 s.copy.windows)
    (oct : ∀ x ∈ s.copy.input, x < 256) (small : s.copy.windows.length ≤ Std.Usize.max) :
    ∃ p n, Ready p n ∧ p.prior = Field.buffer old host ∧ p.source n = s := by
  let c := s.copy
  have len : c.input.length ≤ Std.Usize.max := by unfold c; omega
  have off : c.base ≤ Std.Usize.max := by unfold c; omega
  let data := Slice.from (c.input.map Field.byte) (by simpa using len)
  let table := Slice.from (c.windows.map encode) (by simpa using small)
  let n := table.len
  let p : Request := ⟨.Explicit table,
    ⟨0#u64,0#u64,true,false,s.executable,⟨0#usize,index c.input.length⟩,
      none,true,false,.Output⟩,data,⟨region c.base,region c.input.length⟩,Field.buffer old host⟩
  have read : octets data = c.input := input oct
  have src : p.source n = s := by
    have view : windows n p.view = c.windows := by
      simp only [p,windows,table,Slice.from_val]
      exact decode len sorted
    simp only [Request.source,Job.copy,Request.job,view]
    simp only [p,part_bytes,extent off,value len,read]
    simp [c]
  refine ⟨p,n,⟨?_,?_,?_⟩,rfl,src⟩
  · simp only [p,union.WindowView.impl.len,n]
  · have prior : (octets (Field.buffer old host)).length = old.size := by
      rw [octets,List.length_map,Field.buffer_size]
    simp [Request.available,p,extent len,extent off,value len,prior,read,c,size]
  · change valid (p.source n).copy.input.length 0 (p.source n).copy.windows
    rwa [src]

end LinkPatch.Scan
#print axioms LinkPatch.Scan.realize
