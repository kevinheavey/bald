import WidthCompare

/-! One-byte feature counts and one-byte name lengths. The labels,
signs and any following bytes are unconstrained. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

structure Feature where
  sign : Std.U8
  label : Octets
  fits : label.length < 128

def size (n : Nat) (h : n < 128) : Std.U8 :=
  UScalar.ofNatCore n (by simp; omega)

def Feature.wire (f : Feature) : Octets :=
  f.sign :: size f.label.length f.fits :: f.label

def memoryLabel : Std.Array Std.U8 8#usize :=
  Std.Array.make 8#usize [109#u8,101#u8,109#u8,111#u8,114#u8,121#u8,54#u8,52#u8]

def enabled (f : Feature) : Bool :=
  decide (f.label = memoryLabel.val) && decide (f.sign = 43#u8)

theorem process (f : Feature) (tail : Octets) (r : Reader) (i n : Std.U32)
    (lt : i.val < n.val) (input : Rest r (f.wire ++ tail)) :
    ∃ (j : Std.U32) (s : Reader), j.val = i.val + 1 ∧ Rest s tail ∧
      MemberWidth.custom_loop.body false memoryLabel ⟨i,n⟩ r =
        ok (if enabled f then .done (.Ok (),true) else .cont (⟨j,n⟩,s)) := by
  obtain ⟨j,eq,next⟩ := nextIndex i n lt
  obtain ⟨u,sign,row⟩ := byte r f.sign (size f.label.length f.fits :: (f.label ++ tail)) input
  obtain ⟨v,s,read,vv,rest⟩ := blob u _ f.label tail row (by simp [size]) (by simpa [size] using f.fits)
  refine ⟨j,s,eq,rest,?_⟩
  simp only [MemberWidth.custom_loop.body,next,bind_ok,uncurry,sign,read,
    core.result.Result.Insts.CoreOpsTry.branch,compareArray,vv,enabled]
  split_ifs <;> simp_all

theorem scan (fs : List Feature) (tail : Octets) (i n : Std.U32) (r : Reader)
    (count : i.val + fs.length = n.val) (input : Rest r (fs.flatMap Feature.wire ++ tail)) :
    MemberWidth.custom_loop ⟨i,n⟩ false r memoryLabel = ok (.Ok (),fs.any enabled) := by
  induction fs generalizing i r with
  | nil =>
    have same : i = n := UScalar.eq_of_val_eq (by simpa using count)
    subst i
    rw [MemberWidth.custom_loop,loop.eq_def]
    simp [MemberWidth.custom_loop.body,endIndex,uncurry]
  | cons f fs ih =>
    rw [List.length_cons] at count
    rw [List.flatMap_cons,List.append_assoc] at input
    obtain ⟨j,s,nxt,rest,step⟩ := process f _ r i n (by omega) input
    rw [MemberWidth.custom_loop,loop.eq_def]
    cases found : enabled f
    · have more := ih j s (by omega) rest
      unfold MemberWidth.custom_loop at more
      simpa only [step,found,Bool.false_eq_true,ite_false,bind_ok,List.any_cons,Bool.false_or]
        using more
    · simp [step,found]

#print axioms process
#print axioms scan

end Wasm.Width
