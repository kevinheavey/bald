import WidthFeatures

/-! The fallback skips any number of function imports. It stops at the
first memory flags field, without consulting limits or later imports. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

def wide (b : Std.U8) := decide (b.val &&& 4 ≠ 0)

theorem test32 (n : Std.U32) (b : Std.U8) (eq : n.val = b.val) :
    (n &&& 4#u32 != 0#u32) = wide b := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,wide,decide_eq_true_eq]
  exact not_congr ⟨fun e => by simpa [eq] using congrArg UScalar.val e,
    fun h => UScalar.eq_of_val_eq (by simpa [eq] using h)⟩

structure Label where
  raw : Octets
  fits : raw.length < 128

def Label.bytes (v : Label) : Octets := size _ v.fits :: v.raw

structure Names where
  library : Label
  symbol : Label

def Names.row (ns : Names) (tag : Std.U8) (value : Std.U8) :=
  ns.library.bytes ++ ns.symbol.bytes ++ [tag,value]

structure Import where
  names : Names
  index : Std.U8
  small : index.val < 128

def Import.row (f : Import) := f.names.row 0#u8 f.index

theorem names (ns : Names) (kind b : Std.U8) (tail : Octets) (r : Reader)
    (input : Rest r (ns.row kind b ++ tail)) (short : b.val < 128) :
    ∃ (a c : Bytes) (r₁ r₂ r₃ r₄ : Reader) (n : Std.U32),
      r.blob = ok (.Ok a,r₁) ∧ r₁.blob = ok (.Ok c,r₂) ∧ r₂.byte = ok (.Ok kind,r₃) ∧
      r₃.u32 = ok (.Ok n,r₄) ∧ n.val = b.val ∧ Rest r₄ tail := by
  simp only [Names.row,List.append_assoc,List.cons_append,List.nil_append] at input
  obtain ⟨a,u,p,_,s⟩ := blob r (size _ ns.library.fits) ns.library.raw
    (ns.symbol.bytes ++ kind::b::tail) input (by simp [size]) (by simpa [size] using ns.library.fits)
  obtain ⟨c,v,q,_,t⟩ := blob u (size _ ns.symbol.fits) ns.symbol.raw (kind::b::tail) s
    (by simp [size]) (by simpa [size] using ns.symbol.fits)
  obtain ⟨w,x,z⟩ := byte v kind (b::tail) t
  obtain ⟨n,y,read,eq,rest⟩ := small w b tail z short
  exact ⟨a,c,u,v,w,y,n,p,q,x,read,eq,rest⟩

theorem fallback (fs : List Import) (memory : Names) (flags : Std.U8) (tail : Octets)
    (r : Reader) (i n : Std.U32) (room : i.val + fs.length < n.val)
    (input : Rest r (fs.flatMap Import.row ++ (memory.row 2#u8 flags ++ tail)))
    (short : flags.val < 128) :
    imported_memory64_loop0 ⟨i,n⟩ r = ok (.Ok (wide flags)) := by
  induction fs generalizing i r with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append] at input
    obtain ⟨j,_,next⟩ := nextIndex i n (by simpa using room)
    obtain ⟨_,_,_,_,_,_,k,p,q,x,read,eq,_⟩ := names memory _ _ tail _ input short
    rw [imported_memory64_loop0,loop.eq_def]
    simp only [imported_memory64_loop0.body,next,bind_ok,uncurry,p,q,x,
      core.result.Result.Insts.CoreOpsTry.branch,read,lift,test32 k flags eq]
    simp [UScalar.ofNatCore]
  | cons f fs ih =>
    rw [List.length_cons] at room
    rw [List.flatMap_cons,List.append_assoc] at input
    obtain ⟨j,inc,next⟩ := nextIndex i n (by omega)
    obtain ⟨_,_,_,_,_,s,_,p,q,x,read,_,rest⟩ := names f.names 0#u8 f.index _ _ input f.small
    have continueAt := ih s j (by omega) rest
    unfold imported_memory64_loop0 at continueAt
    rw [imported_memory64_loop0,loop.eq_def]
    simp only [imported_memory64_loop0.body,next,bind_ok,uncurry,p,q,x,
      core.result.Result.Insts.CoreOpsTry.branch,read]
    simp [UScalar.ofNatCore]
    exact continueAt

#print axioms test32
#print axioms names
#print axioms fallback

end Wasm.Width
