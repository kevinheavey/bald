import WidthDispatch

open Aeneas Aeneas.Std Result width
namespace Wasm.Width

theorem imported (s : Bytes) (count : Std.U8) (fs : List Import) (memory : Names) (flags : Std.U8)
    (tail : Octets) (eq : s.val = count :: imports fs memory flags tail)
    (room : fs.length < count.val) (lo : count.val < 128) (short : flags.val < 128) :
    imported_memory64 s = ok (.Ok (wide flags)) := by
  obtain ⟨len,idx⟩ := first s _ _ eq
  have start : 1#u8 ≤ count := by simp; omega
  have stop : count ≤ 127#u8 := by simp; omega
  obtain ⟨n,m,t,sub,dec,cut,bytes⟩ := afterCount s _ _ eq
  simp only [imported_memory64,ge_iff_le,ite_eq_left len,idx,bind_ok,ite_eq_left start,ite_eq_left stop,
    sub,dec,cut]
  rcases dispatch t fs memory flags tail bytes with none | ⟨v,hit,rest⟩
  · unfold prefixTest clang at none
    obtain ⟨k,u,read,e,h⟩ := small ⟨s,0#usize⟩ count _ (eq ▸ beginRead s) lo
    simp only [none,bind_ok,Reader.new,read,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact fallback fs memory flags tail u 0#u32 k (by simp [e,room]) h short
  · unfold prefixTest clang at hit
    obtain ⟨positive,get⟩ := first v _ _ rest
    simp only [hit,bind_ok,ite_eq_left positive,get,core.ops.bit.BitAndSharedU8.bitand,test8]

#print axioms imported

end Wasm.Width
