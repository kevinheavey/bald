import LayoutDynGot
/-! A table of the GOT with thread-local words. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_got
namespace GotSizesCases

/-- The records for an offset, a pair and the module of a program that the loader starts. It finds the first two names. -/
def GotThreadRecords : Option Nat :=
  match (count_tls_relocations uses ⟨⟨[]⟩,none,.from [(.TpOff (target 0),0#u64),(.TlsIndex (target 1),8#u64),(.TlsLdIndex,24#u64)] (by simp; scalar_tac),32#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
      false true ()).match with
  | .ok n => some n.val
  | _ => none
where
  target (n : Nat) : bald_got_key.GotTarget := .Global ⟨BitVec.ofNat 32 n⟩
  uses : core.ops.function.Fn Unit bald_got_key.GotTarget Bool :=
    let once : core.ops.function.FnOnce Unit bald_got_key.GotTarget Bool := ⟨fun _ _ => ok true⟩
    ⟨⟨once,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩

end GotSizesCases
