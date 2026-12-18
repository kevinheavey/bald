import DynPltBits
import DynPltArchRust
import ElfSparc64
import IteratorIndex

/-! SPARC V9's small entries have an index and branch, while large
entries recover the data slot relative to the address of the call. -/
open Aeneas Aeneas.Std Result bald_elf_sparc64
namespace Relr.Dynamic.PltArch.Extracted
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem plus4 (e : Std.U64) (room : e.val + 4 < 2^64) :
    ∃ v, e + 4#u64 = ok v ∧ v.val = e.val + 4 := by
  obtain ⟨v,h,hv⟩ := Relr.Dynamic.Extracted.returned
    (U64.add_spec (x := e) (y := 4#u64) (by scalar_tac))
  exact ⟨v,h,hv⟩

theorem sparcSmall (plt pc : Std.U64) (room : pc.val + 4 < 2^64) :
    (do let a ← small_plt_entry plt pc
        ok ((a.val.take 2).map fun i => (i.val : Int))) = ok (Rust.sparc plt.val pc.val) := by
  obtain ⟨c,h,hc⟩ := plus4 pc room
  let d := core.num.U64.wrapping_sub pc plt
  let p := core.num.U64.wrapping_add plt 32#u64
  let b := core.num.U64.wrapping_sub p c
  let q : Std.U64 := ⟨b.bv >>> 2⟩
  have shift : b >>> 2#i32 = ok q := rfl
  have hq : q.val = b.val / 4 := right b 2
  have hp : p.val = (plt.val + 32) % 2^64 := by
    simp [p,core.num.U64.wrapping_add_val_eq,Std.U64.size,Std.U64.numBits]
  have hd : d.val = (pc.val + (2^64 - plt.val)) % 2^64 := by
    simp [d,core.num.U64.wrapping_sub_val_eq,Std.U64.size,Std.U64.numBits]
  have hb : b.val = (p.val + (2^64 - c.val)) % 2^64 := by
    simp [b,core.num.U64.wrapping_sub_val_eq,Std.U64.size,Std.U64.numBits]
  have bound : plt.val < 2^64 := plt.bv.isLt
  let x := UScalar.cast .U32 d &&& 4194303#u32
  let y := UScalar.cast .U32 q &&& 524287#u32
  have hx : x.val = d.val % 4194304 := low32 d 22 (by decide)
  have hy : y.val = q.val % 524288 := low32 q 19 (by decide)
  simp only [small_plt_entry,bald_elf_sparc64_plt.PLT_ENTRY_SIZE,h,bind_ok,lift]
  unfold b p at shift
  simp only [shift,bind_ok]
  change ok [((50331648 ||| x.val : Nat) : Int),((812122112 ||| y.val : Nat) : Int)] = _
  rw [insertLow 22 _ _ (by decide) (by omega),insertLow 19 _ _ (by decide) (by omega)]
  simp only [Rust.sparc,ok.injEq,List.cons.injEq,and_true]
  constructor <;> omega

theorem sparcLarge (pc data : Std.U64) (room : pc.val + 4 < 2^64) :
    (do let a ← large_plt_entry pc data
        ok (a.val[3]?.map fun i => (i.val : Int))) = ok (some (Rust.large pc.val data.val)) := by
  obtain ⟨c,h,hc⟩ := plus4 pc room
  let d := core.num.U64.wrapping_sub data c
  have hd : d.val = (data.val + (2^64 - c.val)) % 2^64 := by
    simp [d,core.num.U64.wrapping_sub_val_eq,Std.U64.size,Std.U64.numBits]
  let x := UScalar.cast .U32 d &&& 8191#u32
  have hx : x.val = d.val % 8192 := low32 d 13 (by decide)
  simp only [large_plt_entry,h,lift,bind_ok]
  change ok (some ((3260801024 ||| x.val : Nat) : Int)) = _
  rw [insertLow 13 _ _ (by decide) (by omega)]
  simp only [Rust.large,ok.injEq,Option.some.injEq]
  omega

#print axioms sparcSmall
#print axioms sparcLarge
end Relr.Dynamic.PltArch.Extracted
