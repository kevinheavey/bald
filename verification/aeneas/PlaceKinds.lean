import PartialLoop
import StaysPut

/-! Which old places a section of a changed object may take. The loader zeroes some places, protects some once it has
relocated them, and runs or only reads others, so the kinds must not mix. -/
open Aeneas Aeneas.Std Result bald_elf_replace_own
namespace PlaceKinds

inductive Kind
  | code | constants | relocated | data | patched | zeroed

def Kind.index : Kind → Nat
  | .code => 0 | .constants => 1 | .relocated => 2 | .data => 3 | .patched => 4 | .zeroed => 5

/-- `.data.rel.ro` -/
def relro : List Std.U8 := [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]

/-- `bits` are the section's flags: 1 to write it, 4 to run it, 1024 for one copy in each thread. An image that
is `guarded` has room for new data that the loader protects. -/
def kinds (nobits zeroed guarded : Bool) (bits : Std.U64) (called : List Std.U8) : List Kind :=
  if nobits then (if bits &&& 1028#u64 = 0#u64 ∧ bits &&& 1#u64 ≠ 0#u64 then [.zeroed] else [])
  else if zeroed then []
  else if bits &&& 4#u64 ≠ 0#u64 then [.code]
  else if bits &&& 1#u64 = 0#u64 then [.constants]
  else if relro.isPrefixOf called then (if guarded then [.relocated] else [.relocated,.patched])
  else [.data,.patched]

local macro "same% " : term => `(by simp [CODE,CONSTANTS,RELOCATED,DATA,PATCHED,ZEROED,Kind.index,Array.make,Std.Array.empty])

/-- **The kinds of place for a section.** What has no bytes in the file goes only where the loader writes zeros. A `.bss` with
bytes has no old place. What the loader protects once relocated takes a place among a patch's data, which stays writable, only if the
image has no protected room for it. -/
theorem kinds_exact (c : bald_elf_replace_elf.Section) (called : Slice Std.U8) (zeroed guarded : Bool) :
    ∃ r, bald_elf_replace_own.kinds c called zeroed guarded = ok r ∧
      r.val.map (·.val) = (kinds (c.kind = 8#u32) zeroed guarded c.flags called.val).map Kind.index := by
  have nobits : bald_elf_types.SHT_NOBITS = 8#u32 := by unfold bald_elf_types.SHT_NOBITS; rfl
  have tls : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rfl
  have both : (1024#u64 ||| 4#u64 : Std.U64) = 1028#u64 := by decide
  have prefix_ : (relro.map UScalar.val).isPrefixOf (called.val.map UScalar.val) = relro.isPrefixOf called.val := by
    have inj : Function.Injective (UScalar.val : Std.U8 → Nat) := fun a b h => UScalar.eq_of_val_eq h
    rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,List.isPrefixOf_iff_prefix]
    refine ⟨fun h => ?_,fun h => h.map _⟩
    obtain ⟨l,is,eq⟩ := List.prefix_map_iff.mp h
    exact List.map_injective_iff.mpr inj eq ▸ is
  have starts : core.slice.Slice.starts_with core.cmp.PartialEqU8 called (Array.to_slice (Array.make 12#usize relro (by rfl))) =
      ok (relro.isPrefixOf called.val) := by
    rw [core.slice.Slice.starts_with_u8,← prefix_]; rfl
  unfold bald_elf_replace_own.kinds
  simp only [nobits,tls,StaysPut.write_flag,StaysPut.exec_flag,lift,bind_ok,both,bne_iff_ne]
  by_cases a : c.kind = 8#u32
  · by_cases b : c.flags &&& 1028#u64 = 0#u64 <;> by_cases d : c.flags &&& 1#u64 = 0#u64 <;>
      simp only [a,b,d,kinds,ite_true,ite_false,ne_eq,not_true_eq_false,not_false_eq_true,and_true,and_false,decide_true] <;>
      exact ⟨_,rfl,same%⟩
  · cases zeroed
    · by_cases b : c.flags &&& 4#u64 = 0#u64 <;> by_cases d : c.flags &&& 1#u64 = 0#u64 <;> cases e : relro.isPrefixOf called.val <;> cases guarded <;>
        simp only [a,b,d,e,kinds,ite_true,ite_false,ne_eq,not_true_eq_false,not_false_eq_true,decide_false,Bool.false_eq_true] <;>
        first
        | exact ⟨_,rfl,same%⟩
        | exact ⟨_,(Straight.pass (starts.trans (congrArg ok e)) _).trans rfl,same%⟩
    · simp only [a,kinds,ite_true,ite_false,decide_false,Bool.false_eq_true]
      exact ⟨_,rfl,same%⟩

/-- **Not both.** A section that is both written and run is refused, so one area has all permissions that a section needs. -/
theorem placeable_known (c : bald_elf_replace_elf.Section) (called : Slice Std.U8) (unchanged told : Bool) :
    PartialLoop.Gives (placeable c called unchanged told) fun r => ∀ zeroed, r = .Ok zeroed → c.flags &&& 1#u64 ≠ 0#u64 → c.flags &&& 4#u64 = 0#u64 := by
  have merge : bald_elf_types.SHF_MERGE = ok 16#u64 := by unfold bald_elf_types.SHF_MERGE; rfl
  have both : (4#u64 ||| 16#u64 : Std.U64) = 20#u64 := by decide
  have bits : c.flags &&& 20#u64 = 0#u64 → c.flags &&& 4#u64 = 0#u64 := by
    intro h
    have h := congrArg UScalar.bv h
    apply UScalar.eq_of_val_eq
    show (c.flags.bv &&& 4#64).toNat = 0
    have h : c.flags.bv &&& 20#64 = 0#64 := h
    rw [show (4#64 : BitVec 64) = 20#64 &&& 4#64 by decide,← BitVec.and_assoc,h]; rfl
  unfold placeable
  refine PartialLoop.Gives.step fun zeroed _ => ?_
  simp only [StaysPut.write_flag,StaysPut.exec_flag,merge,both,lift,bind_ok]
  repeat' first
    | refine PartialLoop.Gives.ret fun z ok_ w => ?_
    | refine PartialLoop.Gives.step fun _ _ => ?_
    | split
  all_goals first
    | (exfalso; cases ok_; done)
    | (simp_all; done)
    | (simp_all; rename_i h; exact bits (UScalar.eq_of_val_eq (by simpa using h)))

#print axioms kinds_exact
#print axioms placeable_known
end PlaceKinds
