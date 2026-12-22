import StubBytes
import ValidateTlsSlots

/-! The TLS descriptor resolver stub is `endbr64`, `push link_map(%rip)`,
`jmp *resolver(%rip)`. It is accepted exactly when its opcodes match and
both unwrapped displacements reach their words. -/
open Aeneas Aeneas.Std Result bald_validate_tls_slots
namespace ResolverStub

set_option linter.unusedSimpArgs false

theorem known (o : Option Std.U64) (z : Std.U64) :
    core.option.PartialEqOption.eq core.cmp.PartialEqU64 o (some z) = ok (decide (o = some z)) := by
  cases o with
  | none => simp [core.option.PartialEqOption.eq]
  | some y =>
    simp only [core.option.PartialEqOption.eq,Option.some.injEq]

theorem rip_value (code : Slice Std.U8) (place : Std.U64) (h : 4 ≤ code.val.length)
    (fits : place.val + 4 ≤ Std.U64.max) :
    ∃ o, rip code place = ok o ∧
      ∀ z, o = some z ↔ (place.val : Int) + 4 + Stub.signed (code.val.take 4) = z.val := by
  obtain ⟨r,a,run,copy,bytes⟩ := Stub.loads code h
  rcases Stub.add place 4#u64 with ⟨_,big⟩|⟨next,add,value,_⟩
  · have big' : Std.U64.max < place.val + 4 := big
    omega
  have value' : next.val = place.val + 4 := value
  refine ⟨Std.U64.checked_add_signed next (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)),?_,?_⟩
  · unfold rip
    simp only [core.slice.index.Slice.index,run,bind_ok,copy,core.result.Result.ok,
      core.option.Try.branch,lift,add]
  · intro z
    rw [Stub.reaches,core.convert.num.FromI64I32.from_val_eq,Stub.offset32,bytes,value']
    push_cast
    rfl

/-- The opcodes around the two displacements. -/
def Opcodes (b : List Std.U8) : Prop :=
  b.length = 16 ∧ Stub.field b 0 6 = [243#u8,15#u8,30#u8,250#u8,255#u8,53#u8] ∧
    Stub.field b 10 2 = [255#u8,37#u8]

open Classical in
theorem accepted (b : Slice Std.U8) (address header got : Std.U64) :
    resolver_stub b address header got =
      ok (decide (Opcodes b.val ∧ address.val + 16 ≤ Std.U64.max ∧ header.val + 8 ≤ Std.U64.max ∧
        (address.val : Int) + 10 + Stub.signed (Stub.field b.val 6 4) = header.val + 8 ∧
        (address.val : Int) + 16 + Stub.signed (Stub.field b.val 12 4) = got.val)) := by
  unfold resolver_stub Opcodes
  rcases Stub.add address 16#u64 with ⟨a16,big⟩|⟨_,a16,_,fits⟩
  · have no : ¬ address.val + 16 ≤ Std.U64.max := Nat.not_le.mpr big
    simp [a16,lift,core.option.Option.is_some,no]
  rcases Stub.add header 8#u64 with ⟨h8,big⟩|⟨_,h8,_,fits8⟩
  · have no : ¬ header.val + 8 ≤ Std.U64.max := Nat.not_le.mpr big
    simp [a16,h8,lift,core.option.Option.is_some,no]
  have fits' : address.val + 16 ≤ Std.U64.max := fits
  have fits8' : header.val + 8 ≤ Std.U64.max := fits8
  by_cases len : b.val.length = 16
  case neg =>
    have no : ¬ Slice.len b = 16#usize := fun e => len (by
      have := congrArg UScalar.val e; simpa using this)
    simp [a16,h8,lift,core.option.Option.is_some,no,len]
  have yes : Slice.len b = 16#usize := UScalar.eq_of_val_eq (by simpa using len)
  obtain ⟨six,run6,bytes6⟩ := Stub.head b 6#usize (by simp; omega)
  obtain ⟨s1,runs1,bytes1⟩ := Stub.tail b 6#usize (by simp; omega)
  obtain ⟨s2,runs2,bytes2⟩ := Stub.middle b 10#usize 12#usize (by simp) (by simp; omega)
  obtain ⟨s3,runs3,bytes3⟩ := Stub.tail b 12#usize (by simp; omega)
  have bytes6' : six.val = Stub.field b.val 0 6 := bytes6
  have bytes1' : s1.val = b.val.drop 6 := bytes1
  have bytes2' : s2.val = Stub.field b.val 10 2 := bytes2
  have bytes3' : s3.val = b.val.drop 12 := bytes3
  obtain ⟨p,addp,wrapp,valp⟩ := Straight.plus64 address 6#u64 (by change address.val + 6 ≤ _; omega)
  obtain ⟨q,addq,wrapq,valq⟩ := Straight.plus64 address 12#u64 (by change address.val + 12 ≤ _; omega)
  obtain ⟨w,addw,wrapw,valw⟩ := Straight.plus64 header 8#u64 fits8'
  have valp' : p.val = address.val + 6 := valp
  have valq' : q.val = address.val + 12 := valq
  have valw' : w.val = header.val + 8 := valw
  obtain ⟨o2,rip2,is2⟩ := rip_value s1 p (by rw [bytes1',List.length_drop]; omega) (by omega)
  obtain ⟨o3,rip3,is3⟩ := rip_value s3 q (by rw [bytes3',List.length_drop]; omega) (by omega)
  have push : o2 = some w ↔
      (address.val : Int) + 10 + Stub.signed (Stub.field b.val 6 4) = header.val + 8 := by
    rw [is2,bytes1',valp',valw',← Stub.field.eq_def]; push_cast; omega
  have jump : o3 = some got ↔
      (address.val : Int) + 16 + Stub.signed (Stub.field b.val 12 4) = got.val := by
    rw [is3,bytes3',valq',← Stub.field.eq_def]; push_cast; omega
  simp only [a16,h8,lift,bind_ok,core.option.Option.is_some,ite_true,yes,core.slice.index.Slice.index,
    run6,runs1,runs2,runs3,Stub.equal,bytes6',bytes2',Array.make_val,addp,wrapp,addq,wrapq,addw,wrapw,
    rip2,rip3,known,push,jump,len,fits',fits8',true_and]
  by_cases op : Stub.field b.val 0 6 = [243#u8,15#u8,30#u8,250#u8,255#u8,53#u8] <;>
  by_cases op' : Stub.field b.val 10 2 = [255#u8,37#u8] <;>
  by_cases near : (address.val : Int) + 10 + Stub.signed (Stub.field b.val 6 4) = header.val + 8 <;>
    simp [op,op',near]

#print axioms accepted
end ResolverStub
