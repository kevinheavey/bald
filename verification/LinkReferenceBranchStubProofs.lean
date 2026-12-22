import LinkReferenceBranchStub

/-! Recover all 64 address bits from the four immediate fields used
by each indirect jump. In particular the top bit need not be zero. -/
namespace LinkReference.Arch.BranchStub

theorem power_roundtrip (x : Nat) (fits : x < 2^64) :
    let ws := powerWords x
    powerTarget ws[0]! ws[1]! ws[3]! ws[4]! = x := by
  simp [powerWords,powerTarget]
  omega

theorem loong_roundtrip (x : Nat) (fits : x < 2^64) :
    let ws := loongWords x
    loongTarget ws[0]! ws[1]! ws[2]! ws[3]! = x := by
  simp [loongWords,loongTarget]
  omega

end LinkReference.Arch.BranchStub
