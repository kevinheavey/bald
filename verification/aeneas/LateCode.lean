import DelayRead
import ThunkFields

/-! **The code of delayed imports loads the DLL.** What `DelayCode` says of the thunks and resolvers is what the claim about PE links wants of the first
contents of a delayed slot (`Output.late`). -/
open Aeneas Aeneas.Std bald_pe_delay_import
open PeBytes (raw)
open PeLink.Tables (leBytes)
open PeLink.Meaning (Output Coded)
open DelayCode
open ThunkFields
namespace LateCode

private theorem tail : raw x86.TAIL_MERGE.val =
    [0x51, 0x52, 0x50, 0x68, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0x5a, 0x59, 0xff, 0xe0] := by
  unfold x86.TAIL_MERGE
  rfl

private theorem wide : raw x86.RESOLVER.val =
    [0x48, 0x89, 0x4c, 0x24, 0x08, 0x48, 0x89, 0x54, 0x24, 0x10, 0x4c, 0x89, 0x44, 0x24, 0x18, 0x4c, 0x89, 0x4c, 0x24, 0x20, 0x48, 0x83, 0xec,
    0x68, 0x66, 0x0f, 0x7f, 0x44, 0x24, 0x20, 0x66, 0x0f, 0x7f, 0x4c, 0x24, 0x30, 0x66, 0x0f, 0x7f, 0x54, 0x24, 0x40, 0x66, 0x0f, 0x7f, 0x5c,
    0x24, 0x50, 0x48, 0x8b, 0xd0, 0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0x66, 0x0f, 0x6f, 0x44, 0x24, 0x20, 0x66, 0x0f, 0x6f, 0x4c,
    0x24, 0x30, 0x66, 0x0f, 0x6f, 0x54, 0x24, 0x40, 0x66, 0x0f, 0x6f, 0x5c, 0x24, 0x50, 0x48, 0x8b, 0x4c, 0x24, 0x70, 0x48, 0x8b, 0x54, 0x24,
    0x78, 0x4c, 0x8b, 0x84, 0x24, 0x80, 0, 0, 0, 0x4c, 0x8b, 0x8c, 0x24, 0x88, 0, 0, 0, 0x48, 0x83, 0xc4, 0x68, 0xff, 0xe0] := by
  unfold x86.RESOLVER
  rfl

private theorem arm : raw arm64.RESOLVER.val =
    [0xfd, 0x7b, 0xb2, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xe0, 0x07, 0x01, 0xa9, 0xe2, 0x0f, 0x02, 0xa9, 0xe4, 0x17, 0x03, 0xa9, 0xe6, 0x1f, 0x04,
    0xa9, 0xe8, 0x2b, 0x00, 0xf9, 0xe0, 0x07, 0x03, 0xad, 0xe2, 0x0f, 0x04, 0xad, 0xe4, 0x17, 0x05, 0xad, 0xe6, 0x1f, 0x06, 0xad, 0xe1, 0x03,
    0x11, 0xaa, 0x00, 0x00, 0x00, 0x90, 0x00, 0x00, 0x00, 0x91, 0x02, 0x00, 0x00, 0x90, 0x42, 0x00, 0x00, 0x91, 0x40, 0x00, 0x3f, 0xd6, 0xf0,
    0x03, 0x00, 0xaa, 0xe6, 0x1f, 0x46, 0xad, 0xe4, 0x17, 0x45, 0xad, 0xe2, 0x0f, 0x44, 0xad, 0xe0, 0x07, 0x43, 0xad, 0xe8, 0x2b, 0x40, 0xf9,
    0xe6, 0x1f, 0x44, 0xa9, 0xe4, 0x17, 0x43, 0xa9, 0xe2, 0x0f, 0x42, 0xa9, 0xe0, 0x07, 0x41, 0xa9, 0xfd, 0x7b, 0xce, 0xa8, 0x00, 0x02, 0x1f,
    0xd6] := by
  unfold arm64.RESOLVER
  rfl

/-- The operands of the code, whose addresses are below 2 GiB. On i386 two of them are absolute, and move with the image. -/
structure Placed (machine : Machine) (x : Output) (slot a t row helper : Nat) : Prop where
  kind : x.view.machine = DelayRead.reference machine
  page : x.view.base%4096 = 0
  small : slot < 2^31 ∧ t < 2^31 ∧ row < 2^31 ∧ helper < 2^31
  moves : machine = .I386 → x.view.fixed = true ∨ x.relocations.contains (a+1) = true ∧ x.relocations.contains (t+4) = true

theorem late_ok {machine : Machine} {x : Output} {slot a t row helper : Nat} (sound : PeLink.Sound x.bytes x.view) (placed : Placed machine x slot a t row helper)
    (first : x.Points slot a) (thunk : Coded x a (thunkBytes machine x.view.base a slot t)) (thunk_fits : ThunkFits machine x.view.base a slot t)
    (resolver : Coded x t (resolverBytes machine x.view.base t row helper)) (resolver_fits : ResolverFits machine x.view.base t row helper) :
    x.late slot = some (row,helper) := by
  obtain ⟨machine_,page_,⟨s1,s2,s3,s4⟩,moves⟩ := placed
  cases machine with
  | I386 =>
    unfold resolverBytes at resolver
    dsimp only at resolver
    rw [tail] at resolver
    obtain ⟨absolute,to_resolver⟩ := thunk_fits
    obtain ⟨absolute',to_helper⟩ := resolver_fits
    have a1 := near_ok to_resolver (by omega)
    have a2 := near_ok to_helper (by omega)
    exact PeLink.Meaning.late_i386 sound machine_ first thunk resolver (by rfl) (by rfl) (by rfl) ⟨absolute,a1.1,absolute',a2.1⟩ (moves rfl)
      (by rw [a1.2]; push_cast; omega) (by rw [a2.2]; push_cast; omega)
  | Amd64 =>
    unfold resolverBytes at resolver
    dsimp only at resolver
    rw [wide] at resolver
    obtain ⟨to_slot,to_resolver⟩ := thunk_fits
    obtain ⟨to_row,to_helper⟩ := resolver_fits
    have a1 := near_ok to_slot (by omega)
    have a2 := near_ok to_resolver (by omega)
    have a3 := near_ok to_row (by omega)
    have a4 := near_ok to_helper (by omega)
    exact PeLink.Meaning.late_x64 sound machine_ first thunk resolver (by rfl) (by rfl) (by rfl) ⟨a1.1,a2.1,a3.1,a4.1⟩ (by rw [a1.2]; push_cast; omega)
      (by rw [a2.2]; push_cast; omega) (by rw [a3.2]; push_cast; omega) (by rw [a4.2]; push_cast; omega)
  | Arm64 =>
    unfold resolverBytes at resolver
    dsimp only at resolver
    rw [arm] at resolver
    obtain ⟨⟨t1,t2⟩,t3⟩ := thunk_fits
    obtain ⟨⟨r1,r2⟩,h1,h2⟩ := resolver_fits
    have a1 := page_ok (.inr (.inr (.inr rfl))) t1 (by omega)
    have a2 := offset_ok (.inr (.inr rfl)) t2 (by omega)
    have a3 := branch_ok t3 (by omega)
    have a4 := page_ok (.inl rfl) r1 (by omega)
    have a5 := offset_ok (.inl rfl) r2 (by omega)
    have a6 := page_ok (.inr (.inl rfl)) h1 (by omega)
    have a7 := offset_ok (.inr (.inl rfl)) h2 (by omega)
    exact PeLink.Meaning.late_arm64 sound machine_ page_ first thunk resolver (by rfl) (by rfl) (by rfl) ⟨⟨a1.1,a2.1,a3.1⟩,⟨a4.1,a5.1⟩,a6.1,a7.1⟩
      ⟨⟨a1.2.1,a2.2.1,a3.2.1⟩,⟨a4.2.1,a5.2.1⟩,a6.2.1,a7.2.1⟩ ⟨a1.2.2,a2.2.2⟩ (by rw [a3.2.2]; push_cast; omega) ⟨a4.2.2,a5.2.2⟩ ⟨a6.2.2,a7.2.2⟩

#print axioms late_ok
end LateCode
