import DynDirectory

/-! Preserve independent loader flags across link modes. DF_ORIGIN
and DF_1_ORIGIN are separate bits which the writer sets together. -/
namespace LinkReference.Dynamic

structure LoaderFlags where
  origin : Bool := false
  noDelete : Bool := false
  noOpen : Bool := false
  deriving DecidableEq

namespace LoaderFlags

def legacy (f : LoaderFlags) (now symbolic tls : Bool) : Nat :=
  (if f.origin then 1 else 0) + (if symbolic then 2 else 0) +
  (if now then 8 else 0) + (if tls then 16 else 0)

def modern (f : LoaderFlags) (now pie : Bool) : Nat :=
  (if now then 1 else 0) + (if f.noDelete then 8 else 0) + (if f.noOpen then 64 else 0) +
  (if f.origin then 128 else 0) + (if pie then 0x8000000 else 0)

def Matches (f : LoaderFlags) (d : Relr.Dynamic.DynDir) (pie : Bool) :=
  d.pie = pie ∧ d.noDelete = f.noDelete ∧ d.noOpen = f.noOpen ∧
    ((d.ts.lookup 30).getD 0).testBit 0 = f.origin ∧
    ((d.ts.lookup 0x6ffffffb).getD 0).testBit 7 = f.origin

instance (f d pie) : Decidable (Matches f d pie) := by unfold Matches; infer_instance

theorem legacyBits (f : LoaderFlags) (now symbolic tls : Bool) :
    let flags := f.legacy now symbolic tls
    flags.testBit 0 = f.origin ∧ flags.testBit 1 = symbolic ∧
      flags.testBit 3 = now ∧ flags.testBit 4 = tls := by
  obtain ⟨o,d,p⟩ := f
  cases o <;> cases d <;> cases p <;> cases now <;> cases symbolic <;> cases tls <;> decide

theorem modernBits (f : LoaderFlags) (now pie : Bool) :
    let flags := f.modern now pie
    flags.testBit 0 = now ∧ flags.testBit 3 = f.noDelete ∧ flags.testBit 6 = f.noOpen ∧
      flags.testBit 7 = f.origin ∧ flags.testBit 27 = pie ∧ flags &&& 0x80000c9 = flags := by
  obtain ⟨o,d,p⟩ := f
  cases o <;> cases d <;> cases p <;> cases now <;> cases pie <;> decide

end LoaderFlags
end LinkReference.Dynamic
