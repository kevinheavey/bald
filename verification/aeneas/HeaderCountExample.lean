import HeaderCount

/-! The program headers of a PIE besides its LOADs. -/
open Aeneas Aeneas.Std Result bald_layout_segments
open Relr.Dynamic.Headers (Features)
namespace HeaderCountExample

/-- A PIE with a loader, one run of notes with processor features, thread-local data, unwind records and RELRO. -/
def features : Features := { lld := false, interp := true, dynamic := true, tls := true, notes := 1, property := true, stack := true, eh_frame := true, relro := true }

def rows : headers.ExtraHeaders where
  mbind := 0#u64
  attributes := 0#u64
  notes := 1#u64
  spare := 0#u64
  stack := true
  s390_pgste := false
  openbsd_nobtcfi := false
  openbsd_wxneeded := false
  tls := true
  eh_frame := true
  property := true
  sframe := false
  relro := true
  exidx := false
  dynamic := true
  interp := true
  phdr := true

theorem meets : HeaderCount.Meets rows features := by constructor <;> decide +kernel

/-- **Nine headers**: PT_PHDR, PT_INTERP, PT_DYNAMIC, PT_NOTE, PT_TLS, and those of GNU for the stack, RELRO, unwinding and features. -/
theorem nine : rows.count = ok (some 9#u64) := by
  obtain ⟨o,run,is,big⟩ := HeaderCount.planned rows features meets (by decide +kernel)
  have size : Relr.Dynamic.Headers.count features 0 = 9 := by decide +kernel
  cases o with
  | none => exact absurd (big rfl) (by rw [size]; decide)
  | some z => rw [run,(UScalar.eq_of_val_eq ((is z rfl).trans size) : z = 9#u64)]

/-- PT_INTERP is there if the sections are in pages. -/
theorem asked : headers.has_interp_header false .Normal false = ok true :=
  (HeaderCount.interp_exact features .Normal rfl).trans (congrArg ok (by decide +kernel))

#print axioms nine
#print axioms asked
end HeaderCountExample
