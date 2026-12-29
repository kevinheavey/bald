import DriverStubRoute
import DriverIpltEmitSlice

/-! Ordinary x86-64 write_iplt after layout and successful section lookup.
DriverStubRouteSource checks the Rust dispatch projection. The loop and
ImageMut-to-slice correspondence are not directly extracted. The copy uses
the checked slice implementation with translated Igot.slot and x86_64_iplt_jump.
The two layers of the result distinguish a rejected reach check from a
failure or divergence inside the selected writer. -/
open Aeneas Aeneas.Std Result DriverIpltEmit
namespace DriverStubRounds

abbrev Section := bald_output_plt.bald_layout_merge_types.OutputSection
abbrev Image := Slice Std.U8
abbrev Side := Nat → Image → Result Image
abbrev Layout := DriverStubRoute.Inputs Section

def areas (x : Layout) : Areas := ⟨x.code, x.words, x.landing || x.ibt⟩

def reaches (code words : Section) : Bool :=
  match (bald_output_plt.reach.disp32 code words).match with
  | .ok b => b
  | _ => false

theorem reaches_exact (code words : Section) :
    reaches code words = decide (code.addr.val + code.size.val ≤ words.addr.val + 2^31 ∧
      words.addr.val + words.size.val < code.addr.val + 2^31) := by
  rw [reaches, StubReach.disp32_exact, Result.match.ok]

/-- Reject calls outside the fixed-width specialization. Both checks
reduce on the call selected by DriverStubRoute.selection. -/
def ops (checked : Bool) (side : Side) : DriverStubRoute.Ops Section Image (Result Image) where
  limit := 2^System.Platform.numBits
  panic := fail .panic
  bind := Aeneas.Std.bind
  copy c hi out :=
    if c.stride = 16 ∧ c.word = 8 then
      writeStub checked ⟨c.code, c.words, c.ibt⟩ out (Std.Usize.ofNatCore c.index hi)
    else fail .panic
  side := side

def run (checked : Bool) (x : Layout) (rs : List Std.U64) (side : Side) (out : Image) :=
  DriverStubRoute.project reaches x false rs (DriverStubRoute.advance (ops checked side)) (ok out)

/-- No success, room, or side-write hypothesis. In particular a failing
copy short-circuits the side operation at that index. -/
theorem handoff (checked : Bool) (x : Layout) (rs : List Std.U64) (side : Side) (out : Image) :
    run checked x rs side out =
      if reaches x.code x.words then some (rounds checked (areas x) side out rs.length)
      else none := by
  unfold run
  apply DriverStubRoute.project_rounds
  · rfl
  · intro i
    rw [rounds]
    rfl

/-- The byte log and survival of every stub on the very slice returned
by the routed fold. Only the stores following each copy need a contract. -/
theorem written {x : Layout} {rs : List Std.U64} (h : Fits (areas x) rs.length)
    (checked : Bool) (out : Image) (room : (areas x).offset.val + rs.length*16 ≤ out.val.length)
    {other : Nat → List PltWriter.Piece} (sep : Separate (areas x) rs.length out.val.length other)
    (side : Side) (writes : ∀ i < rs.length, ∀ s : Image, s.val.length = out.val.length →
      ∃ t, side i s = ok t ∧ view t = (other i).foldl PltWriter.store (view s)) :
    ∃ t, run checked x rs side out = some (ok t) ∧
      view t = emit (areas x) other (view out) rs.length ∧
      (∀ i < rs.length, PltWriter.Has (view t) (copyAt (areas x) i)) ∧
      t.val.length = out.val.length := by
  have near : bald_output_plt.reach.disp32 x.code x.words = ok true := h.check
  obtain ⟨t, result, eq⟩ := rounds_exact h checked out room sep side writes
  obtain ⟨all, len⟩ := DriverIpltEmit.written h (out := view out)
    (by simpa [view] using room) (other := other) (by simpa [view] using sep)
  refine ⟨t, ?_, eq, by rw [eq]; exact all, ?_⟩
  · rw [handoff, reaches, near, Result.match.ok, result]
    rfl
  · simpa [view] using (congrArg List.length eq).trans len

#print axioms reaches_exact
#print axioms handoff
#print axioms written
end DriverStubRounds
