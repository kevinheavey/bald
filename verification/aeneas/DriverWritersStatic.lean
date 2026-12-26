import HeaderClaims
import DriverWritersHeaders

/-! The static driver has no dynamic job. Its input thread can write debug
sections below the symbol tables. Frame records and notes are loaded. -/
open Aeneas Aeneas.Std
namespace DriverWriters
open BaldStage hiding Plan
open HeaderStage

variable {σ τ : Type} [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]

/-- The correspondence of the output sections with the rooms in the file. -/
structure Rooms (p : Plan) (s : BaldStage.Sections) (a : Addresses) : Prop where
  front : a.headers = p.front
  finish : a.finish = p.image.finish
  inputs : ∀ i, inputZone s a i → p.Room .inputs i
  frames : ∀ i, frameZone s a i → p.Room .frames i
  notes : ∀ k, s.note = some k ∨ k ∈ s.metadata → ∀ i, Zone a k i → p.Room .notes i

theorem headerStores {p : Plan} {s a} {w : Work} {notes tables elf : LinkRoutes.Stores}
    (rooms : Rooms p s a) (par) (g : NoteBytes.Grows σ) (set : Settled w s a p.size)
    (ends : Ends w p.size) (ret : SectionRows.Returns τ w.tail) (cap : p.size ≤ Std.Usize.max)
    (run : ∀ old : Slice Std.U8, old.val.length = p.size → ∃ new, Made σ τ par w old new ∧
      bytesOf new = LinkRoutes.write (LinkRoutes.write (LinkRoutes.write (bytesOf old) notes) tables) elf) :
    Preserves p.size (notes ++ tables ++ elf) p.metadata := by
  refine Plan.fromLeaves (val := fun x : Slice Std.U8 => x.val) (bytes := bytesOf)
    (toByte := fun x => x.val.toUInt8) (Made := Made σ τ par w) (Left := Left w s a)
    (header := headerZone s a) (HeaderStage.leaves par g set ends ret) ?_ HeaderStage.byte ?_ ?_ run
  · intro old new left i outside early
    exact left.same i outside (fun h => early (rooms.finish ▸ (show a.finish ≤ i from h)))
  · intro v
    have len : (fill p.size v).size = p.size := Array.size_replicate
    obtain ⟨x,h,l⟩ := HeaderClaims.slice_of (fill p.size v) (len.symm ▸ cap)
    exact ⟨x,h,l.trans len⟩
  · rintro i (lo | ⟨k,m,z⟩)
    · exact .inl (Nat.lt_of_lt_of_eq lo rooms.front)
    · exact .inr (rooms.notes k m i z)

/-- From the actual stage postconditions and the bounds of the slices passed
by the driver. The two generic permissions to modify the tail are insufficient
without the bounds on the input and unwind jobs. -/
theorem staticFacts {p : Plan} {s a m t d layout} {one : LinkRoutes.Content} {frames tables elf : LinkRoutes.Stores}
    (ok : p.Checked) (rooms : Rooms p s a)
    (applied : ∀ v, Applied m s a t layout (fill p.size v) (LinkRoutes.write (fill p.size v) one.inputs))
    (unwound : ∀ old : ByteArray, old.size = p.size → Fresh s a old → Unwound d s a t layout old (LinkRoutes.write old frames))
    (left : Preserves p.size (one.notes ++ tables ++ elf) p.metadata)
    (input : ∀ x ∈ one.inputs, x.1 < p.base) (frame : ∀ x ∈ frames, x.1 < p.image.finish)
    (note : ∀ x ∈ one.notes, p.front ≤ x.1 ∧ x.1 < p.image.finish)
    (tail_ : ∀ x ∈ tables, p.base ≤ x.1 ∧ x.1 < p.size) (front : ∀ x ∈ elf, x.1 < p.front) :
    p.Facts (groups one [] frames tables elf) := by
  obtain ⟨le₁,le₂,le₃⟩ := ok.sorted
  have contents : Preserves p.size one.inputs (fun i => inputZone s a i ∨ tail a i) :=
    fun v => (applied v).touches.2
  have records : Preserves p.size frames (p.Room .frames) := by
    refine preserves_fresh (zone := frameZone s a) frame (Nat.le_trans le₂ le₃)
      (fun i h _ => rooms.frames i h) ?_ ?_
    · intro i h
      have := (Plan.bounds ok (rooms.frames i h)).2
      omega
    · intro old len fresh i outside hi
      apply (unwound old len fresh).touches.2 i
      rintro (h | late)
      · exact outside h
      · exact Nat.not_le_of_lt hi (rooms.finish ▸ (show a.finish ≤ i from late))
  refine ⟨ok,?_,contents.limit input le₃ ?_,fun _ _ _ => rfl,
    records,left,note,fun x h => (tail_ x h).1,front⟩
  · intro job x mem
    cases job with
    | inputs => exact Nat.lt_of_lt_of_le (input x mem) le₃
    | dynamic => cases mem
    | frames => have := frame x mem; omega
    | notes => have := note x mem; omega
    | tables => exact (tail_ x mem).2
    | headers => have := front x mem; omega
  · rintro i hi (z | late)
    · exact .inl (rooms.inputs i z)
    · exact .inr ⟨rooms.finish ▸ (show a.finish ≤ i from late),hi⟩

#print axioms headerStores
#print axioms staticFacts
end DriverWriters
