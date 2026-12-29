import DriverContentReturn
import DriverPcPatchSerial
import DriverNoteCopy

/-! One ordered batch of allocated shares, with a selected PC32 relocation.
The native correspondence is for block copies and the translated note call.
Selection, scratch/cache setup, other shares and the absence of other
effects on this static path remain obligations of the enclosing caller. -/
namespace DriverContentReturn
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionDeferred DriverPcPatch DriverWriters LinkRoutes
open LinkReference.Equivalence.DriverProductionObserve
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ K : Type} [Foreign σ] [ForeignCalls σ]

/-- Collect the block returned by each section call, preserving both
translation failures and Rust refusals. -/
def blocks : List (Part σ K) → Result (Option Pieces)
  | [] => ok (some [])
  | q :: qs => propagate q.execute fun _ _ u => do
    let rest ← blocks qs
    ok (rest.map fun ps => (position q,LinkBytes.bytes u.val) :: ps)

/-- The *other* shares must return successfully within the mapping. -/
def Ready (size : Nat) (q : Part σ K) : Prop :=
  ∃ b l u, q.execute = ok (.Ok b,l,u) ∧ position q + u.val.length ≤ size

theorem batch {qs : List (Part σ K)} {size : Nat} (ready : ∀ q ∈ qs, Ready size q) :
    ∃ ps, blocks qs = ok (some ps) ∧ Fits size ps ∧
      ∀ acc, DriverSerialCaller.execute [] acc qs = ok (some ⟨acc ++ stores ps,[]⟩) := by
  induction qs with
  | nil => exact ⟨[],rfl,by intro q m; contradiction,fun acc => by simp [DriverSerialCaller.execute,stores]⟩
  | cons q qs ih =>
    obtain ⟨b,l,u,exec,room⟩ := ready q List.mem_cons_self
    obtain ⟨ps,result,fits,tail⟩ := ih (fun x m => ready x (.tail _ m))
    refine ⟨(position q,LinkBytes.bytes u.val) :: ps,?_,?_,?_⟩
    · simp only [blocks,propagate,exec,bind_ok,uncurry,result,Option.map_some]
    · intro x m
      rcases List.mem_cons.mp m with rfl | more
      · simpa only [LinkBytes.bytes_size] using room
      · exact fits x more
    · intro acc
      rw [DriverSerialCaller.step]
      simp [propagate,exec,tail,stores,DriverSerialCaller.emit,position]

/-- Reborrow the whole image after the copies, including all bytes
outside the shares. -/
def image (b : ByteArray) (h : b.size ≤ Std.Usize.max) : DriverNoteCopy.Image :=
  ⟨⟨Slice.from (b.data.toList.map fun x => ⟨x.toBitVec⟩) (by simpa using h),
    Std.Usize.ofNatCore b.size (by scalar_tac),()⟩⟩

def read (out : DriverNoteCopy.Image) := LinkBytes.bytes out.bytes.ptr.val

theorem roundtrip (b : ByteArray) (h : b.size ≤ Std.Usize.max) : read (image b h) = b := by
  apply ByteArray.ext
  simp [read,image,LinkBytes.bytes,Function.comp_def,LinkBytes.raw]

variable {ν : Type} [bald_output_notes.Foreign ν] {layout : bald_output_notes.NoteLayout}
  {own : Slice NoteBytes.Own} {ε : Type}

/-- The continuation represents the remaining native content calls.
Only the ordinary return of write_notes is projected. -/
def NotesAt (ν : Type) [bald_output_notes.Foreign ν] (layout : bald_output_notes.NoteLayout)
    (own : Slice NoteBytes.Own) (next : ByteArray → Except ε ByteArray) : Prop :=
  ∀ b h out, bald_output_notes.write_notes (σ := ν) (image b h) layout own = ok out →
    next b = .ok (read out)

theorem notes {next : ByteArray → Except ε ByteArray}
    (site : NotesAt ν layout own next)
    (ordinary : DriverHeaderNote.Ordinary layout) (off : layout.build_id = none)
    (b : ByteArray) (h : b.size ≤ Std.Usize.max) : next b = .ok b := by
  rw [site b h _ (DriverNoteCopy.unchanged ν _ _ ordinary off),roundtrip]

variable {T : Types} {G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {a : T.Binding} {f : T.Shape} {v : T.Addresses}
  {q : Part σ K} {rel : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64}

/-- Expose the selected copy and field edit at its place in the batch.
No rearrangement across an overlapping sibling or note is involved. -/
theorem expanded (selected : Site q rel n w) (b : ByteArray) (prior later : Pieces)
    (priorFits : Fits b.size prior) (room : position q + q.dst.val.length ≤ b.size)
    (ns : Stores) :
    ∃ u : Slice Std.U8, ∃ ws, observe q = ok (some ws) ∧
      DriverSerialCaller.execute ns (stores prior) [q] =
        ok (some ⟨stores prior ++ DriverSerialCaller.emit q (LinkBytes.bytes u.val),ns⟩) ∧
      write b (stores (prior ++ (position q,LinkBytes.bytes u.val) :: later) ++ ns) =
        write b (stores prior ++ ws ++ stores later ++ ns) := by
  obtain ⟨u,observed,step,same⟩ := serialStep selected ns (stores prior) []
  exact ⟨u,_,observed,step,replaceShare priorFits room same ns⟩

/-- Neither the PC32 execution result, the serial stores, nor the note
return is a premise. Both projections refer to the same ordered jobs. -/
theorem pc (r : Sites T ε G P R D L) (native : L) (jobs : Writers c x us a f v)
    (error : String → ε) (next : ByteArray → Except ε ByteArray)
    (before after : List (Part σ K)) (selected : Site q rel n w)
    (room : position q + q.dst.val.length ≤ jobs.size)
    (small : jobs.size ≤ Std.Usize.max)
    (others : ∀ t ∈ before ++ after, Ready jobs.size t)
    (logical : ∀ answer, serial (DriverSerialCaller.collect [] [] (before ++ q :: after))
        (before ++ q :: after) = ok answer →
      c.contents x us a (c.sections f) v = answer)
    (physical : ∀ ps, blocks (before ++ q :: after) = ok (some ps) →
      ∀ b : ByteArray, b.size = jobs.size → r.content native b = run error ps next b)
    (handoff : NotesAt ν layout own next)
    (ordinary : DriverHeaderNote.Ordinary layout) (off : layout.build_id = none) :
    r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)) := by
  obtain ⟨_,u,_,_,_,ran,exec,_⟩ := runShare selected
  have ready : ∀ t ∈ before ++ q :: after, Ready jobs.size t := by
    intro t mem
    rcases List.mem_append.mp mem with prior | rest
    · exact others t (List.mem_append_left _ prior)
    rcases List.mem_cons.mp rest with rfl | later
    · exact ⟨_,_,u,exec,by rw [ran.writes.size]; exact room⟩
    · exact others t (List.mem_append_right _ later)
  obtain ⟨ps,returned,fits,trace⟩ := batch ready
  have eq := logical _ ((DriverSerialCaller.ordered [] [] _).trans (trace []))
  rw [jobs.contents,List.nil_append] at eq
  have one := Option.some.inj eq
  refine content r native jobs error ps next (physical ps returned) fits
    (by rw [one]) ?_
  intro i copied
  have size : (zeros jobs.size).size = jobs.size := Array.size_replicate
  have ok := ordered (b := zeros jobs.size) (ps := ps) (by rw [size]; exact fits)
  have len : i.size = jobs.size := by
    rw [Except.ok.inj (copied.symm.trans ok.1),ok.2,size]
  rw [one,notes handoff ordinary off i (by rw [len]; exact small)]
  rfl

#print axioms batch
#print axioms roundtrip
#print axioms notes
#print axioms expanded
#print axioms pc
end DriverContentReturn
