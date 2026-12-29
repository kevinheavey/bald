import DriverBufferChain
import DriverFreshCapacity
import CoreLinkPatch

/-! Small fresh PC32 output on the direct write_sections arm. The boundary
with DriverPcPatch.runShare in DriverPcPatchSerial is Executed.writes.puts (Apply.Stores.puts).
The caller still identifies the returned shares with the exclusive ranges
of the copy callback. Nothing here computes a relocation or a note byte. -/
namespace LinkReference.Equivalence.DriverProductionObserve.BufferChain
open CoreLink DriverFreshCapacity

variable {E F G P R D L : Type} {T : LinkRoutes.Types}

/-- The two allocated hosts of DriverPcHosts, in file order. Keep the
actual slices and their file positions. In particular the displacement
and the three single-byte contributions are opaque here. -/
structure PcReturn where
  text : Nat
  dataAt : Nat
  source : ByteArray
  field : ByteArray
  caller : ByteArray
  provider : ByteArray
  first : ByteArray
  second : ByteArray

/-- The eight-byte copy starts at the text host. The piece in
DriverPcPatch.Executed.writes is the four-byte field at offset three.
The provider follows the caller and the data host owns two more bytes. -/
structure PcReturn.Owned (x : PcReturn) (b : ByteArray) : Prop where
  source : x.source.size = 8
  field : x.field.size = 4
  patch : Patch.puts x.source [(3,x.field)] = .ok x.caller
  provider : x.provider.size = 1
  first : x.first.size = 1
  second : x.second.size = 1
  apart : x.text + 9 ≤ x.dataAt
  fits : x.dataAt + 2 ≤ b.size

/-- Give back the disjoint mutable shares. Gaps come from the original
prefix on the path with no note stores. No clipping of returned bytes. -/
def PcReturn.rejoin (x : PcReturn) (b : ByteArray) :=
  front x.text b ++ x.caller ++ x.provider ++ b.extract (x.text+9) x.dataAt ++
    x.first ++ x.second ++ back (x.dataAt+2) b

theorem PcReturn.size {x : PcReturn} {b} (h : x.Owned b) :
    (x.rejoin b).size = b.size := by
  obtain ⟨width,_,put,provider,first,second,apart,fits⟩ := h
  have caller := (Patch.puts_exact put (by simp)).1.trans width
  simp only [rejoin,front,back,ByteArray.size_append,ByteArray.size_extract,
    caller,provider,first,second]
  omega

/-- A refusal retains the entire post-borrow view, without requiring a
successful share list or even a length fact on that branch. -/
abbrev Copy (E : Type) := ByteArray → Except (E × ByteArray) PcReturn

def copyAt (copy : Copy E) (b : ByteArray) : Status E × ByteArray :=
  match copy b with
  | .ok x => (.ok (),x.rejoin b)
  | .error (e,i) => (.error e,i)

/-- On x86-64 write_auxiliary_remapped has two output loops. With
script_writes empty the caller passes no veneer reservations. Keep the
ordinary callback for every case outside the empty loops. -/
def auxiliaryAt (relocs scripts : Nat) (other : Edit E) : Edit E :=
  if relocs = 0 ∧ scripts = 0 then fun b => (.ok (),b) else other

/-- map_output can start the stored-page worker only if populate_output
allows it. Keep all other policy tests and thread results opaque. -/
def workerAt (total : Option Nat) (other : Option (Status E)) : Option (Status E) :=
  total.bind fun n => if 64 * 1024 ≤ n then other else none

structure PrefixCalls (E : Type) where
  copy : Copy E
  relocs : Nat
  scripts : Nat
  auxiliary : Edit E
  tail : Edit E
  headers : Edit E
  worker : Option (Status E)

variable (m : Input L F) (calls : L → PrefixCalls E) (r : Sites T E G P R D L)
  (failure : L → E) (l : L)

def smallJob : Job E :=
  let c := calls l
  ⟨m.sym l,copyAt c.copy,auxiliaryAt c.relocs c.scripts c.auxiliary,c.tail,c.headers,
    workerAt (m.total l) c.worker⟩

/-- Invert the guards on the actual returned view. Even a larger underlying
mapping cannot enlarge the split or activate the background worker. -/
theorem acquired {z : ByteArray} (ok : (install r m failure).fresh l = .ok z) :
    m.total l = some z.size ∧ z.size < 65536 ∧ m.sym l ≤ z.size := by
  simp only [install] at ok
  split at ok
  · rename_i view got
    cases ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at got
    obtain ⟨n,total,acq⟩ := got
    simp [acquire,guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at acq
    obtain ⟨⟨_,small⟩,_,_,_,_,_,fit,b,_,covers,rfl⟩ := acq
    simpa [ByteArray.size_extract,Nat.min_eq_left covers] using
      (show m.total l = some n ∧ n < 65536 ∧ m.sym l ≤ n from ⟨total,small,fit⟩)
  · cases ok

/-- Only successful copies on a reached view need ownership evidence.
A failed copy imposes no postcondition on its bytes. -/
theorem borrows (empty : (calls l).relocs = 0 ∧ (calls l).scripts = 0)
    (copy : ∀ z, (install r m failure).fresh l = .ok z →
      ∀ x, (calls l).copy (front (m.sym l) z) = .ok x → x.Owned (front (m.sym l) z)) :
    Borrows (smallJob m calls l) ((install r m failure).fresh l) where
  split z ok := (acquired m r failure l ok).2.2
  copy z ok i done := by
    change copyAt (calls l).copy (front (m.sym l) z) = _ at done
    unfold copyAt at done
    split at done
    · rename_i x ran
      cases done
      exact PcReturn.size (copy z ok x ran)
    · cases done
  auxiliary _ _ _ _ _ := by simp [smallJob,auxiliaryAt,empty]
  finish z ok := by
    obtain ⟨total,small,_⟩ := acquired m r failure l ok
    simp [smallJob,workerAt,total,show ¬64 * 1024 ≤ z.size by omega]

/-- Supply Output.buffer for the same layout and fresh mapping as the
other writer projections. The tail and late header callbacks are arbitrary. -/
theorem pcBuffer (empty : (calls l).relocs = 0 ∧ (calls l).scripts = 0)
    (copy : ∀ z, (install r m failure).fresh l = .ok z →
      ∀ x, (calls l).copy (front (m.sym l) z) = .ok x → x.Owned (front (m.sym l) z)) :
    let s := project (install r m failure) (smallJob m calls)
    s.buffer l = (do
      let z ← s.fresh l
      let i ← s.content l z
      let t ← s.tables l i
      s.headers l t) :=
  buffer _ _ _ (borrows m calls r failure l empty copy)

/-- Use the mapping evidence of DriverFreshCapacity.fromOS to restrict
the copy obligation to just the zero view. The remaining constructor
arguments begin at Output.bounded, exactly as in Fields.output. -/
def output {c : LinkRoutes.Calls T} {x : T.Settings} {us : List T.Object}
    {p : Prepared c x us} {a : R} {d : D} {mem : ByteArray}
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok l)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (staticImage : jobs.two = []) (noFrames : jobs.three = [])
    (frames : r.frames l = plan.frames) (addresses : r.addresses l = plan.addresses)
    (fields : Fields (install r m failure) l jobs.size mem)
    (empty : (calls l).relocs = 0 ∧ (calls l).scripts = 0)
    (copy : let b := front (m.sym l) (LinkRoutes.zeros jobs.size)
            ∀ u, (calls l).copy b = .ok u → u.Owned b) :=
  Fields.output (r := project (install r m failure) (smallJob m calls)) (p := p)
    (a := a) (d := d) (mem := mem) binding objects plan l checked assigned jobs staticImage noFrames
    frames addresses (pcBuffer m calls r failure l empty (by
      intro z ok
      cases Except.ok.inj (fields.fresh.symm.trans ok)
      exact copy)) ⟨fields.exactSize,fields.covers,fields.touch,fields.mapped,fields.fresh⟩

#print axioms output
#print axioms PcReturn.size
#print axioms acquired
#print axioms borrows
#print axioms pcBuffer
end LinkReference.Equivalence.DriverProductionObserve.BufferChain
