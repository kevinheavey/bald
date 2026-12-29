import DriverWriterFreshTrace
import DriverScopeDisk

/-! The stripped ld.bfd caller pair. Use the same native layout for the
mapped view, split and returned shares. The copy projection below is a
boundary for the serial caller, including Apply.Stores.puts. No assumption
about the value of the displacement. Only the positive Output constructor
requires a successful copy. -/
namespace DriverWriterFresh
open LinkReference.Equivalence DriverProductionObserve BufferChain
open LinkRoutes DriverFreshCapacity SystemLink.Stages DriverWriters

/-- ELF64 sh_offset and sh_size on the two known inputs. -/
def payload (obj : ByteArray) (index : Nat) : ByteArray :=
  let p := Relr.Elf.number obj 40 8 + index * Relr.Elf.number obj 58 2
  let off := Relr.Elf.number obj (p+24) 8
  obj.extract off (off + Relr.Elf.number obj (p+32) 8)

/-- The PC32 piece is read back from the returned caller, as in
DriverProductionPublish.fieldPiece. The remaining shares are plain copies. -/
def returned (a b : ByteArray) (text dataAt : Nat) (caller : ByteArray) : PcReturn :=
  ⟨text,dataAt,payload a 1,caller.extract 3 7,caller,payload b 1,payload a 3,payload b 2⟩

variable {fs : CoreLink.Files} {a b : ByteArray} {text dataAt : Nat}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem widths (reads : DriverScopeDisk.Reads fs .caller)
    (left : fs.read "a.o" = some a) (right : fs.read "b.o" = some b) :
    (payload a 1).size = 8 ∧ (payload b 1).size = 1 ∧
    (payload a 3).size = 1 ∧ (payload b 2).size = 1 := by
  cases Option.some.inj (reads.readA.symm.trans left)
  cases Option.some.inj (reads.readB.symm.trans right)
  decide +kernel

/-- The file check covers both program headers and section ranges.
Only positive, initialized hosts occur in this projection. -/
def Host (p : Plan) (off len : Nat) : Prop :=
  ∃ r q, (r,q) ∈ p.image.solid p.rooms ∧ r.zero = false ∧ q.offset = off ∧ q.size = len

structure Hosts (p : Plan) (text dataAt : Nat) : Prop where
  files : p.image.files p.rooms = true
  code : Host p text 9
  data : Host p dataAt 2
  order : text < dataAt

theorem Hosts.ranges {p : Plan} (h : Hosts p text dataAt)
    (layout : DriverExtent.Checked p.image p.rooms) :
    text + 9 ≤ dataAt ∧ dataAt + 2 ≤ p.image.finish := by
  let spans := (p.image.solid p.rooms).filterMap fun (r,q) => p.image.filed r q
  have mem {off len} (host : Host p off len) : (off,len) ∈ spans := by
    obtain ⟨r,q,m,z,rfl,rfl⟩ := host
    exact List.mem_filterMap.mpr ⟨(r,q),m,by simp [LayoutImage.filed,z]⟩
  have pairs := LayoutImage.apart_pairs (Bool.and_eq_true_iff.mp h.files).2
  let rel := fun s t : Nat × Nat => s = t ∨ s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0
  have sep : spans.Pairwise rel :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp pairs).2).2.imp fun e => .inr e
  have bounds := sep.forall_of_forall_of_flip (fun _ _ => .inl rfl)
    (sep.imp (by intro i j; simp only [flip,rel]; grind)) (mem h.code) (mem h.data)
  simp only [rel,Prod.mk.injEq] at bounds
  have := h.order
  refine ⟨by omega,?_⟩
  obtain ⟨r,q,m,z,off,len⟩ := h.data
  rw [← off,← len]
  exact layout.fits m z

/-- Only the copy and patch equations of the reached call. The final
length of the caller and even the width of its extracted field follow
from successful puts on the original object bytes. -/
structure Returned (fs : CoreLink.Files) (p : Plan) (x : PcReturn) : Prop where
  sources : ∃ a b, fs.read "a.o" = some a ∧ fs.read "b.o" = some b ∧
    x = returned a b x.text x.dataAt x.caller
  patch : CoreLink.Patch.puts x.source [(3,x.field)] = .ok x.caller
  hosts : Hosts p x.text x.dataAt

theorem Returned.owned {p : Plan} {x : PcReturn} {buf : ByteArray}
    (h : Returned fs p x) (reads : DriverScopeDisk.Reads fs .caller)
    (layout : DriverExtent.Checked p.image p.rooms) (room : p.image.finish ≤ buf.size) :
    x.Owned buf := by
  obtain ⟨a,b,ha,hb,eq⟩ := h.sources
  obtain ⟨src,provider,first,second⟩ := widths reads ha hb
  obtain ⟨apart,fits⟩ := h.hosts.ranges layout
  have source : x.source.size = 8 := (congrArg (fun u => u.source.size) eq).trans src
  have len := (CoreLink.Patch.puts_exact h.patch (by simp)).1.trans source
  have field : x.field = x.caller.extract 3 7 := congrArg PcReturn.field eq
  exact ⟨source,by rw [field,ByteArray.size_extract,len]; decide,h.patch,
    (congrArg (fun u => u.provider.size) eq).trans provider,
    (congrArg (fun u => u.first.size) eq).trans first,
    (congrArg (fun u => u.second.size) eq).trans second,apart,Nat.le_trans fits room⟩

variable {T : Types} {E F G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {binding : T.Binding} {shape : T.Shape}
  {addr : T.Addresses} {jobs : Writers c x us binding shape addr}
  (m : Input L F) (calls : L → PrefixCalls E) (r : Sites T E G P R D L)
  (failure : L → E) (l : L)

/-- Keep the external successes at a single handle. The queried length
and page contents have no prescribed values here. -/
structure Mapping (jobs : Writers c x us binding shape addr) (disk : ByteArray) : Prop where
  wire : m.total l = c.extent x us binding (c.sections shape) addr
  stable : Stable m.os (m.handle l)
  extension : EmptyExtension m.os (m.handle l)
  empty : m.os.metadata (m.handle l) = some 0
  extended : m.os.extend (m.handle l) jobs.size = some disk
  measured : ∃ k, m.os.fileLen (m.handle l) disk = some k
  pages : ∃ read, m.os.pages (m.handle l) disk jobs.size = some read
  small : jobs.size < 65536

variable {disk : ByteArray}

theorem mapped (e : DriverStoreBounds.Evidence jobs) (mapping : Mapping m l jobs disk)
    (cut : m.sym l = e.plan.base) :
    mapMut m.os (m.handle l) disk = some (zeros jobs.size) ∧ disk.size = jobs.size ∧
    Fields (install r m failure) l jobs.size (zeros jobs.size) ∧
    e.plan.image.finish ≤ (front (m.sym l) (zeros jobs.size)).size := by
  have size := DriverExtent.bounds e.layout (e.extent.symm.trans jobs.extent)
  obtain ⟨head,pad,cap⟩ := size.sorted
  have splitAt : m.sym l ≤ jobs.size := by rw [cut,e.split]; exact cap
  obtain ⟨_,measured⟩ := mapping.measured
  obtain ⟨_,pages⟩ := mapping.pages
  obtain ⟨view,got,len,zero,fields⟩ := fromOS jobs r m failure l mapping.wire mapping.stable
    mapping.extension mapping.empty mapping.extended measured pages ⟨by omega,mapping.small⟩ splitAt
  subst view
  refine ⟨got,len.symm.trans fields.exactSize,fields,?_⟩
  rw [front,ByteArray.size_extract,fields.exactSize,cut,e.split]
  omega

/-- Restrict the serial copy contract to this one reached prefix.
In particular no length fact is requested on an error return. -/
def Copies (fs : CoreLink.Files) (p : Plan) (n : Nat) : Prop :=
  ∀ u, (calls l).copy (front (m.sym l) (zeros n)) = .ok u → Returned fs p u

theorem prefixSize (e : DriverStoreBounds.Evidence jobs) (mapping : Mapping m l jobs disk)
    (cut : m.sym l = e.plan.base) (reads : DriverScopeDisk.Reads fs .caller)
    (empty : (calls l).relocs = 0 ∧ (calls l).scripts = 0)
    (copy : Copies m calls l fs e.plan jobs.size)
    {z : ByteArray} (fresh : (install r m failure).fresh l = .ok z)
    (ok : (prefixJob (smallJob m calls l) z).1 = .ok ()) :
    (prefixJob (smallJob m calls l) z).2.size = m.sym l := by
  obtain ⟨_,_,fields,room⟩ := mapped m r failure l e mapping cut
  have loans := borrows m calls r failure l empty (by
    intro z got u ran
    cases Except.ok.inj (fields.fresh.symm.trans got)
    exact (copy u ran).owned reads e.layout room)
  exact BufferChain.prefixSize _ loans _ fresh ok

/-- On success identify the copy trace with the same four shares used
for the bounds proof. No notes on this arm. -/
theorem content (e : DriverStoreBounds.Evidence jobs) {u : PcReturn}
    (empty : (calls l).relocs = 0 ∧ (calls l).scripts = 0)
    (ran : (calls l).copy (front (m.sym l) (zeros jobs.size)) = .ok u)
    (owned : u.Owned (front (m.sym l) (zeros jobs.size)))
    (splitAt : m.sym l ≤ (zeros jobs.size).size)
    (inputs : e.shares = shares u) (notes : e.notes = []) :
    BufferChain.content (smallJob m calls l) (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)) := by
  rw [e.inputs,e.note,inputs,notes,show stores [] = [] from rfl,List.append_nil,
    ← content_eq owned splitAt]
  simp only [BufferChain.content,smallJob,copyAt,ran,auxiliaryAt,empty.1,empty.2,and_self,ite_true]
  rfl

/-- Partial application of the production Output constructor. The
remaining arguments start at tables. Stage order comes from pcBuffer
inside BufferChain.output, including its error paths. -/
def output {p : Prepared c x us} {a : R} {d : D}
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok l)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (staticImage : jobs.two = []) (noFrames : jobs.three = [])
    (frames : r.frames l = plan.frames) (addresses : r.addresses l = plan.addresses)
    (e : DriverStoreBounds.Evidence jobs) (mapping : Mapping m l jobs disk)
    (cut : m.sym l = e.plan.base) (reads : DriverScopeDisk.Reads fs .caller)
    (empty : (calls l).relocs = 0 ∧ (calls l).scripts = 0)
    {u : PcReturn} (ran : (calls l).copy (front (m.sym l) (zeros jobs.size)) = .ok u)
    (result : Returned fs e.plan u) (inputs : e.shares = shares u) (notes : e.notes = []) :=
  let facts := mapped m r failure l e mapping cut
  let fields := facts.2.2.1
  let owned := result.owned reads e.layout facts.2.2.2
  BufferChain.output m calls r failure l (p := p) (a := a) (d := d)
    binding objects plan checked assigned jobs staticImage noFrames frames addresses fields empty
    (by
      intro _ v got
      cases Except.ok.inj (ran.symm.trans got)
      exact owned)
    (DriverStoreBounds.bounded e staticImage noFrames)
    (content m calls l e empty ran owned (acquired m r failure l fields.fresh).2.2 inputs notes)

#print axioms Returned.owned
#print axioms mapped
#print axioms prefixSize
#print axioms output
end DriverWriterFresh
