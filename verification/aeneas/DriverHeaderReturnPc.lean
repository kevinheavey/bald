import DriverHeaderReturn
import DriverHeaderTransport

/-! Static x86-64 projection for three file-backed LOADs, no other
synthetic rows except GNU_STACK. The constructor transports the layout
fields, not entry or section counts. The caller still owes those values,
the static route, and identification of the native and store callbacks.
The encoder models the little-endian records of HeaderBytes. This file
does not claim a translation of write_elf_headers. -/
namespace DriverHeaderReturn
open DriverHeaderTransport DriverTypedHeader DriverWriters LinkRoutes
open LinkReference.Equivalence.DriverProductionObserve

structure Segment where
  flags : UInt32
  offset : UInt64
  vaddr : UInt64
  paddr : UInt64
  filesz : UInt64
  memsz : UInt64
  align : UInt64

structure Extra where
  osabi : UInt8
  abi : UInt8
  entry : UInt64
  shoff : UInt64
  flags : UInt32
  shnum : UInt64

def little (n v : Nat) := (List.range n).map fun i => (v / 256 ^ i).toUInt8

def elf (e : Extra) (machine count : Nat) : List UInt8 :=
  let n := e.shnum.toNat
  [127,69,76,70,2,1,1,e.osabi,e.abi,0,0,0,0,0,0,0] ++
  little 2 2 ++ little 2 machine ++ little 4 1 ++ little 8 e.entry.toNat ++
  little 8 64 ++ little 8 e.shoff.toNat ++ little 4 e.flags.toNat ++
  little 2 64 ++ little 2 56 ++ little 2 count ++ little 2 64 ++
  little 2 (if n ≥ 0xff00 then 0 else n) ++
  little 2 (if n-1 ≥ 0xff00 then 0xffff else n-1)

def row (kind flags off v p file mem align : Nat) :=
  little 4 kind ++ little 4 flags ++ little 8 off ++ little 8 v ++
  little 8 p ++ little 8 file ++ little 8 mem ++ little 8 align

def load (page : Nat) (s : Segment) :=
  row 1 s.flags.toNat s.offset.toNat s.vaddr.toNat s.paddr.toNat s.filesz.toNat
    s.memsz.toNat (max page s.align.toNat)

def encodePc (e : Extra) (machine count page : Nat) (ss : List Segment) : Bytes :=
  ⟨elf e machine count, ss.flatMap (load page) ++ row 0x6474e551 6 0 0 0 0 0 16⟩

theorem length (e : Extra) (m n p : Nat) (ss : List Segment) :
    (encodePc e m n p ss).front.length = 64 + 56 * (ss.length + 1) := by
  have rows : (ss.flatMap (load p)).length = 56 * ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [load,row,little]
      omega
  rw [Bytes.front,encodePc,List.length_append,List.length_append,rows]
  simp [elf,row,little]
  omega

variable {A S I Z M : Type}

/-- Only the ordinary fixed-image branch is installed. Reject unsupported
layouts before the range check. The segment projection is applied to
the result of the mutable borrow. -/
def run {ε : Type} (err : ε) (e : Extra) (seg : Z → Segment)
    (x : Fields A S I Z M) (t : ByteArray) : Except ε ByteArray :=
  let ss := x.segments.map seg
  if x.machine = 62 ∧ x.phnum = ss.length + 1 ∧ x.phnum < 2^16 ∧
      x.spare = 0 ∧ x.stack = some 0 ∧ x.stackExec = false ∧ x.phdr = false ∧
      x.size = 0 ∧ (ss.all fun s => s.filesz != 0) = true ∧
      0 < e.shnum.toNat ∧ e.shnum.toNat < 2^32 ∧ 0 < e.shoff.toNat then
    copy err (encodePc e x.machine x.phnum x.align ss) t
  else .error err

/-- The earlier producer exports exactly its written prefix, as in
DriverDeliveredHeaders.Projected. Its input need not be the table return. -/
def project (h : Bytes) (n : Nat) (old : ByteArray) : Option Stores :=
  (copy () h old).toOption.map fun mid => emit 0 (mid.data.toList.take n)

structure Pc (src : Source S I Z M) (last : List Z) (seg : Z → Segment) (e : Extra) : Prop where
  count : src.phnum = 4
  three : last.length = 3
  backed : ((last.map seg).all fun s => s.filesz != 0) = true
  spare : src.spare = 0
  stack : src.stackExec = false
  phdr : src.phdr = false
  relro : src.size = 0
  sections : 0 < e.shnum.toNat ∧ e.shnum.toNat < 2^32
  offset : 0 < e.shoff.toNat

variable {src : Source S I Z M} {last : List Z} {seg : Z → Segment} {e : Extra}
  {arch : A} {x : Fields A S I Z M} {call : Option (Nat × List Z)}

theorem transported {ε : Type} (err : ε) (pc : Pc src last seg e)
    (pages : call = some (4096,last)) (joined : Joined src arch call x) :
    run err e seg x = copy err (encodePc e 62 4 4096 (last.map seg)) := by
  rw [(joined_iff _ _ pages _).mp joined]
  funext t
  simp only [run,DriverTypedHeader.result,pc.count,List.length_map,pc.three,pc.backed,pc.spare,pc.stack,pc.phdr,
    pc.relro,pc.sections.1,pc.sections.2,pc.offset]
  rfl

/-- The trace comes from the post-page segments. The native side reads
only the returned constructor fields. No earlier writer success or
equality between intermediate images is required. -/
theorem pcHeaders {T : Types} {ε G P R D L : Type} {c : Calls T}
    {cfg : T.Settings} {us : List T.Object} {b : T.Binding} {f : T.Shape} {a : T.Addresses}
    (r : Sites T ε G P R D L) (native : L) (jobs : Writers c cfg us b f a)
    (err : ε) (pc : Pc src last seg e) (pages : call = some (4096,last))
    (joined : Joined src arch call x) (old : ByteArray)
    (bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.two,jobs.three,jobs.one.notes,jobs.four,jobs.five])
    (recorded : c.headers cfg us b (c.sections f) a =
      project (encodePc e 62 4 4096 (last.map seg)) 288 old)
    (installed : r.headers native = run err e seg x)
    (content : r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)))
    (tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
      r.tables native i = .ok (write i jobs.four)) :
    ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
      r.headers native t = .ok (write t jobs.five) := by
  let h := encodePc e 62 4 4096 (last.map seg)
  have len : h.front.length = 288 := by rw [length,List.length_map,pc.three]
  have fit : h.front.length ≤ old.size := by
    apply Classical.byContradiction
    intro short
    have bad : project h 288 old = none := by rw [project,copy,ite_eq_right short]; rfl
    rw [jobs.headers,bad] at recorded
    contradiction
  rw [project,copied () h old fit] at recorded
  exact headers r native jobs err h 288 old.data.toList (write old (emit 0 h.front)).data.toList
    (by rw [splice h old fit,len]) len bounded recorded
    (fun t _ => congrFun (installed.trans (transported err pc pages joined)) t) content tables

#print axioms length
#print axioms transported
#print axioms pcHeaders
end DriverHeaderReturn
