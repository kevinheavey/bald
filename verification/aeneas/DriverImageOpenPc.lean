import DriverImageOpen
import DriverHeaderReturnPc
import DriverScopeJoin

/-! Read the result of the installed PC header producer. The post-page
segments supply both the LOADs and the native placement evidence. The
store order and the old buffer come from Output, with no independent
choice of emitted stores or of a reference layout. -/
namespace DriverImageOpen.Pc
open DriverHeaderReturn DriverHeaderTransport DriverTypedHeader
open LinkRoutes Relr.Elf DriverWriters

private theorem digits_eq (n v : Nat) : little n v = digits n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [little,List.range_succ_eq_map,List.map_cons,List.map_map,digits,← ih]
    simp [little,Function.comp_def,Nat.pow_succ',Nat.div_div_eq_div_mul]

def loadOf (s : Segment) : LinkReference.Program :=
  ⟨⟨1,s.offset.toNat,s.vaddr.toNat,s.filesz.toNat,s.memsz.toNat⟩,
    s.flags.toNat,max 4096 s.align.toNat,s.paddr.toNat⟩

def stack : SystemLink.Segment := ⟨0x6474e551,6,0,0,0,0,16,0⟩

def fields (e : Extra) (ss : List Segment) : Front :=
  ⟨false,62,e.osabi,e.abi,e.entry.toNat,e.flags.toNat,e.shoff.toNat,e.shnum.toNat,
    (ss.map loadOf).map loadRow ++ [stack]⟩

theorem encoded (e : Extra) (ss : List Segment) (three : ss.length = 3)
    (small : e.shnum.toNat < 0xff00) :
    (encodePc e 62 4 4096 ss).front = (fields e ss).front := by
  have names : ¬e.shnum.toNat - 1 ≥ 0xff00 := by omega
  have same : load 4096 = Front.row ∘ loadRow ∘ loadOf := by
    funext s
    simp [load,row,digits_eq,Front.row,loadRow,loadOf]
  simp only [encodePc,Bytes.front,elf,same,row,digits_eq,ite_eq_right (Nat.not_le.mpr small),
    ite_eq_right names,Front.front,Front.first,Front.middle,Front.last,fields,List.length_append,
    List.length_map,three,List.flatMap_append,List.flatMap_map]
  rfl

variable {A S I Z M : Type} {src : Source S I Z M} {last : List Z} {seg : Z → Segment}
  {extra : Extra} {arch : A} {call : Option (Nat × List Z)} {a : Placement} {n : Nat}

/-- The only geometry needed beyond the transported fields and Pc. -/
structure Assigned (a : Placement) (e : Extra) (ss : List Segment) (n : Nat) : Prop where
  sites : Sited a
  loads : a.loads = ss.map loadOf
  entry : e.entry.toNat = a.entry
  reserved : 288 ≤ a.finish
  split : a.finish ≤ e.shoff.toNat
  short : e.shnum.toNat < 0xff00
  ends : e.shoff.toNat + 64 * e.shnum.toNat = n
  mapped : n ≤ Relr.Mapping.limit

theorem produced (pc : DriverHeaderReturn.Pc src last seg extra)
    (addr : Assigned a extra (last.map seg) n) :
    Produced a (fields extra (last.map seg)) n := by
  have len : (fields extra (last.map seg)).rows.length = 4 := by simp [fields,pc.three]
  refine ⟨rfl,rfl,addr.entry,?_,by rw [len]; decide,?_,?_,by rw [len]; exact addr.reserved,
    addr.split,⟨pc.sections.1,addr.short⟩,addr.ends,addr.mapped⟩
  · rw [← addr.entry]
    exact extra.entry.toNat_lt
  · intro s m
    rcases List.mem_append.mp m with mem | mem
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp mp
      simp only [DriverReadPages.Fits,loadRow,loadOf]
      exact ⟨by decide,t.flags.toNat_lt,t.offset.toNat_lt,t.vaddr.toNat_lt,t.paddr.toNat_lt,
        t.filesz.toNat_lt,t.memsz.toNat_lt,by have := t.align.toNat_lt; omega⟩
    · obtain rfl := List.mem_singleton.mp mem
      unfold DriverReadPages.Fits stack
      decide
  · constructor
    · rw [addr.loads]
      intro p m
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
      rfl
    · refine ⟨[],[stack],by simp [Other],by simp [Other,stack],?_⟩
      rw [addr.loads]
      rfl

open LinkReference.Equivalence DriverProductionObserve DriverScopeJoin
open SystemLink.Meaning DriverPositiveExample

variable {T : Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : DriverProductionRoot.Front T} {t : Calls T} {fs : CoreLink.Files}
  {e : Execution u f t fs} {x : R} {d : D}

/-- Use the installed writer on the native layout returned by assignment.
Output.headers equates its result with the last job on the table return,
so there is no additional hypothesis about the recorded stores. -/
def Trace (o : Output r e.prep x d) (place : T.Addresses → Placement)
    (header : L → Fields A S I Z M) (more : L → Extra) (segment : Z → Segment) : Prop :=
  ∃ src arch call last err,
    DriverHeaderReturn.Pc src last segment (more o.native) ∧
    call = some (4096,last) ∧ Joined src arch call (header o.native) ∧
    r.headers o.native = DriverHeaderReturn.run err (more o.native) segment (header o.native) ∧
    Assigned (place (r.addresses o.native)) (more o.native) (last.map segment) o.jobs.size

variable {o : Output r e.prep x d} {place : T.Addresses → Placement}
  {header : L → Fields A S I Z M} {more : L → Extra}

theorem Trace.finalBytes (trace : Trace (e := e) o place header more seg) :
    Readback (place o.plan.addresses) o.jobs.image := by
  obtain ⟨src,arch,call,last,err,pc,pages,joined,installed,addr⟩ := trace
  rw [o.addresses] at addr
  let bytes := encodePc (more o.native) 62 4 4096 (last.map seg)
  let old := write (write (zeros o.jobs.size) (o.jobs.one.inputs ++ o.jobs.one.notes)) o.jobs.four
  have len : old.size = o.jobs.size := by
    unfold old
    rw [DriverOpenStatic.write_size,DriverOpenStatic.write_size]
    exact Array.size_replicate ..
  have fit : bytes.front.length ≤ old.size := by
    rw [len,DriverHeaderReturn.length,List.length_map,pc.three]
    have := addr.reserved
    have := addr.split
    have := addr.ends
    omega
  have result : r.headers o.native old = .ok (write old o.jobs.five) :=
    o.headers _ _ o.content (o.tables _ o.content)
  rw [installed,transported err pc pages joined,copied err bytes old fit] at result
  have same := Except.ok.inj result
  rw [encoded (more o.native) (last.map seg) (by rw [List.length_map,pc.three]) addr.short] at same
  have read := readback addr.sites (produced pc addr) old len
  rw [same] at read
  rw [Writers.image,o.staticImage,o.noFrames]
  exact read

/-- Both observed returns and the two opening fields use the very same
buffer. No premise about the success of File.open is needed. -/
theorem caller (bound : r.bind e.pop = .ok x) (checked : r.diagnose e.pop x = .ok d)
    (trace : Trace (e := e) o place header more seg) :
    u.run fs DriverFreshExits.argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (DriverProductionRoot.calls f t) fs DriverFreshExits.argv =
      some o.jobs.image ∧
    Readback (place o.plan.addresses) o.jobs.image := by
  obtain ⟨native,stage⟩ := e.image bound checked o
  exact ⟨native,stage,trace.finalBytes⟩

/-- Leave the separate layout and contents obligations with their owners.
They need only handle the file actually opened from these stores. -/
theorem localCaller (bound : r.bind e.pop = .ok x) (checked : r.diagnose e.pop x = .ok d)
    (trace : Trace (e := e) o place header more seg)
    (extra : List SystemLink.Meaning.Section) (places : SystemLink.Meaning.Places) (startup : Nat)
    (allowed : PC.program.allows extra = true)
    (empty : places.startup = some (startup,startup))
    (interp : DriverNoInterpreter.NoInterp o.jobs.image)
    (count : places.count = 0) (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (fields : ∀ file, File.open o.jobs.image places.startup = .ok file →
      let c : Case := ⟨PC.program.grown extra,places,file⟩
      DriverOwesJoin.Layout c ∧ DriverOwesJoin.Contents c ∧ c.startsAndStops = true) :
    e.Local .caller := by
  have read := trace.finalBytes
  exact ⟨x,d,bound,checked,o,⟨⟨extra,places,startup,allowed,empty,read.headers,
    read.kind,interp,count,bare,fields⟩⟩⟩

#print axioms Trace.finalBytes
#print axioms caller
#print axioms localCaller
end DriverImageOpen.Pc
