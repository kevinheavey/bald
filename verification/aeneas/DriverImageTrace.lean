import DriverHeaderReturnPc
import DriverTraceAbsent
import DriverScopeJoinMeaning

/-! Decode the actual prefix returned by the static header projection.
The LOADs are the post-page vector, including its order and physical
addresses. No condition on the contents of the preceding table buffer. -/
namespace LinkReference.Equivalence.DriverImageTrace
open DriverHeaderReturn DriverHeaderTransport DriverTypedHeader
open DriverReadPages DriverTraceAbsent Relr.Elf
open SystemLink.Meaning DriverPositiveExample

def placed (s : Segment) : SystemLink.Segment :=
  ⟨1,s.flags.toNat,s.offset.toNat,s.vaddr.toNat,s.filesz.toNat,s.memsz.toNat,
    max 4096 s.align.toNat,s.paddr.toNat⟩

def stack : SystemLink.Segment := ⟨0x6474e551,6,0,0,0,0,16,0⟩

def rows (ss : List Segment) := ss.map placed ++ [stack]

private theorem plan {ss : List Segment} (small : ss.length + 1 < 65536) :
    Plan (rows ss) := by
  refine ⟨by simpa [rows] using small,?_,?_,stack,by simp [rows],rfl⟩
  · intro s m
    simp only [rows,List.mem_append,List.mem_map,List.mem_singleton] at m
    rcases m with ⟨t,_,rfl⟩ | rfl
    · exact ⟨show 1 < 256^4 by decide,t.flags.toNat_lt,t.offset.toNat_lt,t.vaddr.toNat_lt,t.paddr.toNat_lt,
        t.filesz.toNat_lt,t.memsz.toNat_lt,Nat.max_lt.mpr ⟨by decide,t.align.toNat_lt⟩⟩
    · simp [Fits,stack]
  · simp [rows,List.filter_map,Function.comp_def,placed,stack]
    rw [List.filter_eq_self.mpr (by intros; rfl)]

private theorem little_eq (n v : Nat) : little n v = digits n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [little,List.range_succ_eq_map,List.map_cons,List.map_map,digits,← ih,little]
    simp [Function.comp_def,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

private theorem table (ss : List Segment) :
    (encodePc e 62 n 4096 ss).programs = (rows ss).flatMap encoded := by
  have one (s : Segment) : load 4096 s = encoded (placed s) := by
    simp [load,row,little_eq,encoded,placed,program,DriverNoUnwindHeader.joined,
      Format.writeProgram,Format.encode]
  rw [encodePc,rows,List.flatMap_append,List.flatMap_map]
  change ss.flatMap (load 4096) ++ _ = ss.flatMap (fun s => encoded (placed s)) ++ _
  rw [funext one]
  rfl

private def ident (e : Extra) : List UInt8 :=
  [127,69,76,70,2,1,1,e.osabi,e.abi,0,0,0,0,0,0,0]

private theorem prefixBytes {out : ByteArray} {e : Extra} {ss : List Segment}
    (tail : List UInt8)
    (eq : out.data.toList = (encodePc e 62 (ss.length+1) 4096 ss).front ++ tail) :
    Serialized out (rows ss) ∧ number out 16 2 = 2 := by
  rw [Bytes.front,table] at eq
  let a := ident e ++ little 2 2 ++ little 2 62 ++ little 4 1 ++ little 8 e.entry.toNat
  let d := little 8 e.shoff.toNat ++ little 4 e.flags.toNat ++ little 2 64
  let n := e.shnum.toNat
  let z := little 2 64 ++ little 2 (if n ≥ 0xff00 then 0 else n) ++
    little 2 (if n-1 ≥ 0xff00 then 0xffff else n-1)
  have bytes : out.data.toList = a ++ digits 8 64 ++ d ++ digits 2 56 ++
      digits 2 (rows ss).length ++ z ++ (rows ss).flatMap encoded ++ tail := by
    simpa only [encodePc,elf,a,ident,d,z,n,rows,List.length_append,List.length_map,
      List.length_cons,List.length_nil,little_eq,List.append_assoc] using eq
  refine ⟨⟨a,d,z,tail,by simp [a,ident,little],by simp [d,little],by simp [z,little],bytes⟩,?_⟩
  apply DriverNoUnwindHeader.field (ident e)
    (little 2 62 ++ little 4 1 ++ little 8 e.entry.toNat ++ digits 8 64 ++ d ++ digits 2 56 ++
      digits 2 (rows ss).length ++ z ++ (rows ss).flatMap encoded ++ tail) rfl _ (by decide)
  simpa only [a,little_eq,List.append_assoc] using bytes

structure Returned (out : ByteArray) (ss : List Segment) : Prop where
  plan : Plan (rows ss)
  bytes : Serialized out (rows ss)
  kind : number out 16 2 = 2

variable {A S I Z M ε : Type} {src : DriverTypedHeader.Source S I Z M} {arch : A}
  {call : Option (Nat × List Z)} {last : List Z} {x : Fields A S I Z M}
  {err : ε} {e : Extra} {seg : Z → Segment} {t out : ByteArray}

private theorem passed {p : Prop} [Decidable p] {b : Except ε ByteArray}
    (ok : (if p then b else .error err) = .ok out) : p ∧ b = .ok out := by
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

/-- Invert success instead of assuming Pc, even for the row count,
stack policy, RELRO and spare slots. The page call fixes alignment. -/
theorem returned (pages : call = some (4096,last)) (joined : Joined src arch call x)
    (ok : run err e seg x t = .ok out) : Returned out (last.map seg) := by
  rw [(joined_iff _ _ pages _).mp joined] at ok
  unfold run at ok
  dsimp only [DriverTypedHeader.result] at ok
  obtain ⟨⟨_,count,small,_⟩,ok⟩ := passed ok
  rw [count] at ok small
  unfold copy at ok
  obtain ⟨fit,ok⟩ := passed ok
  cases ok
  have eq := copied err _ t fit
  rw [copy,ite_eq_left fit] at eq
  rw [Except.ok.inj eq]
  obtain ⟨bytes,kind⟩ := prefixBytes _ (splice _ t fit)
  exact ⟨plan small,bytes,kind⟩

variable {ss : List Segment}

theorem Returned.fields (h : Returned out ss) :
    DriverTraceOwes.noHeader out = true ∧ DriverNoInterpreter.NoInterp out := by
  refine ⟨missing h.plan h.bytes (fun _ _ => rfl),?_⟩
  intro i lt eq
  have read : parsed out = (rows ss).map program := decode h.bytes h.plan.small h.plan.fit
  have mem : Format.readProgram {} out (number out 32 8 + 56*i) ∈ parsed out :=
    List.mem_map_of_mem (f := fun j => Format.readProgram {} out (number out 32 8 + 56*j))
      (List.mem_range.mpr lt)
  rw [read] at mem
  obtain ⟨s,m,same⟩ := List.mem_map.mp mem
  have k : s.kind = 3 := (congrArg Format.Program.kind same).trans eq
  rcases h.plan.kinds m with one | stackKind <;> omega

theorem Returned.opened {f : File} {startup} (h : Returned out ss)
    (read : File.open out startup = .ok f) :
    Readback f.view (rows ss) ∧ TraceCoverage.bare f.view = true ∧ f.view.interp = none :=
  ⟨DriverReadPages.readback h.bytes h.plan.small h.plan.fit read,bare h.plan h.bytes (fun _ _ => rfl) read,
    (DriverNoInterpreter.noInterp_iff read).mpr h.fields.2⟩

open DriverRouteEvidence.Witness (j1)
open LinkEvaluate (go_is)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The command determines the static launch and the requested stack
permission. Check the latter on the last decoded row of this return. -/
theorem Returned.pilot {f : File} (h : Returned out ss) (extra : List Section)
    (w : SystemLink.Meaning.Places) (startup : w.startup.isSome = true)
    (read : File.open out w.startup = .ok f) :
    let c : Case := ⟨PC.program.grown extra,w,f⟩
    DriverNoInterpreter.Launch c ∧ Delivers .traces c ∧
      f.view.access.getLast? = some (DriverReadPages.seg (program stack),
        if j1.loading.executableStack then 7 else 6,16) := by
  have static := DriverNoInterpreter.program_static (j := j1) (p := PC.program)
    (by kernel_rfl) ((go_is _ _).symm.trans PC.programs)
  refine ⟨DriverNoInterpreter.launch static read h.kind h.fields.2,
    (DriverTraceOwes.delivers PC.bfd.1 DriverFramesPair.Example.regularPair extra
      startup h.fields.1 read).2.2,?_⟩
  rw [(h.opened read).1.access,rows,List.map_append,List.map_cons,List.map_nil,
    List.getLast?_concat]
  kernel_rfl

open DriverProductionObserve LinkRoutes

/-- Invert a successful emission before proving any store replay. Neither
the earlier writers' data nor Output.headers is needed for these fields. -/
theorem emitted {T : Types} {G P R D L : Type} {r : Sites T ε G P R D L}
    {native : L} (post : L → List Z)
    (pages : call = some (4096,post native)) (joined : Joined src arch call x)
    (installed : r.headers native = run err e seg x)
    (buffer : r.buffer native = (do
      let z ← r.fresh native
      let i ← r.content native z
      let b ← r.tables native i
      r.headers native b))
    (noId : r.emit native = r.buffer native) (ok : r.emit native = .ok out) :
    Returned out ((post native).map seg) := by
  rw [noId,buffer,installed] at ok
  have step {v : Except ε ByteArray} {k : ByteArray → Except ε ByteArray}
      (h : v >>= k = .ok out) : ∃ b, k b = .ok out := by
    cases v with
    | error => contradiction
    | ok b => exact ⟨b,h⟩
  obtain ⟨_,ok⟩ := step ok
  obtain ⟨_,ok⟩ := step ok
  obtain ⟨_,ok⟩ := step ok
  exact returned pages joined ok

/-- Use the very layout assigned by the checked continuation. The projection
of the post-page vector may depend on the native layout. -/
theorem checked {T : Types} {G P R D L : Type} {c : Calls T}
    {cfg : T.Settings} {us : List T.Object} {p : DriverProductionObserve.Prepared c cfg us}
    {r : Sites T ε G P R D L} {a : R} {d : D}
    (o : DriverProductionObserve.Output r p a d) (post : L → List Z)
    (pages : call = some (4096,post o.native)) (joined : Joined src arch call x)
    (installed : r.headers o.native = run err e seg x) :
    r.checked d = .ok o.jobs.image ∧ Returned o.jobs.image ((post o.native).map seg) := by
  have ok := o.result
  rw [o.checked,o.assigned] at ok
  exact ⟨o.result,emitted post pages joined installed o.buffer o.noId ok⟩

/-- The remaining PC32 obligations can use the entire decoded table,
including physical addresses, on the same opened file. -/
def Returned.image (h : Returned out ss) (extra : List Section)
    (places : SystemLink.Meaning.Places) (startup : Nat)
    (allowed : PC.program.allows extra = true)
    (empty : places.startup = some (startup,startup))
    (headers : DriverOpenStatic.Headers out) (count : places.count = 0)
    (fields : ∀ f, File.open out places.startup = .ok f → Readback f.view (rows ss) →
      let c : Case := ⟨PC.program.grown extra,places,f⟩
      DriverOwesJoin.Layout c ∧ DriverOwesJoin.Contents c ∧ c.startsAndStops = true) :
    DriverScopeJoin.Image out :=
  ⟨extra,places,startup,allowed,empty,headers,h.kind,h.fields.2,count,h.fields.1,
    fun f read => fields f read (h.opened read).1⟩

#print axioms returned
#print axioms Returned.fields
#print axioms Returned.opened
#print axioms Returned.pilot
#print axioms emitted
#print axioms checked
#print axioms Returned.image
end LinkReference.Equivalence.DriverImageTrace
