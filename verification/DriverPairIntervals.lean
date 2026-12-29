import DriverImageApartReturn
import DriverImageRanges
import DriverImageOpen

/-! Intervals for the stripped ld.bfd pair. The two initialized hosts
have different LOAD flags. Thus the header order already separates them
in memory and on disk. Empty NOBITS inputs need no carrier. -/
namespace LinkReference.Equivalence.DriverPairIntervals
open SystemLink.Meaning SystemLink.Stages DriverBaseIndex DriverPositiveExample
open DriverImageApart DriverProductionObserve Relr.Mapping
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The stored branch of BaldStage.Carries, in the coordinates of
one native output section. -/
structure Stored (h : LinkReference.Program) (flags a off n : Nat) : Prop where
  access : h.flags = flags
  start : h.segment.vaddr ≤ a
  stop : a + n ≤ h.segment.vaddr + h.segment.filesz
  file : off = h.segment.offset + (a - h.segment.vaddr)

structure Pair where
  text : Nat
  data : Nat
  bss : Nat
  codeOff : Nat
  dataOff : Nat

/-- Storage ID order, independently of the order of the LOADs. -/
structure HostsAt (q : Pair) (hs : Hosts) : Prop where
  code : hs[0]? = some (q.text,9)
  data : hs[1]? = some (q.data,2)
  zero : hs[2]? = some (q.bss,0)

structure Carried (q : Pair) (ps : List LinkReference.Program) : Prop where
  code : ∃ h ∈ ps, Stored h 5 q.text q.codeOff 9
  data : ∃ h ∈ ps, Stored h 6 q.data q.dataOff 2

private theorem eitherOrder {α : Type} {xs : List α} {R : α → α → Prop} {s t : α}
    (order : xs.Pairwise R) (ms : s ∈ xs) (mt : t ∈ xs) (ne : s ≠ t) :
    R s t ∨ R t s := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp ms with rfl | m <;> rcases List.mem_cons.mp mt with rfl | k
    · contradiction
    · exact .inl (first _ k)
    · exact .inr (first _ m)
    · exact ih rest m k

variable {q : Pair} {hs : Hosts} {b : ByteArray} {f : File} {layout : DriverImageOpen.Placement}

theorem separated (header : DriverImageOpen.Readback layout b)
    (live : Carried q layout.loads) :
    (q.text + 9 ≤ q.data ∨ q.data + 2 ≤ q.text) ∧
    (q.codeOff + 9 ≤ q.dataOff ∨ q.dataOff + 2 ≤ q.codeOff) := by
  obtain ⟨u,mu,fu,su,eu,ou⟩ := live.code
  obtain ⟨v,mv,fv,sv,ev,ov⟩ := live.data
  have ne : u ≠ v := by intro eq; subst v; omega
  rw [← header.loaded] at mu mv
  obtain ⟨hu,ku⟩ := List.mem_filter.mp mu
  obtain ⟨hv,kv⟩ := List.mem_filter.mp mv
  have lu := eq_of_beq ku
  have lv := eq_of_beq kv
  have ru := (header.headers.extent u hu lu).1
  have rv := (header.headers.extent v hv lv).1
  rcases eitherOrder header.headers.apart hu hv ne with next | next
  · obtain ⟨mem,disk⟩ := next lu lv
    unfold SeparateFiles at disk
    omega
  · obtain ⟨mem,disk⟩ := next lv lu
    unfold SeparateFiles at disk
    omega

theorem HostsAt.assigned (atHost : HostsAt q hs)
    (apart : q.text + 9 ≤ q.data ∨ q.data + 2 ≤ q.text) : DriverImageApart.Assigned hs := by
  refine ⟨by rw [atHost.code]; rfl,by rw [atHost.data]; rfl,by rw [atHost.zero]; rfl,?_⟩
  intro x y hx hy
  rw [atHost.code] at hx
  rw [atHost.data] at hy
  cases hx; cases hy
  exact apart

/-- All subranges starting in the stored section, including its last byte. -/
def Backed (b : ByteArray) (f : File) (a off n : Nat) : Prop :=
  ∀ i k, i < n → i + k ≤ n →
    off + i + k ≤ b.size ∧ f.view.offset b (a+i) k = some (off+i) ∧
    loadedByte f.view.segments (Relr.Elf.bytes b) (a+i) = some (Relr.Elf.bytes b (off+i))

theorem Stored.backed {h : LinkReference.Program} {flags a off n : Nat}
    (stored : Stored h flags a off n) (covered : DriverImageRanges.Coverage b f h.segment) :
    Backed b f a off n := by
  obtain ⟨_,start,stop,file⟩ := stored
  intro i k inside fit
  have part := covered.backed (a - h.segment.vaddr + i) k (by omega) (by omega)
  rw [show h.segment.vaddr + (a - h.segment.vaddr + i) = a+i by omega,
    show h.segment.offset + (a - h.segment.vaddr + i) = off+i by omega] at part
  exact part

/-- The zero branch of Carries uses memory coordinates only. This
works also for an entirely unbacked LOAD with an offset beyond EOF. -/
theorem tail {s : Segment} (covered : DriverImageRanges.Coverage b f s)
    {a n : Nat} (start : s.vaddr + s.filesz ≤ a) (stop : a+n ≤ s.vaddr+s.memsz)
    (i : Nat) (inside : i < n) :
    offsetOf f.view.segments (a+i) = none ∧
    loadedByte f.view.segments (Relr.Elf.bytes b) (a+i) = some 0 := by
  have part := covered.tail (a - s.vaddr + i) (by omega) (by omega)
  rwa [show s.vaddr + (a - s.vaddr + i) = a+i by omega] at part

def positions (q : Pair) : List (Nat × Nat) :=
  [(0,q.text),(1,q.data),(2,q.bss),(3,q.text+8),(4,q.data+1),(5,q.bss)]

private theorem positioned {read : Bin} (bin : Six read) (hosts : HostsAt q hs)
    (w : SystemLink.Meaning.Places) (f : File) :
    let c : Case := ⟨PC.program.grown [],places read hs w,f⟩
    c.present.Perm (positions q) := by
  have same : PC.program.grown [] = PC.program := by kernel_rfl
  rw [same]
  have range : List.range PC.program.atoms.size = [0,1,2,3,4,5] := by kernel_rfl
  have keys : (List.range PC.program.atoms.size).map (key PC.program) =
      [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl
  have idx : Indexed PC.program (positions q) := by
    refine ⟨by rw [keys]; decide,?_,?_⟩
    · simp only [positions,List.map_cons,List.map_nil]; decide
    · simp [positions,show PC.program.atoms.size = 6 by kernel_rfl]
  have rowsEq : rows PC.program read hs = positions q := by
    obtain ⟨a,b,c,d,e,g⟩ := bin
    rw [range] at keys
    simp only [List.map_cons,List.cons.injEq] at keys
    obtain ⟨u,v,x,y,z,t,_⟩ := keys
    simp [rows,range,u,v,x,y,z,t,a,b,c,d,e,g,hosts.code,hosts.data,hosts.zero,positions]
  unfold places
  rw [rowsEq]
  exact coverage idx (.refl _)

/-- Backing offsets exist only for the four initialized atoms. -/
def disk (q : Pair) : Nat → Option Nat
  | 0 => some q.codeOff
  | 1 => some q.dataOff
  | 3 => some (q.codeOff+8)
  | 4 => some (q.dataOff+1)
  | _ => none

def Interval (q : Pair) (c : Case) (i a : Nat) : Prop :=
  let d := c.data i
  a % d.align = 0 ∧
    match disk q i with
    | none => d.zero = true ∧ d.size = 0 ∧ c.holds i a = true
    | some off => d.zero = false ∧ off + d.size ≤ c.bytes.size ∧
      c.near a d.size = some off ∧ Backed c.bytes c.file a off d.size

theorem Backed.part {a off n : Nat} (h : Backed b f a off n)
    (j m : Nat) (pos : 0 < m) (fit : j + m ≤ n) :
    off+j+m ≤ b.size ∧ f.view.offset b (a+j) m = some (off+j) ∧
    Backed b f (a+j) (off+j) m := by
  obtain ⟨stop,near,_⟩ := h j m (by omega) fit
  refine ⟨stop,near,?_⟩
  intro i k inside ok
  simpa only [Nat.add_assoc] using h (j+i) k (by omega) (by omega)

private theorem intervals {v : SystemLink.Meaning.Places}
    (code : Backed f.bytes f q.text q.codeOff 9)
    (data : Backed f.bytes f q.data q.dataOff 2)
    (matched : (Case.mk (PC.program.grown []) v f).present.Perm (positions q))
    (aligned : Aligned (PC.program.grown []) (Case.mk (PC.program.grown []) v f).present) :
    let c : Case := ⟨PC.program.grown [],v,f⟩
    ∀ r ∈ c.present, Interval q c r.1 r.2 := by
  rw [show PC.program.grown [] = PC.program by kernel_rfl] at *
  intro c
  rintro ⟨i,a⟩ mem
  have eq : (c.data i).size = (extent PC.program i).1 ∧
      (c.data i).zero = (extent PC.program i).2.2 := by
    rw [data_source]; exact ⟨rfl,rfl⟩
  have align : a % (c.data i).align = 0 := by
    rw [data_source]; exact aligned _ mem
  have empty (size : (c.data i).size = 0) : c.holds i a = true := by
    simp [Case.holds,size,align]
  change Interval q c i a
  unfold Interval
  dsimp only
  refine ⟨align,?_⟩
  have sizes := DriverImageApart.inputs
  simp only [List.map_cons,List.cons.injEq] at sizes
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := sizes
  have m := matched.subset mem
  simp only [positions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp only [s0,s1,s2,s3,s4,s5] at eq
  all_goals simp only [disk,eq.1,eq.2,true_and]
  · simpa only [Nat.add_zero,Case.near,Case.bytes,Case.view,c] using code.part 0 8 (by decide) (by decide)
  · simpa only [Nat.add_zero,Case.near,Case.bytes,Case.view,c] using data.part 0 1 (by decide) (by decide)
  · exact empty eq.1
  · exact code.part 8 1 (by decide) (by decide)
  · exact data.part 1 1 (by decide) (by decide)
  · exact empty eq.1

variable {T : LinkRoutes.Types} {ε G P R D L S U : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D}

/-- One returned bin, one native assignment and one opening. No separate
alignment, host separation, translated offset or file length premises. -/
theorem written (o : Output r p a d) (v : Tables T.Bin S U)
    (storage : T.Addresses → Hosts) (project : L → DriverImageOpen.Placement)
    (returned : v.Returned o.plan.bin)
    (hosts : HostsAt q (storage (r.addresses o.native)))
    (header : DriverImageOpen.Readback (project o.native) o.jobs.image)
    (live : Carried q (project o.native).loads)
    (w : SystemLink.Meaning.Places) {point : Nat} (startup : w.startup = some (point,point)) :
    let chosen := places (v.read o.plan.bin) (storage o.plan.addresses) w
    r.checked d = .ok o.jobs.image ∧
    (q.codeOff + 9 ≤ q.dataOff ∨ q.dataOff + 2 ≤ q.codeOff) ∧
    ∃ f, File.open o.jobs.image chosen.startup = .ok f ∧ f.bytes = o.jobs.image ∧
      c.extent x us (r.binding a) (c.sections (r.frames o.native)) (r.addresses o.native) =
        some f.bytes.size ∧
      (∀ h ∈ (project o.native).loads, DriverImageRanges.Coverage o.jobs.image f h.segment) ∧
      let k : Case := ⟨PC.program.grown [],chosen,f⟩
      k.listed = true ∧ k.apart = true ∧ k.ranges = true ∧
      k.present.Perm (positions q) ∧ ∀ row ∈ k.present, Interval q k row.1 row.2 := by
  let chosen := places (v.read o.plan.bin) (storage o.plan.addresses) w
  obtain ⟨mem,diskApart⟩ := separated header live
  have bin := v.six returned
  obtain ⟨checked,fields⟩ := writer o v.read storage bin (hosts.assigned mem) w
  obtain ⟨file,opened,_,_⟩ := header.headers.opened point
  have start : chosen.startup = some (point,point) := startup
  rw [← start] at opened
  obtain ⟨listed,apart,align⟩ := fields file opened
  obtain ⟨_,bytes,size,ranges,covered⟩ := DriverImageRanges.written o
    (fun _ => chosen) (fun l => (project l).loads) [] start opened header.loaded
  rw [o.addresses] at hosts
  have matched := positioned bin hosts w file
  refine ⟨checked,diskApart,file,opened,bytes,size,covered,listed,apart,ranges,matched,
    intervals ?_ ?_ matched align⟩
  · obtain ⟨h,m,stored⟩ := live.code
    rw [bytes]
    exact stored.backed (covered h m)
  · obtain ⟨h,m,stored⟩ := live.data
    rw [bytes]
    exact stored.backed (covered h m)

#print axioms separated
#print axioms tail
#print axioms written
end LinkReference.Equivalence.DriverPairIntervals
