import DriverImageRequired
import DriverNoGrowPair
import DriverScopeJoin
import DriverComdatPrepPilot

/-! Required sections on the stripped ld.bfd pair. The no-GC command
admits no extra sections. Neither of its objects supplies an implicit
root and the command has no -u names. This field alone cannot certify
that the entry point or a relocation target is present. -/
namespace LinkReference.Equivalence.DriverImageRequired
open SystemLink SystemLink.Meaning DriverPositiveExample
open DriverProductionObserve (Native Output paths)
open DriverProductionRoot (Front calls expand_iff)
open DriverScopeJoin (Execution Caller)
open DriverComdatPrep (Projection table Extracted cleanPair prepareMask)
open DriverFreshExits (argv)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {extra : List Section}

theorem unchanged (ok : PC.program.allows extra = true) :
    PC.program.grown extra = PC.program := by
  rw [(DriverNoGrowPair.selection.unique {} extra).mp ok]
  exact (DriverNoGrowPair.unchanged {}).2.1

theorem noRoots (ok : PC.program.allows extra = true) :
    ∀ a ∈ (PC.program.grown extra).atoms, ¬ Needed (PC.program.grown extra) a := by
  rw [unchanged ok]
  have quiet : (PC.program.atoms.all fun a => !Live.implicit a.data) = true := by kernel_rfl
  have names : PC.program.options.undefined = [] := by kernel_rfl
  intro a mem need
  rcases need.2.2.2 with imp | named
  · have h := Array.all_eq_true_iff_forall_mem.mp quiet a mem
    simp [imp] at h
  · obtain ⟨name,member,_⟩ := (forced_iff _ _).mp named
    simp [names] at member

theorem required (ok : PC.program.allows extra = true) (w : SystemLink.Meaning.Places) (f : File) :
    (Case.mk (PC.program.grown extra) w f).required = true :=
  (required_iff _).mpr fun a mem need => (noRoots ok a mem need).elim

/-- Drop exactly one premise from Image.fields, preserving the single
opening and every other check. -/
theorem layout (ok : PC.program.allows extra = true) (w : SystemLink.Meaning.Places) (f : File) :
    let c := Case.mk (PC.program.grown extra) w f
    DriverOwesJoin.Layout c ↔
      c.listed = true ∧ c.apart = true ∧ c.enters = true ∧ c.ranges = true ∧
      c.walked = true ∧ c.headers = true ∧ c.stepped = true ∧ c.pages = true := by
  constructor
  · intro h
    exact ⟨h.listed,h.apart,h.enters,h.ranges,h.walked,h.headers,h.stepped,h.pages⟩
  · rintro ⟨l,a,e,r,v,h,s,p⟩
    exact ⟨l,a,required ok w f,e,r,v,h,s,p⟩

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {n : Native T ε G P R D L}
  {u : Caller n} {front : Front T} {t : LinkRoutes.Calls T} {fs : CoreLink.Files}
  {q : Projection T ε} (e : Execution u front (table q t) fs) {a : R} {d : D}

/-- Only the group and linkonce observations need to cross from the
actual eager parser. Read both arguments at their original ordinals. -/
def Extracts (q : Projection T ε) (front : Front T) (fs : CoreLink.Files) (x : T.Settings) : Prop :=
  ∀ i (h : i < paths.length) bytes obj file, fs.read paths[i] = some bytes →
    front.eager x i paths[i] bytes = some obj → ObjectFile.read paths[i] bytes = .ok file →
    Extracted (q.header obj) file

theorem mask (reads : DriverScopeDisk.Reads fs .caller)
    (seen : Extracts q front fs (n.settings e.g)) (bound : n.bind e.pop = .ok a) :
    n.kept a = fun _ _ => true := by
  obtain ⟨len,atRow⟩ := expand_iff.mp e.opened
  have size : List.length (α := T.Object) (n.objects e.pop) = 2 := by
    rw [e.files,List.length_map]
    exact len
  have plain : ∀ obj ∈ n.objects e.pop, DriverComdatPrep.Plain (q.header obj) := by
    rw [e.files]
    intro obj mem
    obtain ⟨row,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [len] at lt
    obtain ⟨b,obj,disk,parsed,eq⟩ := atRow i lt
    cases Option.some.inj (hit.symm.trans eq)
    match i with
    | 0 =>
      have same := Option.some.inj (disk.symm.trans reads.readA)
      exact (seen 0 lt b obj PC.a disk parsed (by rw [same]; exact PC.read_a)).plain
        (cleanPair .caller).1
    | 1 =>
      have same := Option.some.inj (disk.symm.trans reads.readB)
      exact (seen 1 lt b obj SystemExample.b disk parsed (by rw [same]; exact SystemExample.read_b)).plain
        (cleanPair .caller).2
    | i+2 => simp [paths] at lt; omega
  obtain ⟨drop,all⟩ := prepareMask q t (x := n.settings e.g) plain (by rw [size]; decide)
  have eq := Option.some.inj (e.prep.comdat.symm.trans drop)
  rw [e.gates.kept a bound,eq]
  exact all

/-- Use the same shape, addresses and mask as the writer, with no
assumption about a reference layout. The lookup conclusion also covers
the ordinary sections, for which required itself says nothing. -/
theorem production (reads : DriverScopeDisk.Reads fs .caller)
    (seen : Extracts q front fs (n.settings e.g)) (bound : n.bind e.pop = .ok a)
    (checked : n.diagnose e.pop a = .ok d) (o : Output n e.prep a d)
    (piece : T.Sections → Nat → Nat → Option (Nat × Nat))
    (output : T.Addresses → Nat → Option Nat)
    (w : SystemLink.Meaning.Places) (ok : PC.program.allows extra = true)
    (start : Nat) (empty : w.startup = some (start,start))
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    let p := PC.program.grown extra
    let rows := Rows.mk (piece (t.sections (n.frames o.native))) (output (n.addresses o.native))
    let places := rows.install (n.kept a) p w
    AsksSystemFor DriverGnuDomain.inv fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (calls front (table q t)) fs argv = some o.jobs.image ∧
    (∀ atom ∈ p.atoms, places.base[((atom.file,atom.data.index) : Section)]? =
      (piece (t.sections o.plan.frames) atom.file atom.data.index).bind fun slot =>
        (output o.plan.addresses slot.1).map (· + slot.2)) ∧
    ∃ f, File.open o.jobs.image places.startup = .ok f ∧ f.bytes = o.jobs.image ∧
      (Case.mk p places f).required = true := by
  have asks := DriverScopeDisk.casesOf (xs := argv) ⟨rfl,_,reads⟩
  rw [reads.kind] at asks
  obtain ⟨run,link⟩ := e.image bound checked o
  obtain ⟨f,read,bytes,_⟩ := headers.opened start
  rw [← empty] at read
  refine ⟨asks.1,run,link,?_,f,read,bytes,required ok _ f⟩
  intro atom mem
  rw [placed _ _ _ mem,mask e reads seen bound,o.frames,o.addresses]
  simp [Rows.address,guard,Option.map_eq_bind,Function.comp_def]

#print axioms noRoots
#print axioms layout
#print axioms mask
#print axioms production
end LinkReference.Equivalence.DriverImageRequired
