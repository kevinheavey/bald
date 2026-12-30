import PeLinkMeaningCheck
import PeLinkMeaningFind
import PeLinkSystem
import CoreLinkClaim

/-! What it means that a linker is correct for PE: `EquivalentIf`, about whole links from the
command line and the files on the disk to the finished `.exe` or `.dll`. See clanker-docs/pe-link-claim.md.

`Right` says what a right file is, in terms of the files that a command selects, and does not mention
how any linker makes one. The Lean linker as a program only matters for which links have to succeed. It
meets the claim (`reference_equivalent`). -/
namespace PeLink.Meaning
open CoreLink PeLink.Link

/-! ## A command -/

/-- What starts a linker. -/
structure Call where
  /-- The name that the linker is called by. It decides how the arguments are read. -/
  name : String
  /-- The directories in the variable `LIB`. -/
  searches : List String := []
  args : List String

namespace Call
variable (c : Call)

/-- The name without directories. Windows ignores case. -/
def program : String := ((System.FilePath.mk c.name).fileName.getD "").toLower

def style : Style := if c.program.startsWith "lld-link" || c.program.startsWith "link" then .microsoft else .gnu

/-- GNU ld, which goes through libraries in order. Others load what a name asks for. -/
def bfd : Bool := c.program == "ld" || c.program.endsWith "-ld"

/-- Microsoft's linker, whose defaults differ from LLD's. -/
def visual : Bool := c.program.startsWith "link"

/-- What the command asks for, and the files that it selects. -/
def load [Disk m] (lax : Bool := false) : m Gathered :=
  Meaning.load c.style c.bfd c.visual (if c.style == .microsoft then c.searches else []) c.args lax

end Call

/-- An object file for another processor than the program. -/
def Gathered.foreign (g : Gathered) : Option String :=
  g.resolved.files.toList.findSome? fun
    | .object o => if o.machine.any (· != g.options.machine) then some s!"{o.path}: not an object for {g.options.machine.name}" else none
    | .import i => if i.machine != g.options.machine then some s!"{i.path}: not an import for {g.options.machine.name}" else none

/-- Why the files that a command selects contradict each other, if they do. -/
def Gathered.clashes (g : Gathered) : Option String := g.clash <|> g.foreign

/-- The program has thread-local data, and a directory for them that leads elsewhere. -/
def Link.untemplated (l : Link) : Bool :=
  !l.threadless && l.template.isNone && (List.range l.resolved.files.size).any fun f => (l.object? f).any fun o => (List.range o.sections.size).any fun n =>
    o.sections[n]?.any fun s => l.threadLocal f n s && s.size != 0

/-- A name that a file defines as the number zero and that a direct call or jump refers to, if every linker puts the image too far from
address zero for that. Only x64 has calls that reach less than all addresses and that no linker sends through a stub. -/
def Gathered.unreachable (g : Gathered) : Option String :=
  if g.options.machine != .x64 || g.options.job.base < 2^31 || g.link.Base 0x400000 then none else
  (List.range g.resolved.files.size).findSome? fun f => g.resolved.files[f]?.bind fun
    | .object o => (List.range o.sections.size).findSome? fun n => do
      let s ← o.sections[n]?
      if s.dropped || g.resolved.discarded f o n then none
      let q ← s.fixups.toList.find? fun q => q.kind == 4 && q.addend == 0 && s.calls q.offset &&
        (CoreLink.field s.data q.offset 4).toOption == some 0 && g.resolved.zeroed f q.target
      return (← o.symbols[q.target]?).name
    | .import _ => none

/-- A name that the DLL exports although it stands for a number. An export table only has addresses, which move with the DLL, so the number is
right only as long as the DLL stays at its base. GNU ld exports absolute symbols even if nobody asks, unless they lie below that base. -/
def Gathered.anchored (g : Gathered) : Option String :=
  let l := g.link
  let number := fun (name : String) => match l.named name with
    | .ok (.number n) => l.options.machine == .i386 || decide (l.options.job.base ≤ n)
    | _ => false
  let own := if !l.options.bfd || !l.exportsAll then [] else l.resolved.table.globals.toList.filterMap fun d => do
    let (f,k) ← l.resolved.named d.name
    if l.isShared d.name f k then some d.name else none
  (l.asked.filterMap (·.target.getRight?) ++ own).find? number

/-- The name that `--kill-at` leaves of two definitions, if nobody asked for the export. LLD takes the one that its hash table has first. -/
def Gathered.tied (g : Gathered) : Option String :=
  let l := g.link
  if !l.options.cuts then none else
  let left := l.definitions.map fun a => (a.cut false).name
  let named := Std.HashSet.ofList (l.options.exports.map (·.name))
  (left.foldl (init := (({} : Std.HashSet String),none)) fun (seen,found) n =>
    if seen.contains n && !named.contains n then (seen,found <|> some n) else (seen.insert n,found)).2

/-- Bounds that LLD and GNU ld give a value with MinGW, whatever files define. The Lean linker has none of them. -/
def bounds : List String := ["__data_start__","__data_end__","__bss_start__","__bss_end__"]

/-- The same for GNU ld alone: more bounds from its script, and what the headers say. For LLD these are ordinary names. -/
def scripted : List String :=
  "__IAT_start__ __IAT_end__ ___tls_start__ ___tls_end__ ___crt_xc_start__ ___crt_xc_end__ \
   ___crt_xi_start__ ___crt_xi_end__ ___crt_xl_start__ ___crt_xp_start__ ___crt_xp_end__ ___crt_xt_start__ ___crt_xt_end__ ___crt_xd_start__ \
   ___crt_xd_end__ __rt_psrelocs_start __rt_psrelocs_end __rt_psrelocs_size __dll__ __dll_characteristics__ __file_alignment__ __section_alignment__ \
   __loader_flags__ __major_image_version__ __minor_image_version__ __major_os_version__ __minor_os_version__ __major_subsystem_version__ \
   __minor_subsystem_version__ __subsystem__ __size_of_stack_reserve__ __size_of_stack_commit__ __size_of_heap_reserve__ __size_of_heap_commit__".splitOn " "

/-- One of these that a file defines. -/
def Gathered.taken (g : Gathered) : Option String :=
  (match g.resolved.weaks with
    | .first => bounds ++ scripted
    | .defined => bounds
    | _ => []).find? fun name => ((g.resolved.table.find? name).bind (·.chosen)).isSome

/-- Why the claim is not about a link, if it is not. Files that disagree on whether a name can be missing have no right program if it is:
LLD and Bald give the file that needs it a null address too, or whatever its fields can hold. For GNU ld such a name is undefined, but so is
one that has a weak definition. Bald takes that definition. A `_tls_used` that doesn't lead to thread-local data says nothing about the data that there are.
For `unreachable` all three linkers write a file. -/
def Gathered.beyond (g : Gathered) : Option String :=
  if g.link.untemplated then some "the program defines _tls_used, but not for its thread-local data" else
  if let some name := g.unreachable then some s!"a direct call to {name}, which a file defines as zero, out of its reach" else
  if let some name := g.anchored then some s!"an export of {name}, which is a number and no address" else
  if let some name := g.tied then some s!"--kill-at leaves the name {name} of two functions, and a hash table decides for LLD" else
  if let some name := g.taken then some s!"a file defines {name}, for which the linker has a value of its own" else
  if g.resolved.weaks = .first then
    (g.resolved.disputed false).head?.map (s!"only a weak definition of {·}, which GNU ld does not take for a file that needs one")
  else (g.resolved.disputed true).head?.map (s!"nothing defines {·}, and only some of the files can do without")

/-! ## A right file -/

theorem output_says {b : ByteArray} {v : View} {r : Runtime} {x : Output} (h : output b v r = .ok x) : x.view = v ∧ x.bytes = b := by
  unfold output at h
  split at h <;> obtain ⟨_,_,h⟩ := bind_ok.mp h <;> cases h <;> exact ⟨rfl,rfl⟩

/-- What the import libraries of the link offer. -/
def Link.sources (l : Link) : List (String × ImportName) :=
  (List.range l.resolved.files.size).flatMap fun f => (List.range ((l.object? f).elim 1 (·.sections.size))).filterMap (l.slotOf f)

/-- Each DLL of the file is one that a file of the link imports from, and so is each name. Windows does not start a
program if one is missing, even if nothing uses it. -/
def Link.Invites (l : Link) (v : View) : Prop :=
  ∀ m ∈ v.imports.toList, m.delayed = l.options.delayed.contains m.library.toLower ∧
    (∃ s ∈ l.sources, s.1 = m.library.toLower) ∧
    ∀ s ∈ m.slots.toList, ∃ t ∈ l.sources, t.1 = m.library.toLower ∧ sameSource m.delayed t.2 s.2 = true

/-- The file `b` is the program or DLL that the link `l` asks for: Windows can load it, and with some choice of
addresses it has the contents of the inputs. -/
structure RightAt (l : Link) (b : ByteArray) (x : Output) (r : Runtime) (im : Image) : Prop where
  /-- Windows accepts the file, and `x` is what it finds there. -/
  sound : Sound b x.view
  runtime : RuntimeFacts (x.view.memory b) r
  unwind : x.view.unwind = r.functions
  tls : x.view.tls = r.tls
  read : output b x.view r = .ok x
  /-- It is the program that the inputs describe. -/
  preserves : Preserves l x im
  invites : l.Invites x.view

def Right (l : Link) (b : ByteArray) : Prop := ∃ x r im, RightAt l b x r im

instance (l : Link) (v : View) : Decidable (l.Invites v) := inferInstanceAs (Decidable (∀ _ ∈ _, _ ∧ _ ∧ _))

/-- Check the file of any linker. `explain` finds the addresses and is not trusted. -/
def audit (explain : Link → Output → Image) (l : Link) (b : ByteArray) : Result (PLift (Right l b)) := do
  let ⟨(v,r),sound,runtime,unwind,tls⟩ ← examine b
  let ⟨x,read⟩ ← keep (output b v r)
  let im := explain l x
  let ok ← l.check x im (Find.describe l)
  let invites ← rule (l.Invites v) "the program imports something that its inputs do not"
  have same : x.view = v := (output_says read).1
  return ⟨x,r,im,by rw [same]; exact sound,by rw [same]; exact runtime,by rw [same]; exact unwind,by rw [same]; exact tls,
    by rw [same]; exact read,ok.down,by rw [same]; exact invites.down⟩

/-! ## The claim -/

/-- The Lean linker. It checks each file against the command and the inputs before it writes it. -/
def Call.link [Disk m] (c : Call) : m (Job × List (String × ByteArray)) := do
  let (j,out) ← Link.link c.style (if c.style == .microsoft then c.searches else []) c.args c.bfd c.visual
  let g ← c.load true
  if let some e := g.clashes then Disk.fail e else
  match out with
  | [] => Disk.fail "no output"
  | (path,b) :: more => do
    let _ ← Disk.lift (label "the finished file is wrong" (audit (fun l x => (find l x).im) g.link b))
    return (j,(path,b) :: more)

/-- The Lean linker as a function of the files that it can see and the command. `none` if it refuses. -/
def reference (c : Files × Call) : Option ByteArray :=
  ((c.2.link : Snapshot _).run c.1).toOption.bind fun x => x.2.head?.map (·.2)

/-- What a command selects from the files that it can see. -/
def selected (c : Files × Call) : Result Gathered := (c.2.load true : Snapshot Gathered).run c.1

/-- What the claim is about. -/
def claim : Subject (Files × Call) Gathered ByteArray where
  asks c g := selected c = .ok g ∧ g.beyond = none
  links c := (reference c).isSome = true
  clashes g := g.clashes.isSome = true
  right g := Right g.link

/-- `bald` is correct on the links that meet `on`, apart from those that `excused` lets it refuse. -/
abbrev EquivalentIf := claim.EquivalentIf

/-! ## The Lean linker meets the claim -/

private theorem bind_run {x : Snapshot α} {f : α → Snapshot β} {files : Files} {y : β} :
    (x >>= f).run files = .ok y ↔ ∃ a, x.run files = .ok a ∧ (f a).run files = .ok y := bind_ok

private theorem lift_run {x : Result α} {files : Files} {y : α} :
    (Disk.lift x : Snapshot α).run files = .ok y ↔ x = .ok y := by
  cases x <;> simp [Disk.lift,Disk.fail,pure]

/-- What the Lean linker writes is right, and it takes no files that contradict each other. -/
theorem Call.link_right {c : Call} {files : Files} {j : Job} {path : String} {b : ByteArray} {more : List (String × ByteArray)}
    (h : (c.link : Snapshot _).run files = .ok (j,(path,b) :: more)) :
    ∃ g, (c.load true : Snapshot Gathered).run files = .ok g ∧ g.clashes = none ∧ Right g.link b := by
  obtain ⟨⟨j',out⟩,_,h⟩ := bind_run.mp h
  obtain ⟨g,hg,h⟩ := bind_run.mp h
  refine ⟨g,hg,?_⟩
  split at h
  · cases h
  · rename_i none_
    split at h
    · cases h
    · obtain ⟨right,_,h⟩ := bind_run.mp h
      cases h
      exact ⟨Option.eq_none_iff_forall_ne_some.mpr none_,right.down⟩

theorem reference_right {c : Files × Call} {b : ByteArray} (h : reference c = some b) :
    ∃ g, selected c = .ok g ∧ g.clashes = none ∧ Right g.link b := by
  unfold reference at h
  cases ok : (c.2.link : Snapshot _).run c.1 with
  | error => simp [ok,Except.toOption] at h
  | ok x =>
    obtain ⟨j,out⟩ := x
    cases out with
    | nil => simp [ok,Except.toOption] at h
    | cons first more =>
      obtain ⟨path,b'⟩ := first
      simp only [ok,Except.toOption,Option.bind_some,List.head?_cons,Option.map_some,Option.some.injEq] at h
      exact h ▸ Call.link_right ok

/-- The Lean linker is correct on every link, and needs no excuse. -/
theorem reference_equivalent : EquivalentIf (fun _ => True) (fun _ => False) reference where
  accepts _ _ _ _ ok := .inl ok
  refuses c g _ asks clash := by
    cases ok : reference c with
    | none => rfl
    | some b =>
      obtain ⟨g',read,no,_⟩ := reference_right ok
      cases asks.1.symm.trans read
      simp [claim,no] at clash
  right c g b _ asks ok := by
    obtain ⟨g',read,_,right⟩ := reference_right ok
    cases asks.1.symm.trans read
    exact right

end PeLink.Meaning
