import DriverNoLibrariesInputs
import SelectionStage
import SystemLinkPrepareProofs

/-! The library condition of selection for direct GNU inputs. Track the two
lists independently. A successful reference choice cannot introduce a library,
and probing the supplied bytes with the library reader yields no names. -/
namespace DriverNoLibChoice
open SystemLink SystemLink.Meaning SystemLink.Stages
open LinkReference DriverNoLibraries
open CoreLink (Files Snapshot bind_ok)

private theorem included {i : Input} {xs : List Input} (mem : i ∈ xs) :
    Resolved.shareds [i] ⊆ Resolved.shareds xs := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · cases i <;> simp [Resolved.shareds]
    · specialize ih rest
      cases x <;> simp only [Resolved.shareds] <;> grind

private theorem listed {i : Input} {out : Outlook} {lib : SharedFile} {always s}
    (h : i.Has out (.shared lib always s)) : lib ∈ Resolved.shareds [i] := by
  generalize eq : Candidate.shared lib always s = x at h
  induction h with
  | object | member => cases eq
  | shared => cases eq; simp [Resolved.shareds]
  | group mem _ ih =>
    simpa [Resolved.shareds] using included mem (ih eq)

private theorem noneChosen {xs : List Input} {q : SystemLink.Request} {c : Choosing} {es : List Entered}
    (empty : Resolved.shareds xs = []) (h : q.Chooses xs c es) : c.libraries = #[] := by
  suffices c.libraries.toList = [] by simpa using this
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro lib mem
  obtain ⟨e,he,found⟩ := List.mem_filterMap.mp (h.history.libraries.mem_iff.mp mem)
  obtain ⟨before,after,eq⟩ := List.append_of_mem he
  obtain ⟨i,hi,x,has,enters,_⟩ := h.why before e after eq
  cases e with
  | object => cases found
  | shared =>
    cases x with
    | object => cases enters
    | shared =>
      have bad := included hi (listed has)
      rw [empty] at bad
      cases bad

variable {o : Options} {xs : List Input} {p : Selection} {named : List Nat}

/-- Even a group or archive is harmless here if no shared file occurs in
the search. The x86 restriction rules out machine-supplied inputs. -/
theorem selected (machine : o.machine = .x86) (gnu : o.lazy = false)
    (empty : Resolved.shareds xs = []) (ok : Chosen.choose o xs named = .ok p) :
    p.link.source.libraries = #[] := by
  unfold Chosen.choose at ok
  obtain ⟨⟨first,index⟩,settle,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨last,atoms⟩,trimmed,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨_,files,c,es,_,search,chosen,libs,_⟩ := settleNames_exact settle
  simp [Searched,gnu,supplied,machine] at search
  subst files
  obtain ⟨_,_,kept⟩ := trim_exact trimmed
  have h := kept.libraries
  rw [libs.1,noneChosen empty chosen] at h
  simpa using h

variable {disk : Files} {src : ScriptSource.State} {j : Command.Job}

/-- A direct-file projection for a library report. Probe even paths for
which the command would forbid a DSO. The fallback name is immaterial. -/
def probe (disk : Files) : ScriptSource.Argument → Option String
  | .file path _ => do
    let bytes ← disk.read path
    let lib ← (SharedFile.read path (SystemLink.named path) bytes).toOption
    return lib.soname
  | _ => none

theorem unread {args : List ScriptSource.Argument} (reg : Regular disk args) :
    args.filterMap (probe disk) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name mem
  obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp mem
  obtain ⟨path,mode,b,_,rfl,read,_,_⟩ := reg a ha
  cases ok : SharedFile.read path (SystemLink.named path) b with
  | error => simp [probe,read,ok,Except.toOption] at found
  | ok lib => exact reg.excludes ⟨⟨mode,ha⟩,read⟩ ok

/-- Only the named row of the very list quantified over by Chosen.Fits. -/
def LibraryRow (c : Chosen) (p : Selection) : Prop :=
  ∀ row ∈ c.conditions p, row.1 = "libraries" → row.2 = true

theorem row_iff (c : Chosen) (p : Selection) : LibraryRow c p ↔ c.sameLibraries p = true := by
  simp [LibraryRow,Chosen.conditions]

theorem exactLoads (empty : p.link.source.libraries = #[]) (c : Chosen) :
    c.sameLibraries p = true ↔ c.libraries = [] := by
  unfold Chosen.sameLibraries Resolved.loads
  rw [empty]
  cases c.libraries <;> simp

/-- Recover the actual choice, including the stack and input settings
computed after opening. The named indices depend on the trimmed linkage. -/
theorem programChoice
    (opened : (System.opened j : Snapshot _).run disk = .ok (src,o,xs))
    (run : (System.program j : Snapshot _).run disk = .ok p) :
    ∃ opts, opts.machine = o.machine ∧ opts.lazy = o.lazy ∧
      Chosen.choose opts xs (System.named xs p.link) = .ok p := by
  unfold System.program at run
  obtain ⟨⟨state,opt,inputs⟩,first,run⟩ := System.snap_ok.mp run
  rw [opened] at first
  cases first
  obtain ⟨opts,info,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨fate,index⟩,settle,run⟩ := bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trimmed,run⟩ := bind_ok.mp run
  cases run
  suffices opts.machine = o.machine ∧ opts.lazy = o.lazy by
    refine ⟨opts,this.1,this.2,?_⟩
    unfold Chosen.choose
    exact bind_ok.mpr ⟨_,settle,bind_ok.mpr ⟨_,trimmed,rfl⟩⟩
  unfold System.informed at info
  dsimp only at info
  split at info <;> obtain ⟨_,_,info⟩ := bind_ok.mp info <;> cases info <;> exact ⟨rfl,rfl⟩

/-- Fill only the library field from the direct reader. This is a model
projection. A production report still needs to justify its provenance. -/
def fromReader (disk : Files) (src : ScriptSource.State) (c : Chosen) : Chosen :=
  {c with libraries := src.files.filterMap (probe disk)}

/-- Growth changes atoms only. No premise about the reported names, the
rest of Fits, scan, or the output file is needed. -/
theorem correspondence (reg : Regular disk src.files) (wrap : j.finish.wrap = [])
    (asks : j.loading.asks = [])
    (opened : (System.opened j : Snapshot _).run disk = .ok (src,o,xs))
    (machine : o.machine = .x86) (gnu : o.lazy = false)
    (run : (System.program j : Snapshot _).run disk = .ok p) (c : Chosen)
    (extra : List Section) :
    p.link.source.libraries = #[] ∧ (fromReader disk src c).libraries = [] ∧
    (fromReader disk src c).sameLibraries (p.grown extra) = true ∧
    LibraryRow (fromReader disk src c) (p.grown extra) := by
  obtain ⟨opts,m,l,ok⟩ := programChoice opened run
  have empty := selected (m.trans machine) (l.trans gnu) (reg.opened wrap asks opened).1 ok
  have none : (fromReader disk src c).libraries = [] := unread reg
  have same := (exactLoads (p := p.grown extra) empty _).mpr none
  exact ⟨empty,none,same,(row_iff _ _).mpr same⟩

/-- For an existing report, including one that filters its inputs,
the library row reduces to provenance. The fallback passed to the decoder
can depend on the search mode. This does not assume any parser succeeds. -/
theorem row_iff_read (reg : Regular disk src.files) (wrap : j.finish.wrap = [])
    (asks : j.loading.asks = [])
    (opened : (System.opened j : Snapshot _).run disk = .ok (src,o,xs))
    (machine : o.machine = .x86) (gnu : o.lazy = false)
    (run : (System.program j : Snapshot _).run disk = .ok p) (c : Chosen) (extra : List Section) :
    LibraryRow c (p.grown extra) ↔ ∀ n ∈ c.libraries, ∃ path b fallback lib,
      Supplied disk src.files path b ∧ SharedFile.read path fallback b = .ok lib ∧ lib.soname = n := by
  have empty := (correspondence reg wrap asks opened machine gnu run c extra).1
  rw [row_iff,exactLoads (p := p.grown extra) empty]
  constructor
  · intro none
    simp [none]
  · intro reads
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n mem
    obtain ⟨_,_,_,_,supplied,read,_⟩ := reads n mem
    exact reg.excludes supplied read

end DriverNoLibChoice
