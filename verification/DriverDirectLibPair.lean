import DriverDomainOpen
import DriverNoLibChoice

/-! Recover regular object reads from a successful GNU opening. The raw domain
alone permits malformed objects. Neither the reference library list nor the
reported file names are used to classify the bytes. -/
namespace LinkReference.Equivalence.DriverDirectLibPair
open CoreLink (Files Snapshot)
open SystemLink (Machine ObjectFile Input Resolved SharedFile)
open SystemLink.Meaning SystemLink.Stages
open DriverGnuDomain DriverDomainOpen DriverNoLibraries DriverNoLibChoice

theorem x86 {b : ByteArray} (raw : regular b = true) : Machine.ofFile b = some .x86 := by
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,beq_iff_eq,and_assoc] at raw
  obtain ⟨_,_,_,_,width,endian,_,_,_,code,_⟩ := raw
  have fmt : Relr.Elf.Format.of b = {} := by
    unfold Relr.Elf.Format.of
    rw [width,endian]
    rfl
  unfold Machine.ofFile
  rw [fmt]
  dsimp only
  rw [show Relr.Elf.Format.number {} b 18 2 = 62 from code]
  rfl

variable {disk : Files} {xs : List Entry} {r : System.Reader} {inputs : List Input}

/-- The ET_REL check already excludes a DSO, including when malformed
section contents will later cause the object reader to fail. -/
theorem noSharedRead {strip : Bool} {paths : List String}
    (domain : Domain disk (argv strip paths)) {path : String} (mem : path ∈ paths)
    {b : ByteArray} (read : disk.read path = some b) (fallback : String) (lib : SharedFile) :
    SharedFile.read path fallback b ≠ .ok lib := by
  obtain ⟨_,_,_,_,found,raw⟩ := directOfDomain domain path mem
  cases Option.some.inj (read.symm.trans found)
  intro accepted
  obtain ⟨_,machine,kind,_⟩ := SharedFile.read_exact accepted
  rw [Option.some.inj (machine.symm.trans (x86 raw))] at kind
  change Relr.Elf.number b 16 2 = 3 at kind
  simp only [regular,DriverGnuDomain.header,Bool.and_eq_true,beq_iff_eq,and_assoc] at raw
  obtain ⟨_,_,_,_,_,_,_,_,rel,_⟩ := raw
  rw [rel] at kind
  contradiction

/-- No requirement on loadedOnly. The read precedes any stripping of bytes. -/
theorem recover (direct : ∀ p ∈ xs.map Prod.fst, Direct disk p)
    (wrap : r.finish.wrap = []) (exports : r.finish.exports = none)
    (ok : (System.openInputs r (arguments xs) : Snapshot _).run disk = .ok inputs) :
    Regular disk (arguments xs) := by
  induction xs generalizing inputs with
  | nil => simp [Regular,arguments]
  | cons x xs ih =>
    rw [List.map_cons] at direct
    rw [show arguments (x :: xs) = .file x.1 x.2 :: arguments xs from rfl,
      System.openInputs] at ok
    obtain ⟨_,one,ok⟩ := System.snap_ok.mp ok
    obtain ⟨_,tail,_⟩ := System.snap_ok.mp ok
    have rest := ih (fun p hp => direct p (List.mem_cons_of_mem _ hp)) tail
    intro arg mem
    change arg ∈ .file x.1 x.2 :: arguments xs at mem
    rcases List.mem_cons.mp mem with rfl | later
    · have head := direct _ List.mem_cons_self
      obtain ⟨b,_,_,read,step⟩ := head.openFile
      obtain ⟨_,_,_,bytes,found,raw⟩ := head
      cases Option.some.inj (read.symm.trans found)
      rw [step,SystemLink.Finish.edit,wrap,exports] at one
      cases parsed : ObjectFile.read x.1 b with
      | error =>
        simp only [List.isEmpty_nil,ite_true,Option.isNone_none] at one
        change Except.map Input.object ((fun f : ObjectFile => {f with withheld := false}) <$>
          SystemLink.Finish.slim r.finish <$> SystemLink.Finish.bound r.finish <$>
          Resolved.plain r.options <$> ObjectFile.read x.1 b) = _ at one
        rw [parsed] at one
        cases one
      | ok f => exact ⟨_,_,b,f,rfl,read,x86 raw,parsed⟩
    · exact rest arg later

variable {j : Command.Job} {src : ScriptSource.State} {o : SystemLink.Options}
  {strip : Bool} {p : Selection}

/-- Recover the batch before pulling and exporting adjust the options. -/
theorem openedRegular (domain : Domain disk (argv strip (xs.map Prod.fst)))
    (paths : src.files = arguments xs) (wrap : j.finish.wrap = [])
    (exports : j.finish.exports = none)
    (ok : (System.opened j : Snapshot _).run disk = .ok (src,o,inputs)) :
    Regular disk src.files := by
  unfold System.opened at ok
  obtain ⟨⟨state,text⟩,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨opts,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,got,ok⟩ := System.snap_ok.mp ok
  split at ok
  · obtain ⟨_,failed,_⟩ := System.snap_ok.mp ok
    cases (show (Except.error _ : CoreLink.Result _) = Except.ok _ from failed)
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  obtain ⟨_,_,ok⟩ := System.snap_ok.mp ok
  cases Except.ok.inj ok
  unfold System.gathered at got
  simp only [wrap,List.isEmpty_nil,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false] at got
  obtain ⟨_,batch,_⟩ := System.snap_ok.mp got
  rw [paths] at batch ⊢
  exact recover (directOfDomain domain) (r := ⟨j.finish,opts⟩) wrap exports batch

/-- Probe the object reader independently of the shared-file reader. Use
the path stored by the decoder and count repeated occurrences in order. -/
def objectPath (disk : Files) : ScriptSource.Argument → Option String
  | .file path _ => do
    let bytes ← disk.read path
    let obj ← (ObjectFile.read path bytes).toOption
    return obj.path
  | _ => none

def report (disk : Files) (src : ScriptSource.State) (c : Chosen) : Chosen :=
  {fromReader disk src c with files := Chosen.numbered (src.files.filterMap (objectPath disk))}

theorem decoded {args : List ScriptSource.Argument} (reg : Regular disk args) :
    args.filterMap (objectPath disk) = ScriptSource.pathsOf args := by
  induction args with
  | nil => rfl
  | cons arg args ih =>
    obtain ⟨path,mode,b,f,rfl,read,_,parsed⟩ := reg arg List.mem_cons_self
    have head : objectPath disk (.file path mode) = some path := by
      simp [objectPath,read,parsed,Except.toOption,(ObjectFile.read_bytes parsed).1]
    rw [List.filterMap_cons,head,ih (fun a ha => reg a (List.mem_cons_of_mem _ ha))]
    rfl

theorem selection (domain : Domain disk (argv strip (xs.map Prod.fst)))
    (paths : src.files = arguments xs) (wrap : j.finish.wrap = [])
    (exports : j.finish.exports = none) (asks : j.loading.asks = [])
    (opened : (System.opened j : Snapshot _).run disk = .ok (src,o,inputs))
    (machine : o.machine = .x86) (gnu : o.lazy = false)
    (run : (System.program j : Snapshot _).run disk = .ok p) (c : Chosen) (extra : List Section) :
    Resolved.shareds inputs = [] ∧ p.link.source.libraries = #[] ∧
    (report disk src c).files = Chosen.numbered (ScriptSource.pathsOf src.files) ∧
    (report disk src c).libraries = [] ∧ LibraryRow (report disk src c) (p.grown extra) := by
  have reg := openedRegular domain paths wrap exports opened
  obtain ⟨none,empty,same,_⟩ := correspondence reg wrap asks opened machine gnu run c extra
  exact ⟨(reg.opened wrap asks opened).1,none,congrArg Chosen.numbered (decoded reg),empty,
    (row_iff _ _).mpr same⟩

end LinkReference.Equivalence.DriverDirectLibPair
