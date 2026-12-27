import DriverGnuDomain
import DriverRepeatedPaths
import SystemLinkArchiveProofs

/-! Opening regular file arguments on one GNU snapshot, before selection.
The raw checks do not imply that the object reader accepts the bytes. -/
namespace LinkReference.Equivalence.DriverDomainOpen
open CoreLink DriverGnuDomain
open SystemLink (Input ObjectFile)
open SystemLink.Stages.Chosen (numbered numbered_get numbered_nodup)

abbrev Entry := String × ScriptSource.Flags

def arguments (xs : List Entry) : List ScriptSource.Argument :=
  xs.map fun x => .file x.1 x.2

/-- Directness below guarantees that the fallback is unreachable. -/
def edit (disk : Files) (r : System.Reader) (p : String) :=
  SystemLink.Finish.edit r.finish r.options p false ((disk.read p).getD ByteArray.empty)

variable {disk : Files} {xs : List Entry} {r : System.Reader}

/-- The option prefix fixes the path suffix uniquely, even with optional stripping. -/
theorem directOfDomain {strip : Bool} {paths : List String}
    (domain : Domain disk (argv strip paths)) : ∀ p ∈ paths, Direct disk p := by
  obtain ⟨other,ps,eq,_,_,direct⟩ := domain
  have same : paths = ps := by
    cases strip <;> cases other <;> simp [argv] at eq <;> exact eq
  exact same.symm ▸ direct

private theorem runBind {α β : Type} (x : Snapshot α) (f : α → Snapshot β) :
    (x >>= f).run disk = (x.run disk).bind (fun a => (f a).run disk) := rfl

/-- Each occurrence uses its own flags. The first edit failure, including
its diagnostic, is the failure of the entire batch. -/
theorem openInputs (r : System.Reader) (direct : ∀ p ∈ xs.map Prod.fst, Direct disk p) :
    (System.openInputs r (arguments xs) : Snapshot _).run disk =
      ((xs.map Prod.fst).mapM (edit disk r)).map (List.map Input.object) := by
  induction xs with
  | nil => rw [arguments, List.map_nil, System.openInputs]; rfl
  | cons x xs ih =>
    rw [List.map_cons] at direct
    obtain ⟨b,_,_,read,step⟩ := (direct _ List.mem_cons_self).openFile
    have head : (System.openInput r (.file x.1 x.2) : Snapshot _).run disk =
        (edit disk r x.1).map Input.object := by
      rw [step, edit, read]; rfl
    rw [show arguments (x :: xs) = .file x.1 x.2 :: arguments xs from rfl,
      System.openInputs, List.map_cons, List.mapM_cons]
    simp only [runBind, head, ih (fun p hp => direct p (List.mem_cons_of_mem _ hp))]
    cases edit disk r x.1 <;> cases (xs.map Prod.fst).mapM (edit disk r) <;> rfl

/-- GNU gathering without inserted requests goes straight through this batch. -/
theorem gathered (j : LinkReference.Command.Job) (src : ScriptSource.State) (o : SystemLink.Options)
    (gnu : o.lazy = false) (asks : j.loading.asks.isEmpty = true)
    (files : src.files = arguments xs) (direct : ∀ p ∈ xs.map Prod.fst, Direct disk p) :
    (System.gathered j src o : Snapshot _).run disk =
      ((xs.map Prod.fst).mapM (edit disk ⟨j.finish,o⟩)).map (List.map Input.object) := by
  unfold System.gathered System.asking
  simp only [gnu, asks, Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
    ite_false, ite_true, files, runBind, openInputs _ direct]
  cases (xs.map Prod.fst).mapM (edit disk ⟨j.finish,o⟩) <;> rfl

/-- These switches can change or truncate the byte array stored in an object. -/
structure Full (r : System.Reader) : Prop where
  wrap : r.finish.wrap.isEmpty = true
  exports : r.finish.exports = none
  loaded : r.finish.loadedOnly = false

private theorem edit_read (full : Full r) {p : String} {b : ByteArray}
    (read : disk.read p = some b) :
    edit disk r p = ((fun x : ObjectFile => {x with withheld := false}) <$>
      SystemLink.Finish.slim r.finish <$> SystemLink.Finish.bound r.finish <$>
      SystemLink.Resolved.plain r.options <$> ObjectFile.read p b) := by
  unfold edit SystemLink.Finish.edit
  rw [read,full.wrap,full.exports]
  rfl

/-- Object-reader success suffices. This needs no successful opening,
selection or link as a premise. -/
theorem accepts (full : Full r) (direct : ∀ p ∈ xs.map Prod.fst, Direct disk p)
    (reads : ∀ p ∈ xs.map Prod.fst, ∃ b obj, disk.read p = some b ∧ ObjectFile.read p b = .ok obj) :
    ∃ inputs, (System.openInputs r (arguments xs) : Snapshot _).run disk = .ok inputs := by
  rw [openInputs r direct]
  suffices ∃ fs, (xs.map Prod.fst).mapM (edit disk r) = .ok fs by
    obtain ⟨fs,h⟩ := this
    rw [h]
    exact ⟨fs.map Input.object,rfl⟩
  clear direct
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at reads
    obtain ⟨b,obj,read,parsed⟩ := reads _ List.mem_cons_self
    obtain ⟨fs,tail⟩ := ih (fun p h => reads p (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.mapM_cons,edit_read full read,parsed,tail]
    exact ⟨_,rfl⟩

private theorem retained (full : Full r) {p : String} {f : ObjectFile}
    (direct : Direct disk p) (ok : edit disk r p = .ok f) :
    f.path = p ∧ disk.read p = some f.bytes ∧ regular f.bytes = true := by
  obtain ⟨_,_,_,b,read,small⟩ := direct
  rw [edit_read full read] at ok
  cases h : ObjectFile.read p b with
  | error e => rw [h] at ok; cases ok
  | ok obj =>
    obtain ⟨path,bytes⟩ := ObjectFile.read_bytes h
    rw [h] at ok
    cases ok
    simp only [SystemLink.Finish.slim, full.loaded, Bool.false_and, Bool.false_eq_true, ite_false]
    cases hb : r.finish.wrapBinds.isEmpty <;> cases hu : r.options.unique <;>
      simp [SystemLink.Finish.bound,SystemLink.Resolved.plain,hb,hu,path,bytes,read,small]

private theorem ordered (full : Full r) {paths : List String} {fs : List ObjectFile}
    (direct : ∀ p ∈ paths, Direct disk p) (ok : paths.mapM (edit disk r) = .ok fs) :
    fs.map (·.path) = paths ∧
      ∀ f ∈ fs, disk.read f.path = some f.bytes ∧ regular f.bytes = true := by
  induction paths generalizing fs with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨f,hf,tail⟩ := bind_ok.mp ok
    obtain ⟨rest,hr,last⟩ := bind_ok.mp tail
    cases last
    obtain ⟨path,read,small⟩ := retained full (direct _ List.mem_cons_self) hf
    obtain ⟨names,all⟩ := ih (fun q h => direct q (List.mem_cons_of_mem _ h)) hr
    refine ⟨by rw [List.map_cons,names,path],?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · rw [path]; exact ⟨read,small⟩
    · exact all g mem

/-- Number the actual returned paths. Even identical files have distinct
identities, with the ordinal counting only earlier equal arguments. -/
theorem positions (full : Full r) (direct : ∀ p ∈ xs.map Prod.fst, Direct disk p)
    {inputs : List Input} (ok : (System.openInputs r (arguments xs) : Snapshot _).run disk = .ok inputs) :
    ∃ fs : List ObjectFile, inputs = fs.map Input.object ∧ fs.map (·.path) = xs.map Prod.fst ∧
      (numbered (fs.map (·.path))).Nodup ∧
      ∀ i : Nat, ∀ hi : i < xs.length, ∃ f : ObjectFile,
        inputs[i]? = some (.object f) ∧ f.path = xs[i].1 ∧
        disk.read xs[i].1 = some f.bytes ∧ regular f.bytes = true ∧
        (numbered (fs.map (·.path)))[i]? =
          some (xs[i].1, ((xs.take i).map Prod.fst).count xs[i].1) := by
  rw [openInputs r direct] at ok
  cases h : (xs.map Prod.fst).mapM (edit disk r) with
  | error e => rw [h] at ok; cases ok
  | ok fs =>
    rw [h] at ok
    cases ok
    obtain ⟨names,all⟩ := ordered full direct h
    refine ⟨fs,rfl,names,numbered_nodup _,?_⟩
    intro i hi
    have len := congrArg List.length names
    simp only [List.length_map] at len
    have hf : i < fs.length := len.symm ▸ hi
    have path : fs[i].path = xs[i].1 := by
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hf]
        using congrArg (fun ps => ps[i]?) names
    refine ⟨fs[i],by simp [hf],path,?_,(all _ (List.getElem_mem hf)).2,?_⟩
    · rw [← path]; exact (all _ (List.getElem_mem hf)).1
    · rw [names,numbered_get _ _ (by simpa using hi),List.getElem_map,List.map_take]

#print axioms openInputs
#print axioms gathered
#print axioms accepts
#print axioms positions
end LinkReference.Equivalence.DriverDomainOpen
