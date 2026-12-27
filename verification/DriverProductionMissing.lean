import DriverDirectLibPair
import DriverDomainNamesSelection
import DriverDomainRelaRows
import DriverMissingStrongDiagnostic

/-! Recover the exact relocation of an ordinary selected atom before scan.
The proof follows the last gather, including the possible second trim. -/
namespace LinkReference.Equivalence.DriverProductionMissing
open SystemLink SystemLink.Meaning SystemLink.Stages DriverGnuDomain DriverMissingStrong
open CoreLink (bind_ok)
set_option maxHeartbeats 1000000

def PC (d : SystemLink.Contribution) : Prop := ∀ r ∈ d.relocs, r.code = 2

private theorem readRows {path b o n} (reg : regular b = true)
    (read : ObjectFile.read path b = .ok o) (lt : n < o.sections.size)
    (alloc : o.sections[n]!.alloc = true) :
    o.sections[n]!.index = n ∧ backwards o.sections[n]! = false ∧ PC o.sections[n]! := by
  obtain ⟨f,reads⟩ := ObjectFile.read_reads read
  have x86 := Option.some.inj (reads.machine.symm.trans (DriverDirectLibPair.x86 reg))
  have slot : o.sections[n]? = some o.sections[n]! := by
    rw [getElem!_pos o.sections n lt,Array.getElem?_eq_getElem lt]
  obtain ⟨s,atRow,sec⟩ := reads.sections.2 _ _ slot
  have info := reads.info
  rw [x86] at info sec
  have tabs := Short.readInfo_tables info
  have ordered := DriverDomainRela.input reg tabs sec (.inl alloc)
  refine ⟨sec.index.trans ?_,?_,?_⟩
  · rw [tabs.sections,Array.getElem?_map,Array.getElem?_range] at atRow
    split at atRow
    · cases atRow; rfl
    · contradiction
  · rcases DriverDomainNames.sectionName reg read n lt with ⟨_,_,dead⟩ | name
    · cases alloc.symm.trans dead
    have valid : ∀ name ∈ DriverDomainNames.permitted,
        (name == ".ctors" || name.startsWith ".ctors." ||
          (name == ".dtors" || name.startsWith ".dtors.")) = false := by decide +kernel
    exact valid _ name
  · intro r mem
    obtain ⟨_,atRel⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨_,_,_,_,code,_⟩ := ordered.atIndex atRel
    exact code

theorem source {l : Resolved} (src : DriverDomainNames.Sources l) {f n}
    (cand : Live.candidate l f n = true) :
    let d := Live.at' l f n
    d.index = n ∧ Frames.named d = false ∧ backwards d = false ∧ PC d := by
  have place := Live.candidate_place cand
  simp only [Live.candidate,Bool.and_eq_true,Bool.not_eq_true'] at cand
  have plain := (src.noneNamed place cand.1.1 cand.2).1
  obtain ⟨_,_,_,reg,read,same⟩ := src _ _ place cand.1.1 cand.2
  have alloc := cand.1.1
  have lt := place.2
  unfold Live.at' at alloc plain ⊢
  rw [same] at lt alloc plain ⊢
  obtain ⟨idx,rest⟩ := readRows reg read lt alloc
  exact ⟨idx,plain,rest⟩

private theorem lower {d : SystemLink.Contribution} (rows : PC d)
    (alone shared pic sheds : Bool) (target : Nat → Edit.Target) :
    Edit.run .x86 alone shared pic sheds d target = .ok d := by
  have no : d.relocs.any (fun r => Lower.run.codes.contains r.code) = false := by
    apply Array.any_eq_false.mpr
    intro i hi
    rw [rows _ (Array.getElem_mem hi)]
    decide
  have tls : d.relocs.any (fun r => r.code == 19 || r.code == 20) = false := by
    apply Array.any_eq_false.mpr
    intro i hi
    rw [rows _ (Array.getElem_mem hi)]
    decide
  cases alone <;> cases sheds <;>
    simp only [Edit.run,beq_self_eq_true,ite_true,Bool.false_eq_true,ite_false,
      Lower.run,Lower.runShed,no,tls,Bool.and_false,Bool.not_false] <;> rfl

private theorem adapted {fate : Fate} {a b : Atom} (forward : backwards a.data = false)
    (ok : fate.adapt a = .ok b) : b.data.relocs = a.data.relocs := by
  unfold Fate.adapt at ok
  extract_lets c files at ok
  split at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; rfl
  · simp only [show backwards c = false from forward,Bool.false_and,Bool.false_eq_true,ite_false] at ok
    cases ok; rfl

private theorem edited {o : Options} {l : Linkage} {a b : Atom}
    (arch : o.machine = .x86) (rows : PC a.data) (ok : edit o l a = .ok b) :
    b.data.relocs = a.data.relocs := by
  unfold edit at ok
  dsimp only at ok
  rw [arch,lower rows] at ok
  cases ok
  rfl

structure Original (p : Selection) (a : Atom) : Prop where
  candidate : Live.candidate p.link.source a.file a.data.index = true
  index : (Chosen.original p a).index = a.data.index
  ordinary : Frames.named a.data = false
  rows : a.data.relocs = (Chosen.original p a).relocs
  pc : PC a.data

theorem gathered {fate : Fate} {index atoms} (ok : gather fate index = .ok atoms)
    (arch : fate.options.machine = .x86) (src : DriverDomainNames.Sources fate.link.source)
    (named : Std.HashSet Nat) {a : Atom} (mem : a ∈ atoms) :
    Original ⟨fate.options,fate.link,atoms.toArray,named,[]⟩ a := by
  unfold gather at ok
  obtain ⟨as,sel,ok⟩ := bind_ok.mp ok
  obtain ⟨bs,ad,ed⟩ := bind_ok.mp ok
  obtain ⟨b,hb,editOk⟩ := (mapM_exact ed).1 a mem
  obtain ⟨x,hx,adaptOk⟩ := (mapM_exact ad).1 b hb
  obtain ⟨out,list,sound⟩ := Live.select_exact sel
  rw [list] at hx
  obtain ⟨⟨⟨f,n⟩,y⟩,listed,rfl⟩ := List.mem_map.mp hx
  obtain ⟨file,cand⟩ := sound.files _ listed
  obtain ⟨idx,plain,forward,pc⟩ := source src cand
  have copy : y.data = Live.at' fate.link.source f n := sound.copied _ listed plain
  have fit := (adapt_fitted adaptOk).trans (edit_fitted editOk)
  have byRows := adapted (by rw [copy]; exact forward) adaptOk
  have codes : PC b.data := by unfold PC; rw [byRows,copy]; exact pc
  have rows := (edited arch codes editOk).trans byRows
  change y.file = f at file
  have ff := fit.file.trans file
  have ii : a.data.index = n := fit.index.trans ((congrArg Contribution.index copy).trans idx)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [ff,ii]; exact cand
  · unfold Chosen.original; rw [ff,ii]; exact idx
  · unfold Frames.named; rw [fit.name,copy]; exact plain
  · unfold Chosen.original; rw [rows,copy,ff,ii]
  · unfold PC; rw [rows,copy]; exact pc

theorem selected {fs xs p} (ask : AsksSystemFor inv fs xs p)
    (raw : ∀ file ∈ p.link.source.files, regular file.bytes = true)
    {a : Atom} (mem : a ∈ p.atoms) : Original p a := by
  have src := (DriverDomainNames.selected ask raw).1
  obtain ⟨_,_,run,covers,_⟩ := ask
  have arch := eq_of_beq (Bool.and_eq_true_iff.mp covers).1
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := System.snap_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,_⟩,trim,run⟩ := bind_ok.mp run
  cases run
  exact gathered (trim_exact trim).1 arch src _ (List.mem_toArray.mp mem)

#print axioms source
#print axioms gathered
#print axioms selected
end LinkReference.Equivalence.DriverProductionMissing
