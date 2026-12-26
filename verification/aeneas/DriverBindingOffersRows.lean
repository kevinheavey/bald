import DriverStrongHome
import SystemLinkOfferProofs
import SystemLinkReader
import LinkReferenceSpared

/-! Ordinary, directly numbered definitions at the boundary between the two
reference readers. Nothing here mentions the global table returned by Bald. -/
namespace DriverBindingOffers
open SystemLink SystemLink.Meaning SystemLink.Stages Relr.Elf.Objects
open LinkObjects LinkResolve LinkPlan

/-- One strong candidate, counted with multiplicity. A second copy of the
same row also fails the test. Weak references need no special ordering. -/
def Sole (i : LinkResolve.Input) (f j : Nat) (z : Symbol) : Prop :=
  z.binding = 1 ∧ z.sect ≠ 0 ∧ z.sect < 0xff00 ∧
    strong (candidates i (key z.name)) = [fromSymbol f j z]

theorem Sole.wins {i f j z} (h : Sole i f j z) :
    oracle i (key z.name) = some (fromSymbol f j z) := by
  rw [oracle,h.2.2.2]
  rfl

/-- The System owner offers the name in the object's own summary. Restrict
to one spelling (no default-version aliases), unedited symbol rows and
direct section indices. A surviving part excludes both omission and loss. -/
structure Regular (p : Selection) (k : Key) (raw : List ByteArray)
    (i : LinkResolve.Input) (ps : List LinkObjects.Part) (f j : Nat) (z : Symbol) : Prop where
  file : f < p.link.source.files.size
  owner : p.link.source.globals[k]!.owner = .regular f j
  ordinary : p.link.source.files[f]!.path ≠ "<common>"
  offered : ∃ lost, (⟨p.link.name k,j,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈
    (p.link.source.files[f]!.summary lost).offers
  plain : definedNames (CoreLink.ofLetters z.name) = [CoreLink.ofLetters z.name]
  read : ∃ bytes path o info, raw[f]? = some bytes ∧ ObjectFile.read path bytes = .ok o ∧
    o.machine = .x86 ∧ readInfoAs 8 1 bytes = .ok info ∧ info.symbols[j]? = some z ∧
    p.link.source.files[f]!.symbols[j]! = o.symbols[j]!
  sole : Sole i f j z
  part : ∃ q ∈ ps, q.block.id = (fromSymbol f j z).sectionId
  kept : ¬ LinkReference.Spared.Lost i ps (fromSymbol f j z).sectionId

variable {p : Selection} {k : Key} {raw : List ByteArray} {i : LinkResolve.Input}
  {ps : List LinkObjects.Part} {f j : Nat} {z : Symbol}

/-- Recover spelling from summary membership and the common ELF row.
Only the System side supplies an owner. -/
theorem Regular.row (r : Regular p k raw i ps f j z) :
    DriverStrongHome.Strong p.link.source.files (p.link.name k) f j ∧
    p.link.name k = CoreLink.ofLetters z.name ∧
    p.link.source.files[f]!.symbols[j]!.location = .inside z.sect ∧
    p.link.source.files[f]!.symbols[j]!.value = z.value := by
  obtain ⟨lost,offered⟩ := r.offered
  obtain ⟨n,range,_,_,_,name,sym,_⟩ := ((ObjectFile.summary_exact _ lost).1 _).mp offered
  change j = n at sym
  subst n
  obtain ⟨offset,lt,eq⟩ := List.mem_range'.mp range
  obtain ⟨bytes,path,o,info,_,read,x86,old,atRow,same⟩ := r.read
  have shared := SystemLink.Reader.retained read x86 old
  have nz : j ≠ 0 := by omega
  obtain ⟨spell,bind,_,_,value,_⟩ := shared.decoded.symbols j z atRow nz
  have loc := shared.direct atRow nz r.sole.2.1 r.sole.2.2.1
  change p.link.name k ∈ definedNames (p.link.source.files[f]!.symbols[j]!.name) at name
  rw [same,spell,r.plain,List.mem_singleton] at name
  refine ⟨⟨r.file,by omega,?_,?_,.inl ⟨z.sect,?_⟩⟩,name,?_,?_⟩ <;>
    simp only [same,spell,name,bind,r.sole.1,loc,value]

theorem Regular.home (r : Regular p k raw i ps f j z) (global : p.link.isGlobal k = true) :
    Chosen.home p k = .inside (Chosen.called p f) z.sect z.value := by
  obtain ⟨_,_,loc,value⟩ := r.row
  simp [Chosen.home,Chosen.homeIn,Chosen.called,Linkage.place,Linkage.definition,
    global,r.owner,loc,value,r.ordinary]

#print axioms Sole.wins
#print axioms Regular.row
#print axioms Regular.home
end DriverBindingOffers
