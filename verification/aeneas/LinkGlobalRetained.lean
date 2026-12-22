import LinkGlobalRow

/-! Classify the defining section even for names that no relocation
reads. Absolute winners have a constant in the plan. For an ordinary
winner, an absent contribution is a real dropped section. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5600000

def present (j : Job) (x : Winning.Row) (sec : Nat) :=
  j.parts.any (fun p => p.block.id == sec + LinkIndex.stride * x.file)

structure Removed (j : Job) (x : Winning.Row) (s : Binding.Sym) (sec : Nat) : Prop where
  field : Binding.SectionField (Binding.extra x.bytes x.obj) x.index s.shndx.val sec
  positive : 0 < sec
  slot : sec < x.obj.sections.size
  inside : x.obj.sections.size < 2^32
  missing : present j x sec = false

def Backed (j : Job) (l : Layout) (d : Defn) (x : Winning.Row) (s : Binding.Sym) :=
  (s.shndx.val = shnAbs ∧ target l d = s.value.val) ∨
    ∃ sec, Ordinary l x s sec ∧ present j x sec ∧ target l d = base l x sec + s.value.val

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {k : Nat} {d : Defn}

theorem classified (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d) :
    ∃ x s spelling, Winning.locate r d = some x ∧ Input x s spelling ∧ s.size.val = d.size ∧
      ((Retained j d.sectionId ∧ Backed j l d x s) ∨
       (¬Retained j d.sectionId ∧ ∃ sec, Removed j x s sec)) := by
  obtain ⟨ms,idx,b,f,i,t,archive,member,read,hit,row,fit,origin,kind,defn,bounds⟩ :=
    Winning.fileRow ready win raw
  have limit := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,member⟩)
  obtain ⟨s,word,input,same,field⟩ := decode idx limit read row fit kind
  obtain ⟨rfl,_⟩ := winner_origin ready win
  subst d
  refine ⟨_,s,word,hit,input,same.size,?_⟩
  rcases bounds with abs | ⟨sec,atSec,range⟩
  · obtain ⟨ms',loaded,source⟩ := prepared_inputs ready
    rw [archive] at loaded
    cases loaded
    let c : Absolute := ⟨fromSymbol idx i t,t⟩
    have entry : c ∈ j.absolute := (parse_constants source c).mpr
      ⟨⟨idx,b,f,_,member,read,row,abs,by change t.kind ≠ 4; omega,rfl⟩,win⟩
    exact .inl ⟨.inr (.inr ⟨c,entry,rfl⟩),
      .inl ⟨same.sect.absolute abs,(absolute_target ready image entry).2.2.1.trans same.value.symm⟩⟩
  have inside := (Array.getElem?_eq_some_iff.mp atSec).choose
  have table := (tables read).2.1
  have ordinary : t.sect ≠ inputAbs := by unfold inputAbs; omega
  simp only [defines,beq_iff_eq,ite_eq_right ordinary,Bool.and_eq_true,bne_iff_ne] at defn
  have pos := Nat.pos_of_ne_zero defn.1
  by_cases retained : Retained j (t.sect + LinkIndex.stride * idx)
  · obtain ⟨_,p,mem,_,eq,lt⟩ := section_target ready image archive member read atSec pos range retained
    rw [eq] at lt
    refine .inl ⟨retained,.inr ⟨t.sect,⟨field,pos,inside,table,?_⟩,?_,?_⟩⟩
    · rw [same.value,same.size]; exact lt
    · exact List.any_eq_true.mpr ⟨p,mem,beq_iff_eq.mpr eq⟩
    · rw [same.value]; rfl
  · refine .inr ⟨retained,t.sect,field,pos,inside,table,?_⟩
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp present
    exact retained (.inr (.inl ⟨p,mem,eq_of_beq eq⟩))

theorem backed (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d)
    (kept : Retained j d.sectionId) :
    ∃ x s spelling, Winning.locate r d = some x ∧ Input x s spelling ∧ s.size.val = d.size ∧
      Backed j l d x s := by
  obtain ⟨x,s,key,hit,h,size,kind⟩ := classified ready image host win raw
  exact ⟨x,s,key,hit,h,size,(kind.resolve_right (fun h => h.1 kept)).2⟩

end LinkReference.GlobalValue
