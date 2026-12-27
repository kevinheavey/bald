import IncrementalElfJoined
import IncrementalElfLeadsCases
import IncrementalElfCoverageCases

/-! One retained caller, two real calls, a weak definition in file 7
and a new strong winner in file 4. Work slot zero is command row two.
The body is eight bytes into the new section. -/
open Aeneas Aeneas.Std Result IncrementalElfNames
open IncrementalElfNames.Cases (key weak fresh)
open IncrementalElfLeads.Cases (caller scan text calls input call object image previous current)
open ChangedNames (Full Moved Touched)
namespace IncrementalElfJoined.Sample

def oldRow : IncrementalElfRetained.Row := ⟨⟨7#u32,[1]⟩,.prior 0⟩
def client : IncrementalElfRetained.Row := ⟨⟨9#u32,[1]⟩,.prior 1⟩
def added : IncrementalElfRetained.Row := ⟨⟨4#u32,[3]⟩,.work 0⟩
def tables : IncrementalElfRetained.Tables :=
  ⟨[oldRow.toObject,client.toObject,⟨4#u32,[]⟩],[oldRow,client,added],[added.toObject]⟩
def prior : Patch := ⟨fun _ => False,fun u => ∃ x ∈ tables.old, x.contains u,fun _ _ => none⟩

def command : Cmd where
  rule _ t := resolve (rows scan.files t)
  load _ _ := True
  root _ said := if (said key 4#u32).isSome then IncrementalElfRetained.Active tables else prior.has

def link (b : Bool) : Image :=
  { image b with kept := ChangedNames.Reached command (image b) }

theorem full (b : Bool) : Full command (link b) where
  loads _ := Iff.rfl
  binds n := by
    have eq : (link b).said n = fun f => (object b f).says n := by
      funext f; simp [ChangedNames.Link.said,link,image]
    rw [eq]; rfl
  keeps u := by
    constructor
    · intro h
      change ChangedNames.Reached command (image b) u at h
      induction h with
      | root root => exact .root root
      | own _ ref ih => exact .own ih ref
      | «name» _ use eq ih => exact .name ih use eq
    · intro h
      change ChangedNames.Reached command (image b) u
      induction h with
      | root root => exact .root root
      | own _ ref ih => exact .own ih ref
      | «name» _ use eq ih => exact .name ih use eq

def jobs : Files := [4#u32,4#u32]

open IncrementalElfCoverage in
#guard work (fun k => if k = Cases.identity (toStr "f.o") (toStr "f.o") then [4#u32] else [])
  [Cases.patch "f.o" "f.o",Cases.patch "f.o" "f.o"] [] == jobs

theorem moved : Moved (link false) (link true) 4#u32 := by
  left
  intro same
  have eq := congrArg (fun i => i.says key) same
  simp [link,image,object,IncrementalElfNames.Cases.input] at eq

theorem touched : Touched (link false) (link true) key :=
  ⟨_,moved,.inr (by simp [link,image,ChangedNames.Link.said,object,IncrementalElfNames.Cases.input])⟩

theorem detected (f) (h : Moved (link false) (link true) f) : f ∈ jobs := by
  by_cases eq : f = 4#u32
  · simp [eq,jobs]
  rcases h with diff | diff
  · exact absurd (by simp [link,image,object,IncrementalElfNames.Cases.input,eq]) diff
  · exact absurd Iff.rfl diff

theorem elections : Elections scan (link false) (link true) jobs where
  scheduled f _ n := by
    by_cases h : n = key
    · exact .inl (by simp [scan,h])
    · exact .inr (by simp [rows,link,image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said,h])
  contents n k mem := by
    obtain ⟨rfl,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [scan] using mem)
    rw [reused detected]
    have eq : rows scan.files ((link true).said key) = [weak,fresh] := by
      simp [scan,rows,link,image,object,IncrementalElfNames.Cases.input,ChangedNames.Link.said,weak,fresh]
    rw [eq]
    exact List.Perm.swap _ _ []
  numbered _ _ _ r mem := by
    rcases (show r = fresh ∨ r = weak by simpa [scan] using mem) with rfl | rfl <;> rfl
  ran n k mem := by
    obtain ⟨_,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [scan] using mem)
    exact accepted.mpr ⟨fresh,rfl,rfl⟩

def sec (u : Site) : Section :=
  if u = caller then text else
    { text with index := if u.2 = 3 then 3#usize else 1#usize, relas := .from [] (by simp) }

def strings (f : IncrementalElfNames.File) (i : Nat) := if f = 9#u32 ∧ i = 1 then key else []

def data (buf : IncrementalElfLeads.Data) (code : List Std.U8) : Data where
  tables := tables
  scan := scan
  commandSlot _ := 2
  spelling := strings
  sectionAt := sec
  address k i := if k = 0 ∧ i = 3 then some 12280#u64 else none
  out := ⟨previous,current code,
    fun u => if u = caller then calls buf else ⟨u,fun f j => strings f j.val,sec u,8192#u64,input⟩,
    fun u => ⟨u,fun f j => strings f j.val,sec u,12280#u64,input⟩,fun _ => 8192#u64⟩

variable {buf : IncrementalElfLeads.Data} {code : List Std.U8}

private theorem sites {u} (active : IncrementalElfRetained.Active tables u) :
    u = (7#u32,1) ∨ u = caller ∨ u = (4#u32,3) := by
  obtain ⟨r,mem,f,i⟩ := active
  obtain ⟨a,b⟩ := u
  change a = r.file at f
  subst a
  simp [tables] at mem
  rcases mem with rfl | rfl | rfl <;> simp [oldRow,client,added] at i <;> subst b
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem transcript (u : Site) :
    IncrementalElfRetained.refs ((data buf code).walker u) =
    if u = caller then [.Name 1#usize,.Name 1#usize] else [] := by
  have cast : UScalar.cast .Usize 1#u32 = 1#usize := by scalar_tac
  by_cases h : u = caller
  · simp [IncrementalElfRetained.refs,Data.walker,data,sec,h,text,call,SectionTargets.targets,
      SectionTargets.Here,SectionTargets.Local,cast]
  · simp [IncrementalElfRetained.refs,Data.walker,data,sec,h]

theorem reads : Reads (data buf code) (link true) where
  index u active := by
    rcases sites active with rfl | rfl | rfl <;> simp [data,sec,caller,text]
  localRef _ _ _ h := False.elim h
  relocation u _ n h := by
    change u = caller ∧ n = key at h
    obtain ⟨rfl,rfl⟩ := h
    rw [show (data buf code).sectionAt caller = text by simp [data,sec]]
    refine ⟨rfl,call 1#u64,List.mem_cons_self,_,rfl,by decide,?_⟩
    simp [Data.strings,data,strings,caller,call]
  localSlot r _ i _ j mem := by
    rw [transcript] at mem
    split at mem <;> simp at mem
  ask u _ j mem := by
    rw [transcript] at mem
    split at mem
    · rename_i h
      simp at mem
      subst j
      simp [h,data,Data.strings,strings,caller,scan]
    · cases mem
  placed n k answer r mem := by
    obtain ⟨_,rfl⟩ := (show n = key ∧ k = 0#usize by simpa [data,scan] using answer)
    change r ∈ [fresh] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨added,12280#u64,rfl,rfl,rfl,List.mem_cons_self,rfl,rfl⟩

/-- Even with the correct election and a live section, a base that
mistakes the function address for the section address is rejected. -/
theorem wrong_base :
    ¬Reads { data buf code with address := fun k i =>
      if k = 0 ∧ i = 3 then some 12288#u64 else none } (link true) := by
  intro h
  obtain ⟨_,a,_,_,_,_,eq,offset⟩ := h.placed key 0#usize List.mem_cons_self fresh List.mem_cons_self
  change some 12288#u64 = some a at eq
  cases eq
  change (12288#u64).val = (12288#u64).val + (8#u64).val at offset
  exact absurd offset (by decide)

/-- A valid batch index cannot double as the current row index.
Row zero still belongs to the old weak provider. -/
theorem wrong_slot :
    ¬Reads { data buf code with commandSlot := id } (link true) := by
  intro h
  obtain ⟨r,_,get,src,_⟩ := h.placed key 0#usize List.mem_cons_self fresh List.mem_cons_self
  change some oldRow = some r at get
  cases get
  cases src

#print axioms wrong_slot
#print axioms full
#print axioms moved
#print axioms touched
#print axioms detected
#print axioms elections
#print axioms reads
#print axioms wrong_base
end IncrementalElfJoined.Sample
