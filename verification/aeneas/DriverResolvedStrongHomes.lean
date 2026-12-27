import CoreLinkSplit
import DriverResolvedStrongFinish
import DriverResolvedStrongOwner

/-! Compute homes from the finished globals. Include GNU linker definitions,
which the section-only DriverBindingOffers table omits. -/
namespace DriverResolvedStrong
open BindFinish DriverBindingOffers
open BaldStage (Binding Parsed Match)
open SystemLink SystemLink.Meaning SystemLink.Stages
open bald_output_apply_types.bald_resolve_types (Definition Global)
open bald_resolve_walk (Inputs Contents Occurs)
open Relr.Elf.Objects (FileInfo Symbol)
open bald_resolve_assign (Three)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {m : Match} {us : List (Parsed α)} {raw : List ByteArray}
  {fs : Array ObjectFile} {b : Binding α}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}

def decode (ls : Labels) (us : List (Parsed α)) (d : bald_output_apply_types.bald_resolve_types.Definition) : Option Home :=
  match d with
  | .LinkerDefined => some .linker
  | _ => readHome ls us d

def pair (ls : Labels) (us : List (Parsed α)) (g : Global (σ := α)) : Option (String × Home) :=
  match (bald_output_apply_types.bald_resolve_types.Global.impl.name g).match with
  | .ok x => (decode ls us g.def).map fun h => (CoreLink.ofLetters (x.val.map (·.val)),h)
  | _ => none

def homes (ls : Labels) (us : List (Parsed α)) (b : Binding α) : Std.HashMap String Home :=
  table (b.globals.filterMap (pair ls us))

theorem image {n} (small : ∀ c ∈ n, c < 256) :
    Three n ↔ CoreLink.ofLetters n ∈ Resolved.assignedNames := by
  have eq : Resolved.assignedNames = (Resolved.assignedNames.map LinkReserved.ascii).map CoreLink.ofLetters := by decide
  constructor
  · intro h
    rw [eq]
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  · intro h
    have mem := List.mem_map_of_mem (f := CoreLink.letters) h
    rw [CoreLink.letters_exact small] at mem
    exact mem

private theorem bytes (x : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∀ c ∈ x.val.map (·.val), c < 256 := by
  intro c mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  exact v.hBounds

open private hit from DriverBindingOffersHome in
theorem Finish.home (fin : Finish spell inputs on read shown us b)
    {x n ls h} (mem : x ∈ b.globals) (sp : Spells x n) (found : decode ls us x.def = some h) :
    (homes ls us b)[CoreLink.ofLetters n]? = some h := by
  obtain ⟨v,vx,rfl⟩ := sp
  refine hit (List.mem_filterMap.mpr ⟨x,mem,by simp [pair,vx,found]⟩) ?_
  intro y hy
  obtain ⟨g,mg,entry_⟩ := List.mem_filterMap.mp hy
  unfold pair at entry_
  split at entry_
  · rename_i u ug
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp entry_
    have same := congrArg CoreLink.letters (congrArg Prod.fst eq)
    dsimp only at same
    rw [CoreLink.letters_exact (bytes u),CoreLink.letters_exact (bytes v)] at same
    have unique := fin.single mg mem (n := v.val.map (·.val))
      ⟨_,Aeneas.Std.Result.match.isOk.mp ug,same⟩ ⟨_,vx,rfl⟩
    rw [unique,found] at ha
    exact (congrArg Prod.snd eq).symm.trans (Option.some.inj ha).symm
  · cases entry_

variable {f j : Nat} {z : Symbol}

open private aux from CoreLinkSplit in
private theorem unversioned {n : String} (no : 64 ∉ CoreLink.letters n) :
    definedNames n = [n] := by
  have absent : '@' ∉ n.toList := fun mem => no (List.mem_map.mpr ⟨_,mem,rfl⟩)
  have split_ : n.splitOn "@" = [n] := by
    rw [String.splitOn,ite_eq_right (by decide)]
    exact aux n "@" '@' rfl (by decide) absent 0
  rw [definedNames,split_]

/-- The unversioned input condition of Together rules out aliases in
the reference summaries. The ELF null row cannot offer a definition. -/
theorem DirectRows.plain {sh} (d : DirectRows inputs sh infos us m raw fs)
    (occ : Occurs inputs sh infos route 0) : Plain fs := by
  intro f lt j valid global defined
  obtain ⟨_,_,_,_,read_,x86,old,eq⟩ := d.rows.reads _ lt
  have dec := (SystemLink.Reader.retained read_ x86 old).decoded
  rw [eq,dec.count] at valid
  have row := Array.getElem?_eq_getElem valid
  have nz : j ≠ 0 := by
    rintro rfl
    exact defined (by rw [eq]; exact (dec.empty _ row).2)
  obtain ⟨_,nm,bind,_⟩ := d.rows.symbol lt row nz
  rw [bind] at global
  obtain ⟨_,binding,_⟩ := d.rows.plain f lt _ _ row global
  have slot : m.slots[f]? = some f := by
    rw [d.slots,List.getElem?_range (by rw [← d.length,← d.rows.size]; exact lt)]
  have inside : f < inputs.files.val.length := d.size ▸ lt
  obtain ⟨_,_,_,_,_,_,_,one⟩ := d.together.file _ _ _ slot (List.getElem?_eq_getElem inside)
  rw [nm,bind]
  refine ⟨Nat.pos_of_ne_zero nz,unversioned ?_,binding⟩
  rw [CoreLink.letters_exact (occ.bytes _ _ _ inside row)]
  exact one.unversioned.1 j _ ⟨row,global⟩

#print axioms DirectRows.plain

theorem DirectRows.decode {sh} (d : DirectRows inputs sh infos us m raw fs)
    (lt : f < fs.size) (row : (infos f).symbols[j]? = some z)
    (small : z.sect < 0xff00) {ls : Labels} {s : bald_output_apply_types.bald_input_types.InputSymbolId}
    (file : s.file.val = f) (num : s.sym.val = j) :
    DriverResolvedStrong.decode ls us (.Section s) = some (.inside (ls f) z.sect z.value) := by
  have slot : m.slots[f]? = some f := by
    rw [d.slots,List.getElem?_range (by rw [← d.length,← d.rows.size]; exact lt)]
  obtain ⟨u,_,_,parsed,_,_,_,one⟩ := d.together.file _ _ _ slot (List.getElem?_eq_getElem (d.size ▸ lt))
  obtain ⟨x,atX,read_⟩ := bald_resolve_walk.reading one.reads one.carried row
  obtain ⟨v,k,hv,ran,sect⟩ := read_.sect
  rw [ite_eq_right (by unfold LinkIndex.inputLargeCommon; omega)] at sect
  have pos : Aeneas.Std.Usize.ofNatCore (show Aeneas.Std.U32 from s.sym).val (by scalar_tac) = v :=
    Aeneas.Std.UScalar.eq_of_val_eq (num.trans hv.symm)
  change readHome ls us (.Section s) = _
  simp only [readHome,pos]
  simp [file,num,parsed,one.carried.symbols,atX,ran,sect,read_.value]

/-- An entry for the provider, its exact status as a linker-owned name,
and the computed home. No Spelt, Bound or report assumption. -/
theorem Run.home (r : Run spell inputs on infos route read shown raw us m b fs)
    {ls : Labels} (lt : f < fs.size) (row : (infos f).symbols[j]? = some z)
    (one : z.binding = 1) (defn : z.sect ≠ 0)
    (sole : ∀ a i, DriverStrongHome.Strong fs (CoreLink.ofLetters z.name) a i → a = f ∧ i = j) :
    (b.Own z.name ↔ CoreLink.ofLetters z.name ∈ Resolved.assignedNames) ∧
    (homes ls us b)[CoreLink.ofLetters z.name]? = some
      (if CoreLink.ofLetters z.name ∈ Resolved.assignedNames then .linker else .inside (ls f) z.sect z.value) := by
  have global : z.binding ≠ 0 := by rw [one]; decide
  obtain ⟨x,_,mem,sp,_,source⟩ := r.cover lt row one defn sole lt row global rfl
  have d := r.direct 0 (by decide)
  have low := (d.rows.plain _ lt _ _ row global).2.2
  have eq := image ((r.occurs 0 (by decide)).bytes _ _ _ (d.size ▸ lt) row)
  rcases source with ⟨three,linker⟩ | ⟨no,s,section_,hf,hj⟩
  · rw [ite_eq_left (eq.mp three)]
    obtain ⟨v,vx,spell_⟩ := sp
    exact ⟨⟨fun _ => eq.mp three,fun _ => ⟨_,mem,linker,_,vx,spell_.symm⟩⟩,
      r.finished.home mem ⟨_,vx,spell_⟩ (by rw [linker]; rfl)⟩
  · have absent := mt eq.mpr no
    rw [ite_eq_right absent]
    refine ⟨⟨?_,fun h => absurd h absent⟩,r.finished.home mem sp (by rw [section_]; exact d.decode lt row low hf hj)⟩
    rintro ⟨y,hy,linker,v,vy,e⟩
    have same := r.finished.single hy mem ⟨_,vy,e.symm⟩ sp
    rw [same,section_] at linker
    cases linker

#print axioms image
#print axioms Finish.home
#print axioms DirectRows.decode
#print axioms Run.home
end DriverResolvedStrong
