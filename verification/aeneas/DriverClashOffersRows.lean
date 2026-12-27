import DriverDriveMemberHeader
import DriverBindTablesRows
import DriverBindOrigins

/-! Recover a direct strong definition from the parser that delivered
this occurrence. The GNU directory guard excludes SHT_SYMTAB_SHNDX,
including after alignment repair. -/
open Aeneas Aeneas.Std Result bald_input_parse LinkBytes
namespace LinkReference.Equivalence.DriverClashOffers
open DriverReadJoin DriverBindOrigins
open DriverGnuDomain (regular)
open Relr.Elf.Objects (FileInfo)
set_option maxHeartbeats 2000000
section
variable {σ υ : Type} [Foreign σ] [Calls σ] [bald_output_apply_types.Foreign υ]
  {r : Reader σ υ} {u : BaldStage.Parsed υ} {n : Nat} {path : String}
  {b : ByteArray} {f : FileInfo}

omit [Calls σ] in
private theorem noIndex {d : Slice Std.U8} {hs scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    (reg : regular (bytes d.val) = true) (carry : Carried a u.file)
    (o : ObjectOf d hs scan t a) : u.file.shndx_ext.val = [] := by
  have none : scan.shndx_ext = none := by
    cases eq : scan.shndx_ext with
    | none => rfl
    | some p =>
      obtain ⟨j,m⟩ := p
      obtain ⟨_,x,at_,kind,_⟩ := o.seen.extra j m eq
      obtain ⟨lt,hx⟩ := List.getElem?_eq_some_iff.mp at_
      have left : j.val < hs.sections.val.length := by rwa [o.repaired.length_eq]
      have same := (same_kind ((List.forall₂_iff_get.mp o.repaired).2 j.val left lt)).2.1
      simp only [List.get_eq_getElem,hx] at same
      exact ((DriverRawGroups.physical reg o.headers (List.getElem?_eq_getElem left)).2.1
        (same.symm ▸ kind)).elim
  rw [carry.shndx_ext,o.shndx_ext]
  cases eq : scan.symtab with
  | none => exact (o.tables.none_ eq).2
  | some i =>
    obtain ⟨_,_,_,_,_,_,empty,_⟩ := o.tables.some_ i eq
    exact empty none

theorem strong (laws : Contracts r) (reg : regular b = true)
    (good : Eligible path b f) (given : Delivered r n path b f u)
    {j : Nat} {s} (row : f.symbols[j]? = some s)
    (global : s.binding = 1) (pos : 0 < s.sect) (low : s.sect < 0xff00) :
    Definition u f j s := by
  obtain ⟨h,short,d,a,data,_,run,_,_,stamp,carry,_⟩ := given
  have read : Relr.Elf.Objects.readInfoAs 8 1 (bytes d.val) = .ok f := by rw [data]; exact h.read
  obtain ⟨_,_,_,o,_⟩ := object_run laws.layouts rfl run read
  have empty := noIndex (by rw [data]; exact reg) carry o
  have arch := DriverDriveMember.machine laws.layouts rfl read run
  have ordinary := good.2.2.1
  simp only [DriverProductionParse.ordinary,Bool.and_eq_true] at ordinary
  obtain ⟨_,eq,_,_,_,wide,little,_⟩ := DriverProductionParse.present laws.layouts
    rfl rfl read (by rw [data]; exact ordinary.2)
      (by rw [data]; exact DriverProductionParse.unmarked good.2.2.2) run
  cases Option.some.inj eq
  refine ⟨by rw [stamp]; exact arch,by rw [stamp]; exact wide,by rw [stamp]; exact little,
    row,global,pos,low,?_⟩
  intro x slot bad
  obtain ⟨i,k,hi,call,_⟩ := (h.symbols.2 _ _ _ slot row).sect
  have get : u.file.symbols.index_usize i = ok x := by simp [Slice.index_usize,hi,slot]
  have sentinel : x.st_shndx = 65535#u16 := UScalar.eq_of_val_eq bad
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx at call
  rw [get,bind_ok,sentinel] at call
  simp [Slice.index_usize,empty,bald_output_apply_types.bald_elf_types.SHN_XINDEX] at call

end
variable {σ : Type} [Foreign σ] [Calls σ] {n : Nat} {b : ByteArray} {f : FileInfo}
open DriverBindTables
open DriverProductionRoot (Raw)
open DriverProductionCarry (Kept across)
open DriverGnuDomain (Domain argv)

variable {reader : DriverReadJoin.Reader σ (Kept σ)} {cmd i disk strip paths x}
  {raw : List (Raw (DriverBindTables.Object σ))} {us : Slice (DriverBindTables.Object σ)}

/-- The same position in the reference and the translated walk. In
particular a different spelling cannot be offered at this position. -/
theorem atRow (laws : Contracts reader) (domain : Domain disk (argv strip paths))
    (read : Batch reader cmd i disk x paths raw) (val : us.val = raw.map Raw.object)
    (lt : n < paths.length) (source : disk.read paths[n] = some b)
    (info : Relr.Elf.Objects.readInfoAs 8 1 b = .ok f)
    {j : Nat} {s} (row : f.symbols[j]? = some s)
    (global : s.binding = 1) (pos : 0 < s.sect) (low : s.sect < 0xff00)
    (home : ∃ h, f.sections[s.sect]? = some h) :
    (∀ text, Offer (raw.map Raw.object) (decoded raw) (walk us) text n j ↔ s.name = text) ∧
    ∃ u y, raw[n]? = some ⟨paths[n],b,u⟩ ∧ (walk us).files.val[n]? = some (walkFile u) ∧
      (walkFile u).symbols.val[j]? = some y ∧ y.st_info.val = s.info ∧
      y.st_shndx.val = s.sect ∧ BaldStage.text u.file.strtab y.st_name.val = s.name := by
  have pass : Pass us := passOf (by rw [val]; exact DriverBindTables.batch laws domain read)
  obtain ⟨_,_,u,src,good,here,given⟩ := read.each n lt
  cases Option.some.inj (src.symm.trans source)
  cases Except.ok.inj (good.2.1.symm.trans info)
  obtain ⟨_,_,disk_,reg⟩ :=
    (DriverDomainOpen.directOfDomain domain _ (List.getElem_mem lt)).read
  cases Option.some.inj (disk_.symm.trans source)
  have defn := strong laws reg good given row global pos low
  have slot : (raw.map Raw.object)[n]? = some u := by rw [List.getElem?_map,here]; rfl
  have file : (walk us).files.val[n]? = some (walkFile u) := by
    rw [← val] at slot; simp [walk,DriverPassKeep.fast,across,slot]
  have eq : decoded raw n = f := by simp only [decoded,here,info]
  constructor
  · intro text
    constructor
    · rintro ⟨_,_,_,d,rfl,_⟩
      exact congrArg Relr.Elf.Objects.Symbol.name
        (Option.some.inj ((eq ▸ row : (decoded raw n).symbols[j]? = some s).symm.trans d.row))
    intro same
    refine ⟨u,s,slot,by rw [eq]; exact defn,same,?_,?_⟩
    · rw [pass.noLoss]; rfl
    intro v atV
    cases Option.some.inj (file.symm.trans atV)
    obtain ⟨_,get⟩ := home
    have len := given.1.sections.length_eq
    have bound : s.sect < (walkFile u).sections.val.length := by
      simpa [walkFile,across,len] using (Array.getElem?_eq_some_iff.mp get).1
    exact ⟨_,List.getElem?_eq_getElem bound,
      pass.clear _ (List.mem_of_getElem? file) _ (List.getElem_mem bound)⟩
  obtain ⟨y,get,same⟩ := bald_resolve_walk.reading given.1.toReadsTables (symbols u) row
  refine ⟨u,y,here,file,get,same.info,?_,same.spelling⟩
  have direct : y.st_shndx.val ≠ 0xffff := defn.direct (bald_resolve_walk.sym y) (by
    rw [(symbols u).symbols,List.getElem?_map,get]; rfl)
  rcases bald_resolve_walk.placed (symbols u) get same with wide | reserved | ordinary
  · exact (direct wide.1).elim
  · have bad := reserved.2.2.2
    unfold LinkIndex.inputLargeCommon at bad
    omega
  · exact ordinary.2.symm

#print axioms strong
#print axioms atRow
end LinkReference.Equivalence.DriverClashOffers
