import DriverScanUsesFlags
import DriverProductionFlagsScan
import DriverScanDirect
import BaldStageNames

/-! Pass the resolution to scan_pre. Only the symbol type column of
the producer's separate translation of ObjectFile is needed. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanUses
open DriverProductionFlags DriverScanSeeds DriverScanDirect
open Scan.Forms Scan.Static Scan.Loop
open BaldStage (Binding Parsed Match)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [Foreign σ]
  {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)} {t : Inputs σ}
  {r : bald_elf_abi.Rela}
  {b : Binding σ} {us : List (Parsed σ)} {a i f j : Nat}

/-- Wiring at the first scan. In particular the file-global vectors
are borrowed intact, with no lookup result assumed. -/
structure Tables (files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ)))
    (res : bald_reloc.bald_resolve_types.Resolution (σ := ρ))
    (us : List (Parsed σ)) (b : Binding σ) (t : Inputs σ) : Prop where
  reached : Reached files res b t
  objects : us.map (·.file) = t.options.files.val
  object : t.options.files.val[t.file.val]? = some t.obj
  maps : t.common.resolution.file_globals.val.map (·.val) = b.files
  borrow : t.common.resolution.file_globals.val[t.file.val]? = some t.globals
  info : files.val.map (fun v => v.symbols.val.map (·.st_info)) =
    us.map (fun u => u.file.symbols.val.map (·.st_info))

variable (h : Tables files res us b t)
include h

theorem Tables.lookup {u x} (file : us[t.file.val]? = some u)
    (hit : b.of us t.file.val i = some x) :
    u.file = t.obj ∧ ∃ id, globalAt (context t) i = some id ∧ b.globals[id.val]? = some x := by
  have obj := h.object
  rw [← h.objects,List.getElem?_map,file,Option.map_some] at obj
  have same := Option.some.inj obj
  have ids : b.files[t.file.val]? = some t.globals.val := by
    rw [← h.maps,List.getElem?_map,h.borrow]; rfl
  simp only [Binding.of,file,Option.bind_eq_bind,Option.bind_some,same] at hit
  split at hit
  · contradiction
  rename_i le
  simp only [ids,Option.bind_some] at hit
  obtain ⟨id,atId,atX⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨same,id,?_,atX⟩
  unfold globalAt
  exact (ite_eq_left (Nat.le_of_not_lt le)).trans atId

theorem Tables.provider {u z} {o : bald_reloc.bald_input_types.InputSymbolId}
    (hf : o.file.val = f) (hj : o.sym.val = j)
    (file : us[f]? = some u) (slot : u.file.symbols.val[j]? = some z) :
    ∃ s, GlobalFlags.Symbol files o s ∧ s.st_info = z.st_info := by
  have eq := congrArg (fun l => l[f]?) h.info
  simp only [List.getElem?_map,file,Option.map_some] at eq
  obtain ⟨v,atV,rows⟩ := Option.map_eq_some_iff.mp eq
  have entry := congrArg (fun l => l[j]?) rows
  simp only [List.getElem?_map,slot,Option.map_some] at entry
  obtain ⟨s,atS,info⟩ := Option.map_eq_some_iff.mp entry
  exact ⟨s,⟨v,hf.symm ▸ atV,hj.symm ▸ atS⟩,info⟩

/-- Both directions at a reached section. The IFUNC exception concerns
the provider, even when the undefined symbol itself has type NOTYPE. -/
theorem Tables.exact {u y x o v z}
    (file : us[t.file.val]? = some u)
    (caller : u.file.symbols.val[(row r).symbol]? = some y) (zero : y.st_shndx = 0#u16)
    (hit : b.of us t.file.val (row r).symbol = some x) (sec : x.def = .Section o)
    (hf : o.file.val = f) (hj : o.sym.val = j)
    (provider : us[f]? = some v) (slot : v.file.symbols.val[j]? = some z) :
    ∃ id, globalAt (context t) (row r).symbol = some id ∧
      (Use (context t) r ↔ ¬ ((do let n ← bald_reloc.bald_input_types.GlobalId.index id
                                  bald_reloc.swept res n) = ok false ∧ z.st_info.val % 16 = 10)) := by
  obtain ⟨obj,id,atId,atX⟩ := h.lookup file hit
  have defs := congrArg (fun l => l[id.val]?) h.reached.binding
  simp only [List.getElem?_map,atX,Option.map_some,sec] at defs
  obtain ⟨g,atG,d⟩ := Option.map_eq_some_iff.mp defs
  obtain ⟨s,defn,eq⟩ : ∃ s, g.def = .Section s ∧
      (⟨s.file,s.sym⟩ : bald_input_types.InputSymbolId) = o := by
    cases e : g.def <;> simp [definition,e] at d
    exact ⟨_,rfl,d⟩
  subst o
  obtain ⟨sym,here,info⟩ := h.provider (o := s) hf hj provider slot
  obtain ⟨flag,atFlag,call⟩ := indexed _ 0 _ _ h.reached.built id.val id g (Nat.zero_add _).symm atG
  obtain ⟨clear,iff⟩ := sectionBits defn here call
  rw [info] at iff
  refine ⟨id,atId,?_⟩
  rw [← iff,not_not]
  constructor
  · intro use
    obtain ⟨k,q,atK,atQ,_,off⟩ := use.flags
    cases Option.some.inj (atK.symm.trans atId)
    cases Option.some.inj (atQ.symm.trans atFlag)
    exact off
  · intro off
    rw [obj] at caller
    refine ⟨?_,⟨y,caller,zero⟩,id,flag,atId,atFlag,clear,off⟩
    change (t.pie || t.common.shared) = false
    rw [h.reached.fixed,h.reached.exe]; rfl

#print axioms Tables.lookup
#print axioms Tables.provider
#print axioms Tables.exact
end LinkReference.Equivalence.DriverScanUses
