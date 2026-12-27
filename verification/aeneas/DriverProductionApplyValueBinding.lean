import DriverProductionApplyValueResolver

/-! Recover the reference row from the binding stage. The source file
and winning file can differ, as can the file ordinal and global ID. -/
open Aeneas Aeneas.Std Result bald_output_apply_types
open BaldStage (Parsed Binding Match StandsFor)
namespace DriverProductionApplyValue

variable {α ρ τ : Type} [Foreign α] [bald_layout_assign_symbols.Foreign ρ]
    [bald_layout_assign_values.Foreign τ]
    [bald_layout_assign_values.Calls τ] {x : Site ρ} {c : GlobalValues.Context τ}
    {us : List (Parsed α)} {b : Binding α} {m : Match} {d : LinkResolve.Defn}
    {slots : Slots.FileSymbolContext} {o : Slots.bald_input_types.ObjectFile}
    {f : Std.Usize} {n id : Std.U32} {ids : Slice Slots.bald_input_types.GlobalId}

def Site.provider (x : Site ρ) : bald_input_types.InputSymbolId := ⟨x.id.file,x.id.sym⟩

def Site.symbol (x : Site ρ) : bald_elf_abi.Sym :=
  ⟨x.sym.st_name,x.sym.st_info,x.sym.st_other,x.sym.st_shndx,x.sym.st_value,x.sym.st_size⟩

/-- Raw inputs at the provider. The offset and section agreement with the
reference will follow from StandsFor, including its section-number read. -/
structure Provider (us : List (Parsed α)) (x : Site ρ) : Prop where
  parsed : ∃ u, us[x.id.file.val]? = some u ∧ u.file.symbols.val[x.id.sym.val]? = some x.symbol
  row : x.obj.symbols.val[x.id.sym.val]? = some x.sym
  defined : x.sym.st_shndx.val ≠ 0
  direct : x.sym.st_shndx.val < 0xff00
  elf64 : x.obj.elf32 = false
  still : x.del.moves_symbols = ok false
  strong : x.sym.st_info.val / 16 = 1
  ordinary : x.sym.st_info &&& 15#u8 ≠ 10#u8

theorem Provider.regular (p : Provider us x) (stands : StandsFor us m x.provider d)
    (strong : d.binding = 1) :
    Regular x d ∧ d.sectionId = m.section x.id.file.val x.sec.val := by
  obtain ⟨u,here,read⟩ := p.parsed
  obtain ⟨w,s,i,k,file,row,num,ran,value,loc⟩ := stands
  unfold Site.provider at file row num loc
  have wu : w = u := Option.some.inj (file.symm.trans here)
  subst u
  have eq : s = x.symbol := Option.some.inj (row.symm.trans read)
  subst s
  have low := p.direct
  have ne : x.symbol.st_shndx ≠ bald_elf_types.SHN_XINDEX := by
    intro eq
    have h : x.sym.st_shndx.val = 65535 := (congrArg UScalar.val eq).trans (by unfold bald_elf_types.SHN_XINDEX; rfl)
    omega
  have lookup : Slice.index_usize w.file.symbols i = ok x.symbol := by
    simp [Slice.index_usize,num,read]
  have kEq : k = x.sec := by
    unfold bald_input_types.ObjectFile.sym_shndx at ran
    simp only [lookup,bind_ok,ne,ite_false,ok.injEq] at ran
    exact ran.symm
  have small : x.sec.val = x.sym.st_shndx.val := by
    rw [Site.sec,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have idx : BaldStage.index x.symbol k.val = x.sec.val := by
    rw [BaldStage.index,kEq,ite_eq_right]
    exact fun h => Nat.not_le_of_gt low h.1
  refine ⟨⟨p.row,p.defined,p.direct,p.elf64,p.still,p.strong.trans strong.symm,strong,p.ordinary,value⟩,?_⟩
  rw [idx] at loc
  rcases loc with ⟨same,_⟩ | ⟨abs,_⟩
  · exact same
  · unfold LinkIndex.inputAbs at abs
    omega

/-- The same file map and global rows in three translations. Only the
definition tags and physical indices of winners are needed from globals. -/
structure Routed (us : List (Parsed α)) (b : Binding α) (c : GlobalValues.Context τ)
    (slots : Slots.FileSymbolContext) (f : Std.Usize) (o : Slots.bald_input_types.ObjectFile)
    (ids : Slice Slots.bald_input_types.GlobalId) : Prop where
  source : ∃ u, us[f.val]? = some u ∧ u.file.first_global = o.first_global
  redirects : b.files[f.val]? = some ids.val
  globals : ∀ (i : Nat) (h : bald_resolve_types.Global (σ := α)) (s : bald_input_types.InputSymbolId), b.globals[i]? = some h → h.def = .Section s →
    ∃ w : Slots.bald_resolve_types.Global, slots.resolution.globals.val[i]? = some w ∧ w.def = .Section ⟨s.file,s.sym⟩
  records : ∃ gs olds swept, GlobalStage.Driven c swept gs olds slots.resolution.values.val ∧
    List.Forall₂ (fun h k => GlobalStage.Same h.def k.def) b.globals gs ∧
    gs.length ≤ olds.length ∧ ∀ j : Std.U32, swept j.val = DriverProductionApplyValue.swept slots j

theorem Routed.generation (route : Routed us b c slots f o ids) (use : Use slots f o n id ids)
    {h} (winner : b.of us f.val n.val = some h) (kind : h.def = .Section x.provider)
    (kept : DriverProductionApplyValue.swept slots id = false) : Generation c x slots id := by
  obtain ⟨u,source,first⟩ := route.source
  have atId : b.globals[id.val]? = some h := by
    simpa [BaldStage.Binding.of,source,first,Nat.not_lt_of_ge use.global,route.redirects,use.redirect]
      using winner
  refine ⟨kept,route.globals _ _ _ atId kind,?_⟩
  obtain ⟨gs,olds,swept,run,same,long,mask⟩ := route.records
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atId
  have inside : id.val < gs.length := same.length_eq ▸ lt
  have related := (List.forall₂_iff_get.mp same).2 id.val lt inside
  simp only [List.get_eq_getElem,eq,kind] at related
  refine ⟨gs,olds,swept,_,_,run,List.getElem?_eq_getElem inside,?_,
    List.getElem?_eq_getElem (lt_of_lt_of_le inside long),mask id⟩
  generalize gs[id.val].def = v at related ⊢
  cases related with
  | @placed _ y file sym =>
    obtain ⟨fi,sy⟩ := y
    have a : x.id.file = fi := UScalar.eq_of_val_eq file
    have b : x.id.sym = sy := UScalar.eq_of_val_eq sym
    subst fi
    subst sy
    rfl

#print axioms Provider.regular
#print axioms Routed.generation

end DriverProductionApplyValue
