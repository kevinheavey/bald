import DriverPlacedWordRead
import DriverAppliedWordControls
import DriverPlacedWordInput

/-! Projected execution for any returned text host. Only the assignment
of the generated word into the reference slot is modelled here. The
production theorem keeps its external provider and resolver obligations. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionApplyTables DriverProductionApplyValue DriverAppliedWord
open DriverProductionApplyTables.Controls (Model maps)
open DriverAppliedWord.Controls (layout res look cache)
namespace DriverPlacedWord.Live

attribute [-instance] FieldsExample.instForeignCallsUnit_fieldsExample FieldsExample.instForeignUnit_fieldsExample
attribute [local instance] DriverProductionApplyTables.Controls.instForeignModel
  DriverProductionApplyTables.Controls.instForeignCallsModel

local instance : bald_output_apply_merge.Foreign Model := by constructor <;> exact Unit
local instance : bald_output_content_validate.Foreign Model := by constructor <;> exact Unit
local instance : bald_layout_assign_symbols.Foreign Model := by constructor <;> exact Unit
local instance : bald_layout_assign_symbols.ForeignCalls Model := by
  constructor <;> (intros; exact fail .panic)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def sym : SymbolValues.Sym := ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩

noncomputable def host (t : Host) :=
  {DriverAppliedWord.Controls.host with addr := t.addr, size := t.size, offset := t.offset}

noncomputable def provider (t : Host) : Site Model :=
  {DriverAppliedWord.Controls.provider with
    obj := {DriverAppliedWord.Controls.provider.obj with
      symbols := .from [by fill,sym] (by simp; scalar_tac), first_global := 1#usize}
    id := ⟨1#u32,1#u32⟩, sym := sym, p := ⟨0xffffffff#u32,8#u64⟩
    outs := .from [host t] (by simp; scalar_tac)}

variable {a : BaldStage.Addresses} {t : Host}

theorem generatedWord (text : Text a t) :
    ∃ w, (provider t).run = ok (.Ok w) ∧ w.val = t.addr.val + 8 := by
  obtain ⟨v,run,is⟩ := SymbolValues.placed (provider t).obj (provider t).id (provider t).sec
    (provider t).p (provider t).outs (provider t).merge (provider t).del (sym := sym)
    (by simp [provider]) (by simp [sym]) rfl
    (by simp [provider,DriverAppliedWord.Controls.provider,bald_layout_assign_symbols.bald_layout_placement.Deletions.moves_symbols,
      std.collections.hash.map.HashMap.len,std.collections.hash.set.HashSet.len])
    (o := 0#u32) (by
      unfold bald_layout_assign_symbols.bald_layout_placement.PlacementTarget.output_section
        bald_layout_assign_symbols.bald_layout_placement.PlacementTarget.MERGE
      simp only [provider,show 0xffffffff#u32 > 2#u32 by decide,ite_true,lift,bind_ok,
        bald_layout_assign_symbols.bald_layout_merge_types.OutputSectionId.from_u32]
      rfl) (s := host t) (by simp [provider])
  refine ⟨v,run,?_⟩
  change v.val = (t.addr.val + 8 + 0) % 2^64 at is
  have := text.low
  have := text.size
  rw [is,Nat.mod_eq_of_lt (by omega),Nat.add_zero]

def inputHeader : bald_elf_abi.Shdr :=
  {DriverAppliedWord.Controls.header with sh_offset := 64#u64, sh_type := 1#u32}

theorem length : rawBytes.length ≤ Std.Usize.max := by
  have h : rawBytes.length = 760 := by
    simp only [rawBytes,List.length_map,Array.length_toList]
    kernel_rfl
  rw [h]; scalar_tac

noncomputable def file (base w : Std.U64) : File Model :=
  ⟨{DriverAppliedWord.Controls.obj with
    first_global := 1#usize
    data := .from rawBytes length
    sections := .from [by fill,inputHeader] (by simp; scalar_tac)
    symbols := .from [by fill,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,
      ⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩] (by simp; scalar_tac)},
    .from [(0#u64,0#u8),(base,0#u8),(w,0#u8)] (by simp; scalar_tac)⟩

noncomputable def files (base w : Std.U64) : Slice (File Model) :=
  .from [file base w] (by simp; scalar_tac)

local instance : SharedTypes.Foreign Model := SharedTypes.units Model

noncomputable def parsed : BaldStage.Parsed Model := by
  refine ⟨?_,fun n => if n = 1 then [record] else []⟩
  constructor
  case first_global => exact 1#usize
  case data => exact .from rawBytes length
  case comdat_offsets => exact Std.Array.repeat 17#usize 0#u32
  all_goals fill

theorem projected (t : Host) (w : Std.U64) :
    Projected [parsed] (file t.addr w) (provider t) := by
  refine ⟨rfl,⟨inputHeader,rfl,?_,?_,?_⟩,⟨parsed,rfl,rfl,rfl⟩,rfl,rfl,show sym = definition by kernel_rfl⟩ <;> kernel_rfl

theorem emit {site : CopySite Model} (h : Located a t site) :
    ∃ S w u, (provider t).run = ok (.Ok w) ∧
      Prepared S (snapshot {} maps (files t.addr w) layout) (Copy.job site.job)
        (file t.addr w) res bytes ∧ Emitted a t site (viaCache look cache) () S w u := by
  obtain ⟨w,run,target⟩ := generatedWord h.text
  obtain ⟨S,made⟩ := prepare (opts := {}) (files := files t.addr w) (j := Copy.job site.job)
    (f := file t.addr w) (layout := layout) rfl rfl ⟨⟨false,rfl⟩,⟨(),rfl⟩⟩ maps
    (by simp [files,Copy.job,h.input,key]) (h := inputHeader)
    (by simp [file,Copy.job,h.input,key]) (by decide +kernel) res bytes
  have plain : Apply.Plainly (viaCache look cache) () S 2#u32 w := by
    refine ⟨?_,⟨0#u8,?_,by decide +kernel⟩,?_,?_⟩
    · rw [made.values]; rfl
    · rw [made.flags]; rfl
    · exact fresh (i := UScalar.cast .Usize 2#u32) (c := cache ()) (by rfl) (by rw [Apply.number]; scalar_tac)
    · intro eq
      have z : w.val = 0 := congrArg UScalar.val eq
      omega
  have dist : displacement S row w = 1 := by
    have eq : S.job.addr = t.addr := by rw [made.job_eq]; exact h.jobAddr
    rw [displacement,DriverFieldTransfer.delta,eq,target]
    change (↑(t.addr.val+8) : Int) + (-4) - ↑(t.addr.val+3) = 1
    omega
  obtain ⟨u,out⟩ := write made.toSettled plain made.base_eq (decode row 2#u32 rfl rfl)
    (src := bytes) (by decide +kernel) (by simp [bytes]; scalar_tac) (by rw [dist]; decide)
  exact ⟨S,w,u,run,made,h,made.job_eq,target,out⟩

#print axioms projected
#print axioms generatedWord
#print axioms emit
end DriverPlacedWord.Live
