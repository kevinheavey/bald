import DriverPcPlacement
import DriverPlacedWordInput

/-! Project the actual provider argument of section_sym_value. Its
placement comes from the serial arenas and its entire output slice
comes from assignment. The symbol reader and deletion map stay external. -/
open Aeneas Aeneas.Std Result
open DriverPcBinReturn (Stage Bin)
open DriverPlacedWord (sections Host Projected)
open DriverProductionApplyValue (Site)
namespace DriverPcPlacement

variable {σ β ρ : Type} [bald_output_header_layout.Foreign σ] [bald_output_content_validate.Foreign β]
  [bald_layout_assign_symbols.Foreign ρ]
  {x : HeaderHandover.Layout (σ := σ)} {seed a : BaldStage.Addresses} {initial : BaldStage.Sections}
  {links : Nat → Nat → Bool} {v : Stage} {b : Bin} {feed : DriverPcRetention.Feed}
  {text : Host} {job : DriverAppliedWord.CopySite β}

abbrev ValueOutput {ρ : Type} [bald_layout_assign_symbols.Foreign ρ] :=
  bald_layout_assign_symbols.bald_layout_merge_types.OutputSection (σ := ρ)

def valueOutput (blank : ValueOutput (ρ := ρ)) (t : Host) : ValueOutput (ρ := ρ) :=
  {blank with addr := t.addr, size := t.size, offset := t.offset}

theorem Bound.small (h : Bound v b x seed feed initial links a text job) :
    a.outputs.length ≤ Std.Usize.max := by
  rw [(DriverPcToPlaced.storageSizes h.placed).1]
  scalar_tac

/-- Every delivered classifier item has a physical row in the copy
frame. Projecting this row into the symbol translation preserves its
decoded destination and its bound in the assigned output. -/
theorem Bound.lookup (h : Bound v b x seed feed initial links a text job) {f j item}
    (mem : (f,j,item) ∈ DriverClassifiedFeeds.deliveries DriverClassifiedFeeds.row links) :
    ∃ p i t, (sections initial v.1.outsecs v.1.placements).placements f j = some p ∧
      p.out_sec.output_section = ok (some i) ∧
      DriverPcHandoff.Hosts.place v.1.placements f j = some (i.val,p.offset.val) ∧
      a.outputs[i.val]? = some t ∧ p.offset.val + item.room.val ≤ t.size.val := by
  obtain ⟨i,off,t,serial,decoded,host,room⟩ := h.rows f j item mem
  have eq := (DriverPcToPlaced.agreement initial b f j).trans decoded
  rw [h.outputs,h.tables] at eq
  obtain ⟨p,found,read⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨out,rfl⟩ := Prod.mk.inj read
  exact ⟨p,i,t,found,out,serial,host,room⟩

/-- No default on a missing row. In particular neither the old placement
nor the old output slice in the site is used as a fallback. -/
def load (s : BaldStage.Sections) (a : BaldStage.Addresses) (small : a.outputs.length ≤ Std.Usize.max)
    (blank : ValueOutput (ρ := ρ)) (src : Site ρ) : Option (Site ρ) :=
  (s.placements src.id.file.val src.sec.val).map fun p =>
    {src with p := ⟨p.out_sec,p.offset⟩
              outs := .from (a.outputs.map (valueOutput blank)) (by rw [List.length_map]; exact small)}

theorem loaded {s : BaldStage.Sections} {small : a.outputs.length ≤ Std.Usize.max}
    {blank : ValueOutput (ρ := ρ)} {src dst : Site ρ}
    (e : load s a small blank src = some dst) :
    s.placements dst.id.file.val dst.sec.val = some (SymbolStage.row dst.p) ∧
    dst.outs.val.map (fun o => (o.addr,o.size)) = a.outputs.map (fun o => (o.addr,o.size)) := by
  obtain ⟨p,atP,rfl⟩ := Option.map_eq_some_iff.mp e
  constructor
  · exact atP
  · simp only [Slice.from_val,List.map_map]
    rfl

/-- Discharge the placed premise of DriverPlacedWord.production. The
same projection also supplies the values field of DriverAppliedWord.World.
Evaluate the translated symbol call at that site, before slot assignment. -/
theorem Bound.provider [bald_layout_assign_symbols.ForeignCalls ρ]
    {α δ : Type} [SharedTypes.Foreign α] [bald_output_apply_x86_64_section.Foreign δ]
    {us : List (BaldStage.Parsed α)} {f : DriverProductionApplyTables.File δ} {src : Site ρ}
    (h : Bound v b x seed feed initial links a text job)
    (blank : ValueOutput (ρ := ρ)) (input : Projected us f src)
    (symbol : src.obj.symbols.val[src.id.sym.val]? = some src.sym)
    (elf : src.obj.elf32 = false) (still : src.del.moves_symbols = ok false) :
    let s := sections initial v.1.outsecs v.1.placements
    ∃ dst w, load s a h.small blank src = some dst ∧ Projected us f dst ∧
      s.placements dst.id.file.val dst.sec.val = some (SymbolStage.row dst.p) ∧
      dst.outs.val.map (fun o => (o.addr,o.size)) = a.outputs.map (fun o => (o.addr,o.size)) ∧
      dst.run = ok (.Ok w) ∧ w.val = job.job.addr.val + job.job.output.len.val := by
  intro s
  obtain ⟨_,file,sec,_⟩ := input.source
  have frame := h.frame false true
  have loc := frame.location
  have mem : (src.id.file.val,src.sec.val,DriverPcHosts.text 1#u64) ∈
      DriverClassifiedFeeds.deliveries DriverClassifiedFeeds.row links := by
    rw [file,sec,DriverClassifiedFeeds.order]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨_,_,_,hit,_⟩ := h.lookup mem
  obtain ⟨dst,e⟩ : ∃ dst, load s a h.small blank src = some dst := by
    rw [load,hit]; exact ⟨_,rfl⟩
  obtain ⟨placed,values⟩ := loaded e
  have same : dst.id = src.id ∧ dst.obj = src.obj ∧ dst.sym = src.sym ∧ dst.del = src.del ∧
      dst.outs.val = a.outputs.map (valueOutput blank) := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨rfl,rfl,rfl,rfl,Slice.from_val _ _⟩
  obtain ⟨id,obj,sym,del,outs⟩ := same
  have proj : Projected us f dst := by
    refine ⟨input.data,input.header,input.parsed,?_⟩
    rw [id,sym]; exact input.provider
  obtain ⟨_,file',sec',val'⟩ := proj.source
  obtain ⟨_,out,off⟩ := loc.text.provider frame.table file' sec' val' placed
  have ordinary : dst.sym.st_shndx.val ≠ 0xfff1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,defn⟩ := DriverPlacedWord.geometry
    rw [proj.provider.2.2,defn]
    decide
  have atHost : dst.outs.val[0]? = some (valueOutput blank text) := by
    rw [outs,List.getElem?_map,loc.text.found]; rfl
  obtain ⟨w,run,eq⟩ := SymbolValues.placed dst.obj dst.id dst.sec dst.p dst.outs dst.merge dst.del
    (sym := dst.sym) (by rw [obj,id,sym]; exact symbol) ordinary (by rw [obj]; exact elf)
    (by rw [del]; exact still) out atHost
  refine ⟨dst,w,e,proj,placed,values,run,?_⟩
  change w.val = (text.addr.val + dst.p.offset.val + dst.sym.st_value.val) % 2^64 at eq
  have low := loc.text.low
  have size := loc.text.size
  rw [eq,off,val',Nat.add_zero,Nat.mod_eq_of_lt (by omega),loc.jobAddr,loc.jobSize]

#print axioms Bound.small
#print axioms Bound.lookup
#print axioms loaded
#print axioms Bound.provider
end DriverPcPlacement
