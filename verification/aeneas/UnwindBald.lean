import FrameFinishes
import FrameHeadless
import UnwindDelivers
import UnwindPltLists

/-! **`UnwindClaim` for Bald**: what `write_eh_frame` writes is what the claim about the unwinding stage asks for, for x86-64 links with
at least one record: those with a search table, with or without records for a PLT, and those without either. `Ready` lists what the collector, the layout and `bald-plt-unwind` supply for this, and `Rest` what the writers of the headers do. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case File Places Section Selection)
open SystemLink.Stages (Blank Described Listing Spots UnwindClaim described)
open FrameGather (Item)
open FrameSections (Image bytes place)
open FrameKept (Id)
open bald_eh_frame (CieKey)
open bald_output_apply_eh (write_eh_frame)
namespace UnwindBald
noncomputable section

variable {κ : Type} [_root_.bald_eh_frame_collect.Foreign κ]
variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {τ : Type} [bald_output_eh_record.Foreign τ] [bald_output_eh_record.Calls τ]
variable {ρ : Type} [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ]

/-- What Bald's writer gets, and what its collector returned: the fragments `eh` for the items `out`. `at_` gives the claim's number of an input section. -/
structure Layout (κ ρ : Type) [_root_.bald_eh_frame_collect.Foreign κ] [bald_output_apply_eh.Foreign ρ] [bald_output_apply_eh.Calls ρ] where
  par : bald_par.Par
  cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := ρ)
  preserve : Bool
  files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := ρ))
  layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)
  osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)
  /-- The section of the search table, if the link has one. -/
  hdr : Option (bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ))
  eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)
  out : List (Item CieKey × Nat)
  at_ : Id → Nat

namespace Layout
variable (g : Layout κ ρ)
/-- The places of the records and of their table in the file, and their sizes. -/
def start : Nat := place g.osec+g.layout.eh.base.val
def size : Nat := g.layout.eh.size.val
def rows : Nat := g.layout.eh.fde_count.val
def table : Nat := match g.hdr with | some h => place h | none => 0
def address : Nat := match g.hdr with | some h => h.addr.val | none => 0
def width : Nat := match g.hdr with | some _ => 12+8*g.rows | none => 0
def zone (i : Nat) : Prop := (g.start ≤ i ∧ i < g.start+g.size) ∨ (g.table ≤ i ∧ i < g.table+g.width)
def Room (n : Nat) : Prop := g.start+g.size ≤ n ∧ g.table+g.width ≤ n
instance (n : Nat) : Decidable (g.Room n) := inferInstanceAs (Decidable (_ ∧ _))
/-- The address of the first record. -/
def base : Nat := g.osec.addr.val+g.layout.eh.base.val
def listing (ds : List Described) : Listing := ds.map (FrameAll.address g.base g.eh g.out g.at_)
end Layout

/-- The file as Bald has it in memory. -/
def image (b : ByteArray) (fits : b.size ≤ Std.Usize.max) : Image :=
  { bytes := { ptr := .from (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8)) (by simpa using fits), len := 0#usize, borrow := () } }

theorem image_bytes (b : ByteArray) (fits : b.size ≤ Std.Usize.max) : bytes (image b fits) = b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8) := Slice.from_val _ _

theorem image_length (b : ByteArray) (fits : b.size ≤ Std.Usize.max) : (bytes (image b fits)).length = b.size := by rw [image_bytes]; simp

/-- The stage: `write_eh_frame` on a file that has room for the two sections. -/
def write (_ : Selection) (_ : Section → Bool) (g : Layout κ ρ) (_ : Places) (_ : Spots) (old : ByteArray) : Option ByteArray :=
  if fits : old.size ≤ Std.Usize.max ∧ g.Room old.size then
    match Option.ofResult (write_eh_frame g.par g.cache g.preserve (image old fits.1) g.files g.layout) with
    | some (.Ok (),after) => some (LinkBytes.bytes (bytes after))
    | _ => none
  else none

def measure (_ : Selection) (_ : Section → Bool) (g : Layout κ ρ) : Option (Nat × Nat) := some (g.size,g.width)

def listing (p : Selection) (keep : Section → Bool) (g : Layout κ ρ) (_ : Places) : Listing :=
  match described p keep with
  | .ok ds => g.listing ds
  | .error _ => []

/-- What the writer needs of a link with a search table in the section `h`. -/
structure Indexed (g : Layout κ ρ) (h : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)) (c : bald_output_eh_record.FragContext (σ := τ)) (ps : List FramePlans.Plan)
    (pieces : List FrameImage.Piece) : Prop where
  fits : ∀ old : Image, g.Room (bytes old).length → FrameBody.Fits g.par g.cache old g.files g.layout g.osec h c
  sum : (pieces.map FrameImage.Piece.size).sum ≤ g.layout.eh.size.val
  low : h.addr.val+4 < 2^63
  /-- The distances that the table has to hold fit into it. -/
  near : (∃ v, LinkReference.Frames.relative g.base (h.addr.val+4) = .ok v) ∧ ∀ rs, List.Forall₂ (FramePlans.Places g.layout.eh g.osec g.layout.outsecs) ps rs →
    ((FrameFinishes.rows g.base pieces rs).map (·.1)).Nodup ∧ (FrameFinishes.rows g.base pieces rs).length = g.layout.eh.fde_count.val ∧
      ∀ r ∈ FrameFinishes.rows g.base pieces rs, (∃ v, LinkReference.Frames.relative r.1 h.addr.val = .ok v) ∧ ∃ v, LinkReference.Frames.relative r.2 h.addr.val = .ok v

/-- The same for a link without `--eh-frame-hdr` and without records for a PLT. -/
structure Plain (p : Selection) (g : Layout κ ρ) (c : bald_output_eh_record.FragContext (σ := τ)) (pieces : List FrameImage.Piece) : Prop where
  settled : ∀ old : Image, g.Room (bytes old).length → FrameHeadless.Settled g.par g.cache old g.files g.layout g.osec c
  sum : g.layout.eh.size.val = (pieces.map FrameImage.Piece.size).sum+4
  asked : p.options.frameHeader = false

def Kind (p : Selection) (g : Layout κ ρ) (c : bald_output_eh_record.FragContext (σ := τ)) (ps : List FramePlans.Plan) (pieces : List FrameImage.Piece) : Prop :=
  match g.hdr with
  | some h => Indexed g h c ps pieces
  | none => Plain p g c pieces

/-- **What the other parts of Bald supply.** The collector (`inputs`, `result`, `sections`), the layout (`kind`, `sizes`, `addr`, `short`, `low`, `apart`, `reaches`), and that the
collected fragments reached the writer (`passed`, `cut`). It speaks of `f` only since a `Case` has a file. -/
structure Ready (p : Selection) (keep : Section → Bool) (g : Layout κ ρ) (w : Places) (c : bald_output_eh_record.FragContext (σ := τ)) (src : Nat → bald_eh_frame.Source (σ := σ))
    (zs : UnwindKeep127.Sections) (ps : List FramePlans.Plan) (pieces : List FrameImage.Piece) : Prop where
  kind : Kind p g c ps pieces
  stored : FrameFields.Stored τ
  fixed : FrameWriter.Static c
  collect : FrameWriteRun.collects c = true
  inputs : ∀ f : File, FrameAll.Inputs ⟨p,w,f⟩ c src g.at_ zs
  result : FrameAll.Result zs g.eh g.out
  some_ : g.out ≠ []
  /-- Bald's own records for the PLT. -/
  linked : ps ≠ [] → FramePlt.Linked ρ
  chain : FramePlans.Chain g.layout.eh.generated ps
  stack : FramePlt.Stack (g.eh.size.val-4) ps.reverse
  attached : ∀ q ∈ ps, FramePlt.Attached g.layout.eh g.osec g.layout.outsecs q
  reuse : ∀ (f : File), ∀ q ∈ ps, q.fde.val = 0 → ∃ (n : Nat) (y : Item CieKey) (m : Nat) (h : FrameDrawn.Got), g.out[n]? = some (y,m) ∧ g.eh.frags.val[n]? = some h ∧
    FrameGather.isFde y.record = false ∧ h.out_off.val = q.cie.val ∧ (FrameComes.origin ⟨p,w,f⟩ g.at_ y).record.relocs = #[] ∧ (FrameComes.origin ⟨p,w,f⟩ g.at_ y).record.size = 24 ∧
      ∀ i (_ : i < 24), Relr.Elf.bytes ((⟨p,w,f⟩ : Case).data (FrameComes.origin ⟨p,w,f⟩ g.at_ y).input).data ((FrameComes.origin ⟨p,w,f⟩ g.at_ y).record.start+i) = (PltRecord.header false)[i].val
  sizes : g.layout.eh.size.val = g.eh.size.val+FramePlt.total_ ps ∧ g.layout.eh.fde_count.val = g.eh.fde_count.val+ps.length
  passed : c.layout.eh.frags.val = g.eh.frags.val.map FrameServed.frag
  addr : c.osec.addr.val+c.layout.eh.base.val = g.base
  small : g.layout.eh.size.val < 2^32-4
  short : g.layout.eh.fde_count.val < 2^32
  low : g.base+g.layout.eh.size.val < 2^63
  sections : ∀ f : File, ∀ i < p.atoms.size, SystemLink.Frames.named p.atoms[i]!.data = true → ∃ z ∈ zs, g.at_ z.1 = i ∧ UnwindKeep127.Walk ⟨p,w,f⟩ keep i (src i) z.2
  /-- No two functions share an address, and the PLT lies apart from them. -/
  apart : ∀ (f : File) ds, described p keep = .ok ds → UnwindKeep127.Bounds ⟨p,w,f⟩ ds ∧ (FrameMany.all zs).length ≤ ds.length ∧ UnwindPltLists.Beside ⟨p,w,f⟩ ds g.layout g.osec ps
  cut : c.layout.eh.frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots 0 pieces).map (fun s => (s.1,s.2.size))
  sources : ∀ (i off : Nat) f x, c.layout.eh.frags.val[i]? = some f → (FrameImage.spots 0 pieces)[i]? = some (off,x) → FrameWriteRun.Source c f x
  /-- The distances that the records have to hold fit into them. -/
  reaches : ∀ s ∈ FrameImage.spots 0 pieces, FrameWriteRun.Reaches g.base s.1 s.2

variable (σ τ) in
def Before (p : Selection) (keep : Section → Bool) (g : Layout κ ρ) (_ : Nat × Nat) (w : Places) (_ : Spots) : Prop :=
  ∃ (c : bald_output_eh_record.FragContext (σ := τ)) (src : Nat → bald_eh_frame.Source (σ := σ)) (zs : UnwindKeep127.Sections) (ps : List FramePlans.Plan) (pieces : List FrameImage.Piece),
    Ready p keep g w c src zs ps pieces

/-- The loader maps the sections where the layout has them, a program header names the table if there is one, and the startup file of a static program registers the section from its start on. -/
def Rest (p : Selection) (g : Layout κ ρ) (w : Places) (b : ByteArray) : Prop := ∀ f, File.open b w.startup = .ok f →
  FrameFilled.Mapped ⟨p,w,f⟩ g.base g.start g.layout.eh.size.val g.address g.table g.layout.eh.fde_count.val ∧
    ((⟨p,w,f⟩ : Case).options.static = true → ∀ x ∈ (⟨p,w,f⟩ : Case).present, SystemLink.Frames.named ((⟨p,w,f⟩ : Case).data x.1) = true →
      x.2 = g.base ∧ ∃ n, (f.view.segments.findSome? fun s =>
        if s.kind == 1 && s.vaddr ≤ x.2 && x.2 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-x.2) else none) = some n ∧
        (⟨p,w,f⟩ : Case).near x.2 n = some g.start ∧ g.layout.eh.size.val ≤ n)

/-- The PLT's records have places in the section. -/
theorem plans {g : Layout κ ρ} {ps : List FramePlans.Plan} (linked : ps ≠ [] → FramePlt.Linked ρ) (attached : ∀ q ∈ ps, FramePlt.Attached g.layout.eh g.osec g.layout.outsecs q) :
    ∃ rs, List.Forall₂ (fun q r => FramePlans.Places g.layout.eh g.osec g.layout.outsecs q r ∧ q.len.val ≤ 128 ∧ r.at.val = g.start+q.offset.val) ps rs := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons q ps ih =>
    obtain ⟨⟨_,_,_,_,ready⟩,_,site⟩ := attached q List.mem_cons_self
    obtain ⟨r,_,_,places,at_,_⟩ := FramePlt.goes (linked (by simp)) ready site
    obtain ⟨rs,more⟩ := ih (fun _ => linked (by simp)) fun q m => attached q (List.mem_cons_of_mem _ m)
    exact ⟨r :: rs,.cons ⟨places,ready.short,at_⟩ more⟩

theorem folded {ws : List (FramePlans.Plan × _root_.bald_output_apply_eh.bald_plt_unwind.x86.Placed)} {a b : Nat} : ∀ {l : List Std.U8}, (∀ x ∈ ws, a ≤ x.2.at.val ∧ x.2.at.val+x.1.len.val ≤ b) → b ≤ l.length →
    (ws.foldl (fun b x => b.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) l).length = l.length ∧
      ∀ i, i < a ∨ b ≤ i → (ws.foldl (fun b x => b.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) l)[i]? = l[i]? := by
  induction ws with
  | nil => intro l _ _; exact ⟨rfl,fun _ _ => rfl⟩
  | cons x ws ih =>
    intro l inside room
    obtain ⟨low,high⟩ := inside x List.mem_cons_self
    have cut : (x.2.bytes.val.take x.1.len.val).length ≤ x.1.len.val := by rw [List.length_take]; omega
    obtain ⟨len,same⟩ := ih (l := l.setSlice! x.2.at.val (x.2.bytes.val.take x.1.len.val)) (fun y m => inside y (List.mem_cons_of_mem _ m)) (by simpa using room)
    refine ⟨by rw [List.foldl_cons,len]; simp,fun i out => ?_⟩
    rw [List.foldl_cons,same i out,FrameSections.stored_at _ _ _ _ (by omega),ite_eq_right (by omega)]

theorem runs_indexed {p keep w} {g : Layout κ ρ} {h} (hd : g.hdr = some h) {c : bald_output_eh_record.FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)} {zs ps pieces} (ready : Ready p keep g w c src zs ps pieces) (index : Indexed g h c ps pieces)
    (old : Image) (room : g.Room (bytes old).length) : ∃ after, write_eh_frame g.par g.cache g.preserve old g.files g.layout = ok (.Ok (),after) ∧
      (bytes after).length = (bytes old).length ∧ ∀ i, ¬g.zone i → (bytes after)[i]? = (bytes old)[i]? := by
  obtain ⟨rs,placed⟩ := plans ready.linked ready.attached
  obtain ⟨distinct,count,near⟩ := index.near.2 rs (placed.imp fun _ _ h => h.1)
  have four : 4 ≤ g.eh.size.val := by
    have := (FrameDrawn.sized ready.result.made ready.some_).2
    omega
  have inside : ∀ q ∈ ps, q.offset.val+q.len.val ≤ g.layout.eh.size.val := fun q m => by
    have := (FramePlt.stack_in ready.stack q (List.mem_reverse.mpr m)).2
    have total : FramePlt.total_ ps.reverse = FramePlt.total_ ps := by unfold FramePlt.total_; rw [List.map_reverse,List.sum_reverse]
    have := ready.sizes.1
    omega
  obtain ⟨room1,room2⟩ := room
  have start_ : g.start = place g.osec+g.layout.eh.base.val := rfl
  have size_ : g.size = g.layout.eh.size.val := rfl
  have table_ : g.table = place h := by unfold Layout.table; rw [hd]
  have width_ : g.width = 12+8*g.rows := by unfold Layout.width; rw [hd]
  have rows_ : g.rows = g.layout.eh.fde_count.val := rfl
  have base_ : g.base = g.osec.addr.val+g.layout.eh.base.val := rfl
  have wide : g.base < 2^64 := by have := ready.low; omega
  have plans_ : List.Forall₂ (fun q r => FramePlans.Places g.layout.eh g.osec g.layout.outsecs q r ∧ q.len.val ≤ 128 ∧ r.at.val+q.len.val ≤ (bytes old).length) ps rs := by
    refine List.forall₂_iff_get.mpr ⟨placed.length_eq,fun i h1 h2 => ?_⟩
    obtain ⟨a,b,at_⟩ := (List.forall₂_iff_get.mp placed).2 i h1 h2
    have := inside _ (List.get_mem ps ⟨i,h1⟩)
    exact ⟨a,b,by omega⟩
  let frames : Std.U64 := UScalar.ofNatCore g.base wide
  obtain ⟨after,body,table,n,ran,size,_,_,perm,_,_,is⟩ := FrameFinishes.finishes (preserve := g.preserve) (index.fits old ⟨room1,room2⟩) ready.fixed ready.collect ready.cut ready.sources index.sum ready.chain
    plans_ (frames := frames) rfl distinct count ready.short ready.reaches (by have := index.low; omega) index.near.1 near
  have header : (FrameHeader.header h.addr frames n table).length = 12+8*g.rows := by
    have many := perm.length_eq
    change (table.map _).length = (FrameFinishes.rows g.base pieces rs).length at many
    rw [List.length_map,count] at many
    simp [FrameHeader.header]; omega
  have parts : ∀ x ∈ ps.zip rs, g.start ≤ x.2.at.val ∧ x.2.at.val+x.1.len.val ≤ g.start+g.size := fun x m => by
    obtain ⟨i,at'⟩ := List.getElem?_of_mem m
    obtain ⟨one,two⟩ := List.getElem?_zip_eq_some.mp at'
    obtain ⟨h1,rfl'⟩ := List.getElem?_eq_some_iff.mp one
    obtain ⟨h2,rfl''⟩ := List.getElem?_eq_some_iff.mp two
    obtain ⟨_,_,at_⟩ := (List.forall₂_iff_get.mp placed).2 i h1 h2
    simp only [List.get_eq_getElem,rfl',rfl''] at at_
    have := inside x.1 (rfl' ▸ List.getElem_mem h1)
    omega
  have first : ((bytes old).setSlice! (place g.osec+g.layout.eh.base.val) body).length = (bytes old).length := by simp
  obtain ⟨len,same⟩ := folded (l := (bytes old).setSlice! (place g.osec+g.layout.eh.base.val) body) parts (by rw [first]; exact room1)
  refine ⟨after,ran,?_,fun i out => ?_⟩
  · rw [is]; unfold FrameFinishes.left
    rw [List.length_setSlice!,len,first]
  · unfold Layout.zone at out
    rw [is]; unfold FrameFinishes.left
    rw [FrameSections.stored_at _ _ _ _ (by rw [header,len,first]; omega),ite_eq_right (by rw [header]; omega),same i (by omega),
      FrameSections.stored_at _ _ _ _ (by omega),ite_eq_right (by omega)]

theorem runs_plain {p keep w} {g : Layout κ ρ} (_ : g.hdr = none) {c : bald_output_eh_record.FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)} {zs ps pieces}
    (ready : Ready p keep g w c src zs ps pieces) (plain : Plain p g c pieces)
    (old : Image) (room : g.Room (bytes old).length) : ∃ after, write_eh_frame g.par g.cache g.preserve old g.files g.layout = ok (.Ok (),after) ∧
      (bytes after).length = (bytes old).length ∧ ∀ i, ¬g.zone i → (bytes after)[i]? = (bytes old)[i]? := by
  have settled := plain.settled old room
  have base_ : g.base = g.osec.addr.val := by unfold Layout.base; rw [settled.first,Nat.add_zero]
  have start_ : g.start = place g.osec := by unfold Layout.start; rw [settled.first,Nat.add_zero]
  obtain ⟨goes,came⟩ := FrameHeadless.written (preserve := g.preserve) settled ready.cut ready.sources plain.sum
  obtain ⟨after,ran⟩ := goes ((FrameHeadless.fits_iff _ _).mpr (by rw [← base_]; exact ready.reaches))
  obtain ⟨_,len,_,same⟩ := came after ran
  have size_ : g.size = g.layout.eh.size.val := rfl
  exact ⟨after,ran,len,fun i out => same i (by unfold Layout.zone at out; omega)⟩

/-- **The writer returns, and only its sections change.** This holds for a file with any contents. -/
theorem runs {p keep w} {g : Layout κ ρ} {c : bald_output_eh_record.FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)} {zs ps pieces} (ready : Ready p keep g w c src zs ps pieces)
    (old : Image) (room : g.Room (bytes old).length) : ∃ after, write_eh_frame g.par g.cache g.preserve old g.files g.layout = ok (.Ok (),after) ∧
      (bytes after).length = (bytes old).length ∧ ∀ i, ¬g.zone i → (bytes after)[i]? = (bytes old)[i]? := by
  have kind := ready.kind
  unfold Kind at kind
  cases hd : g.hdr with
  | some h => rw [hd] at kind; exact runs_indexed hd ready kind old room
  | none => rw [hd] at kind; exact runs_plain hd ready kind old room

/-- What the writer leaves in a link without a search table. -/
theorem plain_left {par cache preserve files} {layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)} {osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)}
    {c : bald_output_eh_record.FragContext (σ := τ)} {old image : Image} (settled : FrameHeadless.Settled par cache old files layout osec c)
    (blank : ∀ i < layout.eh.size.val, (bytes old)[place osec+layout.eh.base.val+i]? = some 0#u8) (ran : write_eh_frame par cache preserve old files layout = ok (.Ok (),image))
    {cs : Case} (no : cs.options.frameHeader = false) (file : ∀ i x, i < layout.eh.size.val → (bytes image)[place osec+layout.eh.base.val+i]? = some x →
      Relr.Elf.bytes cs.bytes (place osec+layout.eh.base.val+i) = x.val) (hdr at_ : Nat) : FrameBody.Left cs layout osec c hdr at_ := by
  intro S new wrong own asked owned _ _
  obtain ⟨room,alone,same,linked,shared,fixed,whole,_⟩ := settled
  obtain ⟨before,back,len,had,put,_,_,came⟩ := FrameHeadless.steps (par := par) (preserve := preserve) (files := files) room alone
  obtain ⟨w,body',h,rfl⟩ := came image ran
  obtain ⟨slots,h⟩ := same.records.mp ⟨w.2,h⟩
  obtain ⟨r,body,run,size,_,good⟩ := FrameThreads.records_exact linked shared par fixed.alone fixed.arch whole rfl asked.shows_ false preserve before (by rw [same.size]; exact len.symm) (by rw [len]; exact asked.fits)
  have := h.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨_,records,others⟩ := good _ _ rfl
  have inside := room.inside
  have room_ := room.file
  have at' (k : Nat) (lt : k < layout.eh.size.val) : (bytes (back body'))[place osec+layout.eh.base.val+k]? = body'.val[k]? := by
    rw [put,FrameSections.stored_at _ _ _ _ (by omega),ite_eq_left (by omega)]
    congr 1; omega
  obtain ⟨_,_,ownAre,_⟩ := owned.stores (ps := []) (b := bytes (back body')) (b' := bytes (back body')) (rows := []) (by rw [room.alone]; exact .done) ⟨rfl,rfl⟩ (by rw [put]; simp; omega)
  refine ⟨body'.val,by omega,fun i x is => ?_,fun f m => ?_,fun k lt free => ?_,fun yes => by rw [no] at yes; cases yes⟩
  · have lt := (List.getElem?_eq_some_iff.mp is).1
    exact file i x (by omega) (by rw [at' i (by omega)]; exact is)
  · rcases List.mem_append.mp m with m | m
    · exact records f m
    · have within := owned.inside f m
      have := ownAre f m
      rw [show (body'.val.drop f.out_off.val).take f.len.val = ((bytes (back body')).drop (place osec+layout.eh.base.val+f.out_off.val)).take f.len.val from List.ext_getElem? fun k => by
        by_cases lt : k < f.len.val
        · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop,Nat.add_assoc,at' _ (by omega)]
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),List.getElem?_eq_none (by rw [List.length_take]; omega)]]
      exact this
  · rcases others k (by omega) (fun f m => free f (List.mem_append_left _ m)) with h | h
    · rw [h,had k lt]; exact blank k lt
    · exact h

theorem data_at (l : List Std.U8) (i : Nat) : (LinkBytes.bytes l).data[i]? = l[i]?.map LinkBytes.raw := by simp [LinkBytes.bytes]

theorem image_at (b : ByteArray) (fits : b.size ≤ Std.Usize.max) (i : Nat) : (bytes (image b fits))[i]?.map LinkBytes.raw = b.data[i]? := by
  rw [image_bytes,List.getElem?_map,Option.map_map,Array.getElem?_toList]
  cases b.data[i]? <;> rfl

theorem returned {α : Type} {m : Result α} {a : α} (h : Option.ofResult m = some a) : m = ok a := by cases m <;> simp_all [Option.ofResult]

/-- What `write` returns is what `write_eh_frame` does. -/
theorem written {p : Selection} {keep : Section → Bool} {g : Layout κ ρ} {w : Places} {s : Spots} {old new : ByteArray} (wrote : write p keep g w s old = some new) :
    ∃ (fits : old.size ≤ Std.Usize.max) (after : Image), g.Room old.size ∧ write_eh_frame g.par g.cache g.preserve (image old fits) g.files g.layout = ok (.Ok (),after) ∧ new = LinkBytes.bytes (bytes after) := by
  unfold write at wrote
  split at wrote
  · rename_i fits
    split at wrote
    · rename_i after ran
      exact ⟨fits.1,after,fits.2,returned ran,(Option.some.inj wrote).symm⟩
    · cases wrote
  · cases wrote

/-- A blank zone lies in the file. -/
theorem roomy {g : Layout κ ρ} (some_ : 0 < g.size) {b : ByteArray} (blank : Blank g.zone b) : g.Room b.size := by
  have at_ {i : Nat} (h : g.zone i) : i < b.size := by
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (blank i h)
    exact lt
  have one := at_ (i := g.start+g.size-1) (.inl (by omega))
  refine ⟨by omega,?_⟩
  by_cases none_ : g.width = 0
  · have : g.table = 0 := by
      unfold Layout.width at none_
      unfold Layout.table
      cases h : g.hdr with
      | none => rfl
      | some _ => rw [h] at none_; dsimp only at none_; omega
    omega
  · have two := at_ (i := g.table+g.width-1) (.inr (by omega))
    omega

/-- **The claim about the unwinding stage holds for Bald.** -/
theorem claim (wide : System.Platform.numBits = 64) : UnwindClaim (γ := Layout κ ρ) measure (fun _ g _ => g.zone) (Before σ τ) Rest write listing where
  measured _ _ _ _ _ := .inl rfl
  touches := by
    intro p keep g sizes w s old new _ ⟨c,src,zs,ps,pieces,ready⟩ wrote
    obtain ⟨fits,after,room,ran,rfl⟩ := written wrote
    obtain ⟨after',ran',len,same⟩ := runs ready (image old fits) (by rw [image_length]; exact room)
    obtain ⟨-,rfl⟩ := Prod.mk.inj (Result.ok_injective (ran.symm.trans ran'))
    rw [image_length] at len
    exact ⟨by simp [len],fun i out => by rw [data_at,same i out,image_at]⟩
  lists := by
    intro p keep g sizes w s old new f ds _ ⟨c,src,zs,ps,pieces,ready⟩ blank wrote same rest opened all apart
    obtain ⟨fits,after,room,ran,rfl⟩ := written wrote
    obtain ⟨mapped,start⟩ := rest f opened
    obtain ⟨bounds,few,beside⟩ := ready.apart f ds all
    have zero : ∀ i < g.layout.eh.size.val, (bytes (image old fits))[place g.osec+g.layout.eh.base.val+i]? = some 0#u8 := fun i lt => by
      have zero := blank (g.start+i) (.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩)
      rw [← image_at old fits] at zero
      obtain ⟨x,is,raw⟩ := Option.map_eq_some_iff.mp zero
      have : x = 0#u8 := UScalar.eq_of_val_eq (congrArg UInt8.toNat raw)
      rw [this] at is; exact is
    have file : ∀ k x, g.zone k → (bytes after)[k]? = some x → Relr.Elf.bytes f.bytes k = x.val := fun k x in_ is => by
      have byte := same.2 k in_
      rw [data_at,is] at byte
      obtain ⟨lt,here_⟩ := Array.getElem?_eq_some_iff.mp byte.symm
      have lt : k < f.bytes.size := lt
      simp only [Relr.Elf.bytes,lt,↓reduceDIte]
      exact congrArg UInt8.toNat here_
    have room' : g.Room (bytes (image old fits)).length := by rw [image_length]; exact room
    have left : FrameBody.Left ⟨p,w,f⟩ g.layout g.osec c g.address g.table := by
      have kind := ready.kind
      unfold Kind at kind
      cases hd : g.hdr with
      | some h =>
        rw [hd] at kind
        obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := kind.fits (image old fits) room'
        have table_ : g.table = place h := by unfold Layout.table; rw [hd]
        have address_ : g.address = h.addr.val := by unfold Layout.address; rw [hd]
        have width_ : g.width = 12+8*g.rows := by unfold Layout.width; rw [hd]
        rw [address_,table_]
        intro _ _ _ _
        exact FrameBody.left (cs := ⟨p,w,f⟩) ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,zero⟩ kind.low ran fun k x in_ is => file k x (by unfold Layout.zone; rw [table_,width_]; exact in_) is
      | none =>
        rw [hd] at kind
        intro _ _ _ _
        exact plain_left (cs := ⟨p,w,f⟩) (kind.settled _ room') zero ran kind.asked (fun i x lt is => file _ x (.inl ⟨Nat.le_add_right _ _,Nat.add_lt_add_left lt _⟩) is) g.address g.table
    have done_ := UnwindPltLists.plt_lists (cs := ⟨p,w,f⟩) left ready.stored ready.fixed ready.collect (ready.inputs f) ready.result ready.some_
      ⟨ready.linked,ready.chain,ready.stack,ready.attached,ready.reuse f⟩ ready.sizes ready.passed ready.addr ready.small ready.short ready.low mapped start all bounds (ready.sections f) few apart beside
    unfold listing
    rw [all]
    exact done_
  complete := by
    intro p keep g sizes w s old _ ⟨c,src,zs,ps,pieces,ready⟩ blank small
    have some_ : 0 < g.size := by
      have := (FrameDrawn.sized ready.result.made ready.some_).2
      have := ready.sizes.1
      unfold Layout.size; omega
    have room := roomy some_ blank
    have fits : old.size ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]; omega
    obtain ⟨after,ran,_⟩ := runs ready (image old fits) (by rw [image_length]; exact room)
    left
    unfold write
    rw [dite_eq_left ⟨fits,room⟩,ran]
    simp [Option.ofResult]

end
#print axioms claim
end UnwindBald
