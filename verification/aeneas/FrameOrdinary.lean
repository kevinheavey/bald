import FrameHeadless
import FrameJoined
import LiveSources

/-! Unwind records in ordinary mode. The reference only checks them there, and leaves them out of the program. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open BaldStage
namespace FrameOrdinary

private theorem all_ok {α β : Type} {f : α → ResultOf β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[],rfl⟩
  | a :: l, h => by
    obtain ⟨b,first⟩ := h a (by simp)
    obtain ⟨bs,rest⟩ := all_ok fun x m => h x (List.mem_cons_of_mem _ m)
    exact ⟨b :: bs,by rw [List.mapM_cons,first]; simp only [Bind.bind,Except.bind]; rw [rest]; rfl⟩

/-- **A static link takes only unwind sections that `Frames.read` can read, and end marks.** -/
theorem gave {reg arc : List ByteArray} {opt mode i ps xs} (static : Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs)) :
    ∀ p ∈ ps, p.block.unwind = true → ∃ rs, FrameReads.Gave (reg ++ arc) p rs := by
  intro p mem frame
  rcases BaldStage.Sources.part_source static ok p mem with ⟨c,_,rfl⟩ | ⟨idx,b,f,s,file,from_⟩
  · cases frame
  obtain ⟨n,row⟩ := List.mem_iff_getElem?.mp from_.here
  rw [Array.getElem?_toList] at row
  obtain ⟨index,small⟩ := FrameCovers.slot from_.read row
  have file := List.mk_mem_indexed_iff_getElem?.mp file
  have wide : n < LinkIndex.stride := by unfold LinkIndex.stride; omega
  have first : p.block.id / LinkIndex.stride = idx := by rw [from_.id,index,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt wide,Nat.zero_add]
  have second : p.block.id % LinkIndex.stride = n := by rw [from_.id,index,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt wide]
  rcases from_.records frame with valid | last
  · have rows := (from_.frames frame).2.2.1
    suffices ∃ rs, Frames.read (reg ++ arc) { p with labels := [] } = .ok rs from this.imp fun _ h => .inl h
    unfold Frames.read
    simp only [first,second,file,from_.read,row,valid,Bind.bind,Except.bind]
    refine all_ok fun pos mem => ?_
    obtain ⟨sym,at_,_⟩ := rows pos mem
    exact ⟨_,by simp only [at_]; rfl⟩
  · simp only [Cfi.terminator,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq,decide_eq_true_eq] at last
    exact ⟨[],.inr ⟨⟨b,f,s,by rw [first]; exact file,from_.read,by rw [second]; exact row,last.1.1.1.2,last.1.1.2,by simp [rowOffsets,last.1.2,offsetsOf],last.2⟩,rfl⟩⟩

variable {ρ : Type} [_root_.bald_output_apply_types.Foreign ρ]
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]
variable {υ : Type} [_root_.bald_eh_frame.Foreign υ] [_root_.bald_eh_frame.Calls υ]
local notation "Out" => _root_.bald_output_apply_types.bald_layout_merge_types.OutputSection

/-- The sections `parts` of the files `link` have unwind records, and the reference takes them. -/
def Taken (d : Demand) (link : List ByteArray) (parts : List LinkObjects.Part) : Prop :=
  ∃ i ps ms a, archiveGroup d.request.regular.length d.request.archives d.reading = .ok ms ∧
    decodeWith d.request.regular ms d.request.options d.reading = .ok (i,ps,a) ∧ link = d.request.regular ++ ms ∧ ∀ p ∈ parts, p ∈ ps ∧ p.block.unwind = true

theorem reads_static (d : Demand) : Targets.Static d.reading := by
  unfold Equivalence.Demand.reading; cases d.mode <;> simp [Targets.Static]

theorem Taken.records {d : Demand} {link : List ByteArray} {parts : List LinkObjects.Part} (taken : Taken d link parts) :
    ∃ rss, List.Forall₂ (FrameReads.Gave link) parts rss := by
  obtain ⟨i,ps,ms,a,_,decoded,rfl,all⟩ := taken
  induction parts with
  | nil => exact ⟨[],.nil⟩
  | cons p parts ih =>
    obtain ⟨rss,rest⟩ := ih fun q m => all q (List.mem_cons_of_mem _ m)
    obtain ⟨rs,first⟩ := gave (reads_static d) decoded p (all p (by simp)).1 (all p (by simp)).2
    exact ⟨rs :: rss,.cons first rest⟩

/-- **`Supplied.sizes`**: the collector succeeds on unwind sections that the reference takes. `calls` says that the stage gives the
collector's result, `same` what the collector reads, and `few` that there are fewer than 2³² sections and records. -/
theorem sizes {s : Stages ρ} {d : Demand} {p : BaldStage.Program ρ}
    (sections_ : FrameSection.Linked υ) (outputs : FrameOutput.Linked υ)
    (nothing : _root_.bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := υ) = ok ⟨false,false,false,false,false⟩)
    (serial : FrameWholeLink.Serial υ) (parallel : FrameWholeLink.Parallel υ) (boxes : FrameTrack.Boxes υ) (collects : FramePlan.Collects υ)
    (cpar : bald_par.Par) (diags : _root_.bald_eh_frame.bald_args_diagnostics.Diagnostics)
    (objects : Slice _root_.bald_eh_frame.bald_input_types.ObjectFile) (resolution : _root_.bald_eh_frame.bald_resolve_types.Resolution)
    (placements : Slice (Slice _root_.bald_eh_frame.bald_layout_placement.Placement)) (policy : _root_.bald_eh_frame.bald_eh_frame_policy.Policy)
    {ats : alloc.vec.Vec _root_.bald_eh_frame.bald_input_types.InputSectionId} (inputs : _root_.bald_eh_frame.input_sections (σ := υ) cpar placements = ok ats)
    {link : List ByteArray} {parts : List LinkObjects.Part} {kept : Nat → Bool} {id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId}
    (taken : Taken d link parts) (same : List.Forall₂ (FrameCollected.Read (σ := υ) objects resolution placements link kept id) parts ats.val)
    (few : ∀ rss, List.Forall₂ (FrameReads.Gave link) parts rss → parts.length + rss.flatten.length < 4294967295) (many : parts.length < Std.Usize.max)
    (calls : ∀ eh, _root_.bald_eh_frame.collect_with_policy (σ := υ) cpar diags objects resolution placements policy = ok (.Ok eh) → (s.unwind p).isSome) :
    (s.unwind p).isSome := by
  obtain ⟨rss,read⟩ := taken.records
  obtain ⟨eh,run,_⟩ := FrameCollected.reference_records sections_ outputs nothing serial parallel cpar diags objects resolution placements policy boxes collects inputs read same
    (few rss read) many default
  exact calls eh run

/-- The program of a link in ordinary mode, with the records in its inputs. The reference itself leaves them out. -/
def program (t : Target) (rss : List (List Frames.Record)) : Audit.Input := ⟨t.job,t.job,[],rss.flatten⟩

/-- **Each record of a function that the link keeps covers code in the program.** -/
theorem covers {d : Demand} {t : Target} (selects : Selects d t) (ordinary : t.runtime = none) {link : List ByteArray} {parts : List LinkObjects.Part}
    (taken : Taken d link parts) {rss : List (List Frames.Record)} (read : List.Forall₂ (FrameReads.Gave link) parts rss) : Audit.InCode (program t rss) := by
  cases selects with
  | runtime => cases ordinary
  | @ordinary c j mode found =>
  obtain ⟨members,_,_,_,_,_,_,_,_,made,_⟩ := found
  unfold decodedJob at made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨ms,members',made⟩ := bind_read made
  obtain ⟨_,_,made⟩ := bind_read made
  obtain ⟨k,parsed,made⟩ := bind_read made
  obtain ⟨_,_,made⟩ := bind_read made
  cases made
  obtain ⟨i,ps,ms',a,members₂,_,rfl,_⟩ := taken
  have reading : d.reading = .reference := by simp [Equivalence.Demand.reading,mode]
  rw [reading] at members₂
  cases members₂.symm.trans members'
  intro r hr
  obtain ⟨raw,live⟩ := List.mem_filter.mp hr
  obtain ⟨p,hp,id⟩ := List.any_eq_true.mp live
  have id := beq_iff_eq.mp id
  obtain ⟨rs,hrs,har⟩ := List.mem_flatten.mp raw
  obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem hrs
  have one := (List.forall₂_iff_get.mp read).2 n (read.length_eq ▸ lt) lt
  rcases one with one | ⟨_,none_⟩
  · exact ⟨p,hp,id,FrameCovers.covered (.inl rfl) parsed (List.mem_filter.mp hp).1 one har id⟩
  · simp only [List.get_eq_getElem] at none_
    rw [none_] at har; cases har

/-- **`Writer` for a link in ordinary mode without an index**, from the collector's records (`FrameJoined.collector`). -/
theorem ordinary {s : Stages ρ} {files : CoreLink.Files} {args : List String} {d : Demand} {raw : List ByteArray} {m : Match} {p : BaldStage.Program ρ}
    {sizes : List Nat} {o : Sections} {a : Addresses} {t : Target} {g : BaldStage.Plan} {xs} (placed : Placed s files args d xs raw m p sizes o a t g) (ordinary : t.runtime = none)
    {link : List ByteArray} {parts : List LinkObjects.Part} (taken : Taken d link parts) {rss : List (List Frames.Record)} (read : List.Forall₂ (FrameReads.Gave link) parts rss)
    (some_ : (program t rss).records ≠ []) (unasked : d.index = false) {fr : Out} (loose : FrameHeadless.Loose o a fr)
    (solid : ∀ r ∈ (program t rss).records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    {par cache preserve inputs layout osec} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (ship : FrameHeadless.Shipped (σ := σ) s p o a fr par cache preserve inputs layout osec c)
    {id fs} (got : FrameShipped.Collected (program t rss) (g.layout a t) layout c link parts id fs) : Nonempty (FrameClaims.Writer s d p o a t g) := by
  refine FrameHeadless.headless placed rfl (covers placed.planned.knows.selects ordinary taken read) unasked ?_ loose solid ship got
  obtain ⟨i,ps,ms,b,members,decoded,_,all⟩ := taken
  refine ⟨_,ms,i,ps,b,members,decoded,?_⟩
  cases read with
  | nil => exact absurd rfl some_
  | @cons q => exact ⟨q,all q (by simp)⟩

#print axioms gave
#print axioms sizes
#print axioms covers
#print axioms ordinary
end FrameOrdinary
