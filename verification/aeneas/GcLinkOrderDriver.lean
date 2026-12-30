import GcDriven
import GcLinkOrder

/-! Supply the link-order field when assembling the stage 82 proof. -/
namespace BaldStage.GcLinkOrder
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
open bald_gc_mark.bald_gc_unwind (link_order_group)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_gc_mark.Foreign τ] [bald_gc_mark.Calls τ]
  {υ : Type} [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ]

/-- The file facts used before calling the workers, all projections of
stage 82 that are independent of the resulting list of groups. -/
structure Inputs (w : GcWork τ υ) (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) : Prop where
  twins : Twins us w.objs
  few : raw.length < 2^32 ∧ ∀ p ∈ us, p.file.sections.val.length < 2^31
  indexed : ∃ look, ∀ (file : Nat) u old f, us[file]? = some u → Holds raw file old f → Indexed look u old f
  files : ∀ (file : GcFileId) old f obj, Holds raw file.val old f → w.objs[file.val]? = some obj → GcFileDriven w us b file old f obj

variable {w : GcWork τ υ} {raw : List ByteArray} {us : List (Parsed σ)} {b : Binding σ}
  {x : Settings} {d : Demand} {m : Match} {opt : LinkOptions} {i : Input} {ps : List Part}

omit [bald_gc_start_stop.Calls υ] in
/-- Read the file at its original index, before filtering. -/
theorem Inputs.listed (h : Inputs w raw us b) (l : Linking x d raw us m b opt i ps)
    {n obj} (here : w.objs[n]? = some obj) : ∃ old f, Holds raw n old f ∧ Listed obj old f := by
  have low := (List.getElem?_eq_some_iff.mp here).choose
  rw [← h.twins.length_eq] at low
  have parsed := List.getElem?_eq_getElem low
  obtain ⟨old,f,holds,reads⟩ := l.reads_of parsed
  obtain ⟨obj',there,twin⟩ := h.twins.at parsed
  obtain rfl := Option.some.inj (there.symm.trans here)
  have few := h.few.1
  rw [l.reads.length_eq] at low
  obtain ⟨fi,rfl⟩ : ∃ fi : GcFileId, fi.val = n := ⟨⟨BitVec.ofNat 32 n⟩,Nat.mod_eq_of_lt (by omega)⟩
  have q := h.files fi old f _ holds here
  obtain ⟨_,indexed⟩ := h.indexed
  refine ⟨old,f,holds,twin.listed rfl reads.toReadsTables (indexed _ _ _ _ parsed holds) q.machine q.ordered q.asks ?_ q.few⟩
  intro s ms order
  by_cases zero : s.link = 0
  · have := (numbered holds.2 ms).1; omega
  · obtain ⟨_,at_,_⟩ := Edited.steady_ordered (steady_of l holds) ms order zero
    exact (Array.getElem?_eq_some_iff.mp at_).choose

omit [bald_gc_start_stop.Calls υ] in
theorem Inputs.sized (h : Inputs w raw us b) (l : Linking x d raw us m b opt i ps) :
    ∀ obj ∈ w.objs, Sized obj := by
  intro obj mem
  obtain ⟨n,here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨old,f,holds,q⟩ := h.listed l here
  have len : obj.sections.val.length = f.sections.size := by simpa using q.headers.length_eq
  refine ⟨by rw [len]; exact (tables holds.2).2.1,q.few,?_⟩
  intro j mj
  obtain ⟨s,at_,_⟩ := (q.ordered j.val).mp ⟨j,mj,rfl⟩
  rw [len]
  exact (Array.getElem?_eq_some_iff.mp at_).choose

omit [bald_gc_start_stop.Calls υ] in
/-- Discharge the field from the scheduled construction, independently of
any evidence for marking, the marker tables or the sweep. -/
theorem Inputs.link_orders (h : Inputs w raw us b) (l : Linking x d raw us m b opt i ps)
    (schedule : Scheduled w.objs w.orders) :
    ∀ G, G ∈ w.orders ↔ ∃ (fi : Aeneas.Std.Usize) (obj : GcFile τ),
      w.objs[fi.val]? = some obj ∧ link_order_group fi obj = .ok (some G) := by
  have few : w.objs.length < 2^32 := by rw [← h.twins.length_eq,l.reads.length_eq]; exact h.few.1
  obtain ⟨app,_⟩ := schedule.append few (h.sized l) w.frames
  exact GcLinkOrder.orders app few

omit [bald_gc_start_stop.Calls υ] in
/-- Exactly the trigger of each dependent, read from the bytes of its
own file. No facts about the other kinds of conditional edges are used. -/
theorem Inputs.link (h : Inputs w raw us b) (l : Linking x d raw us m b opt i ps)
    (schedule : Scheduled w.objs w.orders) (a t : GcSection) :
    ChaseWaiting.Kept w.orders a t ↔ a.file = t.file ∧ ∃ old f s, Holds raw t.file.val old f ∧
      f.sections[t.section.val]? = some s ∧ s.flags &&& 0x80 ≠ 0 ∧ s.link ≠ 0 ∧ a.section.val = s.link := by
  have few := h.few.1
  have length : w.objs.length = raw.length := h.twins.length_eq.symm.trans l.reads.length_eq
  have value {k : Nat} (small : k < 2^32) : (⟨BitVec.ofNat 32 k⟩ : Aeneas.Std.U32).val = k :=
    Nat.mod_eq_of_lt small
  constructor
  · rintro ⟨g,mem,k⟩
    obtain ⟨fi,obj,here,ran⟩ := (h.link_orders l schedule g).mp mem
    have low := (List.getElem?_eq_some_iff.mp here).choose
    obtain ⟨old,f,holds,q⟩ := h.listed l here
    have size := (tables holds.2).2.1
    obtain ⟨r,call,pairs⟩ := q.pairs (fi := fi) (by omega) size
    obtain rfl : some g = r := by simpa using ran.symm.trans call
    obtain ⟨n,s,at_,flag,nonzero,eq⟩ := (pairs _).mp (kept_pairs.mp k)
    have inside := (Array.getElem?_eq_some_iff.mp at_).choose
    have link := q.links s (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_) flag
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl,old,f,s,by rw [value (k := fi.val) (by omega)]; exact holds,
      by rw [value (k := n) (by omega)]; exact at_,flag,nonzero,value (by omega)⟩
  · rintro ⟨same,old,f,s,holds,at_,flag,nonzero,owner⟩
    have low := (List.getElem?_eq_some_iff.mp holds.1).choose
    have here := List.getElem?_eq_getElem (show t.file.val < w.objs.length by omega)
    obtain ⟨old',f',holds',q⟩ := h.listed l here
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    let fi := Aeneas.Std.UScalar.cast .Usize t.file
    have fi_eq : fi.val = t.file.val := Aeneas.Std.U32.cast_Usize_val_eq _
    have size := (tables holds.2).2.1
    obtain ⟨r,call,pairs⟩ := q.pairs (fi := fi) (by omega) size
    have inside := (Array.getElem?_eq_some_iff.mp at_).choose
    have link := q.links s (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_) flag
    have file : (⟨BitVec.ofNat 32 fi.val⟩ : GcFileId) = t.file := by
      rw [Aeneas.Std.UScalar.eq_equiv,value (by omega),fi_eq]
    have pair := (pairs (a,t)).mpr ⟨_,s,at_,flag,nonzero,by
      rw [file]
      have owner' : a.section = ⟨BitVec.ofNat 32 s.link⟩ := by
        rw [Aeneas.Std.UScalar.eq_equiv,value (by omega),owner]
      have dep : t.section = ⟨BitVec.ofNat 32 t.section.val⟩ := by
        rw [Aeneas.Std.UScalar.eq_equiv,value (by omega)]
      exact Prod.ext (by rw [← same,← owner']) (by rw [← dep])⟩
    cases r with
    | none => cases pair
    | some g => exact ⟨g,(h.link_orders l schedule g).mpr ⟨fi,_,by rw [fi_eq]; exact here,call⟩,kept_pairs.mpr pair⟩

/-- The actual constructor with the file and link-order fields filled.
Its remaining arguments are inferred from GcDriven.mk, so a new driver
obligation automatically becomes an argument here. -/
abbrev Inputs.assemble (h : Inputs w raw us b) (l : Linking x d raw us m b opt i ps)
    (schedule : Scheduled w.objs w.orders) (words : List (List Nat)) (live : Nat → Nat → Bool) :=
  GcDriven.mk (w := w) (raw := raw) (us := us) (b := b) (words := words) (live := live)
    (twins := h.twins) (indexed := h.indexed) (few := h.few) (files := h.files)
    (orders := h.link_orders l schedule)

/-- Leave the remaining fields to the driver. The continuation can use the
membership theorem when proving the least-mark equation as well. -/
structure Run (w : GcWork τ υ) (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ)
    (words : List (List Nat)) (live : Nat → Nat → Bool) : Prop extends Inputs w raw us b where
  schedule : Scheduled w.objs w.orders
  finish : (∀ G, G ∈ w.orders ↔ ∃ (fi : Aeneas.Std.Usize) (obj : GcFile τ),
    w.objs[fi.val]? = some obj ∧ link_order_group fi obj = .ok (some G)) → GcDriven w raw us b words live

theorem Run.driven {words live} (h : Run w raw us b words live) (l : Linking x d raw us m b opt i ps) :
    GcDriven w raw us b words live :=
  h.finish (h.toInputs.link_orders l h.schedule)

/-- The same command and no-GC path as GcDrives. -/
def Drives (τ υ : Type) [bald_gc_mark.Foreign τ] [bald_gc_mark.Calls τ] [bald_gc_start_stop.Foreign υ] [bald_gc_start_stop.Calls υ] (s : Stages σ) : Prop :=
  ∀ files args d x xs raw m us b live, Equivalence.Asks files args d → Readable d → Read s files args x raw us → s.bind x us = some b →
    Arguments files args x xs → Extracted d x raw m → SameReading us raw → x.finish.wrap = [] →
    (∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) → s.live x us b = some live →
      if d.request.gc then ∃ w : GcWork τ υ, Run w raw us b (Spared.words d.request.options) live
      else ∀ n, live n.1 n.2 = true ↔ ¬(Real us n ∧ b.dropped n.1 n.2 = true)

theorem Drives.drives {s : Stages σ} (h : Drives τ υ s) : GcDrives τ υ s := by
  intro files args d x xs raw m us b live asks readable read bind args_ extracted reading unwrapped bound ran
  have result := h files args d x xs raw m us b live asks readable read bind args_ extracted reading unwrapped bound ran
  split at result <;> rename_i gc
  · obtain ⟨w,run⟩ := result
    rw [ite_eq_left gc]
    obtain ⟨i,ps,decoded⟩ := readable
    obtain ⟨same,names⟩ := bound _ _ _ .plain decoded
    have link : Linking x d raw us m b d.request.options i ps :=
      ⟨same,reading,by rw [unwrapped]; rfl,decoded,names⟩
    exact ⟨w,run.driven link⟩
  · rw [ite_eq_right gc]
    exact result

theorem Drives.sound {s : Stages σ} (h : Drives τ υ s) {files args d x xs raw m us b live} (asks : Equivalence.Asks files args d) (readable : Readable d)
    (read : Read s files args x raw us) (bind : s.bind x us = some b) (arguments : Arguments files args x xs) (extracted : Extracted d x raw m)
    (reading : SameReading us raw) (bound : ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps)
    (ran : s.live x us b = some live) (aside : Aside files args d x raw us m b) :
    ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Live d us opt m live i ps :=
  GcDrives.sound h.drives asks readable read bind arguments extracted reading bound ran aside

#print axioms Inputs.sized
#print axioms Inputs.link_orders
#print axioms Inputs.link
#print axioms Inputs.assemble
#print axioms Run.driven
#print axioms Drives.drives
#print axioms Drives.sound
end BaldStage.GcLinkOrder
