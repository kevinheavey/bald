import FrameAll
import UnwindKeep127Ranges

/-! Derive the live part of a frame description from what the section walk observed.
The symbol lookup is only needed at relocations that actually name kept code. -/
open Aeneas Aeneas.Std
open SystemLink.Meaning (Case Section)
open SystemLink.Stages (Described Describes)
open FrameKept (Id)
open bald_eh_frame (CieKey)
namespace UnwindKeep127

variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {cs : Case} {keep : Section → Bool} {ds : List Described}
abbrev Sections := List (Id × FrameAnyLink.Parts)

/-- For locals look up the actual placement, including its index bound. For globals
use the resolution's section answer. GNU mode ignores the absolute-symbol bit. -/
def Retained (src : bald_eh_frame.Source (σ := σ)) (home : Nat → Nat)
    (there : Std.U32 → Option Bool) (s : Std.U32) (code : Section) : Prop :=
  if s.val < src.obj.first_global.val then
    src.file.val = code.1 ∧ home s.val = code.2 ∧ ∃ p, src.file_placements.val[code.2]? = some p ∧ p.out_sec ≠ bald_eh_frame.bald_layout_placement.DROPPED
  else s ≠ 0#u32 ∧ there s = some false

omit [bald_eh_frame.Calls σ] in
theorem stays {src : bald_eh_frame.Source (σ := σ)} {home there s code}
    (held : Retained src home there s code) (fixed : Std.U32 → Bool) :
    FrameLive.stays (FrameAny.here src home) there fixed src.obj.first_global.val false s = true := by
  unfold Retained at held
  split at held
  · rename_i local_
    obtain ⟨_,same,p,found,kept⟩ := held
    rw [FrameLive.in_section (d := false) local_]
    · rfl
    · simp [FrameAny.here,FrameSource.drops,same,found,kept]
  · rename_i global_
    simp [FrameLive.stays,global_,held.1,held.2]

/-- One section and its symbol table. This uses the predicate of
`FrameAnyLink.any_finds`, before it is hidden by `FrameComes.Section`. -/
structure Walk (cs : Case) (keep : Section → Bool) (i : Nat) (src : bald_eh_frame.Source (σ := σ))
    (ps : FrameAnyLink.Parts) : Prop where
  ordinary : cs.program.atoms[i]!.data.code = false
  seen : ∃ rs pic home there fixed,
    SystemLink.Frames.records cs.program.atoms[i]!.data = .ok rs ∧
    List.Forall₂ (FrameFile.Tells src.data cs.program.atoms[i]!.data pic
      (FrameLive.stays (FrameAny.here src home) there fixed src.obj.first_global.val false) (FrameAny.Is src)) rs.toList ps ∧
    ∀ r ∈ rs, r.cie.isSome → ∀ x, r.subject = .ok x → ∀ s : Std.U32, s.val = x.symbol → ∀ code : Section, ∀ off,
      cs.link.place (cs.link.key cs.program.atoms[i]!.file x.symbol) = .inside code.1 code.2 off → keep code = true →
      Retained src home there s code ∧ cs.plan.kind (cs.link.key cs.program.atoms[i]!.file x.symbol) ≠ 10

theorem live {d : Described} {rs x off} (is : Describes cs.program keep d rs x off)
    {src : bald_eh_frame.Source (σ := σ)} {ps} (walk : Walk cs keep d.atom src ps)
    (read : SystemLink.Frames.records cs.program.atoms[d.atom]!.data = .ok rs) :
    (∃ a b o h, FrameMixed.Part.fde a b o h true ∈ ps ∧ a.val = d.record.start) ∧
    cs.plan.kind (cs.link.key cs.program.atoms[d.atom]!.file x.symbol) ≠ 10 := by
  obtain ⟨all,pic,home,there,fixed,parsed,tells,resolve⟩ := walk.seen
  obtain rfl : all = rs := Except.ok.inj (parsed.symm.trans read)
  obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr is.record)
  have lt' : j < ps.length := tells.length_eq ▸ lt
  have t := (FrameFile.forall_get tells).2 j d.record _ (by rw [List.getElem?_eq_getElem lt,eq]) (List.getElem?_eq_getElem lt')
  have m := List.getElem_mem lt'
  unfold FrameFile.Tells at t
  rw [is.owner] at t
  obtain ⟨a,b,o,h,k,part,start,_,_,_,y,s,subject,sym,_,accept,_⟩ := t
  have hy : y = x := Except.ok.inj (subject.symm.trans is.subject)
  subst y
  obtain ⟨held,kind⟩ := resolve d.record is.record (by rw [is.owner]; rfl) x is.subject s sym d.code off is.place is.stays
  have yes := accept (stays held fixed) ⟨_,_,is.encodes,is.size,is.some_⟩
  subst k
  rw [part] at m
  exact ⟨⟨a,b,o,h,m,start⟩,kind⟩

theorem keeps {at_ : Id → Nat} {zs : Sections} {src : Nat → bald_eh_frame.Source (σ := σ)}
    (described : SystemLink.Stages.described cs.program keep = .ok ds) (bounds : Bounds cs ds)
    (sections : ∀ i < cs.program.atoms.size, SystemLink.Frames.named cs.program.atoms[i]!.data = true →
      ∃ z ∈ zs, at_ z.1 = i ∧ Walk cs keep i (src i) z.2) :
    ∀ d ∈ ds, FrameAll.Keeps cs at_ zs keep d := by
  intro d m
  obtain ⟨lt,named,rs,x,off,read,is⟩ := SystemLink.Stages.describes described m
  obtain ⟨z,mz,eq,walk⟩ := sections d.atom lt named
  obtain ⟨part,kind⟩ := live is walk read
  refine ⟨by simp [Case.data,walk.ordinary],⟨z,mz,eq,part⟩,fun y sub => ?_,fun a p => ?_⟩
  · have hy : y = x := Except.ok.inj (sub.symm.trans is.subject)
    subst y
    simp [Case.indirect,kind]
  · have := bounds.fits d m
    have := bounds.low d m a p
    omega

/-- The final zero-length lookup is at the exclusive end. It needs either
a byte beyond the records or its own translation. -/
theorem mapped {a p n hdr q rows : Nat} (near : cs.near a n = some p)
    (last : cs.near (a+n) 0 = some (p+n)) (constant : cs.constant a n 4 = true)
    (machine : cs.view.machine = .x86)
    (header : cs.options.frameHeader = true → ∃ s, cs.view.segments.find? (·.kind == 0x6474e550) = some s ∧
      s.vaddr = hdr ∧ cs.near s.vaddr s.filesz = some q ∧ 12+8*rows ≤ s.filesz) :
    FrameFilled.Mapped cs a p n hdr q rows := by
  refine ⟨fun k m le => ?_,fun k m le => ?_,constant,machine,header⟩
  · by_cases h : k < n
    · exact Relr.Mapping.mapRange_subrange cs.file.read.layout near k m h le
    · obtain rfl : k = n := by omega
      obtain rfl : m = 0 := by omega
      exact last
  · have still : cs.file.still a n = true := (Bool.and_eq_true _ _ ▸ constant).2
    unfold SystemLink.Meaning.File.still at *
    apply List.all_eq_true.mpr
    intro w mem
    have := List.all_eq_true.mp still w mem
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this ⊢
    omega

variable {κ : Type} [_root_.bald_eh_frame_collect.Foreign κ]
variable {τ : Type} [bald_output_eh_record.Foreign τ]
variable {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)}
variable {out : List (FrameGather.Item CieKey × Nat)}

/-- Tight packing and a constant mapped region give every fragment its bounds and permissions. -/
theorem placed {c : bald_output_eh_record.FragContext (σ := τ)} {a p n hdr q rows : Nat}
    (made : FrameGather.Collected eh out) (region_ : FrameFilled.Mapped cs a p n hdr q rows)
    (addr : c.osec.addr.val+c.layout.eh.base.val = a) (passed : c.layout.eh.frags.val = eh.frags.val.map FrameServed.frag)
    (fits : eh.size.val ≤ n) (small : n < 2^32-4) (low : a+n < 2^64) :
    FrameRights.Placed cs c a (eh.frags.val.map FrameServed.frag) := by
  have inside : ∀ f ∈ eh.frags.val.map FrameServed.frag, f.out_off.val+f.len.val ≤ n := by
    intro f m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    change g.out_off.val+g.len.val ≤ n
    have := (FrameDrawn.ends made.tight).2 g mg
    rw [made.size] at fits
    omega
  refine ⟨addr,passed,fun f m => ?_,fun f m => ?_⟩
  · have := inside f m
    omega
  · have := inside f m
    exact FramePlt.constant_part region_.fixed (by omega) (by omega) (region_.still _ _ this)

#print axioms live
#print axioms keeps
#print axioms mapped
#print axioms placed
end UnwindKeep127
