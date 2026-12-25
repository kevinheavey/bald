import FrameAnyLink
import FrameRights
import FrameSaid

/-! What the walk through the input sections says about each of the collector's records is what `FrameRights.rights_lists` asks for (`Comes`): it comes from a record of its
section, a description with the header that its pointer names. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record
open SystemLink.Meaning (Case)
open SystemLink.Frames (Split)
open FrameGather (isFde Item)
open FrameServed (ident)
open FrameOwn FrameRights
open bald_eh_frame (CieKey)
namespace FrameComes

theorem one_start {c : SystemLink.Contribution} : ∀ {pos next : Nat} {rs : List SystemLink.Frames.Record}, Split c .x86 pos next rs →
    ∀ r ∈ rs, ∀ t ∈ rs, r.start = t.start → r = t := by
  intro pos next rs s
  induction s with
  | done => simp
  | more _ _ _ _ _ _ _ _ _ rest ih =>
    intro r mr t mt e
    have low := FrameFile.starts rest
    rcases List.mem_cons.mp mr with rfl | mr <;> rcases List.mem_cons.mp mt with rfl | mt
    · rfl
    · have := low _ mt; simp only at e; omega
    · have := low _ mr; simp only at e; omega
    · exact ih r mr t mt e

/-- The record of the section that starts at `p`. -/
def recordAt (c : SystemLink.Contribution) (p : Nat) : SystemLink.Frames.Record := match SystemLink.Frames.records c with
  | .ok all => (all.toList.find? (·.start == p)).getD default
  | .error _ => default

theorem record_at {c : SystemLink.Contribution} {all : Array SystemLink.Frames.Record} (read : SystemLink.Frames.records c = .ok all) {r : SystemLink.Frames.Record} (m : r ∈ all) :
    recordAt c r.start = r := by
  unfold recordAt
  rw [read]
  have mem : r ∈ all.toList := by simpa using m
  cases h : all.toList.find? (·.start == r.start) with
  | none => have := List.find?_eq_none.mp h r mem; simp at this
  | some t =>
    have same := List.find?_some h
    simp only [beq_iff_eq] at same
    change (all.toList.find? (·.start == r.start)).getD default = r
    rw [h]
    exact one_start (SystemLink.Frames.split read).1 _ (List.mem_of_find?_eq_some h) _ mem same

/-- The record of the inputs that the collector has as `x`. `at_` gives the number of the input section. -/
def origin (cs : Case) (at_ : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId → Nat) (x : Item CieKey) : Origin :=
  let r := recordAt (cs.data (at_ x.file)) x.record.in_off.val
  ⟨at_ x.file,r,match r.cie with | some p => recordAt (cs.data (at_ x.file)) p | none => r,(r.relocs.find? (·.offset == r.start+8)).getD default⟩

variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {τ : Type} [Foreign τ] [Calls τ]

/-- An input section in a link: Bald's collector and writer and the claim have the same section, and `ps` is what the walk gives of it. -/
structure Section (cs : Case) (c : FragContext (σ := τ)) (src : Nat → bald_eh_frame.Source (σ := σ)) (i : Nat) (id : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId)
    (ps : List (FrameMixed.Part CieKey)) : Prop where
  link : ∃ (s : InputFrames (σ := τ)) (all : Array SystemLink.Frames.Record) (pic : Bool) (keeps : Std.U32 → Bool), Read cs c i s ∧ s.id = ident id ∧
    SystemLink.Frames.records (cs.data i) = .ok all ∧
    List.Forall₂ (FrameFile.Tells (src i).data (cs.data i) pic keeps (FrameAny.Is (src i))) all.toList ps ∧
    (∀ h ∈ all, h.cie = none → Reaches cs c i s h ∧ SystemLink.Frames.encoding (cs.data i).data h.start = .ok 0x1b) ∧
    ∀ r ∈ all, ∀ h ∈ all, h.cie = none → r.cie = some h.start → ∀ x, r.subject = .ok x → (∃ n : Std.U32, n.val = x.symbol ∧ keeps n = true) →
      Reaches cs c i s r ∧ Usual cs i r h x
  bytes : (cs.data i).data = LinkBytes.bytes (src i).data.val

omit [bald_eh_frame.Calls σ] in
theorem part_record {data : Slice Std.U8} {c : SystemLink.Contribution} {pic : Bool} {keeps : Std.U32 → Bool} {Is} {all : Array SystemLink.Frames.Record} {ps : List (FrameMixed.Part CieKey)}
    (tells : List.Forall₂ (FrameFile.Tells data c pic keeps Is) all.toList ps) {p : FrameMixed.Part CieKey} (m : p ∈ ps) : ∃ r ∈ all, FrameFile.Tells data c pic keeps Is r p := by
  obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp m
  have lt' := tells.length_eq ▸ lt
  exact ⟨_,Array.mem_toList_iff.mp (List.getElem_mem lt'),by simpa using (List.forall₂_iff_get.mp tells).2 n lt' lt⟩

/-- **Each record of the collector comes from a record of its section.** -/
theorem comes {cs : Case} {c : FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)} {at_ : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId → Nat}
    {id : _root_.bald_eh_frame_collect.bald_input_types.InputSectionId} {ps : List (FrameMixed.Part CieKey)} (sect : Section cs c src (at_ id) id ps) {x : Item CieKey}
    (from_ : FrameMany.From id ps x) : Comes cs c (FrameSaid.Says cs (FrameSaid.Named src)) x (origin cs at_ x) := by
  obtain ⟨file,from_⟩ := from_
  obtain ⟨⟨s,all,pic,keeps,read,ids,records,tells,headers,kept⟩,bytes⟩ := sect
  generalize hi : at_ id = i at *
  have small := read.small
  have size := read.size
  have sizes := SystemLink.Frames.sizes records
  have cast {a : Std.Usize} (h : a.val < 2^32) : (UScalar.cast .U32 a : Std.U32).val = a.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  -- The header of a part, with its key.
  have header {a b : Std.Usize} {k : _root_.bald_eh_frame_collect.CachedCie} {key : CieKey} (m : FrameMixed.Part.cie a b k key ∈ ps) :
      ∃ h ∈ all, h.cie = none ∧ a.val = h.start ∧ b.val = h.start+h.size ∧ k.encoding = 0x1b#u8 ∧ k.relative = false ∧ FrameSaid.Says cs (FrameSaid.Named src) key i h := by
    obtain ⟨h,mh,t⟩ := part_record tells m
    unfold FrameFile.Tells at t
    split at t
    · rename_i none_
      obtain ⟨a',b',k',key',e,ha,hb,head,rs,names,is⟩ := t
      obtain ⟨rfl,rfl,rfl,rfl⟩ := FrameMixed.Part.cie.inj e
      have enc := (headers h mh none_).2
      rw [bytes] at enc
      obtain ⟨e1,e2⟩ := FrameFile.usual_encoding head enc
      obtain ⟨own,rfl,keys⟩ := is
      rw [ha,hb] at keys
      have long_ := (sizes h mh).2
      have full_ : (cs.data i).data.size = (src i).data.val.length := by rw [bytes]; simp
      refine ⟨h,mh,none_,ha,hb,e1,e2,FrameSaid.keyed keys (by omega) (fun q lt => by rw [bytes]; exact FrameCopied.byte_at _ _ lt) ?_⟩
      have facts_ := facts (read.apart.imp fun h => by omega) (SystemLink.Frames.split records).1 (by omega) h (by simpa using mh)
      have names := List.forall₂_map_right_iff.mp names
      refine List.forall₂_iff_get.mpr ⟨names.length_eq,fun n l1 l2 => ?_⟩
      have one := (List.forall₂_iff_get.mp names).2 n l1 l2
      obtain ⟨_,_,low,_⟩ := facts_.only_ (h.relocs.toList.get ⟨n,l1⟩) (by simp)
      exact ⟨by omega,one.1,one.2.1,one.2.2.2.1,one.2.2.2.2⟩
    · obtain ⟨_,_,_,_,_,e,_⟩ := t; cases e
  by_cases fde : isFde x.record = true
  · rw [ite_eq_left fde] at from_
    obtain ⟨a,b,o,k,a',b',mf,mc,isO,off,len,enc⟩ := from_
    obtain ⟨h,mh,none_,ha,_,e1,_,said⟩ := header mc
    obtain ⟨r,mr,t⟩ := part_record tells mf
    unfold FrameFile.Tells at t
    split at t
    · obtain ⟨_,_,_,_,e,_⟩ := t; cases e
    · rename_i p cie
      obtain ⟨a2,b2,o2,k2,_,e,hs,he,ho,_,z,n,subject,isN,keep,_,full⟩ := t
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := FrameMixed.Part.fde.inj e
      have sr := sizes r mr
      have sh := sizes h mh
      have isP : p = h.start := by rw [← ho,← isO,cast (by omega),ha]
      subst isP
      have start : x.record.in_off.val = r.start := by rw [off,cast (by omega),hs]
      have is : origin cs at_ x = ⟨i,r,h,z⟩ := by
        have one := record_at records mr
        have two := record_at records mh
        have three : (r.relocs.find? (·.offset == r.start+8)).getD default = z := by
          unfold SystemLink.Frames.Record.subject at subject
          split at subject
          · rename_i y found; cases subject; rw [found]; rfl
          · cases subject
        unfold origin
        simp only [file,hi,start,one,cie,two,three]
      obtain ⟨reach,usual⟩ := kept r mr h mh none_ cie z subject ⟨n,isN,keep rfl⟩
      rw [is]
      refine ⟨⟨s,all,read,by rw [file]; exact ids,records,mr,mh,reach⟩,start,by rw [len,hs,he]; simp only [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega),⟨none_,said⟩,
        fun no => absurd (fde.symm.trans no) (by simp),fun _ => ⟨by rw [enc,e1],usual,?_⟩⟩
      intro zero
      have := usual.long_
      obtain ⟨w,mw,_,_⟩ := full rfl (by omega) usual.encodes zero
      rcases usual.still w mw with q | q <;> omega
  · have no : isFde x.record = false := by simpa using fde
    rw [ite_eq_right fde] at from_
    obtain ⟨a,b,k,mc,off,len,enc,kind⟩ := from_
    obtain ⟨h,mh,none_,ha,hb,_,e2,said⟩ := header mc
    have sh := sizes h mh
    have start : x.record.in_off.val = h.start := by rw [off,cast (by omega),ha]
    have is : origin cs at_ x = ⟨i,h,h,(h.relocs.find? (·.offset == h.start+8)).getD default⟩ := by
      have one := record_at records mh
      unfold origin
      simp only [file,hi,start,one,none_]
    rw [is]
    refine ⟨⟨s,all,read,by rw [file]; exact ids,records,mh,mh,(headers h mh none_).1⟩,start,by rw [len,ha,hb]; simp only [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega),⟨none_,said⟩,
      fun _ => ⟨by rw [kind,e2]; rfl,rfl⟩,fun yes => absurd yes fde⟩

#print axioms record_at
#print axioms comes
end FrameComes
