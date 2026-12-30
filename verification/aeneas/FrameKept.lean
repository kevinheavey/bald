import FrameComes
import UnwindDescribes

/-! Each function that the claim lists (`described`) has its record in the collector's result. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case)
open SystemLink.Stages (Described Describes)
open FrameGather (isFde Item)
open FrameMixed (Owned)
open bald_eh_frame (CieKey)
namespace FrameKept

abbrev Id := _root_.bald_eh_frame_collect.bald_input_types.InputSectionId

theorem lives_mem {K : Type} : ∀ (ps : List (FrameMixed.Part K)) (met : List (Std.U32 × _root_.bald_eh_frame_collect.CachedCie × K)) {a b o c}, Owned met ps → FrameMixed.Part.fde a b o c true ∈ ps →
    ∃ x ∈ FrameMany.lives met ps, x.start = a
  | .cie a' b' c' k :: ps, met, a, b, o, c, own, m => by
    rcases List.mem_cons.mp m with h | m
    · cases h
    · exact lives_mem ps _ own.2.2 m
  | .fde a' b' o' c' stays :: ps, met, a, b, o, c, own, m => by
    obtain ⟨⟨k,here⟩,own⟩ := own
    rcases List.mem_cons.mp m with h | m
    · cases h
      exact ⟨_,by simp only [FrameMany.lives,here]; exact List.mem_cons_self,rfl⟩
    · obtain ⟨x,mx,is⟩ := lives_mem ps met own m
      refine ⟨x,?_,is⟩
      cases stays <;> simp only [FrameMany.lives,here]
      · exact mx
      · exact List.mem_cons_of_mem _ mx

/-- A description that stays is in the output. -/
theorem present {zs : List (Id × List (FrameMixed.Part CieKey))} {out : List (Item CieKey × Nat)}
    (has : List.Forall₂ (fun (x : Id × FrameMany.Live CieKey) i => FrameMany.Has x.1 x.2 i) (FrameMany.all zs) (FrameGather.fdes out)) {id : Id} {ps : List (FrameMixed.Part CieKey)}
    (mem : (id,ps) ∈ zs) (own : Owned [] ps) {a b o c} (part : FrameMixed.Part.fde a b o c true ∈ ps) :
    ∃ (n : Nat) (y : Item CieKey) (m : Nat), out[n]? = some (y,m) ∧ isFde y.record = true ∧ y.file = id ∧ y.record.in_off = UScalar.cast .U32 a := by
  obtain ⟨x,mx,is⟩ := lives_mem ps [] own part
  have here : (id,x) ∈ FrameMany.all zs := List.mem_flatMap.mpr ⟨(id,ps),mem,List.mem_map.mpr ⟨x,mx,rfl⟩⟩
  obtain ⟨n,lt,at_⟩ := List.mem_iff_getElem.mp here
  have lt' := has.length_eq ▸ lt
  have one := (List.forall₂_iff_get.mp has).2 n lt lt'
  simp only [List.get_eq_getElem,at_] at one
  obtain ⟨m1,fde⟩ := List.mem_filter.mp (List.getElem_mem lt')
  obtain ⟨⟨y,m⟩,my,isY⟩ := List.mem_map.mp m1
  simp only at isY
  obtain ⟨k,hk,at'⟩ := List.mem_iff_getElem.mp my
  refine ⟨k,y,m,by rw [List.getElem?_eq_getElem hk,at'],by rw [isY]; exact fde,by rw [isY]; exact one.1,?_⟩
  rw [isY,one.2.2.1,is]

/-- Where a relocation leads that names a place in a whole section. -/
theorem code_of {cs : Case} {d : Described} {k : Nat} {off symbol : Nat} {addend : Int} {seen : Bool} (stands : cs.stands k symbol addend seen = true)
    (place : cs.place k = .inside d.code.1 d.code.2 off) (plain : cs.indirect k = false)
    (whole : Case.whole cs.link.source.files[d.code.1]!.sections[d.code.2]! = true) (offset : d.offset = off+addend)
    (room : ∀ base, cs.places.base[d.code]? = some base → 0 ≤ (base : Int)+d.offset ∧ (base : Int)+d.offset < 2^64) :
    SystemLink.Stages.Listing.codeOf cs d = some (((symbol : Int)+addend) % 2^64).toNat := by
  unfold Case.stands at stands
  simp only [place] at stands
  split at stands
  · cases stands
  · have loose : Case.mergeable cs.link.source.files[d.code.1]!.sections[d.code.2]! = false := by
      unfold Case.whole at whole
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at whole; exact whole.1
    simp only [plain,loose,Bool.false_eq_true,ite_false,beq_iff_eq] at stands
    unfold Case.home at stands
    unfold SystemLink.Stages.Listing.codeOf
    cases base : cs.places.base[d.code]? with
    | none => rw [show ((d.code.1,d.code.2) : SystemLink.Meaning.Section) = d.code from rfl,base] at stands; cases stands
    | some b =>
      rw [show ((d.code.1,d.code.2) : SystemLink.Meaning.Section) = d.code from rfl,base] at stands
      have is : b+off = symbol := Option.some.inj stands
      have := room b base
      change some ((b : Int)+d.offset).toNat = _
      rw [Option.some.injEq]
      omega

section
open bald_output_eh_record
variable {σ : Type} [bald_eh_frame.Foreign σ] [bald_eh_frame.Calls σ]
variable {τ : Type} [Foreign τ] [Calls τ]

/-- **A function that the claim lists is one that `FrameRights.rights_lists` finds in the output.** `stays_` says that Bald keeps the function, too. -/
theorem kept {cs : Case} {c : FragContext (σ := τ)} {src : Nat → bald_eh_frame.Source (σ := σ)} {at_ : Id → Nat} {id : Id} {ps : List (FrameMixed.Part CieKey)}
    (sect : FrameComes.Section cs c src (at_ id) id ps) (own : Owned [] ps) {zs : List (Id × List (FrameMixed.Part CieKey))} (mem : (id,ps) ∈ zs) {out : List (Item CieKey × Nat)}
    (has : List.Forall₂ (fun (x : Id × FrameMany.Live CieKey) i => FrameMany.Has x.1 x.2 i) (FrameMany.all zs) (FrameGather.fdes out))
    {keep : SystemLink.Meaning.Section → Bool} {d : Described} (atom : d.atom = at_ id) (data : cs.data d.atom = cs.program.atoms[d.atom]!.data)
    {rs : Array SystemLink.Frames.Record} (read : SystemLink.Frames.records (cs.data d.atom) = .ok rs) {x : SystemLink.Reloc} {off : Nat} (is : Describes cs.program keep d rs x off)
    (part : ∃ a b o k, FrameMixed.Part.fde a b o k true ∈ ps ∧ a.val = d.record.start) (plain : cs.indirect (cs.link.key cs.program.atoms[d.atom]!.file x.symbol) = false)
    (room : ∀ base, cs.places.base[d.code]? = some base → 0 ≤ (base : Int)+d.offset ∧ (base : Int)+d.offset < 2^64) :
    ∃ (n : Nat) (y : Item CieKey) (m : Nat), out[n]? = some (y,m) ∧ isFde y.record = true ∧ y.record.in_off.val = d.record.start ∧ FrameRights.Kept cs d (FrameComes.origin cs at_ y) := by
  obtain ⟨a,b,o,k,part,start⟩ := part
  obtain ⟨n,y,m,hy,fde,file,at'⟩ := present has mem own part
  obtain ⟨⟨s,all,_,_,rd,_,records,_,headers,_⟩,_⟩ := sect
  rw [← atom] at rd records headers
  obtain rfl : rs = all := Except.ok.inj (read.symm.trans records)
  have sizes := SystemLink.Frames.sizes records _ is.record
  have small := rd.small
  have size := rd.size
  have in_ : y.record.in_off.val = d.record.start := by
    rw [at',UScalar.cast_val_eq,start]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have origin : FrameComes.origin cs at_ y = ⟨d.atom,d.record,d.header,x⟩ := by
    have one := FrameComes.record_at records is.record
    have two := FrameComes.record_at records is.header
    have three : (d.record.relocs.find? (·.offset == d.record.start+8)).getD default = x := by
      have subject := is.subject
      unfold SystemLink.Frames.Record.subject at subject
      split at subject
      · rename_i z found; cases subject; rw [found]; rfl
      · cases subject
    unfold FrameComes.origin
    simp only [file,← atom,in_,one,is.owner,two,three]
  have enc : d.encoding = 0x1b := by
    have := (headers _ is.header is.first).2
    rw [data,is.encodes] at this
    exact Except.ok.inj this
  refine ⟨n,y,m,hy,fde,in_,?_⟩
  rw [origin]
  refine ⟨rfl,rfl,rfl,enc,by rw [data,← enc]; exact is.size,Nat.pos_of_ne_zero is.some_,fun symbol stands => ?_⟩
  exact code_of stands is.place plain is.whole is.offset room
end

#print axioms present
#print axioms code_of
#print axioms kept
end FrameKept
