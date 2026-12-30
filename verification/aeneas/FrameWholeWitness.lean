import FrameAll
import FrameRightsWitness
import FrameShippedWitness

/-! One link for the whole chain of theorems about unwind data: `write_eh_frame` runs on the program of [FrameRightsWitness](FrameRightsWitness.lean) with both sections still empty,
and leaves exactly that program. So `FrameAll.lists` applies, with all that it rests on, and the claim about unwind data holds for the file that Bald's writer made. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning
open SystemLink.Stages (Described Listing spans)
open LinkObjects LinkObjects.Unwind LinkReference.Frames
open bald_output_apply_eh (write_eh_frame)
open FrameSections (bytes place)
open FrameStored (IsFile)
open FrameCells (header)
open FrameShippedWitness (osec hdr layout settled)
open FrameRightsWitness (link context function parts source id)
namespace FrameWholeWitness

abbrev ps : List FrameImage.Piece := FrameRecords.pieces FrameObject.places [FrameObject.record]

/-- The program, and the file before the writer runs: both sections are empty. -/
def full : List Std.U8 := FrameRightsWitness.stored.map fun n => ⟨BitVec.ofNat 8 n⟩
def before : List Std.U8 := full.take 0x100 ++ List.replicate 84 0#u8

theorem sizes : full.length = 340 ∧ before.length = 340 := by decide +kernel

def old : FrameSections.Image := { bytes := { ptr := .from before (by rw [sizes.2]; scalar_tac), len := 0#usize, borrow := () } }

theorem old_bytes : bytes old = before := Slice.from_val _ _

/-- What the writer puts into the file, as numbers. -/
def cells : List LinkReference.Cell := FrameImage.pieceCells 0x2000 0x100 (FrameImage.spots 0 ps) ++
  header 0x2000 0x2040 0x140 (index (FrameImage.pieceRows 0x2000 (FrameImage.spots 0 ps)))

/-- They are those of the program. -/
theorem covered : ∀ i < 340, (0x100 ≤ i ∧ i < 0x130 ∨ 0x140 ≤ i) → ∃ c ∈ cells, c.pos ≤ i ∧ i < c.pos+c.width ∧ (full[i]?.map (·.val)) = some (c.val/256^(i-c.pos)%256) := by
  decide +kernel

theorem rest : ∀ i < 340, ¬(0x100 ≤ i ∧ i < 0x130 ∨ 0x140 ≤ i) → before[i]? = full[i]? ∧ (0x130 ≤ i → full[i]? = some 0#u8) := by
  decide +kernel

theorem number_next (b : ByteArray) (p n : Nat) : Relr.Elf.number b p (n+1) = Relr.Elf.bytes b p+256*Relr.Elf.number b (p+1) n := by
  simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,List.map_map,Relr.value,Nat.add_zero]
  congr 3
  apply List.map_congr_left
  intro i _
  simp only [Function.comp,Nat.succ_eq_add_one]
  congr 1; omega

/-- The bytes of a number in a file. -/
theorem digit {b : ByteArray} : ∀ (n p k : Nat), k < n → Relr.Elf.bytes b (p+k) = Relr.Elf.number b p n/256^k%256
  | 0, _, _, h => by omega
  | n+1, p, 0, _ => by
    have small : Relr.Elf.bytes b p < 256 := by unfold Relr.Elf.bytes; split <;> [exact UInt8.toNat_lt _; omega]
    rw [number_next,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]; rfl
  | n+1, p, k+1, h => by
    have small : Relr.Elf.bytes b p < 256 := by unfold Relr.Elf.bytes; split <;> [exact UInt8.toNat_lt _; omega]
    rw [number_next,show p+(k+1) = p+1+k by omega,digit n (p+1) k (by omega),Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]

/-- The sections in the types of the stage that lays them out. -/
def fr : SharedTypes.bald_layout_merge_types.OutputSection :=
  ⟨.from [] (by simp),2#u64,1#u32,none,8#u64,52#u64,0#u64,0x2000#u64,0x2000#u64,0x100#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩
def hd : SharedTypes.bald_layout_merge_types.OutputSection := { fr with size := 20#u64, addr := 0x2040#u64, offset := 0x140#u64 }

theorem reaches : ∀ at_ c origin r, (at_,FrameImage.Piece.fde c origin r) ∈ FrameImage.spots 0 ps →
    origin ≤ at_ ∧ ∃ v, relative r.span.start (0x2000+at_+8) = .ok v := by
  have all : ((FrameImage.spots 0 ps).all fun x => match x.2 with
      | .fde _ origin r => decide (origin ≤ x.1) && (match relative r.span.start (0x2000+x.1+8) with | .ok _ => true | .error _ => false)
      | .cie _ => true) = true := by decide +kernel
  intro a c origin r m
  have := List.all_eq_true.mp all _ m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at this
  refine ⟨this.1,?_⟩
  cases h : relative r.span.start (0x2000+a+8) with
  | ok w => exact ⟨w,rfl⟩
  | error _ => rw [h] at this; cases this.2

theorem fits_ : ∀ r ∈ FrameClaims.needed 0x2000 0x2040 ps, r.Fits := by
  have all : ((FrameClaims.needed 0x2000 0x2040 ps).all fun r => match relative r.dest r.base with | .ok _ => true | .error _ => false) = true := by decide +kernel
  intro r m
  have := List.all_eq_true.mp all r m
  unfold FrameClaims.Distance.Fits
  cases h : relative r.dest r.base with
  | ok w => exact ⟨w,rfl⟩
  | error _ => rw [h] at this; cases this

theorem near : ∀ r ∈ index (FrameImage.pieceRows 0x2000 (FrameImage.spots 0 ps)),
    (∃ v, relative r.span.start 0x2040 = .ok v) ∧ ∃ v, relative r.fde 0x2040 = .ok v := by
  have all : ((index (FrameImage.pieceRows 0x2000 (FrameImage.spots 0 ps))).all fun r =>
      (match relative r.span.start 0x2040 with | .ok _ => true | .error _ => false) && (match relative r.fde 0x2040 with | .ok _ => true | .error _ => false)) = true := by decide +kernel
  intro r m
  have := List.all_eq_true.mp all r m
  simp only [Bool.and_eq_true] at this
  constructor
  · cases h : relative r.span.start 0x2040 with
    | ok w => exact ⟨w,rfl⟩
    | error _ => rw [h] at this; cases this.1
  · cases h : relative r.fde 0x2040 with
    | ok w => exact ⟨w,rfl⟩
    | error _ => rw [h] at this; cases this.2

/-- **Bald's writer turns the file with empty sections into the program.** -/
theorem writes_ (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    ∃ after, write_eh_frame (σ := FrameShippedWitness.Modeled) par () preserve old files layout = ok (.Ok (),after) ∧ bytes after = full := by
  have long_ : (bytes old).length = 340 := by rw [old_bytes]; exact sizes.2
  have link : FrameStored.Link (σ := FrameShippedWitness.Modeled) par () old files layout osec hdr FrameWrittenWitness.context ps := by
    obtain ⟨places,sources⟩ := FrameServedWitness.sourced
    exact ⟨settled par files _ (by omega),⟨places,sources,by decide,by decide⟩⟩
  have spread : FrameStored.Spread osec.addr.val hdr.addr.val ps := ⟨by decide +kernel,by decide +kernel⟩
  obtain ⟨after,ran⟩ := FrameStored.completed (preserve := preserve) link spread fits_
  refine ⟨after,ran,?_⟩
  have file := (FrameShippedWitness.file_is (bytes after)).2
  have empty : ∀ i < layout.eh.size.val, (bytes old)[place osec+i]? = some 0#u8 := by
    have all : ∀ i < 52, before[0x100+i]? = some 0#u8 := by decide +kernel
    rw [old_bytes]; exact all
  obtain ⟨⟨⟨out,placed,_,has⟩,⟨par',table,count,room,r,sorted,counted,size,run,_,head⟩⟩,_,len,outside⟩ :=
    FrameStored.stored link spread (o := fr) (e := hd) ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ empty ran file
  generalize LinkBytes.bytes (bytes after) = b at file has head
  have outLen : out.length = 48 := by assumption
  have body : FrameIndexed.InFile b (FrameImage.pieceCells 0x2000 0x100 (FrameImage.spots 0 ps)) := by
    refine has.cells ?_
    have held := FrameImage.pieces_hold 0x2000 0x100 ps 0 out placed (by omega) (by omega) reaches
    change FrameImage.Holds _ 0x100 _
    simpa only [List.nil_append] using FrameImage.Holds.within [] [0#u8,0#u8,0#u8,0#u8] (show FrameImage.Holds out (0x100+([] : List Std.U8).length) _ from held)
  have table_ : FrameIndexed.InFile b (header 0x2000 0x2040 0x140 (index (FrameImage.pieceRows 0x2000 (FrameImage.spots 0 ps)))) := by
    obtain ⟨r',run',holds⟩ := FrameImage.header_holds par' fr.addr hd.addr (FrameImage.pieceRows 0x2000 (FrameImage.spots 0 ps)) (by decide +kernel) (by decide +kernel) (by
      have all : (match relative 0x2000 0x2044 with | .ok _ => true | .error _ => false) = true := by decide +kernel
      change ∃ v, relative 0x2000 0x2044 = .ok v
      cases h : relative 0x2000 0x2044 with
      | ok w => exact ⟨w,rfl⟩
      | error _ => rw [h] at all; cases all) near (by decide) table count sorted counted room size
    obtain rfl : r' = r := by simpa using run'.symm.trans run
    exact head.cells (holds _)
  have both : FrameIndexed.InFile b cells := fun c m => (List.mem_append.mp m).elim (body c) (table_ c)
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < 340
  · obtain ⟨x,is⟩ : ∃ x, (bytes after)[i]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have byte := file i x is
    by_cases held : 0x100 ≤ i ∧ i < 0x130 ∨ 0x140 ≤ i
    · obtain ⟨c,m,le,lt',val⟩ := covered i lt held
      obtain ⟨y,here,same⟩ := Option.map_eq_some_iff.mp val
      have := digit (b := b) c.width c.pos (i-c.pos) (by omega)
      rw [both c m,show c.pos+(i-c.pos) = i by omega,byte,← same] at this
      rw [is,here,UScalar.eq_of_val_eq this]
    · obtain ⟨keep,zero⟩ := rest i lt held
      by_cases last : 0x130 ≤ i ∧ i < 0x134
      · rw [zero last.1,is]
        have := has (i-0x100) 0#u8 (by
          rw [List.getElem?_append_right (by omega)]
          have : i-0x100-out.length = 0 ∨ i-0x100-out.length = 1 ∨ i-0x100-out.length = 2 ∨ i-0x100-out.length = 3 := by omega
          rcases this with h | h | h | h <;> rw [h] <;> rfl)
        rw [show fr.offset.val+(i-0x100) = i by change 0x100+(i-0x100) = i; omega,byte] at this
        rw [UScalar.eq_of_val_eq this]
      · have := outside i (by change i < 0x100 ∨ 0x100+52 ≤ i; omega) (by change i < 0x140 ∨ _; omega)
        rw [this,old_bytes]; exact keep
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [sizes.1]; omega)]

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The claim's own list of functions for this program. -/
theorem described : SystemLink.Stages.described FrameRightsWitness.program (fun _ => true) = .ok [function] := by
  have all : (match SystemLink.Stages.described FrameRightsWitness.program (fun _ => true) with
      | .ok ds => ds.map fun d => ((d.atom,d.code.1,d.code.2,d.offset,d.size,d.encoding),(d.record.start,d.record.size,d.record.cie,d.record.relocs.toList),(d.header.start,d.header.size,d.header.cie,d.header.relocs.toList))
      | .error _ => []) =
      [((1,0,1,0,16,0x1b),(24,24,some 0,[{offset := 32, code := 2, symbol := 1, addend := 0}]),(0,24,none,[]))] := by decide +kernel
  generalize SystemLink.Stages.described FrameRightsWitness.program (fun _ => true) = r at all
  match r with
  | .error _ => cases all
  | .ok [] => cases all
  | .ok (_ :: _ :: _) => simp at all
  | .ok [⟨a,⟨b,c,d,⟨e⟩⟩,⟨b',c',d',⟨e'⟩⟩,⟨f,f'⟩,g,h,i⟩] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at all
    obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := all
    rfl

abbrev zs : List (FrameKept.Id × List (FrameMixed.Part bald_eh_frame.CieKey)) := [(id,parts)]

theorem inputs (f : File) : FrameAll.Inputs (link f) context (fun _ => source) (fun _ => 1) zs where
  each := by
    intro z m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨FrameRightsWitness.sect f,rfl,by simp,⟨FrameRightsWitness.key,congrArg (fun k => some (k,FrameRightsWitness.said,FrameRightsWitness.key)) (FrameRightsWitness.thin (by simp))⟩,trivial⟩
  one := FrameRightsWitness.one f

theorem gathered : FrameAll.Result zs FrameRightsWitness.frames FrameRightsWitness.out where
  made := FrameRightsWitness.made
  linked := FrameRightsWitness.linked
  has := .cons ⟨rfl,rfl,(FrameRightsWitness.thin (by simp)).symm,by simp,rfl,rfl⟩ .nil
  from_ := fun e m => ⟨_,List.mem_singleton_self _,FrameRightsWitness.from_ e m⟩

theorem base_ (f : File) : (link f).places.base[function.code]? = some 0x1000 := by
  change ((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,1) : SystemLink.Meaning.Section)]? = _
  rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert_self]

theorem keeps (f : File) : ∀ d ∈ [function], FrameAll.Keeps (link f) (fun _ => 1) zs (fun _ => true) d := by
  intro d m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨FrameRightsWitness.data_ f,⟨_,List.mem_singleton_self _,rfl,24#usize,48#usize,0#u32,FrameRightsWitness.said,by simp [parts],rfl⟩,fun x is => ?_,fun b is => ?_⟩
  · obtain rfl : {offset := 32, code := 2, symbol := 1, addend := 0} = x := by simpa [SystemLink.Frames.Record.subject,function,FrameRightsWitness.record] using is
    change (link f).indirect (FrameRightsWitness.program.link.key 0 1) = false
    rw [FrameRightsWitness.key_]
    unfold Case.indirect; rw [show (link f).plan.kind 1 = 3 from FrameRightsWitness.kind_.1]; rfl
  · obtain rfl := Option.some.inj ((base_ f).symm.trans is)
    decide

/-- **The whole chain for one link**: the program can be read, Bald's writer makes it from the file with empty sections, the claim lists its function, and `FrameAll.lists`
shows that its record is right. -/
theorem whole_link (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    ∃ (f : File) (after : FrameSections.Image) (l : Listing), File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧
      write_eh_frame (σ := FrameShippedWitness.Modeled) par () preserve old files layout = ok (.Ok (),after) ∧ IsFile (link f).bytes (bytes after) ∧
      SystemLink.Stages.described (link f).program (fun _ => true) = .ok [function] ∧ l.length = 1 ∧ l.Lists (link f) [function] := by
  obtain ⟨f,opened,facts_,quiet,own⟩ := FrameRightsWitness.opens
  obtain ⟨after,ran,done_⟩ := writes_ par preserve files
  have long_ : (bytes old).length = 340 := by rw [old_bytes]; exact sizes.2
  have settled := settled par files old (by omega)
  have file : IsFile (link f).bytes (bytes after) := by
    change IsFile f.bytes _
    rw [own,done_]
    intro k x is
    obtain ⟨n,here,rfl⟩ := List.getElem?_map .. ▸ is |> Option.map_eq_some_iff.mp
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    have lt' : k < FrameRightsWitness.bytes.size := by simpa [FrameRightsWitness.bytes,ByteArray.size] using lt
    unfold Relr.Elf.bytes
    rw [dite_eq_left lt']
    have : FrameRightsWitness.bytes.get k lt' = UInt8.ofNat n := by
      change (FrameRightsWitness.stored.map UInt8.ofNat)[k]'(by simpa using lt) = _
      rw [List.getElem_map,at_]
    rw [this]; rfl
  have empty : ∀ i < layout.eh.size.val, (bytes old)[place osec+layout.eh.base.val+i]? = some 0#u8 := by
    have all : ∀ i < 52, before[0x100+i]? = some 0#u8 := by decide +kernel
    rw [old_bytes]; exact all
  have given : FrameBody.Given par () old files layout osec hdr context :=
    ⟨settled.room.space,settled.alone,settled.same,settled.sorts,settled.linked,settled.shared,⟨rfl,rfl⟩,settled.whole,.inl (by decide),empty⟩
  obtain ⟨xs,ys,l,size,long',called,own_,total,lies,rest⟩ := FrameAll.lists (FrameBody.left given (by decide) ran (FrameBody.has file _ _ _ _)) FrameWrittenWitness.linked FrameWrittenWitness.static rfl (inputs f) gathered (by simp [FrameRightsWitness.out]) (ps := [])
    ⟨fun h => absurd rfl h,.done,trivial,by simp,by simp⟩ ⟨rfl,rfl⟩ (FrameRightsWitness.placed_ facts_ quiet) (by decide) (by decide) (FrameRightsWitness.mapped own facts_ quiet)
    described (keeps f)
  refine ⟨f,after,l,opened,ran,file,described,by rw [long']; simp,rest ?_ ?_ fun _ x mem named_ => ?_⟩
  rotate_left 2
  -- The section of the file, where its records begin.
  · have here : (link f).present = [(0,0x1000),(1,0x2000)] := by
      have one : (link f).places.base[((link f).program.atoms[0]!.file,(link f).program.atoms[0]!.data.index)]? = some 0x1000 := base_ f
      have two : (link f).places.base[((link f).program.atoms[1]!.file,(link f).program.atoms[1]!.data.index)]? = some 0x2000 := by
        change ((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,2) : SystemLink.Meaning.Section)]? = _
        rw [Std.HashMap.getElem?_insert_self]
      change [0,1].filterMap _ = _
      simp only [List.filterMap_cons,List.filterMap_nil,one,two,Option.map_some]
    rw [here] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · have : (link f).data 0 = FrameRightsWitness.code := by
        unfold Case.data
        change (if _ then FrameRightsWitness.code else if _ then FrameRightsWitness.code else FrameRightsWitness.code) = _
        split <;> [rfl; split <;> rfl]
      change SystemLink.Frames.named ((link f).data 0) = true at named_
      rw [this] at named_
      exact absurd named_ (by decide)
    · obtain ⟨segment,near_⟩ := FrameRightsWitness.starts facts_
      refine ⟨[],xs ++ ys,84,rfl,rfl,segment,?_,by rw [show SystemLink.Frames.total (xs ++ ys)+4 = 52 from total]; decide,?_,fun x m _ => ?_⟩
      · change f.view.offset f.bytes _ _ = _
        rw [own]; exact near_
      · change _ ≤ f.bytes.size
        rw [own]; decide +kernel
      · obtain ⟨_,_,_,g,_,_,_,at_,_⟩ := lies x m
        change 0x2000+0 ≤ x.2
        rw [at_]; change 0x2000+0 ≤ 0x2000+0+_; omega
  all_goals
    have none_ : spans ys = [] := by
      generalize spans ys = zs at own_
      cases own_; rfl
    have two : ∃ x0 x1, xs = [x0,x1] := by
      match xs, size with
      | [x0,x1], _ => exact ⟨x0,x1,rfl⟩
    obtain ⟨x0,x1,rfl⟩ := two
    have a := called 0 _ _ _ x0 rfl rfl rfl
    obtain ⟨_,n,symbol,row,extent,stands⟩ := called 1 _ _ _ x1 rfl rfl rfl
    have a : x0.row = none := a.2
    have kept := FrameRightsWitness.kept f
    have code := kept.code symbol (by rw [kept.input] at stands ⊢; exact stands)
    have extent' := kept.size
    rw [kept.input,kept.record] at extent
    obtain rfl : n = 16 := Except.ok.inj (extent.symm.trans extent')
    have addr := code.symm.trans (show SystemLink.Stages.Listing.codeOf (link f) function = some 0x1000 by unfold SystemLink.Stages.Listing.codeOf; rw [base_ f]; rfl)
    rw [Option.some.inj addr] at row
    obtain ⟨r,single⟩ : ∃ r, spans ([x0,x1] ++ ys) = [⟨0x1000,16,r⟩] := by
      refine ⟨0x2000+24,?_⟩
      rw [SystemLink.Stages.spans_append,none_,List.append_nil]
      unfold spans
      simp only [List.filterMap_cons,List.filterMap_nil,a,row]
      rfl
    rw [single]
    first
      | exact ⟨by simp,List.pairwise_singleton _ _⟩
      | simp

#print axioms writes_
#print axioms whole_link
end FrameWholeWitness
