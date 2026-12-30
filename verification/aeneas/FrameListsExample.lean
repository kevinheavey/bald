import FrameLists
import FrameListed
import FrameProgram
import FrameServedWitness
import FrameWrittenWitness

/-! The records in the finished file of [FrameProgram](FrameProgram.lean): what Bald's writer leaves for the header and the description of [FrameWrittenWitness](FrameWrittenWitness.lean), and
what the claim reads there. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open SystemLink.Meaning (File)
open SystemLink.Stages (Listing)
open FrameRightsWitness (link stored bytes function record header)
open FrameWrittenWitness (Modeled input cie fde raw0 raw1 what row rows_)
open FrameCopied (Region Leads)
namespace FrameListsExample

/-- The section in the file, and its two records. -/
def body : List Std.U8 := ((stored.map fun n => (⟨BitVec.ofNat 8 n⟩ : Std.U8)).drop 256).take 52
def first : List Std.U8 := body.take 24
def second : List Std.U8 := (body.drop 24).take 24

theorem lengths : body.length = 52 ∧ first.length = 24 ∧ second.length = 24 := by decide +kernel

/-- The writer leaves the header as it is. -/
theorem headed : FrameWritten.Wrote (σ := Modeled) input cie 0x2000#u64 what (fun _ => False) raw0.val first where
  length := by decide +kernel
  field i y h := (FrameWrittenWitness.none0 h).elim
  other q _ _ := by rw [show first = raw0.val by decide +kernel]

/-- It fills in the distance to the code and to the header. -/
theorem described : FrameWritten.Described (σ := Modeled) input fde 0x2018#u64 what 28#u32 raw1.val second := by
  have same : ∀ q < 24, ¬(4 ≤ q ∧ q < 12) → second[q]? = raw1.val[q]? := by decide +kernel
  refine ⟨⟨by decide +kernel,fun i y h k a s n is => ?_,fun q no other => ?_⟩,by decide +kernel⟩
  · obtain ⟨rfl,_⟩ := rows_ h
    cases is
    have spot : FrameWritten.spotAt 0x2018#u64 8#usize = 0x2020#u64 := by
      have eight : UScalar.cast .U64 8#usize = 8#u64 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
      unfold FrameWritten.spotAt; rw [eight]; rfl
    refine ⟨_,_,rfl,?_,?_⟩ <;> rw [spot]
    · decide
    · change Stub.unsigned ((second.drop 8).take 4) = _
      decide +kernel
  · by_cases lt : q < 24
    · refine same q lt fun h => ?_
      exact other 0 row ⟨rfl,by decide,by decide⟩ _ _ _ _ rfl ⟨by change 8 ≤ q; omega,by change q < 8+4; omega⟩
    · rw [List.getElem?_eq_none (by rw [lengths.2.2]; omega),List.getElem?_eq_none (by rw [show raw1.val.length = 24 by decide +kernel]; omega)]

theorem still {f : File} (quiet : f.view.writes f.bytes = []) (a n : Nat) : f.still a n = true := by unfold File.still; rw [quiet]; rfl

section
variable {f : File} (own : f.bytes = bytes) (facts_ : FrameRightsWitness.facts f.view = true) (quiet : f.view.writes f.bytes = [])
include own facts_ quiet

/-- The loader maps them where the writer put them. -/
theorem regions : Region (link f) 0x2000 256 body ∧ Region (link f) 0x2000 256 first ∧ Region (link f) 0x2018 280 second := by
  obtain ⟨c0,c1,c2⟩ := FrameRightsWitness.constants facts_ quiet
  have near : (link f).near 0x2000 84 = some 256 := by
    change f.view.offset f.bytes _ _ = _
    rw [own]; exact (FrameRightsWitness.starts facts_).2
  have whole : Region (link f) 0x2000 256 body := by
    refine ⟨fun k m le => ?_,fun k m _ => still quiet _ _,fun k lt => ?_,by rw [lengths.1]; exact c0⟩
    · rw [lengths.1] at le
      exact Relr.Mapping.mapRange_subrange f.read.layout near k m (by omega) (by omega)
    · have all : ∀ k (h : k < body.length), Relr.Elf.bytes bytes (256+k) = body[k].val := by decide +kernel
      change Relr.Elf.bytes f.bytes _ = _
      rw [own]; exact all k lt
  refine ⟨whole,?_,FrameLists.part whole (k := 24) (m := 24) (by rw [lengths.1]; decide) c2⟩
  have := FrameLists.part whole (k := 0) (m := 24) (by rw [lengths.1]; decide) c1
  exact this

/-- Both are copies of the input's records, and the reference leads to the function. -/
theorem copies : SystemLink.Stages.Copied (link f) 1 header 0x2000 256 ∧ SystemLink.Stages.Copied (link f) 1 record 0x2018 280 := by
  obtain ⟨_,r1,r2⟩ := regions own facts_ quiet
  have data := FrameRightsWitness.data_ f
  constructor
  · refine FrameCopied.copied headed r1 rfl (by decide +kernel) (by decide) (by decide +kernel) (fun _ h => h.elim) (fun q lt => ?_) (by rw [lengths.2.1]; decide) (by simp [header])
      (fun i y h => (FrameWrittenWitness.none0 h).elim)
    rw [data]
    exact (by decide +kernel : ∀ q (h : q < raw0.val.length), Relr.Elf.bytes FrameWitness.reads.data (0+q) = raw0.val[q].val) q lt
  · refine FrameCopied.copied described.wrote r2 rfl (by decide +kernel) (by decide) (by decide +kernel) (fun _ h => h.2) (fun q lt => ?_) (by rw [lengths.2.2]; decide) (fun x m => ?_) (fun i y h k a s n is => ?_)
    · rw [data]
      exact (by decide +kernel : ∀ q (h : q < raw1.val.length), Relr.Elf.bytes FrameWitness.reads.data (24+q) = raw1.val[q].val) q lt
    · simp only [record,List.mem_toArray,List.mem_singleton] at m
      subst m
      refine ⟨by decide,by decide,.Pc32,0,row,8#usize,0x1000#u64,0#i64,0x1000,⟨rfl,by decide,by decide⟩,rfl,rfl,⟨.distance,by decide,by decide,
        show (link f).immobile (FrameRightsWitness.program.link.key 0 1) = false by rw [FrameRightsWitness.key_]; exact FrameRightsWitness.moves f,?_⟩⟩
      change (link f).stands (FrameRightsWitness.program.link.key 0 1) 0x1000 0 ((link f).plan.kind (FrameRightsWitness.program.link.key 0 1) != 3) = true
      rw [FrameRightsWitness.key_,show (link f).plan.kind 1 = 3 from FrameRightsWitness.kind_.1]
      exact (FrameRightsWitness.stands f 0x1000).mpr rfl
    · obtain ⟨rfl,_⟩ := rows_ h
      cases is
      exact ⟨{offset := 32, code := 2, symbol := 1, addend := 0},by simp [record],rfl,.distance⟩
end

theorem reads : SystemLink.Frames.address (LinkBytes.bytes (second.drop 8)) 0x1b 0 (0x2018+8) = .ok 0x1000 ∧ SystemLink.Frames.encoding FrameWitness.reads.data 0 = .ok 0x1b ∧
    SystemLink.Frames.extent FrameWitness.reads.data 0x1b (24+8) = .ok 16 := by
  have yes : (match SystemLink.Frames.address (LinkBytes.bytes (second.drop 8)) 0x1b 0 (0x2018+8) with | .ok n => n == 0x1000 | .error _ => false) = true ∧
      (match SystemLink.Frames.encoding FrameWitness.reads.data 0 with | .ok n => n == 0x1b | .error _ => false) = true ∧
      (match SystemLink.Frames.extent FrameWitness.reads.data 0x1b (24+8) with | .ok n => n == 16 | .error _ => false) = true := by decide +kernel
  have known {r : CoreLink.Result Nat} {n : Nat} (h : (match r with | .ok m => m == n | .error _ => false) = true) : r = .ok n := by
    cases r with
    | ok m => rw [eq_of_beq h]
    | error _ => cases h
  exact ⟨known yes.1,known yes.2.1,known yes.2.2⟩

/-- **The claim finds the function's record in the finished file** (`listed`), whose section is a header, its description and an end mark (`header`, `description`, `back`, `laid`). -/
theorem listed_example : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ Listing.written (link f) function 0x2018 = true ∧
    SystemLink.Stages.Back (link f).bytes 256 280 ⟨24,some ⟨0x1000,16,0x2018⟩⟩ ∧ SystemLink.Frames.Laid (link f).bytes 256 0x2000 256 [⟨24,none⟩,⟨24,some ⟨0x1000,16,0x2018⟩⟩] := by
  obtain ⟨f,opened,facts_,quiet,own⟩ := FrameRightsWitness.opens
  obtain ⟨whole,r1,r2⟩ := regions own facts_ quiet
  obtain ⟨c1,c2⟩ := copies own facts_ quiet
  obtain ⟨leads,encodes,extent⟩ := reads
  have data := FrameRightsWitness.data_ f
  have behind : ∀ i y, FrameWritten.Row (σ := Modeled) input cie i y → ∀ k a s n, what i = some (k,a,s,n) → 8 ≤ a.val := fun i y h => (FrameWrittenWitness.none0 h).elim
  have head := FrameLists.header (off := 256) (addr := 0x2000) headed r1 c1 (by decide +kernel) behind (by decide +kernel)
  have back_ := FrameLists.back (off := 256) (code := 0x1000) (n := 16) described r2 (by rw [lengths.2.2]; decide) headed r1 (by rw [lengths.2.1]; decide) (by decide) (by decide) (by decide) behind (by decide +kernel)
  rw [lengths.2.2] at back_
  have entry := FrameLists.description (off := 256) (addr := 0x2000) (enc := 0x1b) (code := 0x1000) (n := 16) (w := 4) described r2 c2 (by decide +kernel) c1 r1 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [data]; decide +kernel) (by rw [data]; decide +kernel) (by simp [header]) (by rw [data]; exact encodes) rfl (by decide) (by decide)
    (fun s m rule is => by
      simp only [record,List.mem_toArray,List.mem_singleton] at m
      subst m
      cases Option.some.inj is
      exact .inl (by decide)) leads (by rw [data]; exact extent)
  obtain ⟨n,rules⟩ : ∃ n, SystemLink.Frames.instructions (link f).program.atoms[function.atom]!.data.data 0 function.encoding function.record.start = .ok n := by
    have yes : (match SystemLink.Frames.instructions FrameWitness.reads.data 0 0x1b 24 with | .ok _ => true | .error _ => false) = true := by decide +kernel
    change ∃ n, SystemLink.Frames.instructions FrameWitness.reads.data 0 0x1b 24 = .ok n
    cases h : SystemLink.Frames.instructions FrameWitness.reads.data 0 0x1b 24 with
    | ok n => exact ⟨n,rfl⟩
    | error _ => rw [h] at yes; cases yes
  have written := FrameListed.listed (c := link f) (d := function) (start := 0) (h := 0x2000) (p' := 256) rfl rfl rules c2 c1 described r2 (by rw [lengths.2.2]; decide) (by decide) (by decide) leads (by
    have base : (link f).places.base[function.code]? = some 0x1000 := by
      change ((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,1) : SystemLink.Meaning.Section)]? = _
      rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert_self]
    unfold Listing.codeOf
    rw [base]; rfl)
  refine ⟨f,opened,written,back_,?_⟩
  have two {P : Nat → bald_layout_script_types.Frag → Prop} (a : P 0 cie) (b : P 1 fde) : ∀ (i : Nat) g, [cie,fde][i]? = some g → P i g := by
    intro i g h
    match i with
    | 0 => cases Option.some.inj h; exact a
    | 1 => cases Option.some.inj h; exact b
    | n+2 => simp at h
  obtain ⟨_,fixed1,fixed2⟩ := FrameRightsWitness.constants facts_ quiet
  refine FrameLists.laid whole (frags := [cie,fde]) (S := fun i o => o = if i = 0 then first else second) (two rfl rfl) (two rfl rfl) rfl ?_ ?_ (two fixed1 fixed2) (by rw [lengths.1]; rfl) (by decide +kernel)
  · intro i g x h hx
    match i with
    | 0 => cases Option.some.inj h; cases Option.some.inj hx; rfl
    | 1 => cases Option.some.inj h; cases Option.some.inj hx; rfl
    | n+2 => simp at h
  · intro i g x h hx o _ _ _
    match i with
    | 0 => cases Option.some.inj h; cases Option.some.inj hx; exact head
    | 1 => cases Option.some.inj h; cases Option.some.inj hx; exact entry
    | n+2 => simp at h

#print axioms listed_example
#print axioms headed
#print axioms described
#print axioms copies

/-- **`write_run` writes both records of the link** (`placed_exact`). -/
theorem run_example (clear : Bool) (out : Slice Std.U8) (size : out.val.length = 48) : ∃ r out', write_run (σ := Modeled) false clear false FrameWrittenWitness.context FrameWrittenWitness.frags 0#usize 0#usize out = ok (r,out') ∧
    ∀ w, r = .Ok w → FrameImage.Placed 0x2000 0 (FrameRecords.pieces FrameObject.places [FrameObject.record]) out'.val := by
  obtain ⟨places,sources⟩ := FrameServedWitness.sourced
  have same : FrameWrittenWitness.context.layout.eh.frags.val = FrameWrittenWitness.frags.val := (alloc.vec.Vec.from_val _ _).trans (Slice.from_val _ _).symm
  rw [same] at places sources
  obtain ⟨r,out',run,_,good⟩ := FrameWriteRun.placed_exact FrameWrittenWitness.linked.toLinked FrameWrittenWitness.static FrameWrittenWitness.frags _ clear 0#usize places sources out (by rw [size]; decide) (by rw [size]; scalar_tac)
  exact ⟨r,out',run,fun w is => (good w is).1⟩

/-- Two threads can write one record each: next to each other they are the section (`runs_join`). -/
theorem join_example (par : bald_par.Par) : ∃ a b : List Std.U8, FrameImage.Placed 0x2000 0 [.cie LinkObjects.Cfi.cie] a ∧
    FrameImage.Placed 0x2000 24 [.fde LinkObjects.Cfi.cie 0 (LinkReference.Frames.Audit.placed FrameObject.places FrameObject.record)] b ∧
    FrameImage.Placed 0x2000 0 (FrameRecords.pieces FrameObject.places [FrameObject.record]) (a ++ b) := by
  obtain ⟨_,_,_,_,⟨a,rest,_,⟨b,none_,_,empty,wrote⟩,head⟩,_⟩ := FrameServedWitness.served par false (.from (List.replicate 52 0#u8) (by simp; scalar_tac)) (by simp)
  have one : FrameImage.Placed 0x2000 0 [.cie LinkObjects.Cfi.cie] a := ⟨a,[],by simp,rfl,head⟩
  have two : FrameImage.Placed 0x2000 24 [.fde LinkObjects.Cfi.cie 0 (LinkReference.Frames.Audit.placed FrameObject.places FrameObject.record)] b := ⟨b,[],by simp,rfl,wrote⟩
  refine ⟨a,b,one,two,?_⟩
  have := (FrameWriteRun.runs_join 0x2000 [([.cie LinkObjects.Cfi.cie],a,[]),([.fde LinkObjects.Cfi.cie 0 (LinkReference.Frames.Audit.placed FrameObject.places FrameObject.record)],b,[(0x1000#u64,0x2018#u64)])] 0
    (fun k r h => by
      match k with
      | 0 => cases Option.some.inj h; exact ⟨one,rfl⟩
      | 1 => cases Option.some.inj h; exact ⟨two,rfl⟩
      | n+2 => simp at h)).1
  rw [show a ++ b = a ++ (b ++ []) by simp]
  exact this

#print axioms join_example
#print axioms run_example
end FrameListsExample
