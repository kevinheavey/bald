import Batteries.Tactic.OpenPrivate
import FrameComes
import FrameWitness
import FrameWrittenWitness

/-! A link for which the hypotheses of `FrameRights.rights_lists` about the collector, the inputs and the finished file hold together. It is the link of
[FrameWitness](FrameWitness.lean) and [FrameWrittenWitness](FrameWrittenWitness.lean): one file with one function. The program has 340 bytes: the function at 0x1000, its unwind
records at 0x2000, and the search table at 0x2040. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning
open bald_eh_frame (CieKey)
open FrameGather (Item)
namespace FrameRightsWitness
open private parse from SystemLinkAudit

def stored : List Nat := [
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,0,16,0,0,0,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,3,0,64,0,0,0,0,0,1,0,0,0,5,
  0,0,0,232,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,1,0,0,0,0,0,0,0,32,0,0,
  0,0,0,0,0,32,0,0,0,0,0,0,84,0,0,0,0,0,0,0,84,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,80,229,116,100,4,0,0,0,64,1,0,0,0,0,0,0,64,32,0,0,0,0,0,0,64,32,0,0,0,0,0,
  0,20,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,195,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,
  1,122,82,0,1,120,16,1,27,12,7,8,144,1,0,0,20,0,0,0,28,0,0,0,224,239,255,255,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,27,3,59,188,
  255,255,255,1,0,0,0,192,239,255,255,216,255,255,255]

def bytes : ByteArray := ⟨(stored.map UInt8.ofNat).toArray⟩

/-- What the proof reads from the file. -/
def facts (v : View) : Bool :=
  let writable := fun (a n : Nat) => v.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz
  v.machine == .x86 && v.allows 4 0x2000 52 && !writable 0x2000 52 && v.allows 4 0x2000 24 && !writable 0x2000 24 && v.allows 4 0x2018 24 && !writable 0x2018 24 &&
    ((List.range 53).all fun k => (List.range (53-k)).all fun m => v.offset bytes (0x2000+k) m == some (256+k)) &&
    (v.segments.find? (·.kind == 0x6474e550)).any (fun s => s.vaddr == 0x2040 && s.filesz == 20) && v.offset bytes 0x2040 20 == some 320 &&
    ((v.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x2000 && 0x2000 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x2000) else none) == some 84 &&
      v.offset bytes 0x2000 84 == some 256)

theorem opens : ∃ f, File.open bytes (some (0,0)) = .ok f ∧ facts f.view = true ∧ f.view.writes f.bytes = [] ∧ f.bytes = bytes := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse bytes .x86 (some (0,0)) = .ok w ∧ w.writes bytes = [] ∧
      (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) = true ∧ facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    have : (match parse bytes .x86 (some (0,0)) with
      | .error _ => false
      | .ok w => w.writes bytes == [] && (Relr.Mapping.layoutOk w.segments bytes.size && w.machine == .x86) &&
          facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
    split at this
    · cases this
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at this
      exact ⟨w,ok,this.1.1,by simp [this.1.2],this.2⟩
  have order : Compare.ordered (w.spans bytes) = true := by
    have : w.spans bytes = #[] := by
      unfold View.spans
      rw [writes]
      simp
    rw [this]; decide
  have read : View.read bytes .x86 (some (0,0)) = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order]; rfl⟩
  cases h : File.open bytes (some (0,0)) with
  | error =>
    unfold File.open at h
    split at h
    · cases h
    · rename_i e; rw [read] at e; cases e
  | ok f =>
    unfold File.open at h
    split at h
    · rename_i e; rw [read] at e; cases e; cases h; exact ⟨_,rfl,all,writes,rfl⟩
    · cases h

/-- The section with the code of the function. -/
def code : Contribution := ⟨1,".text",1,6,1,16,0,0,⟨(List.replicate 16 0xc3).toArray⟩,#[]⟩

def file : ObjectFile :=
  { path := "a.o", machine := .x86, flags := 0, sections := #[default,code,FrameWitness.reads],
    symbols := #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"",0,3,0,.inside 1,0,0,0⟩], comdats := [], groups := [], features := 0, markers := default, execStack := false, bytes := .empty, cuts := #[] }

def resolved : Resolved := {files := #[file], names := #[#[none,none]]}

/-- One object with one function, which has one unwind record. The symbol of its code section is local. -/
def program : Selection := {options := {frameHeader := true}, atoms := #[⟨0,code⟩,⟨0,FrameWitness.reads⟩], link := ⟨resolved,#[0]⟩}

def places : Places := {base := (({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000, startup := some (0,0)}

theorem key_ : program.link.key 0 1 = 1 := by decide +kernel
theorem place_ : program.link.place 1 = .inside 0 1 0 := by decide +kernel
theorem kind_ : program.plan.kind 1 = 3 ∧ program.plan.dynamic 1 = false := by decide +kernel

theorem home (f : File) : (⟨program,places,f⟩ : Case).home (0,1) 0 = some 0x1000 := by
  change ((((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,1) : SystemLink.Meaning.Section)]?).map (·+0)) = _
  rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert_self]
  rfl

/-- The relocation of the record leads to the function, at 0x1000. -/
theorem stands (f : File) (symbol : Nat) : (⟨program,places,f⟩ : Case).stands 1 symbol 0 false = true ↔ symbol = 0x1000 := by
  have a : (⟨program,places,f⟩ : Case).place 1 = .inside 0 1 0 := place_
  have b : (⟨program,places,f⟩ : Case).dynamic 1 = false := by unfold Case.dynamic; rw [show (⟨program,places,f⟩ : Case).plan.dynamic 1 = false from kind_.2]; rfl
  have c : (⟨program,places,f⟩ : Case).indirect 1 = false := by unfold Case.indirect; rw [show (⟨program,places,f⟩ : Case).plan.kind 1 = 3 from kind_.1]; rfl
  have d : Case.mergeable (⟨program,places,f⟩ : Case).link.source.files[0]!.sections[1]! = false := by
    change (code.flags &&& 0x10 != 0) = false
    decide
  unfold Case.stands
  simp only [a,b,c,d,Bool.false_eq_true,ite_false,home f]
  rw [beq_iff_eq]
  exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩

/-- The function moves with the file. -/
theorem moves (f : File) : (⟨program,places,f⟩ : Case).immobile 1 = false := by
  have a : (⟨program,places,f⟩ : Case).place 1 = .inside 0 1 0 := place_
  unfold Case.immobile
  rw [a]; exact Bool.and_false _

/-- The records of the input, the header and the description. -/
def header : SystemLink.Frames.Record := ⟨0,24,none,#[]⟩
def record : SystemLink.Frames.Record := ⟨24,24,some 0,#[{offset := 32, code := 2, symbol := 1, addend := 0}]⟩

theorem found_ : FrameWitness.found = #[header,record] := by
  have all : FrameWitness.found.toList.map (fun r => (r.start,r.size,r.cie,r.relocs.toList)) =
      [(0,24,none,[]),(24,24,some 0,[{offset := 32, code := 2, symbol := 1, addend := 0}])] := by decide +kernel
  generalize FrameWitness.found = rs at all
  obtain ⟨l⟩ := rs
  match l with
  | [] => cases all
  | [_] => simp at all
  | _ :: _ :: _ :: _ => simp at all
  | [⟨a,b,c,⟨d⟩⟩,⟨a',b',c',⟨d'⟩⟩] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true] at all
    obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := all
    rfl

abbrev Id := _root_.bald_eh_frame_collect.bald_input_types.InputSectionId
def id : Id := ⟨0#u32,2#u32⟩

/-- The key of the header. -/
def key : CieKey := ⟨.from (FrameWitness.data.val.take 24) (by simp [FrameWitness.data]; scalar_tac),none,.new _⟩

def said : _root_.bald_eh_frame_collect.CachedCie := ⟨0#u32,0x1b#u8,false⟩

/-- What the walk through the section gives. -/
def parts : List (FrameMixed.Part CieKey) := [.cie 0#usize 24#usize said key,.fde 24#usize 48#usize 0#u32 said true]

/-- What the collector returns. -/
def out : List (Item CieKey × Nat) := [(⟨id,⟨0#u32,24#u32,0#u32,0x1b#u8,.Cie⟩,key⟩,0),(⟨id,⟨24#u32,24#u32,0#u32,0x1b#u8,.Fde⟩,key⟩,0)]

def frames : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := FrameParsed.Shipped) :=
  ⟨0#u32,3#u8,(.from [⟨id,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨id,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] (by scalar_tac) : alloc.vec.Vec _),52#u64,1#usize,0#u64,.new _,false,.All,none,none,.Gnu,
    false,false⟩

theorem made : FrameGather.Collected frames out := by
  refine ⟨?_,?_,by decide,by decide⟩
  · have : frames.frags.val = [⟨id,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨id,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] := by simp [frames]
    rw [this]
    refine .cons ⟨rfl,rfl,rfl,?_⟩ (.cons ⟨rfl,rfl,rfl,?_⟩ .nil)
    · exact ⟨0#u32,rfl,fun _ => rfl⟩
    · exact ⟨0#u32,rfl,rfl⟩
  · have : frames.frags.val = [⟨id,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨id,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] := by simp [frames]
    rw [this]
    exact ⟨rfl,rfl,rfl⟩

theorem linked : FrameGather.Linked out := by
  have own : FrameGather.owner out key = some 0 := by simp [FrameGather.owner,out,FrameGather.isFde,List.findIdx?_cons]
  intro i x c h
  match i with
  | 0 => cases Option.some.inj h; exact ⟨own,rfl⟩
  | 1 => cases Option.some.inj h; exact ⟨own,(by decide : (0 : Nat) < 1)⟩
  | n+2 => simp [out] at h

theorem thin {n : Std.Usize} {m : Std.U32} (h : n.val = m.val) : UScalar.cast .U32 n = m :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,h]; exact Nat.mod_eq_of_lt m.hBounds)

theorem from_ : ∀ e ∈ out, FrameMany.From id parts e.1 := by
  intro e m
  simp only [out,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact ⟨rfl,0#usize,24#usize,said,List.mem_cons_self,(thin (by simp)).symm,by simp,rfl,rfl⟩
  · exact ⟨rfl,24#usize,48#usize,0#u32,said,0#usize,24#usize,by simp [parts],by simp [parts],thin (by simp),(thin (by simp)).symm,by simp,rfl⟩

open FrameWitness (files names object placed)
open bald_output_eh_record (FragContext InputFrames)

/-- The section as the collector sees it, and as the writer does. -/
def source : bald_eh_frame.Source (σ := FrameWitness.Modeled) := ⟨files,names,FrameWitness.placements,0#u32,object,placed,FrameWitness.data,.Full FrameWitness.rows⟩
abbrev context : FragContext (σ := FrameWrittenWitness.Modeled) := FrameWrittenWitness.context
abbrev input : InputFrames (σ := FrameWrittenWitness.Modeled) := FrameWrittenWitness.input

section
variable (f : File)
/-- The link of the claim, with the finished file `f`. -/
abbrev link : Case := ⟨program,places,f⟩

theorem data_ : (link f).data 1 = FrameWitness.reads := by
  have no : FrameWitness.reads.code = false := by decide
  unfold Case.data
  change (if (!FrameWitness.reads.code) = true then FrameWitness.reads else _) = _
  rw [no]; rfl

theorem held : FrameTake.held (FrameWriter.relas input) = [FrameWrittenWitness.row] := by
  simp [FrameWriter.relas,input,FrameWrittenWitness.input,FrameTake.held,FrameWrittenWitness.rows]

theorem read : FrameOwn.Read (link f) context 1 input := by
  refine ⟨FrameWrittenWitness.opens,rfl,by decide,by rw [data_]; decide,fun q h => by rw [data_]; exact FrameCopied.byte_at _ q h,?_,?_⟩
  · rw [data_,held]
    exact .cons ⟨by decide,by decide,by decide⟩ .nil
  · rw [data_]; exact List.pairwise_singleton _ _

theorem known_ : ∃ (n : Std.U32) (v : Std.U64) (flags : Std.U8) (file : bald_output_eh_record.bald_input_types.FileId), FrameWrittenWitness.row.sym = ok n ∧
    bald_output_eh_record.bald_input_types.InputSectionId.impl.file input.id = ok file ∧
    input.values.val[n.val]? = some v ∧ input.symbol_flags.val[n.val]? = some flags ∧ bald_output_eh_record.bald_input_types.SymbolValue.get v flags = ok (some v) ∧
    (v = 0#u64 → bald_output_eh_record.EhLayout.imported (σ := FrameWrittenWitness.Modeled) context.layout input.obj ⟨file,n⟩ = ok false) ∧
    bald_output_eh_record.EhLayout.section_target (σ := FrameWrittenWitness.Modeled) context.layout input.obj ⟨file,n⟩ v FrameWrittenWitness.row.r_addend = ok (.Ok (0x1000#u64,0#i64)) :=
  (FrameWrittenWitness.planned1 0#usize 0 FrameWrittenWitness.row ⟨by rw [held]; rfl,by decide,by decide⟩).known

theorem reaches : FrameOwn.Reaches (link f) context 1 input record := by
  intro x m
  simp only [record,List.mem_toArray,List.mem_singleton] at m
  subst m
  refine ⟨by decide,fun n y hx hy => ?_⟩
  rw [held] at hy
  match n with
  | 0 =>
    cases Option.some.inj hy
    refine ⟨.Pc32,0x1000#u64,0#i64,0x1000,⟨.distance,by decide,by decide,
      show (link f).immobile (program.link.key 0 1) = false by rw [key_]; exact moves f,?_⟩,(fun h => by cases h),known_⟩
    change (link f).stands (program.link.key 0 1) 0x1000 0 ((link f).plan.kind (program.link.key 0 1) != 3) = true
    rw [key_,show (link f).plan.kind 1 = 3 from kind_.1]
    exact (stands f 0x1000).mpr rfl
  | n+1 => simp at hy

theorem usual : FrameOwn.Usual (link f) 1 record header {offset := 32, code := 2, symbol := 1, addend := 0} := by
  refine ⟨rfl,⟨by simp [record],rfl,rfl⟩,?_,?_,?_,by decide⟩
  · intro s m; simp only [record,List.mem_toArray,List.mem_singleton] at m; subst m; exact .inl rfl
  · rw [data_]
    have : (match SystemLink.Frames.encoding FrameWitness.reads.data header.start with | .ok n => n == 0x1b | .error _ => false) = true := by decide +kernel
    split at this
    · rename_i n is; rw [is]; simpa using this
    · cases this
  · intro s m; simp [header] at m

theorem sect : FrameComes.Section (link f) context (fun _ => source) 1 id parts := by
  have usual := usual f
  have enc := usual.encodes
  refine ⟨⟨input,#[header,record],false,fun _ => true,read f,rfl,by rw [data_,← found_]; exact FrameWitness.records,?_,?_,?_⟩,by rw [data_]; rfl⟩
  · obtain ⟨ps,tells,_⟩ := FrameWitness.walked
    rw [found_] at tells
    obtain ⟨h,head⟩ : ∃ h, FrameFile.Header FrameWitness.data false 0 h := by
      cases tells with
      | cons one _ => obtain ⟨_,_,h,_,_,_,_,head,_⟩ := one; exact ⟨h,head⟩
    have enc := enc
    rw [data_] at enc
    obtain ⟨e1,e2⟩ := FrameFile.usual_encoding head enc
    obtain ⟨b,raw,n,cut,run,is⟩ := head
    have head : FrameFile.Header FrameWitness.data false 0 said := ⟨b,raw,n,cut,run,by rw [← is,e1,e2]; rfl⟩
    rw [data_]
    refine .cons ⟨0#usize,24#usize,said,key,rfl,by simp [header],by simp [header],head,[],.nil,[],rfl,⟨by simp [key,source],rfl,.nil⟩⟩ (.cons ?_ .nil)
    refine ⟨24#usize,48#usize,0#u32,said,true,rfl,by simp [record],by simp [record],by simp,head,{offset := 32, code := 2, symbol := 1, addend := 0},1#u32,by simp [SystemLink.Frames.Record.subject,record],rfl,
      fun _ => rfl,fun _ _ => rfl,fun _ _ _ zero => ?_⟩
    have some_ : (match SystemLink.Frames.extent FrameWitness.reads.data 0x1b (record.start+8) with | .ok n => n == 16 | .error _ => false) = true := by decide +kernel
    rw [zero] at some_
    cases some_
  · intro h m none_
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨fun x m => by simp [header] at m,enc⟩
    · cases none_
  · intro r mr h mh none_ own x subject _
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at mr mh
    rcases mh with rfl | rfl
    · rcases mr with rfl | rfl
      · cases own
      · obtain rfl : {offset := 32, code := 2, symbol := 1, addend := 0} = x := by simpa [SystemLink.Frames.Record.subject,record] using subject
        exact ⟨reaches f,usual⟩
    · cases none_
end

private theorem bind_ok_ex {α β : Type} {m : Std.Result α} {k : α → Std.Result β} {r : β} (h : (Bind.bind m k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  cases m <;> simp_all

/-- One target stands for one symbol of the claim. -/
theorem one (f : File) : ∀ i n j m t, FrameSaid.Named (fun _ => source) i n t → FrameSaid.Named (fun _ => source) j m t →
    (link f).link.key (link f).program.atoms[i]!.file n = (link f).link.key (link f).program.atoms[j]!.file m := by
  have zero (i : Nat) : (link f).program.atoms[i]!.file = 0 := by
    match i with
    | 0 | 1 => rfl
    | n+2 => rfl
  have target {u : Std.U32} {t} (run : bald_eh_frame.resolve_target 0#u32 object names u = ok (.Ok t)) : t = .Local 0#u32 u := by
    unfold bald_eh_frame.resolve_target at run
    have len : (Slice.len object.symbols).val = 2 := by simp [object]
    have cast : (UScalar.cast .Usize u : Std.Usize).val = u.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    simp only [lift,bind_ok] at run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok_ex run
      obtain ⟨_,_,run⟩ := bind_ok_ex run
      obtain ⟨_,_,run⟩ := bind_ok_ex run
      obtain ⟨_,_,run⟩ := bind_ok_ex run
      obtain ⟨_,_,run⟩ := bind_ok_ex run
      simp at run
    · rename_i low
      have own : ¬(UScalar.cast .Usize u : Std.Usize) ≥ object.first_global := fun h => low (by
        have : object.first_global.val ≤ (UScalar.cast .Usize u : Std.Usize).val := h
        change (Slice.len object.symbols).val ≤ _
        rw [len]; simpa [object] using this)
      rw [ite_eq_right own] at run
      simp only [bald_eh_frame.bald_input_types.SymbolId.from_u32,bald_eh_frame.bald_got_key.GotTarget.local,bind_ok,ok.injEq,core.result.Result.Ok.injEq] at run
      exact run.symm
  rintro i n j m t ⟨u,rfl,a⟩ ⟨v,rfl,b⟩
  have a := target a
  have b := target b
  rw [zero,zero]
  rw [a] at b
  cases b
  rfl

/-- The function, as the claim describes it. -/
def function : SystemLink.Stages.Described := ⟨1,record,header,(0,1),0,16,0x1b⟩

section
variable {f : File} (own : f.bytes = bytes) (facts_ : facts f.view = true) (quiet : f.view.writes f.bytes = [])
include facts_ quiet

theorem constants : (link f).constant 0x2000 52 4 = true ∧ (link f).constant 0x2000 24 4 = true ∧ (link f).constant 0x2018 24 4 = true := by
  have still (a n : Nat) : f.still a n = true := by unfold File.still; rw [quiet]; rfl
  simp only [facts,Bool.and_eq_true,Bool.not_eq_true'] at facts_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,a⟩,a'⟩,b⟩,b'⟩,c⟩,c'⟩,_⟩,_⟩,_⟩,_⟩ := facts_
  refine ⟨?_,?_,?_⟩ <;> unfold Case.constant <;> simp only [Bool.and_eq_true,Bool.not_eq_true']
  · exact ⟨⟨a,a'⟩,still _ _⟩
  · exact ⟨⟨b,b'⟩,still _ _⟩
  · exact ⟨⟨c,c'⟩,still _ _⟩

omit quiet in
/-- From the first record on, the loader maps 84 bytes. -/
theorem starts : (f.view.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x2000 && 0x2000 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x2000) else none) = some 84 ∧
    f.view.offset bytes 0x2000 84 = some 256 := by
  unfold facts at facts_
  have both := (Bool.and_eq_true _ _ ▸ facts_).2
  exact ⟨eq_of_beq (Bool.and_eq_true _ _ ▸ both).1,eq_of_beq (Bool.and_eq_true _ _ ▸ both).2⟩

/-- The layout puts the two records at 0x2000. -/
theorem placed_ : FrameRights.Placed (link f) context 0x2000 (frames.frags.val.map FrameServed.frag) := by
  obtain ⟨_,b,c⟩ := constants facts_ quiet
  have is : frames.frags.val.map FrameServed.frag = [FrameWrittenWitness.cie,FrameWrittenWitness.fde] := by simp [frames]; exact ⟨rfl,rfl⟩
  rw [is]
  refine ⟨rfl,by simp [context,FrameWrittenWitness.context,FrameWrittenWitness.layout,FrameWrittenWitness.frames],?_,?_⟩
  · intro g m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨by decide,by decide⟩
  · intro g m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact b
    · exact c

include own in
/-- The loader maps the records and the table. -/
theorem mapped : FrameFilled.Mapped (link f) 0x2000 256 52 0x2040 320 1 := by
  have all := constants facts_ quiet
  simp only [facts,Bool.and_eq_true,beq_iff_eq] at facts_
  obtain ⟨⟨⟨⟨⟨machine,_⟩,near⟩,seg⟩,hdr⟩,_⟩ := facts_
  refine ⟨fun k m le => ?_,fun k m _ => ?_,all.1,machine.1.1.1.1.1,fun _ => ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp near k (List.mem_range.mpr (by omega))) m (List.mem_range.mpr (by omega))
    change f.view.offset f.bytes _ _ = _
    rw [own]; simpa using this
  · change f.still _ _ = true
    unfold File.still; rw [quiet]; rfl
  · obtain ⟨s,is,both⟩ : ∃ s, f.view.segments.find? (·.kind == 0x6474e550) = some s ∧ (s.vaddr == 0x2040 && s.filesz == 20) = true := by
      cases h : f.view.segments.find? (·.kind == 0x6474e550) with
      | none => rw [h] at seg; cases seg
      | some s => rw [h] at seg; exact ⟨s,rfl,seg⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    refine ⟨_,is,both.1,?_,by rw [both.2]⟩
    change f.view.offset f.bytes _ _ = _
    rw [own,both.1,both.2]; exact hdr
end

theorem kept (f : File) : FrameRights.Kept (link f) function (FrameComes.origin (link f) (fun _ => 1) ⟨id,⟨24#u32,24#u32,0#u32,0x1b#u8,.Fde⟩,key⟩) := by
  have records : SystemLink.Frames.records ((link f).data 1) = .ok #[header,record] := by rw [data_,← found_]; exact FrameWitness.records
  have one := FrameComes.record_at records (r := record) (by simp)
  have two := FrameComes.record_at records (r := header) (by simp)
  have is : FrameComes.origin (link f) (fun _ => 1) ⟨id,⟨24#u32,24#u32,0#u32,0x1b#u8,.Fde⟩,key⟩ = ⟨1,record,header,{offset := 32, code := 2, symbol := 1, addend := 0}⟩ := by
    unfold FrameComes.origin
    simp only [show (24#u32 : Std.U32).val = record.start from rfl,one]
    simp only [record] at two ⊢
    rw [show (0 : Nat) = header.start from rfl,two]
    simp
  rw [is]
  refine ⟨rfl,rfl,rfl,rfl,?_,by decide,fun symbol h => ?_⟩
  · change SystemLink.Frames.extent ((link f).data 1).data 0x1b (record.start+8) = .ok 16
    rw [data_]
    have some_ : (match SystemLink.Frames.extent FrameWitness.reads.data 0x1b (record.start+8) with | .ok n => n == 16 | .error _ => false) = true := by decide +kernel
    split at some_
    · rename_i n is; rw [is]; simpa using some_
    · cases some_
  · change (link f).stands (program.link.key 0 1) symbol 0 ((link f).plan.kind (program.link.key 0 1) != 3) = true at h
    rw [key_,show (link f).plan.kind 1 = 3 from kind_.1] at h
    obtain rfl := (stands f symbol).mp h
    have base : (link f).places.base[function.code]? = some 0x1000 := by
      change ((({} : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) 0x1000).insert (0,2) 0x2000)[((0,1) : SystemLink.Meaning.Section)]? = _
      rw [Std.HashMap.getElem?_insert,ite_eq_right (by decide),Std.HashMap.getElem?_insert_self]
    unfold SystemLink.Stages.Listing.codeOf
    rw [base]; rfl

/-- **The hypotheses of `FrameRights.rights_lists` about the collector, the inputs and the finished file hold together** for this link. So each of its fragments is a header or
a description of the inputs. -/
theorem witness : ∃ f : File, File.open bytes (some (0,0)) = .ok f ∧ FrameGather.Collected frames out ∧ FrameGather.Linked out ∧
    FrameRights.Placed (link f) context 0x2000 (frames.frags.val.map FrameServed.frag) ∧ FrameFilled.Mapped (link f) 0x2000 256 52 0x2040 320 1 ∧
    (∀ e ∈ out, FrameRights.Comes (link f) context (FrameSaid.Says (link f) (FrameSaid.Named fun _ => source)) e.1 (FrameComes.origin (link f) (fun _ => 1) e.1)) ∧
    (∃ y m, out[1]? = some (y,m) ∧ FrameRights.Kept (link f) function (FrameComes.origin (link f) (fun _ => 1) y)) ∧
    ∃ info : FrameBody.Frag → FrameTaken.Known FrameWrittenWitness.Modeled, ∀ g ∈ frames.frags.val.map FrameServed.frag, FrameTaken.Known.Right (link f) context 0x2000 info g := by
  obtain ⟨f,opened,facts_,quiet,own⟩ := opens
  have comes : ∀ e ∈ out, FrameRights.Comes (link f) context (FrameSaid.Says (link f) (FrameSaid.Named fun _ => source)) e.1 (FrameComes.origin (link f) (fun _ => 1) e.1) :=
    fun e m => FrameComes.comes (sect f) (from_ e m)
  have place := placed_ facts_ quiet
  obtain ⟨info,right,_⟩ := FrameRights.rights made linked place (FrameSaid.twins (one f)) comes (by simp [out])
  exact ⟨f,opened,made,linked,place,mapped own facts_ quiet,comes,⟨_,_,rfl,kept f⟩,info,right⟩

#print axioms witness
#print axioms one
#print axioms sect
#print axioms found_
#print axioms made
#print axioms linked
#print axioms from_
#print axioms opens
#print axioms stands
end FrameRightsWitness
