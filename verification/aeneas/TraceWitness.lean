import TraceWhole
import TraceTableCases
import Batteries.Tactic.OpenPrivate

/-! A link for which all assumptions of `TraceWhole.delivers` hold: an object with one function and its table for stack traces, to which Bald adds a row for
code of its own. The file has 288 bytes: the headers, the joined table at 0xb0, the function at 0x100 and Bald's code at 0x110, all in one segment. -/
open Aeneas Aeneas.Std Result bald_sframe
open TraceRead TraceTable TraceLoop TraceStage TraceWhole TraceTableCases
open SystemLink.Meaning (Case File)
namespace TraceWitness
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

/-- The table of the object. Its only row has a relocation for the start of the function. -/
def input : Slice Std.U8 := bytes (small 3#u8)

/-- Bald finds this table wherever it looks. -/
local instance (priority := high) : Calls Unit := by
  constructor
  case function12 => exact fun _ _ => ok (.Ok input)
  all_goals intros; exact fail .panic

def object_ : bald_input_types.ObjectFile := {object with symbols := .from [⟨0#u32,2#u8,0#u8,1#u16,0#u64,16#u64⟩] (by scalar_tac)}
def rela : bald_elf_abi.Rela := ⟨28#u64,2#u64,0#i64⟩
def relas : TraceKeep.Relas := .Full ⟨.from [rela] (by scalar_tac),0⟩
def placements : Slice bald_layout_placement.Placement := .from [⟨1#u32,0#u64⟩,⟨1#u32,0#u64⟩] (by scalar_tac)
def owner_ : bald_input_types.InputSectionId := ⟨0#u32,2#u32⟩

def files : Slice bald_input_types.ObjectFile := .from [object_] (by scalar_tac)
def fde : Fde := ⟨owner_,28#usize,48#usize,3#usize,1#u32,0#u32,0#i64⟩
def abi : Array Std.U8 3#usize := Array.make 3#usize [3#u8,0#u8,248#u8]
def read : Input := ⟨.V2,abi,false,false,.from [fde] (by scalar_tac)⟩
def inputs : Slice bald_input_types.InputSectionId := .from [owner_] (by scalar_tac)
def parsed : alloc.vec.Vec (core.result.Result Input String) := .from [.Ok read] (by scalar_tac)
def joined : Plan := ⟨.V2,.from [fde] (by scalar_tac),.new _,abi,false,3#u64,false⟩
def plan : Plan := {joined with synthetic := .from [own] (by scalar_tac), fre_bytes := 9#u64}

/-- Bald's section is at 0x1110. -/
def outsec : bald_layout_merge_types.OutputSection := by
  constructor
  case addr => exact 0x1110#u64
  all_goals nothing
def outsecs : Slice bald_layout_merge_types.OutputSection := .from [outsec] (by scalar_tac)
def values : Slice (Slice bald_input_types.SymbolValue) := .from [.from [(0x1100#u64 : bald_input_types.SymbolValue)] (by scalar_tac)] (by scalar_tac)
def flags : Slice (Slice Std.U8) := .from [bytes [0#u8]] (by scalar_tac)
def out : alloc.vec.Vec (Std.U64 × Std.Usize) := .from [(0x1100#u64,0#usize),(0x1110#u64,1#usize)] (by scalar_tac)
def order : Slice (Std.U64 × Std.Usize) := .from [(0x1100#u64,0#usize),(0x1110#u64,1#usize)] (by scalar_tac)
def empty : Slice Std.U8 := bytes (List.replicate 77 0#u8)

def file8 : List Std.U8 := [127#u8,69#u8,76#u8,70#u8,2#u8,1#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,62#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,17#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,64#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,64#u8,0#u8,56#u8,0#u8,2#u8,0#u8,64#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,32#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,32#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,84#u8,229#u8,116#u8,100#u8,4#u8,0#u8,0#u8,0#u8,176#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,176#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,176#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,77#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,77#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,226#u8,222#u8,2#u8,1#u8,3#u8,0#u8,248#u8,0#u8,2#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,40#u8,0#u8,0#u8,0#u8,80#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,96#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,3#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8,8#u8,0#u8,3#u8,16#u8,6#u8,3#u8,24#u8,0#u8,0#u8,0#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8]

/-- The whole file, and its table. -/
def reader_ : Reader := ⟨bytes file8,false⟩
def table_ : Slice Std.U8 := bytes ((file8.drop 176).take 77)

/-- What Bald's functions return here. `returned` tests it. -/
structure Runs : Prop where
  tables : bald_sframe.tables 20#usize object_ owner_ placements ⟨input,false⟩ 2#u32 relas = ok (.Ok read)
  join : bald_sframe.join files inputs parsed = ok (.Ok joined)
  starts : bald_sframe.starts plan outsecs values flags = ok (.Ok out)
  write : write_sorted 20#usize empty plan 0x10b0#u64 files order = ok (.Ok (),table_)

local instance : BEq Version := ⟨fun a b => match a,b with | .V2,.V2 | .V3,.V3 => true | _,_ => false⟩
def numbers (f : Fde) : List Int := [f.section.file.val,f.section.section.val,f.at.val,f.fres.val,f.fre_len.val,f.num_fres.val,f.sym.val,f.addend.val]
def same (a b : Input) : Bool := a.version == b.version && a.abi.val == b.abi.val && a.frame_pointer == b.frame_pointer && a.big_endian == b.big_endian &&
  a.fdes.val.map numbers == b.fdes.val.map numbers

/-- What they do return. The compiler evaluates this, so it is a test and no proof. -/
def returned : List Bool :=
  [match (bald_sframe.tables 20#usize object_ owner_ placements ⟨input,false⟩ 2#u32 relas).match with
    | .ok (.Ok r) => same r read
    | _ => false,
  match (bald_sframe.join files inputs parsed).match with
    | .ok (.Ok r) => same ⟨r.version,r.abi,r.frame_pointer,r.big_endian,r.fdes⟩ read && r.synthetic.val.length == 0 && r.fre_bytes.val == 3
    | _ => false,
  match (bald_sframe.starts plan outsecs values flags).match with
    | .ok (.Ok r) => r.val = out.val
    | _ => false,
  match (write_sorted 20#usize empty plan 0x10b0#u64 files order).match with
    | .ok (.Ok _,t) => t.val = table_.val
    | _ => false]
#guard returned == [true,true,true,true]

/-! ## The case of the claim -/

open SystemLink in
def text : Contribution := ⟨1,".text",1,6,16,16,0,0,⟨(List.replicate 16 0x90).toArray⟩,#[]⟩
open SystemLink in
def traces_ : Contribution := ⟨2,".sframe",1,2,8,51,0,1,LinkBytes.bytes (small 3#u8),#[{offset := 28, code := 2, symbol := 0, addend := 0}]⟩
open SystemLink in
def objectFile : SystemLink.ObjectFile := ⟨"a.o",.x86,0,#[⟨0,"",0,0,0,0,0,0,.empty,#[]⟩,text,traces_],#[{(default : InputSymbol) with «name» := "f", binding := 1, kind := 2, location := .inside 1, size := 16}],[],[],0,default,false,.empty,#[],false⟩
def resolved : SystemLink.Resolved := {files := #[objectFile], dropped := #[{}]}
def program : SystemLink.Meaning.Selection := {options := default, atoms := #[⟨0,text⟩], link := ⟨resolved,#[]⟩}
def file_ : ByteArray := LinkBytes.bytes file8

/-- What the claim reads in the file. -/
def facts (v : SystemLink.View) : Bool :=
  ((v.segments.find? (·.kind == 0x6474e554)).map (·.vaddr)) == some 0x10b0 &&
    (v.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ 0x10b0 && 0x10b0 < s.vaddr+s.filesz then some (s.vaddr+s.filesz-0x10b0) else none) == some 112 &&
    v.offset file_ 0x10b0 112 == some 176

open private parse from SystemLinkAudit
open SystemLink in
theorem opens : ∃ f, File.open file_ (some (0,0)) = .ok f ∧ f.bytes = file_ ∧ facts f.view = true := by
  obtain ⟨w,ok,writes,tests,all⟩ : ∃ w, parse file_ .x86 (some (0,0)) = .ok w ∧ w.writes file_ = [] ∧
      (Relr.Mapping.layoutOk w.segments file_.size && w.machine == .x86) = true ∧ facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} = true := by
    have : (match parse file_ .x86 (some (0,0)) with
      | .error _ => false
      | .ok w => w.writes file_ == [] && (Relr.Mapping.layoutOk w.segments file_.size && w.machine == .x86) &&
          facts {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}}) = true := by decide +kernel
    split at this
    · cases this
    · rename_i w ok
      simp only [Bool.and_eq_true,beq_iff_eq] at this
      exact ⟨w,ok,this.1.1,by simp [this.1.2],this.2⟩
  have order : Compare.ordered (w.spans file_) = true := by
    have : w.spans file_ = #[] := by
      unfold View.spans
      rw [writes]
      simp
    rw [this]; decide
  have read : View.read file_ .x86 (some (0,0)) = .ok {w with sites := w.entries.foldl (fun m e => m.insert e.site e) {}} := by
    unfold View.read
    exact CoreLink.bind_ok.mpr ⟨w,ok,by rw [tests,order]; rfl⟩
  cases h : File.open file_ (some (0,0)) with
  | error =>
    unfold File.open at h
    split at h
    · cases h
    · rename_i e; rw [read] at e; cases e
  | ok f =>
    refine ⟨f,rfl,?_⟩
    unfold File.open at h
    split at h
    · rename_i e; rw [read] at e; cases e; cases h; exact ⟨rfl,all⟩
    · cases h

/-- The function is at 0x1100. -/
def link (f : File) : Case := ⟨program,{base := ({} : Std.HashMap (Nat × Nat) Nat).insert (0,1) 0x1100},f⟩

theorem leads {f : File} (bytes : f.bytes = file_) (facts_ : facts f.view = true) :
    (link f).traces = (SystemLink.Traces.table .x86 (link f).bytes 176 288).map fun w => (0x10b0,176,w) := by
  unfold facts at facts_
  obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp facts_
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h12
  have h1 := beq_iff_eq.mp h1
  have h2 := beq_iff_eq.mp h2
  have h3 := beq_iff_eq.mp h3
  have b : (link f).bytes = file_ := bytes
  have v : (link f).view = f.view := rfl
  obtain ⟨s,found,at_⟩ := Option.map_eq_some_iff.mp h1
  unfold SystemLink.Meaning.Case.traces SystemLink.Meaning.Case.near
  rw [v,b,found]
  simp only [Option.bind_eq_bind,Option.bind_some,at_]
  rw [h2]
  simp only [Option.bind_some,h3]
  cases SystemLink.Traces.table .x86 file_ 176 288 <;> rfl

theorem kept_ (f : File) (n : Nat) : (link f).kept 0 n = decide (n = 1) := by
  unfold SystemLink.Meaning.Case.kept link
  simp only [Std.HashMap.getElem?_insert]
  by_cases h : n = 1
  · subst h; simp
  · simp [h,Ne.symm h]

theorem same_ (f : File) : TraceKeep.Same .x86 2 object_ placements 2#u32 objectFile 2 ((link f).kept 0) [rela] := by
  refine ⟨rfl,fun site q kind found type_ => ?_,fun s b live => ?_⟩
  · have hit : q = rela ∧ site = 28 := by
      simp only [List.find?_cons,List.find?_nil] at found
      split at found
      · rename_i h; cases found; exact ⟨rfl,by have := of_decide_eq_true h; rw [← this]; rfl⟩
      · cases found
    obtain ⟨rfl,rfl⟩ := hit
    refine ⟨_,rfl,?_,rfl,fun s isS => ?_⟩
    · have type : rela.rtype = ok 2#u32 := by
        simp [bald_elf_abi.Rela.rtype,rela,core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,lift,core.result.Result.expect]
        rw [ite_eq_left (Nat.le_trans Nat.and_le_left (by scalar_tac)),bind_ok]
        exact congrArg ok (by decide)
      cases ok_inj (type.symm.trans type_); rfl
    · have sym : rela.sym = ok 0#u32 := by
        have shift : (2#u64 : Std.U64) >>> 32#i32 = ok ⟨(2#u64 : Std.U64).bv >>> 32⟩ := Straight.shr 2#u64 32#i32 (by decide)
        simp only [bald_elf_abi.Rela.sym,rela,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,core.convert.num.TryFromU32U64.try_from,
          core.num.tryFromUScalar,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
        rw [ite_eq_left (by decide),bind_ok]
        exact congrArg ok (by decide)
      cases ok_inj (sym.symm.trans isS); exact ⟨rfl,rfl⟩
  · unfold is_live bald_input_types.SymbolId.from_u32 bald_input_types.SymbolId.index bald_input_types.ObjectFile.sym_real_section at live
    obtain ⟨_,h,live⟩ := bound live
    cases ok_inj h
    obtain ⟨_,h,live⟩ := bound live
    cases ok_inj h
    obtain ⟨o,h,live⟩ := bound live
    obtain ⟨y,isY,h⟩ := bound h
    have isY := got isY
    rw [TraceStarts.size32] at isY
    have symbols : object_.symbols.val = [⟨0#u32,2#u8,0#u8,1#u16,0#u64,16#u64⟩] := rfl
    rw [symbols] at isY
    have zero : s.val = 0 := by
      have := (List.getElem?_eq_some_iff.mp isY).1
      simp at this; exact this
    rw [zero] at isY ⊢
    cases isY
    have isO : o = some 1#u32 := by
      simp [bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_input_types.SectionId.from_u32,lift] at h
      rw [← h]; rfl
    subst isO
    dsimp only at live
    obtain ⟨_,h,live⟩ := bound live
    cases ok_inj h
    obtain ⟨o1,h,live⟩ := bound live
    have isO : o1 = some ⟨1#u32,0#u64⟩ := by
      simp only [core.slice.Slice.get,core.slice.index.Usize.get] at h
      simp [placements] at h
      rw [← h]
    subst isO
    have isB : b = true := by
      simp [core.option.Option.is_some_and,is_live.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PlacementBool.call_once] at live
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget,bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,bald_layout_placement.DROPPED,bald_layout_placement.PlacementTarget.DROPPED] at live
      exact live
    rw [isB]
    show true = (link f).kept 0 1
    rw [kept_]; rfl

theorem left_ : TraceKeep.Left relas [rela] := by
  have one : ∀ (k : Nat), bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (.Full ⟨.from [rela] (by scalar_tac),k⟩) =
      ok ([rela][k]?,.Full (if k < 1 then ⟨.from [rela] (by scalar_tac),k+1⟩ else ⟨.from [rela] (by scalar_tac),k⟩)) := by
    intro k
    unfold bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
    dsimp only
    rw [TraceStarts.slice_step]
    rw [bind_ok]
    cases k with
    | zero => simp [core.option.Option.copied,Slice.from_val]
    | succ k => simp [core.option.Option.copied,Slice.from_val]
  exact .cons (one 0) (.nil (one 1))

theorem took_ (runs : Runs) {f : File} : Took (link f) files owner_ (0,2) read := by
  refine ⟨2,0,20#usize,object_,placements,2#u32,relas,input,[rela],.inl ⟨rfl,rfl,rfl⟩,?_,by decide,rfl,same_ f,left_,runs.tables⟩
  unfold dataOf
  have h1 : bald_input_types.InputSectionId.impl.file owner_ = ok 0#u32 := rfl
  have h2 : bald_input_types.InputSectionId.impl.section owner_ = ok 2#u32 := rfl
  have h3 : Slice.index_usize files (UScalar.cast .Usize (0#u32 : Std.U32)) = ok object_ := by
    have zero : (UScalar.cast .Usize (0#u32 : Std.U32)).val = 0 := TraceStarts.size32 _
    obtain ⟨y,run,_⟩ := Straight.result (Slice.index_usize_spec files (UScalar.cast .Usize (0#u32 : Std.U32)) (by rw [zero]; decide))
    have := got run
    rw [zero] at this
    cases this; exact run
  rw [h1,bind_ok]
  unfold bald_input_types.FileId.index
  rw [bind_ok,h3,bind_ok,h2,bind_ok]
  unfold bald_input_types.SectionId.index
  rw [bind_ok]; rfl

def places_ : List (bald_input_types.InputSectionId × (Nat × Nat)) := [(owner_,(0,2))]

def row : SystemLink.Traces.Row := ⟨28,0,16,[0,0],1,48,3⟩

theorem table_read : ∃ t : SystemLink.Traces.Table, SystemLink.Traces.tables .x86 traces_.data = .ok [t] ∧ t.rows = [row] ∧ t.version = 2 := by
  have good : (match SystemLink.Traces.tables .x86 traces_.data with
    | .ok [t] => (t.version == 2 && match t.rows with
      | [r] => r.site == 28 && r.start == 0 && r.size == 16 && r.form == [0,0] && r.count == 1 && r.first == 48 && r.length == 3
      | _ => false)
    | _ => false) = true := by decide +kernel
  split at good
  · rename_i t h
    obtain ⟨v,good⟩ := Bool.and_eq_true_iff.mp good
    refine ⟨t,h,?_,by simpa using v⟩
    split at good
    · rename_i r is
      rw [is]
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := good
      cases r; simp_all [row]
    · cases good
  · cases good

theorem rows_of (f : File) : rowsOf (link f) places_ = [⟨0,2,row,0,0⟩] := by
  obtain ⟨t,read_,rows_,version_⟩ := table_read
  have ts : tsOf (link f) (0,2) = [t] := by
    have : SystemLink.Traces.tables .x86 (link f).link.source.files[(0,2).1]!.sections[(0,2).2]!.data = .ok [t] := read_
    unfold tsOf
    rw [this]
  have kept : ∀ n, (link f).kept 0 n = decide (n = 1) := kept_ f
  have keeps : SystemLink.Traces.keep .x86 0 2 objectFile ((link f).kept 0) t = .ok [⟨0,2,row,0,0⟩] := by
    unfold SystemLink.Traces.keep
    rw [rows_,version_,show (link f).kept 0 = fun n => decide (n = 1) from funext kept]
    have found : objectFile.sections[2]!.relocs.find? (·.offset == row.site) = some {offset := 28, code := 2, symbol := 0, addend := 0} := by rfl
    have place : objectFile.symbols[0]!.location = .inside 1 := by rfl
    have code : SystemLink.Traces.code .x86 2 = some 2 := rfl
    simp only [List.mapM_cons,List.mapM_nil,found,place,code]
    rfl
  have kss : kssOf (link f) (0,2) = [[⟨0,2,row,0,0⟩]] := by
    unfold kssOf
    rw [ts,List.mapM_cons,List.mapM_nil]
    show (match (do let r ← SystemLink.Traces.keep .x86 0 2 objectFile ((link f).kept 0) t; let rs ← (pure [] : CoreLink.Result _); pure (r::rs) : CoreLink.Result _) with | .ok kss => kss | _ => []) = _
    rw [keeps]; rfl
  unfold rowsOf places_
  simp [kss]

theorem home_ (f : File) (v : Nat) : (link f).home (0,1) v = some (0x1100+v) := by
  unfold SystemLink.Meaning.Case.home link
  simp

theorem start_ (f : File) : startOf (link f) ⟨0,2,row,0,0⟩ = 0x1100 := by
  unfold startOf
  show ((((link f).home (0,1) 0).getD 0 : Nat) : Int)+0 = _
  rw [home_]; rfl

theorem present_ (f : File) : (link f).present = [(0,0x1100)] := by
  unfold SystemLink.Meaning.Case.present
  show ((List.range 1).filterMap fun i => ((link f).places.base[(program.atoms[i]!.file,program.atoms[i]!.data.index)]?).map (i,·)) = _
  have : (link f).places.base[((0,1) : Nat × Nat)]? = some 0x1100 := by unfold link; simp
  rw [show List.range 1 = [0] from rfl]
  show ([0].filterMap fun i => ((link f).places.base[(program.atoms[i]!.file,program.atoms[i]!.data.index)]?).map (i,·)) = _
  simp only [List.filterMap_cons,List.filterMap_nil]
  rw [show ((program.atoms[0]!).file,(program.atoms[0]!).data.index) = (0,1) from rfl,this]; rfl

theorem rows_ (f : File) : rows (link f) places_ 2 outsecs plan.synthetic.val = [(0x1100,16,[0,0],1,[0,3,8]),(0x1110,16,[0,0],2,[0,3,16,6,3,24])] := by
  unfold rows
  rw [rows_of,List.map_cons,List.map_nil,tells_is,start_]
  have a : traceOf (0x1100 : Int).toNat (ofKept (link f) ⟨0,2,row,0,0⟩) = (0x1100,16,[0,0],1,[0,3,8]) := by
    unfold traceOf ofKept
    show (0x1100,16,[0,0],1,(((traces_.data.extract 48 51).toList.map unraw).map (·.val))) = _
    have : (traces_.data.extract 48 51).toList = [0,3,8] := by decide +kernel
    rw [this]; rfl
  have b : (plan.synthetic.val.map (ownTrace 2 outsecs)) = [(0x1110,16,[0,0],2,[0,3,16,6,3,24])] := by
    show [ownTrace 2 outsecs own] = _
    have : outsecs.val[own.section.val]? = some outsec := rfl
    unfold ownTrace
    rw [this]; rfl
  rw [a,b]; rfl

theorem functions (f : File) : Functions (link f) places_ 2 outsecs plan.synthetic.val := by
  refine ⟨fun k mem => ?_,?_,?_,fun o mem x at_ code size => ?_⟩
  · rw [rows_of,List.mem_singleton] at mem
    subst mem; rw [start_]; decide
  · rw [rows_]; simp [Apart]
  · rw [rows_]; simp
  · rw [present_,List.mem_singleton] at at_
    subst at_
    have : o = own := List.mem_singleton.mp mem
    subst this
    right
    have s : ((link f).data 0).size = 16 := by
      unfold SystemLink.Meaning.Case.data
      dsimp only
      split
      · rfl
      · split <;> rfl
    have a : (ownTrace 2 outsecs own).1 = 0x1110 := by
      have : outsecs.val[own.section.val]? = some outsec := rfl
      unfold ownTrace; rw [this]; rfl
    rw [s,a]

theorem known (wide_ : 2^40+2^39 ≤ Std.Usize.max) (runs : Runs) {f : File} (bytes_ : f.bytes = file_) (facts_ : facts f.view = true) :
    Known (link f) files places_ 2 0 20#usize inputs parsed joined plan outsecs values flags out order 0x10b0#u64 empty table_ reader_ 176 288 where
  took := .cons (fun i h => by cases h; exact took_ runs) .nil
  all_ := by
    intro s
    have places : SystemLink.Live.places (link f).link.source = [(0,0),(0,1),(0,2)] := by rfl
    rw [places]
    have a : (link f).takesPart (0,0) = false := by unfold SystemLink.Meaning.Case.takesPart; exact Bool.and_eq_false_iff.mpr (.inl (show SystemLink.Traces.named objectFile.sections[0]! = false by decide +kernel))
    have b : (link f).takesPart (0,1) = false := by unfold SystemLink.Meaning.Case.takesPart; exact Bool.and_eq_false_iff.mpr (.inl (show SystemLink.Traces.named objectFile.sections[1]! = false by decide +kernel))
    have c : (link f).takesPart (0,2) = true := by
      unfold SystemLink.Meaning.Case.takesPart
      refine Bool.and_eq_true_iff.mpr ⟨show SystemLink.Traces.named objectFile.sections[2]! = true by decide +kernel,?_⟩
      show (!({} : Std.HashSet Nat).contains 2) = true
      simp
    simp only [places_,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro rfl; exact ⟨by simp,c⟩
    · rintro ⟨rfl | rfl | rfl,h⟩
      · rw [a] at h; cases h
      · rw [b] at h; cases h
      · rfl
  joins := runs.join
  shape := .inl ⟨rfl,rfl,rfl⟩
  is_version := rfl
  same_rows := rfl
  same_version := rfl
  same_abi := rfl
  same_pointer := rfl
  same_order := rfl
  more_bytes := by decide
  proper := by
    intro f mem
    have : f = own := List.mem_singleton.mp mem
    subst this
    exact ⟨⟨_,rfl,rfl⟩,by decide⟩
  valued := by
    intro x mem sym n a at_ live value
    cases List.mem_singleton.mp mem
    have zero : sym = 0 := by
      unfold TraceStarts.valueOf at value
      cases sym with
      | zero => rfl
      | succ sym => cases value
    subst zero
    have isA : a = 0x1100 := by
      have : TraceStarts.valueOf values flags 0 0 = some 0x1100 := by
        show (if 0#u8 &&& bald_input_types.symbol_flags.DEFERRED = 0#u8 then some 0x1100 else none) = _
        rw [ite_eq_left (by unfold bald_input_types.symbol_flags.DEFERRED; decide)]
      exact (Option.some.inj (this.symm.trans value)).symm
    have isN : n = 1 := by cases at_; rfl
    subst isA isN
    exact home_ f 0
  room := by
    intro o mem s at_
    have : o = own := List.mem_singleton.mp mem
    subst this
    have : outsecs.val[own.section.val]? = some outsec := rfl
    rw [this] at at_; cases at_; decide
  starts := runs.starts
  perm := .refl _
  sorted := by show [((0x1100#u64 : Std.U64),(0#usize : Std.Usize)),(0x1110#u64,1#usize)].Pairwise _; simp
  size := by decide
  wrote := runs.write
  wide := wide_
  few := by decide
  small := by decide
  high := by decide
  bytes := bytes_
  image := ⟨rfl,by decide,by decide,by show (file8.drop 176).take 77 = (((file8.drop 176).take 77).drop 0).take 77; simp⟩
  within := by decide
  most := by decide
  leads := leads bytes_ facts_


/-- **The assumptions of `TraceWhole.delivers` hold together**, and so does the condition of the claim. -/
theorem example_delivers (wide_ : 2^40+2^39 ≤ Std.Usize.max) (runs : Runs) : ∃ c : Case, c.takesPart (0,2) = true ∧ LinkReference.Equivalence.Delivers LinkReference.Equivalence.Stage.traces c := by
  obtain ⟨f,_,own,facts_⟩ := opens
  have k := known wide_ runs own facts_
  exact ⟨link f,((k.all_ (0,2)).mp (by simp [places_])).2,delivers k (functions f)⟩

#print axioms example_delivers
end TraceWitness
