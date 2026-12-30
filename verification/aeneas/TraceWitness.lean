import TraceRuns
import Batteries.Tactic.OpenPrivate

/-! A link for which all assumptions of `TraceWhole.delivers` hold: the one of `TraceRuns`, where Bald's functions return what this needs. -/
open Aeneas Aeneas.Std Result bald_sframe
open TraceRead TraceTable TraceLoop TraceStage TraceWhole TraceTableCases TraceRuns TraceRun
open SystemLink.Meaning (Case File)
namespace TraceWitness
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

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
  refine ⟨rfl,fun site q kind found isType => ?_,fun s b live => ?_⟩
  · have hit : q = rela ∧ site = 28 := by
      simp only [List.find?_cons,List.find?_nil] at found
      split at found
      · rename_i h; cases found; exact ⟨rfl,by have := of_decide_eq_true h; rw [← this]; rfl⟩
      · cases found
    obtain ⟨rfl,rfl⟩ := hit
    refine ⟨_,rfl,?_,rfl,fun s isS => ?_⟩
    · cases ok_inj (type_.symm.trans isType); rfl
    · cases ok_inj (sym_.symm.trans isS); exact ⟨rfl,rfl⟩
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

theorem took_ {f : File} : Took (link f) files owner_ (0,2) read := by
  refine ⟨2,0,20#usize,object_,placements,2#u32,relas,input,[rela],.inl ⟨rfl,rfl,rfl⟩,?_,by decide,rfl,same_ f,left_,tables_runs⟩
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

theorem lies_ (f : File) : (link f).lies ⟨0,2,row,0,0⟩ = ((0,1),0x1110) := by
  show ((0,1),((link f).home (0,1) objectFile.sections[1]!.size).getD 0) = _
  rw [home_]; rfl

theorem base_ (f : File) : base (link f) ⟨0,2,row,0,0⟩ = 0x1100 := by
  unfold base
  rw [lies_,home_]; rfl

theorem tells_ (f : File) : (link f).tells ⟨0,2,row,0,0⟩ = (0x1100,16,[0,0],1,[0,3,8]) := by
  have h := rows_ f
  unfold rows at h
  rw [rows_of] at h
  exact (List.cons.inj h).1

theorem own_ (f : File) : ownTrace 2 outsecs own = (0x1110,16,[0,0],2,[0,3,16,6,3,24]) := by
  have h := rows_ f
  unfold rows at h
  rw [rows_of] at h
  exact (List.cons.inj (List.cons.inj h).2).1

theorem functions (f : File) : Functions (link f) places_ 2 outsecs plan.synthetic.val := by
  have sole : ∀ k ∈ rowsOf (link f) places_, k = ⟨0,2,row,0,0⟩ := fun k mem => by rw [rows_of,List.mem_singleton] at mem; exact mem
  have mine : ∀ o ∈ plan.synthetic.val, o = own := fun o mem => List.mem_singleton.mp mem
  refine ⟨fun k mem => ?_,fun k mem => ?_,fun k mem l isL differ => ?_,fun o mem => ?_,fun o mem g isG => ?_,fun o mem k isK => ?_,fun o mem x at_ code size => ?_⟩
  · rw [sole k mem,start_]; decide
  · rw [sole k mem,base_,lies_,tells_]; decide
  · exact absurd (by rw [sole k mem,sole l isL]) differ
  · rw [mine o mem,own_ f]; decide
  · rw [mine o mem,mine g isG]; exact .inl rfl
  · right; rw [mine o mem,sole k isK,own_ f,lies_]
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

/-- Bald's function for the lazy half of a PLT of 16 bytes adds the row of this example. -/
theorem adds_runs : Plan.add_x86_64_ibt_lazy joined own.section 16#u64 = ok plan := by
  have none_ : core.num.U64.saturating_sub 16#u64 16#u64 = 0#u64 := by decide
  have steps : Plan.add_x86_64_ibt_lazy.HEADER = own.fres := by unfold Plan.add_x86_64_ibt_lazy.HEADER CFA_SP; rfl
  have long : UScalar.cast .U64 (Slice.len own.fres) = 6#u64 := UScalar.eq_of_val_eq (by rw [TraceKeep.size64,Slice.len_val]; rfl)
  have sum_ := sum64 (a := 3#u64) (b := 6#u64) (c := 9#u64) (by simp)
  have push : alloc.vec.Vec.push (alloc.vec.Vec.new Synthetic) own = ok (alloc.vec.Vec.from [own] (by scalar_tac)) := by
    unfold alloc.vec.Vec.push
    rw [dite_eq_left (by simp; scalar_tac)]; rfl
  have next (x : TracePlan.Item) (xs : List TracePlan.Item) : core.array.iter.IntoIter.next (⟨x::xs⟩ : TracePlan.Items) = ok (some x,⟨xs⟩) := rfl
  have last : core.array.iter.IntoIter.next (⟨[]⟩ : TracePlan.Items) = ok (none,⟨[]⟩) := rfl
  have one (rest : List TracePlan.Item) : Plan.add_x86_64_ibt_lazy_loop.body own.section (⟨(0#u64,16#u32,0#u8,0#u8,own.fres)::rest⟩ : TracePlan.Items) (alloc.vec.Vec.new _) 3#u64 =
      ok (.cont (⟨rest⟩,alloc.vec.Vec.from [own] (by scalar_tac),9#u64)) := by
    unfold Plan.add_x86_64_ibt_lazy_loop.body
    rw [next,bind_ok]
    simp only [uncurry]
    rw [ite_eq_left (by decide)]
    simp only [lift,bind_ok,long,sum_]
    rw [show (⟨own.section,0#u64,16#u32,0#u8,0#u8,own.fres⟩ : Synthetic) = own from rfl,push,bind_ok]
  have two_ (offset : Std.U64) (info rep : Std.U8) (fres : Slice Std.U8) (v i) : Plan.add_x86_64_ibt_lazy_loop.body own.section (⟨[(offset,0#u32,info,rep,fres)]⟩ : TracePlan.Items) v i = ok (.cont (⟨[]⟩,v,i)) := by
    unfold Plan.add_x86_64_ibt_lazy_loop.body
    rw [next,bind_ok]
    simp only [uncurry]
    rw [ite_eq_right (by decide)]
  have end_ (v i) : Plan.add_x86_64_ibt_lazy_loop.body own.section (⟨[]⟩ : TracePlan.Items) v i = ok (.done (v,i)) := by
    unfold Plan.add_x86_64_ibt_lazy_loop.body
    rw [last,bind_ok]; rfl
  unfold Plan.add_x86_64_ibt_lazy
  simp only [lift,none_,bind_ok]
  rw [show core.convert.num.TryFromU32U64.try_from 0#u64 = ok (.Ok 0#u32) from rfl,bind_ok]
  dsimp only
  rw [show ∀ a : Array TracePlan.Item 2#usize, core.array.iter.IntoIter.into_iter a = ok ⟨a.val⟩ from fun _ => rfl,bind_ok,steps]
  have all_ : ∀ e, Plan.add_x86_64_ibt_lazy_loop ⟨[(0#u64,16#u32,0#u8,0#u8,own.fres),(16#u64,0#u32,FDE_PCMASK,16#u8,e)]⟩ joined.synthetic joined.fre_bytes own.section =
      ok (alloc.vec.Vec.from [own] (by scalar_tac),9#u64) := by
    intro e
    unfold Plan.add_x86_64_ibt_lazy_loop
    exact (LoopRounds.more (one _)).trans ((LoopRounds.more (two_ _ _ _ _ _ _)).trans (LoopRounds.last (end_ _ _)))
  rw [show ∀ x y : TracePlan.Item, (Array.make 2#usize [x,y]).val = [x,y] from fun _ _ => rfl,all_,bind_ok]
  rfl

/-- The section has the size of the table. -/
theorem size_runs : Plan.size plan = ok 77#u64 := by
  unfold Plan.size
  have old : Version.Insts.CoreCmpPartialEqVersion.eq plan.version Version.V3 = ok false := rfl
  have a : alloc.vec.Vec.len plan.fdes = 1#usize := UScalar.eq_of_val_eq (by simp; rfl)
  have b : alloc.vec.Vec.len plan.synthetic = 1#usize := UScalar.eq_of_val_eq (by simp; rfl)
  have stride : FDE = 20#usize := by unfold FDE; rfl
  have cast : UScalar.cast .U64 (68#usize : Std.Usize) = 68#u64 := UScalar.eq_of_val_eq (by rw [TraceKeep.size64]; simp)
  run [old,bind_ok,Bool.false_eq_true,ite_false,lift,a,b,stride,two.2.1,cast,row_bytes_,plus 1#usize 1#usize 2#usize,product_ (a := 2#usize) (b := 20#usize) (c := 40#usize) (by simp),
    plus 28#usize 40#usize 68#usize,sum64 (a := 68#u64) (b := 9#u64) (c := 77#u64) (by simp)]

theorem known (wide_ : 2^40+2^39 ≤ Std.Usize.max) {f : File} (bytes_ : f.bytes = file_) (facts_ : facts f.view = true) :
    Known (link f) files places_ 2 0 20#usize inputs parsed joined plan outsecs values flags out order 0x10b0#u64 empty output_ reader_ 176 288 where
  took := .cons (fun i h => by cases h; exact took_) .nil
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
  joins := join_runs
  shape := .inl ⟨rfl,rfl,rfl⟩
  is_version := rfl
  made := ⟨1,by decide,.lazily .none adds_runs⟩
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
  starts := starts_runs
  perm := .refl _
  sorted := by show [((0x1100#u64 : Std.U64),(0#usize : Std.Usize)),(0x1110#u64,1#usize)].Pairwise _; simp
  size := ⟨77#u64,size_runs,by decide⟩
  wrote := write_runs
  wide := wide_
  few := by decide
  many := by decide
  small := by decide
  high := by decide
  bytes := bytes_
  image := ⟨rfl,by decide,by decide,by show (file8.drop 176).take 77 = (((file8.drop 176).take 77).drop 0).take 77; simp⟩
  within := by decide
  most := by decide
  leads := leads bytes_ facts_


/-- **The assumptions of `TraceWhole.delivers` hold together**, and so does the condition of the claim. -/
theorem example_delivers (wide_ : 2^40+2^39 ≤ Std.Usize.max) : ∃ c : Case, c.takesPart (0,2) = true ∧ LinkReference.Equivalence.Delivers LinkReference.Equivalence.Stage.traces c := by
  obtain ⟨f,_,own,facts_⟩ := opens
  have k := known wide_ own facts_
  exact ⟨link f,((k.all_ (0,2)).mp (by simp [places_])).2,delivers k (functions f)⟩

#print axioms example_delivers
end TraceWitness
