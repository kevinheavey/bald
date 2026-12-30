import FrameFile
import FrameMany
import FrameObject

/-! An input section with a header and the descriptions of two functions, of 16 and 32 bytes. The link keeps the first and drops the second. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open Relr.Elf.Objects (Section FileInfo)
open FrameParsed (Shipped)
namespace FrameWalkExample

/-- The section, and behind it its two relocations as the file has them. -/
def file : List Std.U8 :=
  [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,122#u8,82#u8,0#u8,1#u8,120#u8,16#u8,1#u8,27#u8,12#u8,7#u8,8#u8,144#u8,1#u8,0#u8,0#u8,
   20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
   20#u8,0#u8,0#u8,0#u8,52#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,32#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
   32#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
   56#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def data : Slice Std.U8 := .from (file.take 72) (by simp [file]; scalar_tac)
def section_ : Section := ⟨3,1,2,0,72,0,0,0⟩
/-- Sections 1 and 2 have the code of the functions, and the symbols 1 and 2 stand for them. -/
def info : FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,0,16,0,0,0⟩,⟨2,1,6,0,32,0,0,0⟩,section_],0,#[⟨[],0,0,0,0,0⟩,⟨[],1,3,0,0,0⟩,⟨[],2,3,0,0,0⟩]⟩
def relas : List bald_elf_abi.Rela := [⟨32#u64,0x100000002#u64,0#i64⟩,⟨56#u64,0x200000002#u64,0#i64⟩]
def rows : Slice bald_elf_abi.Rela := .from relas (by simp [relas]; scalar_tac)

/-- Section 2 is dropped. -/
def dropped (sect : Nat) : Bool := sect == 2
def here (s : Std.U32) : Option Bool := if s = 1#u32 then some false else if s = 2#u32 then some true else none

/-- What the walk asks. The key of a header is its place. -/
def input : walk.Input Unit Nat where
  bald_eh_frame_runsliveTargetsInst := ⟨fun _ s => ok (here s),fun _ _ => ok none,fun _ _ => ok false⟩
  bald_eh_frame_runsrelocsOffsetsInst := ⟨fun _ => ok 2#usize,fun _ i => do let r ← Slice.index_usize rows i; ok r.r_offset⟩
  data _ := ok data
  rela _ i := Slice.index_usize rows i
  undefined _ _ := ok false
  empty _ _ := ok false
  prefetch _ _ := ok ()
  key _ a _ _ _ := ok (.Ok a.val)

/-- It counts the descriptions that it is shown. -/
def counts : walk.Observer Nat Unit := ⟨fun n _ _ => ok (n+1)⟩
theorem takes (shown : walk.Fde → Prop) : FrameParse.Takes counts () shown (fun n o => o = n) := fun n o _ _ held _ => ⟨o+1,rfl,by rw [held]⟩

def policy : bald_eh_frame_policy.Policy := ⟨false,false,true,false⟩
def found : Found := ⟨false,false,false,false,false⟩

theorem reads (i : Std.Usize) (r : bald_elf_abi.Rela) (h : relas[i.val]? = some r) : Slice.index_usize rows i = ok r := by simp [Slice.index_usize,rows,h]

theorem lists : FrameRelocs.Lists (FrameParsed.offsets input.bald_eh_frame_runsrelocsOffsetsInst) () (relas.map (·.r_offset)) := by
  refine ⟨⟨_,rfl,rfl⟩,fun i x h => ?_⟩
  rw [List.getElem?_map] at h
  obtain ⟨r,is,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [FrameParsed.offsets,input,reads i r is,bind_ok]

theorem asks : FrameParsed.Asks input () data relas here 0 where
  data := rfl
  rows := lists
  rela := reads
  empty _ _ _ _ := ⟨_,rfl⟩
  prefetch _ _ := rfl
  key := rfl
  symbols _ _ _ _ := rfl

theorem two : LinkObjects.Cfi.records (LinkBytes.bytes file) info section_ 24 [72,96] = true := by decide +kernel

/-- The descriptions lie one behind the other. -/
theorem each_example : 24+8 ≤ Relr.Elf.number (LinkBytes.bytes file) 72 8 ∧ Relr.Elf.number (LinkBytes.bytes file) 72 8+17 ≤ Relr.Elf.number (LinkBytes.bytes file) 96 8 := by
  obtain ⟨low,apart⟩ := FrameReads.one_each two
  exact ⟨low 72 (by simp),((List.pairwise_cons.mp apart).1 96 (by simp)).1⟩

/-- The walk returns the header and the description of the kept function, and shows only that one. -/
theorem records_example : ∃ w o' found', walk.records (σ := Shipped) input counts () () 0 ⟨false,false,3#usize⟩ policy found = ok (.Ok (some w),o',found') ∧ o' = 1 ∧ w.rows.val = 2 ∧
    w.records.val = [FrameParse.cie ⟨0#u32,27#u8,false⟩ 24#usize,FrameParse.record 24#usize 48#usize 0#u32 27#u8 .Fde] ∧ w.keys.val = [0] := by
  obtain ⟨w,o',found',is,run,_,told,rows_,held,shape⟩ := FrameParsed.records_exact (f := info) (ps := [72,96]) (s := section_) (file := file) (data := data) ⟨by decide,by decide +kernel⟩ (by decide) 3#usize policy
    asks dropped (fun i sym at_ kind => by
      match i with
      | 0 => cases Option.some.inj at_; cases kind
      | 1 => cases Option.some.inj at_; exact ⟨by decide,fun n is => by obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq is; rfl⟩
      | 2 => cases Option.some.inj at_; exact ⟨by decide,fun n is => by obtain rfl : n = 2#u32 := UScalar.eq_of_val_eq is; rfl⟩
      | n+3 => simp [info] at at_) (.cons ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩ (.cons ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩ .nil)) (by decide +kernel)
    (takes _) 0 rfl found
  obtain ⟨⟨a,b,k⟩,_,rfl,start,stop,⟨sym,named,stays⟩,⟨a',b',k'⟩,_,rfl,start',stop',⟨sym',named',stays'⟩,rfl⟩ := told
  have n1 : Relr.Elf.number (LinkBytes.bytes file) (72+12) 4 = 1 := by decide +kernel
  have n2 : Relr.Elf.number (LinkBytes.bytes file) (96+12) 4 = 2 := by decide +kernel
  have s1 : LinkObjects.Cfi.stop (LinkBytes.bytes file) section_ 24 = 48 := by decide +kernel
  rw [n1] at named
  rw [n2] at named'
  cases Option.some.inj named
  cases Option.some.inj named'
  simp only at start stop stays stays'
  rw [s1] at stop
  obtain rfl : a = 24#usize := UScalar.eq_of_val_eq start
  obtain rfl : b = 48#usize := UScalar.eq_of_val_eq stop
  obtain rfl : k = true := stays.trans (by decide)
  obtain rfl : k' = false := stays'.trans (by decide)
  have kept : FrameParse.kept ⟨0#u32,27#u8,false⟩ [⟨24#usize,48#usize,true⟩,⟨a',b',false⟩] = [FrameParse.record 24#usize 48#usize 0#u32 27#u8 .Fde] := rfl
  rw [kept,ite_eq_right (by simp)] at shape
  rw [kept] at held
  exact ⟨w,o',found',run,held,rows_,shape⟩

/-- The same section for the claim. -/
def part : SystemLink.Contribution := ⟨3,".eh_frame",1,2,8,72,0,0,LinkBytes.bytes data.val,#[{offset := 32, code := 2, symbol := 1, addend := 0},{offset := 56, code := 2, symbol := 2, addend := 0}]⟩

theorem files : FrameFile.Asks input () data part relas here (fun _ => none) (fun _ => false) 3#usize (fun a => a = 32 ∨ a = 56) (fun a _ _ k => k = a) where
  bytes := rfl
  rows := lists
  rela := reads
  names := .cons ⟨rfl,by decide,by decide,by decide,rfl⟩ (.cons ⟨rfl,by decide,by decide,by decide,rfl⟩ .nil)
  fits r m := by simp only [relas,List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl | rfl <;> scalar_tac
  prefetch _ _ := rfl
  key _ _ _ _ _ _ _ _ _ := ⟨_,rfl,rfl⟩
  empty _ _ _ _ _ _ := ⟨_,rfl⟩
  symbols _ _ _ _ _ := ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

def all : Array SystemLink.Frames.Record := match SystemLink.Frames.records part with
  | .ok all => all
  | .error _ => #[]

theorem records : SystemLink.Frames.records part = .ok all := by
  have ok_ : (match SystemLink.Frames.records part with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold all
  split at ok_
  · rename_i is; rw [is]
  · cases ok_

/-- **For any headers**: the walk gives one part for each record that the Lean linker reads (`collects`, `derives`). Here these are a header and two descriptions. -/
theorem collects_example : ∃ w o' found' ps, walk.records (σ := Shipped) input counts () () 0 ⟨false,false,3#usize⟩ policy found = ok (.Ok (some w),o',found') ∧ ps.length = 3 ∧
    List.Forall₂ (FrameFile.Tells data part false (FrameLive.stays here (fun _ => none) (fun _ => false) 3 false) (fun a _ _ k => k = a)) all.toList ps ∧
    FrameMixed.Owned [] ps ∧ FrameMixed.Left (ps.any FrameMixed.Part.gone) (ps.flatMap FrameMixed.Part.out) (ps.flatMap FrameMixed.Part.keys) w.records.val w.keys.val ∧
    w.records.val = [FrameParse.cie ⟨0#u32,27#u8,false⟩ 24#usize,FrameParse.record 24#usize 48#usize 0#u32 27#u8 .Fde] ∧ w.keys.val = [0] := by
  have subjects : ∀ r ∈ all, r.cie.isSome → (∃ x, r.subject = .ok x) ∧ (r.start+8 = 32 ∨ r.start+8 = 56) := by
    have one : (all.toList.all fun r => !r.cie.isSome || (match r.subject with | .ok _ => true | .error _ => false) && decide (r.start+8 = 32 ∨ r.start+8 = 56)) = true := by decide +kernel
    intro r m some_
    have := List.all_eq_true.mp one r (Array.mem_toList_iff.mpr m)
    simp only [some_,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at this
    refine ⟨?_,this.2⟩
    cases h : r.subject with
    | ok x => exact ⟨x,rfl⟩
    | error _ => simp [h] at this
  obtain ⟨w,o,f,run,_,_,shape⟩ := records_example
  obtain ⟨res,o',found',run',either⟩ := FrameFile.collects (p := policy) rfl rfl (by decide) files records subjects (takes _) 0 rfl found
  have same := run.symm.trans run'
  simp only [ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,_⟩ := same
  rcases either with ⟨_,no,_⟩ | ⟨_,ps,is,tells,owned,_,_,_,left⟩
  · cases no
  · cases is
    exact ⟨w,o,f,ps,run,tells.length_eq.symm.trans (by decide +kernel),tells,owned,left,shape⟩

#print axioms collects_example
#print axioms each_example
#print axioms records_example

/-- The key of a header is a number here. -/
def eq : core.cmp.Eq Nat := { partialEqInst := { eq := fun a b => ok (decide (a = b)) } }
def hash : core.hash.Hash Nat := ⟨fun _ _ h => ok h⟩
open bald_input_types in
def ids : Slice InputSectionId := .from [⟨0#u32,3#u32⟩,⟨1#u32,3#u32⟩] (by simp; scalar_tac)

/-- **The collector for two files with this section**, for small links and for large ones. Both have as many descriptions. -/
theorem both_example (par : bald_par.Par) : ∃ (w : walk.Walked Nat) (o' : Nat) (found' : Found) (small large : bald_layout_script_types.EhFrames (σ := Shipped)) (room : [(w.records,w.keys),(w.records,w.keys)].length ≤ Std.Usize.max),
    walk.records (σ := Shipped) input counts () () 0 ⟨false,false,3#usize⟩ policy found = ok (.Ok (some w),o',found') ∧
    collect_serial eq hash ids (.from _ room) = ok (.Ok small) ∧ parallel.collect_parallel eq hash par ids (.from _ room) = ok (.Ok large) ∧ small.fde_count.val = large.fde_count.val := by
  obtain ⟨w,o',found',ps,run,_,tells,owned,left,records_,keys⟩ := collects_example
  have room : [(w.records,w.keys),(w.records,w.keys)].length ≤ Std.Usize.max := by simp; scalar_tac
  have gives : List.Forall₂ FrameMany.Gives [((⟨0#u32,3#u32⟩ : bald_input_types.InputSectionId),ps),(⟨1#u32,3#u32⟩,ps)] (ids.val.zip [(w.records,w.keys),(w.records,w.keys)]) := by
    simp only [ids,Slice.from_val,List.zip_cons_cons,List.zip_nil_right]
    exact .cons ⟨rfl,owned,left⟩ (.cons ⟨rfl,owned,left⟩ .nil)
  have few : FrameGather.count [(w.records,w.keys),(w.records,w.keys)] < 2^32 := by simp [FrameGather.count,records_]
  have bytes : FrameGather.total [(w.records,w.keys),(w.records,w.keys)]+4 < 2^64 := by simp [FrameGather.total,FrameGather.bytes,records_,FrameParse.cie,FrameParse.record]
  obtain ⟨small,out,one,made,_,has,_⟩ := FrameMany.serial eq hash (fun _ _ => rfl) ids (.from _ room) (by simp [ids]) _ (by rw [alloc.vec.Vec.from_val]; exact gives) (by rw [alloc.vec.Vec.from_val]; exact few)
    (by rw [alloc.vec.Vec.from_val]; exact bytes)
  obtain ⟨large,out',two,made',_,has',_⟩ := FrameMany.parallel eq hash (fun _ _ => rfl) par ids (.from _ room) (by simp [ids]) _ (by rw [Slice.from_val]; exact gives) (by rw [Slice.from_val]; exact few)
    (by rw [Slice.from_val]; exact bytes) (by simp; scalar_tac)
  refine ⟨w,o',found',small,large,room,run,one,two,?_⟩
  have a := has.length_eq
  have b := has'.length_eq
  unfold FrameGather.fdes at a b
  rw [List.filter_map,List.length_map] at a b
  rw [made.fdes,made'.fdes]
  exact a.symm.trans b

open LinkObjects LinkReference in
/-- In a whole object file, the walk's descriptions are the claim's records of the kept functions. -/
theorem object_example : ∃ (p : LinkObjects.Part) (is : List FrameParse.Item), is.length = 1 ∧ List.Forall₂ (FrameReads.Shows [FrameObject.object_]) (is.map fun i => (p,i)) [FrameObject.record] := by
  obtain ⟨_,_,_,p,_,_,_,id,gave⟩ := FrameObject.taken
  have file_ : p.block.id/LinkIndex.stride = 0 := by rw [id]; decide
  have sect : p.block.id%LinkIndex.stride = 2 := by rw [id]; decide
  have walked : FrameReads.Walked [FrameObject.object_] FrameObject.kept p [⟨24#usize,48#usize,true⟩] := by
    intro b f s one two three
    rw [file_] at one
    cases Option.some.inj one
    cases Except.ok.inj (FrameObject.reads.symm.trans two)
    rw [sect,FrameObject.section_] at three
    cases Option.some.inj three
    rw [FrameObject.offsets,file_]
    refine ⟨_,_,rfl,rfl,FrameObject.ends.symm,?_,rfl⟩
    have slot : Relr.Elf.number FrameObject.object_ (128+12) 4 = 1 := by
      have w := FrameObject.words
      simp only [Prod.mk.injEq] at w
      exact w.2.2.1
    rw [slot]
    have row := congrArg (·[1]?) FrameObject.symbols
    simp only [Array.getElem?_map] at row
    obtain ⟨sym,is,fields⟩ := Option.map_eq_some_iff.mp (row.trans rfl)
    refine ⟨sym,is,?_⟩
    have one : sym.sect = 1 := congrArg (·.2.2) fields
    rw [one]; rfl
  exact ⟨p,[⟨24#usize,48#usize,true⟩],rfl,FrameReads.link_live (.cons gave .nil) (.cons walked .nil)⟩

#print axioms both_example
#print axioms object_example
end FrameWalkExample
