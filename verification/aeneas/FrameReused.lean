import FrameBooked
import FrameRights
import IteratorStream

/-! The header that Bald's record for the PLT takes from an input is the usual one for the claim, too, and has no relocations there. With the plans one behind the other
([FrameBooked](FrameBooked.lean)), this is what [FrameRights](FrameRights.lean) asks about Bald's own records. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open SystemLink.Meaning (Case)
open FrameAdded (Frag File Frames Plan Picked)
open FrameGather (Item isFde)
open FrameDrawn (Got)
open FrameRights (Origin Comes Plt)
namespace FrameReused
variable {ρ : Type} [Foreign ρ] [Calls ρ]

/-- What the test for relocations in the header finds out. -/
theorem quiet {it j} {rows : List (bald_elf_abi.Rela)} {frag : Frag (σ := ρ)} (reads : IteratorStream.Reads (bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela (σ := ρ)).next it rows)
    (none_ : core.iter.traits.iterator.Iterator.any.default bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela
      _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool it frag = ok (false,j)) :
    ∀ y ∈ rows, ¬(frag.in_off.val ≤ y.r_offset.val ∧ y.r_offset.val < frag.in_off.val+frag.len.val) := by
  let keep : bald_elf_abi.Rela → Bool := fun y => decide (frag.in_off.val ≤ y.r_offset.val) && decide (y.r_offset.val < frag.in_off.val+frag.len.val)
  have a : (core.convert.num.FromU64U32.from frag.in_off).val = frag.in_off.val := by simp
  have b : (core.convert.num.FromU64U32.from frag.len).val = frag.len.val := by simp
  have small : frag.in_off.val < 2^32 := frag.in_off.bv.isLt
  have small' : frag.len.val < 2^32 := frag.len.bv.isLt
  obtain ⟨stop,add,wrap,stop_⟩ := Straight.plus64 (core.convert.num.FromU64U32.from frag.in_off) (core.convert.num.FromU64U32.from frag.len) (by
    have top : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
    omega)
  have both := And.intro add wrap
  obtain ⟨j',run⟩ := IteratorStream.findOn (bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela (σ := ρ))
    _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool frag keep reads fun y _ => by
      show _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool.call_mut frag y = _
      unfold _root_.bald_output_apply_eh.bald_plt_unwind.attach_one.closure_3.Insts.CoreOpsFunctionFnMutTupleRelaBool.call_mut
      have is : core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64
          { start := core.convert.num.FromU64U32.from frag.in_off, «end» := stop } y.r_offset = ok (keep y) := by
        have first : core.cmp.PartialOrdU64.le (core.convert.num.FromU64U32.from frag.in_off) y.r_offset = ok (decide (frag.in_off.val ≤ y.r_offset.val)) := by
          simp [core.cmp.impls.PartialOrdU64.le,liftFun2]
        have second : core.cmp.PartialOrdU64.lt y.r_offset stop = ok (decide (y.r_offset.val < frag.in_off.val+frag.len.val)) := by
          rw [← a,← b,← stop_]
          simp [core.cmp.impls.PartialOrdU64.lt,liftFun2]
        unfold core.ops.range.Range.contains
        rw [first,bind_ok]
        by_cases le : frag.in_off.val ≤ y.r_offset.val
        · simp only [le,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,keep,Bool.true_and]; exact second
        · simp only [le,decide_false,Bool.not_false,ite_true,keep,Bool.false_and]
      simp only [lift,bind_ok,both,is]
  intro y m inside
  unfold core.iter.traits.iterator.Iterator.any.default at none_
  rw [run,bind_ok] at none_
  have none_ := congrArg Prod.fst (Result.ok_injective none_)
  have some_ : (rows.find? keep).isSome = true := List.find?_isSome.mpr ⟨y,m,by simp only [keep,Bool.and_eq_true,decide_eq_true_eq]; exact inside⟩
  rw [some_] at none_
  cases none_

/-- What Bald reads for the section of `frag` is the claim's input `i`. -/
structure Sees (cs : Case) (i : Nat) (files : Slice (File (σ := ρ))) (frag : Frag (σ := ρ)) : Prop where
  bytes : ∀ {fi n file si m raw}, bald_input_types.InputSectionId.file frag.section = ok fi → bald_input_types.FileId.index fi = ok n → Slice.index_usize files n = ok file →
    bald_input_types.InputSectionId.section frag.section = ok si → bald_input_types.SectionId.index si = ok m → bald_input_types.ObjectFile.section_bytes file m = ok (.Ok raw) →
    (cs.data i).data.size = raw.val.length ∧ ∀ q (h : q < raw.val.length), Relr.Elf.bytes (cs.data i).data q = raw.val[q].val
  rows : ∀ {fi n file si m rs it}, bald_input_types.InputSectionId.file frag.section = ok fi → bald_input_types.FileId.index fi = ok n → Slice.index_usize files n = ok file →
    bald_input_types.InputSectionId.section frag.section = ok si → bald_input_types.SectionId.index si = ok m → bald_input_types.ObjectFile.relas_for file m = ok (.Ok rs) →
    bald_reloc_records.Relocations.iter rs = ok it → ∃ rows, IteratorStream.Reads (bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela (σ := ρ)).next it rows ∧
      List.Forall₂ (fun x (y : bald_elf_abi.Rela) => x.offset = y.r_offset.val) (cs.data i).relocs.toList rows

/-- **The header that Bald takes is the usual one**, with the bytes that it has in the input and no relocation. -/
theorem picked {cs : Case} {i : Nat} {files : Slice (File (σ := ρ))} {frag : Frag (σ := ρ)} (sees : Sees cs i files frag) {eh : Frames (σ := ρ)} {usual : List Std.U8}
    (same : usual = PltRecord.header false) (kept : bald_layout_script_types.EhFrames.rewrite_record eh frag.out_off = ok none) (pick : Picked eh files usual frag)
    {r : SystemLink.Frames.Record} (fact : FrameOwn.Fact (cs.data i) r) (at_ : frag.in_off.val = r.start) (len : frag.len.val = r.size) :
    r.relocs = #[] ∧ r.size = 24 ∧ ∀ q (_ : q < 24), Relr.Elf.bytes (cs.data i).data (r.start+q) = (PltRecord.header false)[q].val := by
  obtain ⟨fi,n,file,si,m,raw,rs,it,j,a1,a2,a3,a4,a5,a6,cut,b1,b2,b3⟩ := pick
  obtain ⟨inside,cut⟩ := cut kept
  obtain ⟨size,bytes⟩ := sees.bytes a1 a2 a3 a4 a5 a6
  obtain ⟨rows,reads,all⟩ := sees.rows a1 a2 a3 a4 a5 b1 b2
  have none_ := quiet reads b3
  have long_ : frag.len.val = 24 := by
    have := congrArg List.length (cut.trans same)
    rw [List.length_take,List.length_drop] at this
    simp only [PltRecord.header,List.length_cons,List.length_nil] at this
    omega
  refine ⟨?_,by omega,fun q lt => ?_⟩
  · refine Array.eq_empty_iff_forall_not_mem.mpr fun x mx => ?_
    obtain ⟨k,row,low,high⟩ := fact.only_ x mx
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp row
    have both := (List.forall₂_iff_get.mp all).2 k lt (by rw [← all.length_eq]; exact lt)
    simp only [List.get_eq_getElem,is] at both
    exact none_ (rows[k]'(by rw [← all.length_eq]; exact lt)) (List.getElem_mem _) (by omega)
  · rw [← at_,bytes _ (by omega)]
    have at_q := congrArg (fun l : List Std.U8 => l[q]?) (cut.trans same)
    simp only [List.getElem?_take_of_lt (show q < frag.len.val by omega),List.getElem?_drop] at at_q
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem lt] at at_q
    exact congrArg UScalar.val (Option.some.inj at_q)

/-- The layout has the collector's fragment `g` as `f`. -/
def Carries (f : Frag (σ := ρ)) (g : Got) : Prop :=
  f.in_off.val = g.in_off.val ∧ f.len.val = g.len.val ∧ f.out_off.val = g.out_off.val ∧ (f.kind = .Cie 0#u32 → ∃ z, (FrameServed.frag g).kind = .Cie z)

section
variable {κ : Type} [_root_.bald_eh_frame_collect.Foreign κ] {K : Type} {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]

/-- **What the theorem about the whole section asks about Bald's own records** (`FrameRights.Plt`), from the calls of `attach_one` (`Book`). `site` says that the settled layout leaves
each record in reach of its section (`FramePlt.sited`). -/
theorem plt {cs : Case} {c : _root_.bald_output_eh_record.FragContext (σ := τ)} {Says : K → Nat → SystemLink.Frames.Record → Prop}
    {eh : _root_.bald_eh_frame_collect.bald_layout_script_types.EhFrames (σ := κ)} {out : List (Item K × Nat)} (made : FrameGather.Collected eh out) {origin : Item K → Origin}
    (comes : ∀ e ∈ out, Comes cs c Says e.1 (origin e.1)) {files : Slice (File (σ := ρ))} {layout : _root_.bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := ρ)}
    {osec : _root_.bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := ρ)} {v : List (Frag (σ := ρ))} (carries : List.Forall₂ Carries v eh.frags.val)
    (linked : FramePlt.Linked ρ) (usual : ∀ a, _root_.bald_output_apply_eh.bald_plt_unwind.x86.standard (σ := ρ) true false = ok a → a.val = PltRecord.header false) {first last : Frames (σ := ρ)}
    (kept : ∀ (eh' : Frames (σ := ρ)) at_, eh'.header_proof = first.header_proof → _root_.bald_output_apply_eh.bald_layout_script_types.EhFrames.rewrite_record eh' at_ = ok none)
    (sees : ∀ (n : Nat) f y m, v[n]? = some f → out[n]? = some (y,m) → Sees cs (origin y).input files f) {ps : List Plan}
    (book : FrameBooked.Book files v (eh.size.val-4) first last ps) (final : layout.eh.generated = last.generated)
    (site : ∀ p ∈ ps, ∃ code, FramePlt.Site layout.eh osec layout.outsecs p code) : Plt cs layout osec eh out origin ps where
  linked _ := linked
  chain := by rw [final]; exact book.chain
  stack := book.stack
  attached p m := ⟨(book.ready p m).2,site p m⟩
  reuse p m zero := by
    obtain ⟨f,mf,kind,at_,eh',a,proof,std,pick⟩ := book.reuse p m zero
    obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp mf
    have lt' : n < eh.frags.val.length := by rw [← carries.length_eq]; exact lt
    have lt'' : n < out.length := by rw [← made.frags.length_eq]; exact lt'
    obtain ⟨c1,c2,c3,c4⟩ := (List.forall₂_iff_get.mp carries).2 n lt lt'
    have draws := (List.forall₂_iff_get.mp made.frags).2 n lt' lt''
    simp only [List.get_eq_getElem] at c1 c2 c3 c4 draws
    have hy : out[n]? = some ((out[n]).1,(out[n]).2) := List.getElem?_eq_getElem lt''
    have co := comes _ (List.getElem_mem lt'')
    have see := sees n _ _ _ (List.getElem?_eq_getElem lt) hy
    generalize out[n] = e at *
    obtain ⟨y,m'⟩ := e
    generalize same_ : origin y = o at *
    obtain ⟨d1,d2,d3,d4⟩ := draws
    have no : isFde y.record = false := by
      cases yes : isFde y.record with
      | false => rfl
      | true =>
        simp only [yes,ite_true] at d4
        obtain ⟨id,isId,_⟩ := d4
        obtain ⟨z,cie⟩ := c4 kind
        simp only [FrameServed.frag,isId,FrameServed.kind] at cie
        cases cie
    obtain ⟨s,all,read,_,run,mo,_⟩ := co.read
    have fact := FrameOwn.facts (read.apart.imp fun h => by omega) (SystemLink.Frames.split run).1 (by omega) o.record (by simpa using mo)
    obtain ⟨none_,size,bytes⟩ := picked see (usual a std) (kept eh' _ proof) pick fact
      (by rw [c1,show (eh.frags.val[n]).in_off.val = y.record.in_off.val from congrArg UScalar.val d2]; exact co.start)
      (by rw [c2,show (eh.frags.val[n]).len.val = y.record.len.val from congrArg UScalar.val d3]; exact co.size)
    refine ⟨n,y,m',eh.frags.val[n],hy,List.getElem?_eq_getElem lt',no,by rw [← c3,at_],?_⟩
    rw [same_]; exact ⟨none_,size,bytes⟩
end

#print axioms quiet
#print axioms picked
#print axioms plt
end FrameReused
