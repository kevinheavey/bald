import DefaultStage
import RelroNames

/-! The GNU tests on ordinary code and data, and their effect on a
successful default assignment. The lazy reservation is not itself a
reason to start a range. The file-offset search still runs at zero. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge
namespace DriverPcRelro
open LoadStage DefaultCalls DefaultStage LayoutStage

/-- No restriction on rank, input provenance, section size or order. -/
structure Ordinary (s : Step.Section) : Prop where
  script : s.script_command = none
  localFree : s.flags.val &&& 1024 = 0
  ordinaryName : NameTests.bytes s.name ∈ [str ".text",str ".data",str ".bss"]

open RelroNames in
theorem tests {s : Step.Section} (h : Ordinary s) (now : Bool) :
    bald_layout_builtin_step.relro.in_relro_for s now false = ok false ∧
    bald_layout_builtin_step.relro.has_lazy_header s = ok false := by
  obtain ⟨l,_,_,e,rfl⟩ := kept_exact s now
  obtain ⟨m,_,_,f,rfl⟩ := header_exact s h.script
  rw [e,f]
  have plain : always.contains (NameTests.bytes s.name) = false ∧
      got.contains (NameTests.bytes s.name) = false ∧ plts.contains (NameTests.bytes s.name) = false ∧
      ifuncs.contains (NameTests.bytes s.name) = false ∧ others.contains (NameTests.bytes s.name) = false := by
    have n := h.ordinaryName
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with n|n|n <;> rw [n] <;> decide
  obtain ⟨a,b,c,d,g⟩ := plain
  unfold kept named
  simp only [h.localFree,a,b,c,d,g]
  simp

private theorem found {α : Type} {x : Result α} {y : α} (h : ∃ v, x = ok v ∧ v = y) : x = ok y := by
  obtain ⟨_,e,rfl⟩ := h
  exact e

-- The two extraction modes increment with checked or wrapping addition.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open bald_layout_builtin_step in
/-- At zero the search skips all file-backed allocated sections above
the headers and falls back to saturating subtraction. -/
theorem offset (outs : Slice Step.Section) (base : Std.U64)
    (high : ∀ s ∈ outs.val, s.flags.val.testBit 1 → s.sh_type.val ≠ 8 → 0 < s.addr.val) :
    relro.file_offset outs 0#u64 base = ok 0#u64 := by
  have short := outs.property
  unfold relro.file_offset relro.file_offset_loop
  apply found
  refine LoopRun.run _ outs.val.length (fun n k => k.val = n) _ ?_ 0 _ rfl
  rintro n k rfl
  unfold relro.file_offset_loop.body
  have len : (Slice.len outs).val = outs.val.length := by simp
  by_cases more : k.val < outs.val.length
  swap
  · refine .inr ⟨core.num.U64.saturating_sub 0#u64 base,?_,?_⟩
    · rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)]
      simp only [lift,bind_ok,bald_address_domains.FileOffset.new]
    · apply UScalar.eq_of_val_eq
      change (BitVec.ofNat 64 (max 0 (0 - base.val))).toNat = 0
      simp
  obtain ⟨s,at_⟩ : ∃ s, outs.val[k.val]? = some s := ⟨_,List.getElem?_eq_getElem more⟩
  obtain ⟨j,add,wrap,eq⟩ := LoopRun.up k (by omega)
  have allocBit : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    rw [bald_elf_types.SHF_ALLOC]; exact Straight.shl _ _ (by decide)
  have lt : k < Slice.len outs := by rw [UScalar.lt_equiv,len]; exact more
  refine .inl ⟨j,?_,more,eq⟩
  simp only [lt,ite_true,LoopRun.peek at_,allocBit,bind_ok,bald_layout_merge_types.OutputSection.is_nobits,bald_elf_types.SHT_NOBITS]
  rw [show (lift (s.flags &&& 2#u64) : Result Std.U64) = ok (s.flags &&& 2#u64) from rfl,bind_ok,SectionStep.flag s.flags 2#u64 1 rfl]
  by_cases a : s.flags.val.testBit 1 = true
  case pos =>
    rw [ite_eq_left a]
    by_cases z : s.sh_type = 8#u32
    case pos => rw [ite_eq_left (by simpa using z)]; first | rw [add,bind_ok] | rw [lift,bind_ok,wrap]
    case neg =>
      rw [ite_eq_right (by simpa using z)]
      have pos := high s (List.mem_of_getElem? at_) a (fun e => z (UScalar.eq_of_val_eq e))
      rw [ite_eq_right (by rw [UScalar.le_equiv]; exact Nat.not_le.mpr pos)]
      first | rw [add,bind_ok] | rw [lift,bind_ok,wrap]
  case neg =>
    rw [ite_eq_right a]
    first | rw [add,bind_ok] | rw [lift,bind_ok,wrap]

open bald_layout_default_addresses in
/-- Follow the successful call through layout_with_headers, protected,
and file_offset. No need to assume any output addresses or RELRO fields. -/
theorem range {outs : Slice Step.Section} {order : Slice LoadBody.Id} {ss : List Step.Section} {o : Options}
    {r : bald_layout_segments.Grouping} (R : Ready outs order ss o r)
    (names : ∀ s ∈ ss, Ordinary s) (positive : 0 < o.headers.val)
    {v : alloc.vec.Vec Seg.Segment} (grouped_ : bald_layout_segments.default_segments (over grouped outs) order r = ok v)
    {g : alloc.vec.Vec Given.Segment} (is : g.val = v.val.map back) {A : Addresses} {outs₂ : Slice Given.Section}
    (run : assign (σ := Unit) (over given outs) order g o = ok (.Ok A,outs₂)) (low : A.memory.val < 2^47) :
    A.relro.address = 0#u64 ∧ A.relro.size = 0#u64 ∧ A.relro.offset = 0#u64 := by
  obtain ⟨T,_,is_T⟩ := RelroTests.tests o.now
  unfold assign at run
  simp only [lift,bind_ok] at run
  have add := U64.checked_add_bv_spec o.base o.headers
  cases sum : U64.checked_add o.base o.headers with
  | none => rw [sum] at run; simp at run
  | some address =>
  rw [sum] at run add
  obtain ⟨-,isA,-⟩ := add
  simp only at run
  obtain ⟨bss,runB,run⟩ := bound run
  have runB : bald_layout_builtin_step.plain.padded_bss outs o.word = ok bss := by
    rw [← taken_given outs]; exact runB
  -- The layout of the loaded sections.
  have fit : LoadPlace.Fit (ruled o bss) := ⟨R.pages.1,R.pages.2.1,R.pages.2.2⟩
  obtain ⟨v',runV,all_⟩ := HeadStage.headed o.now outs order ss R.row R.usual r R.grouping.1 R.grouping.2 (ruled o bss) fit R.small o.base
    o.headers ⟨address,o.headers,none,0#u64⟩ (by simp only; omega) R.some_ R.room T is_T
  obtain rfl : v = v' := by simpa using grouped_.symm.trans runV
  obtain ⟨res,outs',segs',base',c',size,lay,down,sizes,spec⟩ := all_ (vec (fun g => opened (mapped g)) g) (by
    rw [vec_val,is,List.map_map]; rfl)
  obtain ⟨p,runL,run⟩ := bound run
  have runL : ok (result res,over given outs',vec (fun g => back (closed g)) segs',base',uncursor c') = ok p := by
    rw [← runL]
    change _ = (do
      let (res,outs',g',base',c') ← bald_layout_builtin_step.plain.layout_with_headers (over taken (over given outs)) order
        (vec (fun g => opened (mapped g)) g) o.base ⟨address,o.headers,none,0#u64⟩ (ruled o bss) o.now
      ok (result res,over given outs',vec (fun g => back (closed g)) g',base',uncursor c'))
    rw [taken_given]
    exact (Straight.pass lay (fun p => ok (result p.1,over given p.2.1,vec (fun g => back (closed g)) p.2.2.1,p.2.2.2.1,uncursor p.2.2.2.2))).symm
  obtain rfl := inj runL
  cases res with
  | Err e => simp [result] at run
  | Ok u =>
  simp only [uncurry_apply_pair,result] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := bound run
  simp only [uncurry_apply_pair] at run
  -- The RELRO range.
  obtain ⟨range,runP,run⟩ := bound run
  cases range with
  | none => simp at run
  | some range =>
  obtain ⟨start,length⟩ := range
  simp only [uncurry_apply_pair] at run
  obtain ⟨spot,runS,run⟩ := bound run
  have runS : bald_layout_builtin_step.relro.file_offset outs' start base' = ok spot := by
    rw [← taken_given outs']; exact runS
  simp only [bald_address_domains.FileOffset.get,bind_ok] at run
  obtain ⟨⟨last,_,_⟩,_,run⟩ := bound run
  cases last with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry_apply_pair,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  obtain ⟨_,_,ss',_,_,row',others,starts,_,_,near,_⟩ := spec rfl low (vec closed segs') (vec_val _ _)
  have none_ : c'.relro_start = none := by
    cases h : c'.relro_start with
    | none => rfl
    | some x =>
      obtain ⟨k,s,_,at_,_,_,_,guard,_⟩ := starts rfl x h
      obtain ⟨e,f⟩ := tests (names s (List.mem_of_getElem? at_)) o.now
      have a := inj ((is_T s).1.symm.trans e)
      have b := inj ((is_T s).2.symm.trans f)
      simp [LoadPlace.Guarded,a,b] at guard
  unfold «protected» at runP
  obtain ⟨rfl,rfl⟩ : 0#u64 = start ∧ 0#u64 = length := by simpa [uncursor,none_] using runP
  have N : Numbered outs outs' order ss ss' := ⟨R.row,row',others,R.whole⟩
  have high : ∀ s ∈ outs'.val, s.flags.val.testBit 1 → s.sh_type.val ≠ 8 → 0 < s.addr.val := by
    intro s m alloc file
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    have here : k ∈ order.val.map LoadBody.number := by
      by_contra miss
      exact miss (N.whole k s (by rw [← N.others.2 k miss]; exact f) alloc)
    obtain ⟨_,_,_,q⟩ := N.at here
    have below := (near.below s (List.mem_of_getElem? (q.trans f)) ((allocated_bit s).mpr alloc)
      ((overlay_bits s).mpr (fun t => file t.2))).1
    exact lt_of_lt_of_le (show 0 < address.val by omega) below
  obtain rfl := inj (runS.symm.trans (offset outs' base' high))
  exact ⟨rfl,rfl,rfl⟩

#print axioms tests
#print axioms found
#print axioms offset
#print axioms range
end DriverPcRelro
