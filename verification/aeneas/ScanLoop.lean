import ScanTypes
import LoopRounds

/-! The loop over the relocations of one section, and what it does in a
static link at fixed addresses. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The number of relocations in a table. -/
def count : Relocations → Nat
  | .Full rows => rows.val.length
  | .Compact rows => rows.val.length

theorem len_exact (rows : Relocations) : ∃ n, Relocations.len rows = ok n ∧ n.val = count rows := by
  cases rows <;> exact ⟨_,rfl,rfl⟩

/-- A loop that keeps `keep` visits rows until the last one is done. -/
theorem scan_rows_keeps {T C : Type} (hooks : Rows T C) (cx : FileCx) (shndx : Std.Usize) (rows : Relocations) (alloc_ : Bool)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (keep : Nat → T → demands.Demands → Prop)
    (step : ∀ t out i, i.val < count rows → keep i.val t out → ∃ n t' out',
      scan_row hooks t cx (shndx,rows,i) (alloc_,decide (head.sh_flags &&& 2#u64 = 0#u64)) out = ok (.Ok n,t',out') ∧
        1 ≤ n.val ∧ i.val + n.val ≤ count rows ∧ keep (i.val + n.val) t' out')
    (t : T) (out : demands.Demands) (start : keep 0 t out) :
    ∃ t' out', scan_rows hooks t cx shndx rows alloc_ out = ok (.Ok (),t',out') ∧ keep (count rows) t' out' := by
  obtain ⟨len,rl,vl⟩ := len_exact rows
  have fits : count rows ≤ Std.Usize.max := by rw [← vl]; scalar_tac
  have lt : shndx.val < cx.obj.sections.val.length := (List.getElem?_eq_some_iff.mp is).1
  obtain ⟨h,rh,vh⟩ := Straight.result (Slice.index_usize_spec cx.obj.sections shndx lt)
  have : h = head := by rw [vh]; exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans is)
  subst this
  have flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold scan_rows
  simp only [rh,flag,lift,bind_ok,bind_tc_ok]
  suffices all : ∀ k, ∀ (i : Std.Usize) t out, i.val + k = count rows → keep i.val t out →
      ∃ t' out', scan_rows_loop0 hooks cx t cx.file cx.shared cx.has_ifuncs shndx rows alloc_ out
        (decide (h.sh_flags &&& 2#u64 = 0#u64)) i = ok (.Ok (),t',out') ∧ keep (count rows) t' out' from
    all (count rows) 0#usize t out (Nat.zero_add _) start
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i t out at_ now
    unfold scan_rows_loop0
    by_cases done_ : i.val < count rows
    swap
    · have over : ¬i < len := by change ¬i.val < len.val; omega
      have : i.val = count rows := by omega
      refine ⟨t,out,LoopRounds.last ?_,this ▸ now⟩
      simp only [scan_rows_loop0.body,scan_rows_loop0_loop0,rl,over,ite_false,uncurry,bind_ok,bind_tc_ok,ite_true]
    · obtain ⟨n,t',out',run,pos,room,next⟩ := step t out i done_ now
      obtain ⟨j,add,add',vj⟩ := Straight.plusSize i n (by omega)
      have more : i < len := by change i.val < len.val; omega
      obtain ⟨t2,out2,rest,last_⟩ := ih (count rows - j.val) (by omega) j t' out' (by omega) (by rw [vj]; exact next)
      refine ⟨t2,out2,(LoopRounds.more ?_).trans (by unfold scan_rows_loop0 at rest; exact rest),last_⟩
      simp only [scan_rows_loop0.body,scan_rows_loop0_loop0,rl,more,ite_true,run,add,add',uncurry,lift,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]

/-- The hooks that the loop gets for x86-64 in a link without an IFUNC. -/
structure Hooks (text : X86Section) (hooks : Rows X86 Std.U8) : Prop where
  classify : ∀ x cx r a, hooks.classify x cx r a = (do
    let c ← X86.class_of x cx.obj r
    ok (match c with | .Ok c => .Ok (some c) | .Err e => .Err e))
  absolute : ∀ x c a, ∃ b, hooks.absolute x c a = ok b
  resolves : ∀ x cx c, ∃ b, hooks.resolves x cx c = ok b
  scan : ∀ x c s out, hooks.scan x c s out = (do let (r,out) ← X86.site x c s text out; ok (r,x,out))

/-- The demands that decide about slots and sites are the same. -/
def Same (a b : demands.Demands) : Prop := b.got = a.got ∧ b.absolute = a.absolute

/-- The two helpers of the scan that note names leave slots and sites alone. -/
structure Quiet (cx : FileCx) (shndx : Std.Usize) : Prop where
  hidden : ∀ a s, ∃ b, demands.Demands.local_call a s = ok b ∧ Same a b
  consumed : ∀ a rows, ∃ b, note_consumed cx shndx rows a = ok b ∧ Same a b

theorem decoded (r : CompactRela) : ∃ x, CompactRela.decode r = ok x := by
  unfold CompactRela.decode
  simp only [KIND_BITS]
  first
  | rw [Straight.shrBy _ _ (by decide),Straight.shlBy _ _ (by decide)]
    simp only [lift,bind_ok,bind_tc_ok]
    rw [Straight.shl _ _ (by decide)]
    simp only [bind_ok,bind_tc_ok]
    rw [Straight.sub _ _ (by decide)]
    simp only [bind_ok,bind_tc_ok]
    exact ⟨_,rfl⟩
  | simp only [lift,bind_ok,bind_tc_ok]
    exact ⟨_,rfl⟩

theorem read (rows : Relocations) (i : Std.Usize) (lt : i.val < count rows) :
    ∃ r, Relocations.get rows i = ok (some r) ∧ ∀ s, ∃ s', Relocations.at_with_scratch rows i s = ok (r,s') := by
  cases rows with
  | Full rows =>
    have is : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem lt
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows i = ok (some rows.val[i.val]) := by
      rw [← is]; rfl
    refine ⟨rows.val[i.val],?_,fun s => ⟨s,?_⟩⟩
    · simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.copied]
    · simp only [Relocations.at_with_scratch,got,bind_ok,bind_tc_ok,core.option.Option.expect,Result.ofOption]
  | Compact rows =>
    have is : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem lt
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) rows i = ok (some rows.val[i.val]) := by
      rw [← is]; rfl
    obtain ⟨x,rx⟩ := decoded rows.val[i.val]
    refine ⟨x,?_,fun s => ⟨some x,?_⟩⟩
    · simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.map,
        Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,rx]
    · simp only [Relocations.at_with_scratch,got,bind_ok,bind_tc_ok,core.option.Option.expect,Result.ofOption,rx,core.mem.maybe_uninit.MaybeUninit.write,uncurry]

theorem past (rows : Relocations) (i : Std.Usize) (over : ¬i.val < count rows) : Relocations.get rows i = ok none := by
  cases rows with
  | Full rows =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Rela) rows i = ok none := by
      rw [← (List.getElem?_eq_none (Nat.not_lt.mp over) : rows.val[i.val]? = none)]; rfl
    simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.copied]
  | Compact rows =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) rows i = ok none := by
      rw [← (List.getElem?_eq_none (Nat.not_lt.mp over) : rows.val[i.val]? = none)]; rfl
    simp only [Relocations.get,got,bind_ok,bind_tc_ok,core.option.Option.map]

/-- The rows that a sequence consumed. -/
theorem taken (rows : Relocations) (i n : Std.Usize) (fits : i.val + n.val ≤ count rows) : ∃ a b,
    Relocations.slice (core.slice.index.SliceIndexRangeFromUsizeSlice _) (core.slice.index.SliceIndexRangeFromUsizeSlice _) rows ⟨i⟩ = ok a ∧
      Relocations.slice (core.slice.index.SliceIndexRangeToUsizeSlice _) (core.slice.index.SliceIndexRangeToUsizeSlice _) a ⟨n⟩ = ok b := by
  have over {α : Type} (s : Slice α) (h : i.val + n.val ≤ s.val.length) : ∃ a b,
      core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice α) s ⟨i⟩ = ok (some a) ∧
        core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice α) a ⟨n⟩ = ok (some b) := by
    refine ⟨s.drop i,_,ite_eq_left (by change i.val ≤ s.val.length; omega),ite_eq_left ?_⟩
    change n.val ≤ (s.drop i).val.length
    have : (s.drop i).val.length = s.val.length - i.val := by simp [Slice.drop]
    omega
  cases rows with
  | Full rows =>
    obtain ⟨a,b,ra,rb⟩ := over rows fits
    refine ⟨.Full a,.Full b,?_,?_⟩
    · simp only [Relocations.slice,Relocations.get_range,ra,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,Relocations.Full.constructor]
    · simp only [Relocations.slice,Relocations.get_range,rb,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,Relocations.Full.constructor]
  | Compact rows =>
    obtain ⟨a,b,ra,rb⟩ := over rows fits
    refine ⟨.Compact a,.Compact b,?_,?_⟩
    · simp only [Relocations.slice,Relocations.get_range,ra,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,Relocations.Compact.constructor]
    · simp only [Relocations.slice,Relocations.get_range,rb,bind_ok,bind_tc_ok,core.option.Option.map,core.option.Option.expect,Result.ofOption,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,Relocations.Compact.constructor]

/-- What a row has to satisfy: its symbol, field and type. -/
structure Row (cx : FileCx) (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela) : Prop where
  own : ∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n
  inside : (row r).offset ≤ text.bytes.val.length
  accepted : ∀ next, (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok next) →
    Accepted (nats text.bytes) cx.obj (row r) next

/-- In a static link with fixed addresses, Bald scans a loaded section whose
relocations the reference accepts without an error, and asks for no GOT slot. -/
theorem section_slots (self : X86) (fixed_ : Fixed self) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok self.classes)
    (text : X86Section) (hooks : Rows X86 Std.U8) (calls : Hooks text hooks) (cx : FileCx) (closed : Closed cx)
    (pic : cx.common.pic = false) (shndx : Std.Usize) (quiet : Quiet cx shndx) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (accepted : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → Row cx text rows i r)
    (out : demands.Demands) (space : out.absolute.val.length + count rows ≤ Std.Usize.max) :
    ∃ out', scan_rows hooks self cx shndx rows true out = ok (.Ok (),self,out') ∧ out'.got = out.got := by
  let keep (i : Nat) (x : X86) (b : demands.Demands) : Prop :=
    x = self ∧ b.got = out.got ∧ b.absolute.val.length ≤ out.absolute.val.length + i
  suffices steps : ∀ x a (i : Std.Usize), i.val < count rows → keep i.val x a → ∃ n x' a',
      scan_row hooks x cx (shndx,rows,i) (true,decide (head.sh_flags &&& 2#u64 = 0#u64)) a = ok (.Ok n,x',a') ∧
        1 ≤ n.val ∧ i.val + n.val ≤ count rows ∧ keep (i.val + n.val) x' a' by
    obtain ⟨x,b,run,same,got,_⟩ := scan_rows_keeps hooks cx shndx rows true head is keep steps self out ⟨rfl,rfl,Nat.le_refl _⟩
    exact ⟨b,by rw [run,same],got⟩
  intro x a i lt now
  obtain ⟨same,got,few⟩ := now
  subst same
  obtain ⟨r,here,scratch⟩ := read rows i lt
  obtain ⟨s',at_⟩ := scratch none
  have total : ∃ next, ∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok next ∧ (next.isSome → j.val < count rows) := by
    obtain ⟨j,_,_,vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
    replace vj : j.val = i.val + 1 := vj
    have same (k : Std.Usize) (h : k.val = i.val + 1) : k = j := UScalar.eq_of_val_eq (h.trans vj.symm)
    by_cases more : j.val < count rows
    · obtain ⟨y,ry,_⟩ := read rows j more
      exact ⟨some y,fun k h => by rw [same k h]; exact ⟨ry,fun _ => more⟩⟩
    · exact ⟨none,fun k h => by rw [same k h]; exact ⟨past rows j more,by simp⟩⟩
  obtain ⟨next,after⟩ := total
  have good := accepted i r here
  have low : i.val < 2^32 := by omega
  have up : i.val + 1 ≤ Std.Usize.max := by omega
  obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
  replace vj : j.val = i.val + 1 := vj
  have id_ : ∃ id, bald_input_types.SectionRelocationId.from_usize_unchecked shndx i = ok id := site_id shndx i small.1 (by omega)
  obtain ⟨id,rid⟩ := id_
  -- The absolute words are noted first.
  obtain ⟨c,cls⟩ : ∃ c, X86.class_of x cx.obj r = ok (.Ok c) := by
    obtain ⟨c,_,_,cls,_⟩ := no_slot x fixed_ symbols absolute table ⟨cx,shndx,rows,i,r,true⟩ text a closed pic (fun _ => True) trivial
      (by obtain ⟨b,rb,_⟩ := quiet.hidden a ⟨cx,shndx,rows,i,r,true⟩; exact ⟨b,rb,trivial⟩) ⟨small.1,low⟩ up next
      (fun j h => (after j h).1) good.own good.inside room (good.accepted next fun j h => (after j h).1)
    exact ⟨c,cls⟩
  obtain ⟨word,isWord⟩ := calls.absolute x c true
  obtain ⟨a1,noted,got1,few1⟩ : ∃ a1, (if word then (do
        let sri ← bald_input_types.SectionRelocationId.from_usize_unchecked shndx i
        let v ← alloc.vec.Vec.push a.absolute sri
        ok { a with absolute := v }) else ok a) = ok a1 ∧ a1.got = out.got ∧ a1.absolute.val.length ≤ out.absolute.val.length + i.val + 1 := by
    cases word
    · exact ⟨a,rfl,got,by omega⟩
    · obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute id (by omega))
      refine ⟨{ a with absolute := v },?_,got,?_⟩
      · simp only [ite_true,rid,push,bind_ok,bind_tc_ok]
      · simp only [is,List.length_append,List.length_singleton]; omega
  obtain ⟨need,isNeed⟩ := calls.resolves x cx c
  have tight : decide (head.sh_flags &&& 2#u64 = 0#u64) = false := decide_eq_false loaded
  cases need
  · refine ⟨1#usize,x,a1,?_,Nat.le_refl _,lt,rfl,got1,by change _ ≤ _ + (i.val + 1); omega⟩
    unfold scan_row
    simp only [tight,core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,calls.classify,cls,
      core.result.Result.Insts.CoreOpsTry.branch,isWord,noted,isNeed,add,add',lift]
  obtain ⟨c',n,b,cls',site,⟨gotb,fewb⟩,one⟩ := no_slot x fixed_ symbols absolute table ⟨cx,shndx,rows,i,r,true⟩ text a1 closed pic
    (fun b => b.got = out.got ∧ b.absolute.val.length ≤ out.absolute.val.length + i.val + 1) ⟨got1,few1⟩
    (by obtain ⟨b,rb,g,f⟩ := quiet.hidden a1 ⟨cx,shndx,rows,i,r,true⟩; exact ⟨b,rb,g.trans got1,by rw [f]; exact few1⟩)
    ⟨small.1,low⟩ up next (fun j h => (after j h).1) good.own good.inside (room) (good.accepted next fun j h => (after j h).1)
  have : c' = c := by
    have := cls'.symm.trans cls
    simpa using this
  subst this
  rcases one with zero | ⟨one,some_⟩
  · have : n = 0#usize := UScalar.eq_of_val_eq zero
    subst this
    refine ⟨1#usize,x,b,?_,Nat.le_refl _,lt,rfl,gotb,by change _ ≤ _ + (i.val + 1); omega⟩
    unfold scan_row
    simp only [tight,core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,calls.classify,cls,
      core.result.Result.Insts.CoreOpsTry.branch,isWord,noted,isNeed,add,add',lift,ite_true,calls.scan,site]
  · have : n = 1#usize := UScalar.eq_of_val_eq one
    subst this
    have fits : j.val < count rows := (after j vj).2 some_
    obtain ⟨p,q,rp,rq⟩ := taken rows j 1#usize (by change j.val + 1 ≤ _; omega)
    obtain ⟨b',rb,g,f⟩ := quiet.consumed b q
    have two : 1#usize + 1#usize = ok 2#usize ∧ Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
      obtain ⟨z,a,b,v⟩ := Straight.plusSize 1#usize 1#usize (by change 2 ≤ _; scalar_tac)
      have : z = 2#usize := UScalar.eq_of_val_eq v
      subst this
      exact ⟨a,b⟩
    refine ⟨2#usize,x,b',?_,by decide,by change i.val + 2 ≤ _; omega,rfl,g.trans gotb,by rw [f]; change _ ≤ _ + (i.val + 2); omega⟩
    unfold scan_row
    simp only [tight,core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,calls.classify,cls,
      core.result.Result.Insts.CoreOpsTry.branch,isWord,noted,isNeed,add,add',lift,ite_true,calls.scan,site,
      show ¬(1#usize : Std.Usize) = 0#usize by decide,rp,rq,rb,two.1,two.2]

#print axioms scan_rows_keeps
#print axioms section_slots
end Scan.Static
