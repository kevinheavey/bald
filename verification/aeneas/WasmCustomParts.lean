import WasmCustoms
import Straight
import WasmLinkJoins
import WasmLinkUtf8

/-! How Bald makes one custom section of those of the inputs with one name. `place` says where each part goes, before any of them is
filled in, and `join` appends it there. Both agree with `Link.joins`, where the claim expects the parts. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result bald_wasm_customs WasmLink.Meaning
namespace WasmCustomParts

abbrev Section := bald_wasm_binary.binary.Custom
abbrev Buffer := alloc.vec.Vec Std.U8
abbrev Piece := alloc.borrow.Cow (Slice Std.U8) Buffer

/-- A name of Bald's, as the claim has it: with a character for each byte. -/
def Named (n : String) (label : Str) : Prop := n = CoreLink.spell label.utf8

/-- Rust's strings are valid UTF-8, so the names that the module gets are as well. -/
theorem Named.valid {n : String} {label : Str} (h : Named n label) (valid : label.utf8.IsValidUTF8) : WasmLink.utf8 (CoreLink.letters n) = true :=
  h ▸ WasmLink.utf8_valid valid

private theorem literal_utf8 (s : String) (h) : (toStr s h).utf8 = s.toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
  simp only [Str.utf8,toStr,Slice.from_val,List.map_map,Function.comp_def,ByteArray.toList_eq_data]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  exact back x

private theorem spell_inj {a b : ByteArray} (h : CoreLink.spell a = CoreLink.spell b) : a = b := by
  have codes (x : ByteArray) : CoreLink.letters (CoreLink.spell x) = x.data.toList.map UInt8.toNat :=
    CoreLink.letters_exact fun c m => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp m; exact y.toNat_lt
  have h := congrArg CoreLink.letters h
  rw [codes,codes] at h
  exact ByteArray.ext (Array.ext' ((List.map_inj_right fun _ _ => UInt8.toNat_inj.mp).mp h))

theorem Named.same {n : String} {label : Str} (h : Named n label) : label = toStr "__llvm_covfun" ↔ n = "__llvm_covfun" := by
  have plain : CoreLink.spell "__llvm_covfun".toByteArray = "__llvm_covfun" := by decide +kernel
  constructor
  · rintro rfl
    rw [h,literal_utf8,plain]
  · intro k
    have same : label.utf8 = (toStr "__llvm_covfun").utf8 := by
      rw [literal_utf8]
      exact spell_inj (h.symm.trans (k.trans plain.symm))
    have same : (label.val.map fun b : Std.U8 => b.val.toUInt8) = (toStr "__llvm_covfun").val.map fun b => b.val.toUInt8 :=
      congrArg (fun b : ByteArray => b.data.toList) same
    refine Slice.ext _ _ ((List.map_inj_right fun x y e => ?_).mp same)
    have e := congrArg UInt8.toNat e
    have hx : x.val < 256 := x.bv.isLt
    have hy : y.val < 256 := y.bv.isLt
    simp at e
    exact UScalar.eq_of_val_eq (by omega)

/-- The end of a part, if it fits in 32 bits. -/
private theorem ends (start : Std.U32) (len : Std.Usize) : ∃ r, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from len = ok r ∧
    match r with
    | .Ok n => match Std.U32.checked_add start n with
      | some e => e.val = start.val+len.val
      | none => 2^32 ≤ start.val+len.val
    | .Err _ => 2^32 ≤ start.val+len.val := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar]
  by_cases fits : len.val ≤ UScalar.max .U32
  · rw [ite_eq_left fits]
    refine ⟨_,rfl,?_⟩
    have same : (UScalar.cast .U32 len).val = len.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have spec := Std.U32.checked_add_bv_spec start (UScalar.cast .U32 len)
    dsimp only
    split at spec <;> rename_i h <;> simp only [h]
    · rw [spec.2.1,same]
    · rw [same] at spec; scalar_tac
  · rw [ite_eq_right fits]
    exact ⟨_,rfl,by dsimp only; scalar_tac⟩

/-- **Where a part goes.** `none` only if that is too large for 32 bits. -/
theorem place_exact {n : String} {label : Str} (named : Named n label) (size : Std.U32) (len : Std.Usize) :
    ∃ start size', parts.place label size len = ok (start,size') ∧
      match start with
      | some s => s.val = partStart n size.val ∧ size'.val = s.val+len.val
      | none => 2^32 ≤ partStart n size.val+len.val := by
  have after (start : Std.U32) : ∃ r size', (do
      let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from len
      let o ← core.result.Result.ok r
      let cf ← core.option.Try.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o1 ← lift (Std.U32.checked_add start val)
        let cf1 ← core.option.Try.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 => ok (some start,val1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o2 ← core.option.FromResidual.from_residual Std.U32 residual
          ok (o2,size)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ← core.option.FromResidual.from_residual Std.U32 residual
        ok (o1,size)) = ok (r,size') ∧
      match r with
      | some s => s = start ∧ size'.val = s.val+len.val
      | none => 2^32 ≤ start.val+len.val := by
    obtain ⟨r,run,is⟩ := ends start len
    rw [run]
    cases r with
    | Err e => exact ⟨none,size,by simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual],is⟩
    | Ok k =>
      dsimp only at is
      cases h : Std.U32.checked_add start k with
      | none =>
        rw [h] at is
        exact ⟨none,size,by simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,lift,h],is⟩
      | some e =>
        rw [h] at is
        exact ⟨some start,e,by simp [core.result.Result.ok,core.option.Try.branch,lift,h],rfl,is⟩
  unfold parts.place
  by_cases special : label = toStr "__llvm_covfun"
  · have special' := named.same.mp special
    simp only [core.str.traits.PartialEqStr.eq,special,decide_true,bind_ok,ite_true,lift]
    have round : UScalar.roundUp size.val (8#u32 : Std.U32).val = partStart n size.val := by
      simp [UScalar.roundUp,partStart,special',Nat.mul_comm]
    have spec := UScalar.checked_next_multiple_of_spec size 8#u32
    cases h : Std.U32.checked_next_multiple_of size 8#u32 with
    | none =>
      rw [show UScalar.checked_next_multiple_of size 8#u32 = none from h] at spec
      refine ⟨none,size,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],?_⟩
      rcases spec with spec | spec
      · simp at spec
      · rw [round] at spec
        have : UScalar.max .U32 = 2^32-1 := by rw [UScalar.max_def]; simp
        dsimp only; omega
    | some s =>
      rw [show UScalar.checked_next_multiple_of size 8#u32 = some s from h] at spec
      have at_ : s.val = partStart n size.val := spec.2.trans round
      obtain ⟨r,size',run,is⟩ := after s
      refine ⟨r,size',(by rw [show core.option.Try.branch (some s) = ok (.Continue s) from rfl,bind_ok]; simp only [lift,bind_ok] at run; exact run),?_⟩
      cases r with
      | none => rw [← at_]; exact is
      | some r => obtain ⟨rfl,is⟩ := is; exact ⟨at_,is⟩
  · have plain : partStart n size.val = size.val := ite_eq_right fun k => special (named.same.mpr k)
    simp only [core.str.traits.PartialEqStr.eq,special,decide_false,bind_ok,Bool.false_eq_true,ite_false]
    obtain ⟨r,size',run,is⟩ := after size
    refine ⟨r,size',run,?_⟩
    rw [plain]
    cases r with
    | none => exact is
    | some r => obtain ⟨rfl,is⟩ := is; exact ⟨rfl,is⟩

#print axioms place_exact

/-! ## The bytes -/

def shown (l : List Std.U8) : List UInt8 := l.map fun b => UInt8.ofBitVec b.bv

def pieceBytes : Piece → List Std.U8
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- The contents of a section. -/
def contents (s : Section) : List UInt8 := shown (s.pieces.val.flatMap pieceBytes)

/-- The length that Bald keeps is that of the contents. -/
def Whole (s : Section) : Prop := s.len.val = (contents s).length

private theorem push_ok (s : Section) (whole : Whole s) (v : Buffer) (room : s.len.val+v.val.length ≤ Std.Usize.max)
    (count : s.pieces.val.length < Std.Usize.max) :
    ∃ t, bald_wasm_binary.binary.Custom.push s (.Owned v) = ok t ∧ contents t = contents s++shown v.val ∧ Whole t ∧ t.«name» = s.«name» ∧
      t.pieces.val.length = s.pieces.val.length+1 := by
  have long : (Slice.len v.deref).val = v.val.length := congrArg List.length (Slice.from_val _ _)
  obtain ⟨n,sum,wrapped,is⟩ := Straight.plusSize s.len (Slice.len v.deref) (by rw [long]; exact room)
  obtain ⟨ps,run,pushed⟩ := Straight.result (alloc.vec.Vec.push_spec s.pieces (.Owned v : Piece) count)
  have run' : bald_wasm_binary.binary.Custom.push s (.Owned v) = ok {s with pieces := ps, len := n} := by
    unfold bald_wasm_binary.binary.Custom.push
    simp only [alloc.borrow.Cow.deref,alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow,bind_ok,lift,sum,wrapped,run]
  have shape : contents {s with pieces := ps, len := n} = contents s++shown v.val := by
    simp [contents,pushed,shown,pieceBytes]
  refine ⟨_,run',shape,?_,rfl,by simp [pushed]⟩
  unfold Whole at whole ⊢
  rw [shape,List.length_append,← whole]
  rw [is,long]; simp [shown]

/-- **A part is appended at its place**, with zeros before it where that is needed. -/
theorem join_exact (s : Section) (whole : Whole s) (start : Std.U32) (v : Buffer) (le : (contents s).length ≤ start.val)
    (room : start.val+v.val.length ≤ Std.Usize.max) (count : s.pieces.val.length+1 < Std.Usize.max) :
    ∃ t, parts.join s start v = ok t ∧ contents t = contents s++List.replicate (start.val-(contents s).length) 0++shown v.val ∧ Whole t ∧
      t.«name» = s.«name» ∧ t.pieces.val.length ≤ s.pieces.val.length+2 := by
  have same : (UScalar.cast .Usize start).val = start.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  obtain ⟨gap,sub,wrapped,is⟩ := Straight.minusSize (UScalar.cast .Usize start) s.len (by rw [same,whole]; exact le)
  have is : gap.val = start.val-(contents s).length := by rw [is,same,whole]
  unfold parts.join
  simp only [bald_wasm_binary.binary.Custom.size,bind_ok,lift,sub,wrapped]
  by_cases none_ : gap = 0#usize
  · have zero : start.val-(contents s).length = 0 := by rw [← is,none_]; rfl
    obtain ⟨t,run,shape,whole',label,more⟩ := push_ok s whole v (by rw [whole]; omega) (by omega)
    refine ⟨t,by simpa [none_] using run,by rw [shape,zero]; simp,whole',label,by omega⟩
  · obtain ⟨z,fill,zeros,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 gap rfl)
    have len : z.val.length = gap.val := by rw [zeros]; simp
    obtain ⟨u,run,shape,whole',label,more⟩ := push_ok s whole z (by rw [whole,len,is]; omega) (by omega)
    have total : (contents u).length = start.val := by rw [shape]; simp [shown,len,is]; omega
    obtain ⟨t,run',shape',whole'',label',more'⟩ := push_ok u whole' v (by rw [whole',total]; exact room) (by omega)
    refine ⟨t,?_,?_,whole'',label'.trans label,by omega⟩
    · have some_ : (gap != 0#usize) = true := by simpa using none_
      simp only [some_,ite_true,fill,run,bind_ok]
      exact run'
    · rw [shape',shape,zeros,is]
      simp [shown]

#print axioms join_exact

/-! ## All parts of a section -/

/-- What layout works out: the places of parts with these lengths, from `size` bytes on. -/
inductive Places (label : Str) : Std.U32 → List Std.Usize → List Std.U32 → Prop
  | nil {size} : Places label size [] []
  | cons {size size' start len lens starts} : parts.place label size len = ok (some start,size') → Places label size' lens starts →
      Places label size (len::lens) (start::starts)

/-- What the writer does with the parts, each with its place. -/
def joinAll (s : Section) (rows : List (Std.U32 × Buffer)) : Result Section := rows.foldlM (fun s r => parts.join s r.1 r.2) s

theorem joined_glue {n : String} {label : Str} (named : Named n label) : ∀ {rows : List Buffer} {size : Std.U32} {starts : List Std.U32} {s : Section},
    Places label size (rows.map alloc.vec.Vec.len) starts → Whole s → (contents s).length = size.val → s.pieces.val.length+2*rows.length < Std.Usize.max →
    ∃ t, joinAll s (starts.zip rows) = ok t ∧ contents t = glue n (contents s) (rows.map fun v => shown v.val) ∧ t.«name» = s.«name»
  | [], _, _, s, .nil, _, _, _ => ⟨s,rfl,rfl,rfl⟩
  | v::rows, size, _, s, .cons (start := start) (size' := size') one more, whole, len, count => by
    obtain ⟨_,_,run,is⟩ := place_exact named size v.len
    rw [one] at run
    have run := (Result.ok.injEq ..).mp run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨at_,ends⟩ := is
    have long : v.len.val = v.val.length := by simp
    have le : (contents s).length ≤ start.val := by rw [len,at_]; exact partStart_le n _
    have fits : size'.val ≤ Std.Usize.max := by scalar_tac
    simp only [List.length_cons] at count
    obtain ⟨u,run,shape,whole',label',pieces⟩ := join_exact s whole start v le (by omega) (by omega)
    have total : (contents u).length = size'.val := by rw [shape,ends,long]; simp [shown]; omega
    obtain ⟨t,run',glued,label''⟩ := joined_glue named (rows := rows) more whole' total (by omega)
    refine ⟨t,?_,?_,label''.trans label'⟩
    · simp only [joinAll,List.zip_cons_cons,List.foldlM_cons,run,bind_ok,bind_tc_ok]
      exact run'
    · rw [glued,shape]
      simp only [glue,List.map_cons,List.foldl_cons,len,at_]

/-- **Every input's section is in the joined one, where the claim looks for it.** `rows` are the filled-in sections of one name, with their
files and positions. -/
theorem parts_exact {l : Link} {strip : WasmLink.Strip} {j : Join} (mem : j ∈ l.joins strip) {label : Str} (named : Named j.name label)
    {rows : List (Nat × Nat × Buffer)} (all : rows.map (fun r => (r.1,r.2.1,r.2.2.val.length)) = rowsOf j.name (l.contributions strip))
    {starts : List Std.U32} (placed : Places label 0#u32 (rows.map (·.2.2.len)) starts) (count : 2*rows.length < Std.Usize.max) :
    ∃ t, joinAll ⟨label,alloc.vec.Vec.new Piece,0#usize⟩ (starts.zip (rows.map (·.2.2))) = ok t ∧ t.«name» = label ∧
      ∀ x ∈ j.parts, ∃ r ∈ rows, x.file = r.1 ∧ x.custom = r.2.1 ∧ ((contents t).drop x.start).take r.2.2.val.length = shown r.2.2.val := by
  have empty : contents ⟨label,alloc.vec.Vec.new Piece,0#usize⟩ = [] := by simp [contents,shown]
  obtain ⟨t,run,glued,label'⟩ := joined_glue named (rows := rows.map (·.2.2)) (s := ⟨label,alloc.vec.Vec.new Piece,0#usize⟩)
    (by simpa [List.map_map,Function.comp_def] using placed) (by unfold Whole; rw [empty]; rfl) (by rw [empty]; rfl) (by simpa using count)
  rw [empty] at glued
  refine ⟨t,run,label',fun x m => ?_⟩
  rw [joins_arranged mem,← all] at m
  have := glue_parts («name» := j.name) (parts := rows.map fun r => (r.1,r.2.1,shown r.2.2.val)) (j := (#[],0)) (b := []) rfl x
    (by simpa [List.map_map,Function.comp_def,shown] using m)
  rcases this with m | ⟨p,m,h1,h2,h3⟩
  · simp at m
  · obtain ⟨r,m',rfl⟩ := List.mem_map.mp m
    refine ⟨r,m',h1,h2,?_⟩
    rw [glued]
    simpa [List.map_map,Function.comp_def,shown,contents] using h3

#print axioms parts_exact

end WasmCustomParts
