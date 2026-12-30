import WasmCodeStage
import WasmRun

/-! Stage `Code` of the claim with `--compress-relocations`: `emit` gets bodies whose fields have short numbers, and puts them between the
linker's own. That each is what the claim asks for is for `bald_wasm_compress::compress::rewrite` (WasmShortenAll and WasmLinkShort). -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code LinkBytes
open CoreLink (Codec)
namespace WasmBody
set_option linter.unusedSimpArgs false
variable {σ τ : Type} [bald_wasm_patch.Foreign σ] [bald_wasm_patch.Calls σ] [bald_wasm_image_code.Foreign τ] [bald_wasm_image_code.Calls τ]

theorem blob_ok {v w : Buffer} {s : Slice Std.U8} (h : bald_wasm_image_code.bald_wasm_binary.binary.blob v s = ok w) (room : v.val.length+5 ≤ Std.Usize.max) :
    s.val.length < 2^32 ∧ bytes w.val = bytes v.val ++ Codec.blob.put (bytes s.val) := by
  unfold bald_wasm_image_code.bald_wasm_binary.binary.blob at h
  unbind h with r, hr
  unbind h with n, hn
  unbind h with u, hu
  rcases small hr with ⟨x, rfl, hx⟩ | rfl
  rotate_left
  · simp [core.result.Result.expect] at hn
  cases same hn
  have hx : n.val = s.val.length := hx
  refine ⟨by rw [← hx]; scalar_tac, ?_⟩
  rw [extended h, bytes_append, uint_ok room hu, hx, ByteArray.append_assoc]
  show _ ++ (_ ++ _) = _ ++ (Codec.u32.put (bytes s.val).size ++ _)
  rw [bytes_size]

/-- An upper bound for bodies with their sizes. -/
def most (xs : List (alloc.vec.Vec Std.U8)) : Nat := (xs.map fun x => x.val.length+5).sum

/-- Each body gets its size before it. -/
theorem blobs_ok {xs : List (alloc.vec.Vec Std.U8)} : ∀ {i} {v w : Buffer}, (core.iter.traits.iterator.IteratorSliceIter _).Yields i xs →
    v.val.length+most xs+5 ≤ Std.Usize.max → blobs_loop i v = ok w →
    w.val.length ≤ v.val.length+most xs ∧ (∀ x ∈ xs, x.val.length < 2^32) ∧ bytes w.val = bytes v.val ++ text (xs.map (·.val)) := by
  induction xs with
  | nil =>
    intro i v w all _ run
    cases all with | nil stop =>
    unfold blobs_loop at run
    rw [WasmRun.unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold blobs_loop.body at hx
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨Nat.le_add_right _ _, nofun, by simp [text, CoreLink.putAll]⟩
  | cons x xs ih =>
    intro i v w all room run
    cases all with | cons step rest =>
    unfold blobs_loop at run
    rw [WasmRun.unroll] at run
    unbind run with y, hy
    dsimp only at hy
    unfold blobs_loop.body at hy
    rw [show core.slice.iter.IteratorSliceIter.next i = _ from step, bind_ok] at hy
    dsimp only at hy
    unbind hy with u, hu
    cases same hy
    have deref_ : (alloc.vec.Vec.deref x).val = x.val := Slice.from_val _ _
    simp only [most, List.map_cons, List.sum_cons] at room ih ⊢
    obtain ⟨one, put⟩ := blob_ok hu (by omega)
    rw [deref_] at one put
    have long := congrArg ByteArray.size put
    have five := u32_size x.val.length one
    rw [blob_size] at long
    simp only [ByteArray.size_append, bytes_size, size] at long
    obtain ⟨more, fits, is⟩ := ih rest (by omega) run
    refine ⟨by omega, List.forall_mem_cons.mpr ⟨one, fits⟩, ?_⟩
    rw [is, put]
    show _ = _ ++ text (x.val :: xs.map (·.val))
    rw [text_cons, ← blob_size, ByteArray.append_assoc]

theorem blobs_all {s : Slice (alloc.vec.Vec Std.U8)} {v w : Buffer} (room : v.val.length+most s.val+5 ≤ Std.Usize.max) (run : blobs v s = ok w) :
    w.val.length ≤ v.val.length+most s.val ∧ (∀ x ∈ s.val, x.val.length < 2^32) ∧ bytes w.val = bytes v.val ++ text (s.val.map (·.val)) := by
  unfold blobs at run
  unbind run with i, hi
  cases same hi
  exact blobs_ok (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0) (by simpa using room) run

/-- The section's contents with finished bodies. -/
def Finished (input : Input) (c : ByteArray) : Prop :=
  (∀ x ∈ input.compressed_bodies.val, x.val.length < 2^32) ∧
    c = Codec.u32.put input.function_count.val ++ bytes input.code_prefix.val ++
      text ((input.compressed_bodies.val.take input.signature_prefix.val).map (·.val)) ++ bytes input.code_middle.val ++
      text ((input.compressed_bodies.val.drop input.signature_prefix.val).map (·.val)) ++ bytes input.code_tail.val

/-- **The code section with finished bodies.** -/
theorem emit_finished {par : bald_par.Par} {input : Input} {output out p p' : Buffer} (short : input.compressed = true)
    (room : output.val.length+16+input.code_prefix.val.length+input.code_middle.val.length+input.code_tail.val.length+most input.compressed_bodies.val < 2^32)
    (run : emit par input output p = ok (.Ok (), out, p')) :
    if input.function_count.val = 0 then out = output else
      ∃ c, Finished input c ∧ bytes out.val = bytes output.val ++ (CoreLink.single 10 ++ Codec.blob.put c) := by
  have big : (2 : Nat)^32 ≤ Std.Usize.max+1 := by scalar_tac
  unfold emit at run
  unbind run with p1, hc
  have p1_ : p1.val = [] := by
    unfold alloc.vec.Vec.clear at hc
    simpa using congrArg (·.val) (same hc).symm
  split at run
  · next none_ =>
    cases same run
    rw [ite_eq_left (by rw [none_]; rfl)]
  next some_ =>
  rw [ite_eq_right (by intro z; exact some_ (UScalar.eq_of_val_eq z))]
  unbind run with o, ho
  have : o = none := by
    unfold direct_size at ho
    rw [short, ite_eq_left rfl] at ho
    exact (same ho).symm
  subst this
  dsimp only at run
  unbind run with ⟨r, p2⟩, h
  unfold contents at h
  unbind h with o1, h1
  unbind h with o2, h2
  rw [short] at h
  simp only [ite_true] at h
  unbind h with ⟨sig, rest⟩, h3
  simp only [uncurry_apply_pair] at h
  unbind h with o3, h4
  unbind h with o4, h5
  unbind h with o5, h6
  unbind h with o6, h7
  cases same h
  simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
  unbind run with out', hs
  cases same run
  obtain ⟨sig_, rest_⟩ := split_ok h3
  have split : most input.compressed_bodies.val = most sig.val+most rest.val := by
    rw [sig_, rest_]
    unfold most
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have one := uint_ok (by rw [p1_]; simp; omega) h1
  have one_len := congrArg ByteArray.size one
  have five := u32_size input.function_count.val (by scalar_tac)
  rw [ByteArray.size_append, bytes_size, bytes_size, p1_] at one_len
  simp only [List.length_nil, Nat.zero_add] at one_len
  have two := extended h2
  have two_len := congrArg List.length two
  rw [List.length_append] at two_len
  obtain ⟨len3, fits3, three⟩ := blobs_all (by omega) h4
  have four := extended h5
  have four_len := congrArg List.length four
  rw [List.length_append] at four_len
  obtain ⟨len5, fits5, five_⟩ := blobs_all (by omega) h6
  have six := extended h7
  have six_len := congrArg List.length six
  rw [List.length_append] at six_len
  have deref_ : (alloc.vec.Vec.deref p').val = p'.val := Slice.from_val _ _
  have done := section_ok (by rw [deref_]; omega) (by rw [deref_]; omega) hs
  rw [deref_] at done
  refine ⟨_, ⟨fun x mem => ?_, rfl⟩, ?_⟩
  · rw [← List.take_append_drop input.signature_prefix.val input.compressed_bodies.val, ← sig_, ← rest_] at mem
    exact (List.mem_append.mp mem).elim (fits3 x) (fits5 x)
  · rw [done, six, bytes_append, five_, four, bytes_append, three, two, bytes_append, one, p1_, bytes_nil, ByteArray.empty_append, ← sig_, ← rest_]

omit [bald_wasm_image_code.Calls τ] in
/-- **The section reads as all bodies.** -/
theorem finished_read {input : Input} {c : ByteArray} (fin : Finished input c) {first middle last} (around : Around input first middle last)
    (each : input.compressed_bodies.val.length = input.functions.val.length) :
    WasmLink.Tables.codeSection.get c = .ok (texts (first ++ (input.compressed_bodies.val.take input.signature_prefix.val).map (·.val) ++ middle ++
      (input.compressed_bodies.val.drop input.signature_prefix.val).map (·.val) ++ last)).toArray := by
  obtain ⟨fits, is⟩ := fin
  have count : input.function_count.val = (texts (first ++ (input.compressed_bodies.val.take input.signature_prefix.val).map (·.val) ++ middle ++
      (input.compressed_bodies.val.drop input.signature_prefix.val).map (·.val) ++ last)).length := by
    have := around.count
    simp only [texts, List.length_map, List.length_append, List.length_take, List.length_drop]
    omega
  have small := input.function_count.hBounds
  have := WasmLink.Meaning.code_section (bodies := texts (first ++ (input.compressed_bodies.val.take input.signature_prefix.val).map (·.val) ++ middle ++
      (input.compressed_bodies.val.drop input.signature_prefix.val).map (·.val) ++ last)) (by rw [← count]; exact small) (by
    intro x mem
    obtain ⟨t, inside, rfl⟩ := List.mem_map.mp mem
    rw [LinkBytes.bytes_size]
    have ours : ∀ {xs : List (alloc.vec.Vec Std.U8)}, (∀ x ∈ xs, x ∈ input.compressed_bodies.val) → t ∈ xs.map (·.val) → t.length < 2^32 := by
      intro xs sub here
      obtain ⟨y, there, rfl⟩ := List.mem_map.mp here
      exact fits y (sub y there)
    rcases List.mem_append.mp inside with inside | inside
    · rcases List.mem_append.mp inside with inside | inside
      · rcases List.mem_append.mp inside with inside | inside
        · rcases List.mem_append.mp inside with inside | inside
          · exact around.short t (List.mem_append_left _ (List.mem_append_left _ inside))
          · exact ours (fun _ => List.mem_of_mem_take) inside
        · exact around.short t (List.mem_append_left _ (List.mem_append_right _ inside))
      · exact ours (fun _ => List.mem_of_mem_drop) inside
    · exact around.short t (List.mem_append_right _ inside))
  rw [← this, is, around.before, around.between, around.after, count, ← text_eq]
  simp only [text_append, ByteArray.append_assoc]

omit [bald_wasm_image_code.Calls τ] in
/-- **Stage `Code` with finished bodies,** if each of them has the contents that the claim asks for. -/
theorem finished_stage {input : Input} {c : ByteArray} (fin : Finished input c) {first middle last} (around : Around input first middle last)
    (each : input.compressed_bodies.val.length = input.functions.val.length) {object : Nat → Nat} {l : WasmLink.Meaning.Link} {out : WasmLink.Module}
    {im : WasmLink.Meaning.Image} (formed : ∀ o ∈ l.files, WasmLink.WellFormed o)
    (listed : Listed input.functions.val first.length middle.length input.signature_prefix.val object l im out) (typed : Typed l im out)
    (bodies : ∀ f i n file g fixups (q : Nat) (k : Key) t, im.at (.func f i) = some n → l.files[f]? = some file →
      WasmLink.Meaning.defined? file.module WasmLink.Meaning.isFunc file.module.functions i = some g →
      WasmLink.Meaning.defined? file.module WasmLink.Meaning.isFunc file.code i = some fixups →
      input.functions.val[q]? = some k → k.1.val = object f → file.own .func i = some k.2.val → input.compressed_bodies.val[q]? = some t →
      l.Contents out im true f 0 g.body.toList fixups.toList (WasmField.bytes t.val))
    (read : WasmLink.Tables.codeSection.get c = .ok (out.functions.map (·.body))) : WasmLink.Meaning.Code l im out := by
  intro f i n at_
  obtain ⟨file, j, hf, own, q, k, key, same_, rfl, place⟩ := listed f i n at_
  obtain ⟨keep, g, type, hg, ht, as_⟩ := typed f i n file at_ hf
  obtain ⟨fixups, hx⟩ := formed_code (formed file (Array.mem_of_getElem? hf)) hg
  have all := Except.ok.inj (read.symm.trans (finished_read fin around each))
  have lt : q < input.compressed_bodies.val.length := by rw [each]; exact (List.getElem?_eq_some_iff.mp key).1
  obtain ⟨t, ht'⟩ : ∃ t, input.compressed_bodies.val[q]? = some t := ⟨_, List.getElem?_eq_getElem lt⟩
  have is : (first ++ (input.compressed_bodies.val.take input.signature_prefix.val).map (·.val) ++ middle ++
      (input.compressed_bodies.val.drop input.signature_prefix.val).map (·.val) ++ last)[if q < input.signature_prefix.val then first.length+q else
        first.length+middle.length+q]? = some t.val := by
    by_cases early : q < input.signature_prefix.val
    · rw [ite_eq_left early, List.append_assoc, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by simp only [List.length_map, List.length_take]; omega), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_take_of_lt early, ht']
      rfl
    · rw [ite_eq_right early, List.append_assoc, List.getElem?_append_right (by simp only [List.length_append, List.length_map, List.length_take]; omega),
        List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_take, List.length_drop]; omega), List.getElem?_map, List.getElem?_drop]
      rw [show input.signature_prefix.val+(first.length+middle.length+q-(first ++ (input.compressed_bodies.val.take input.signature_prefix.val).map (·.val) ++ middle).length) = q by
        simp only [List.length_append, List.length_map, List.length_take]; omega, ht']
      rfl
  generalize (if q < input.signature_prefix.val then first.length+q else first.length+middle.length+q) = p at place is
  obtain ⟨h, h_, body_⟩ : ∃ h, out.functions[p]? = some h ∧ h.body = LinkBytes.bytes t.val := by
    have := congrArg (·[p]?) all
    simp only [texts, Array.getElem?_map, List.getElem?_toArray, List.getElem?_map, is, Option.map_some] at this
    exact Option.map_eq_some_iff.mp this
  have output : WasmLink.Meaning.defined? out WasmLink.Meaning.isFunc out.functions n = some h := by
    unfold WasmLink.Meaning.defined?
    simp only [place]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact h_
  have done := bodies f i n file g fixups q k t at_ hf hg hx key same_ own ht'
  rw [← read_bytes, ← body_] at done
  exact WasmLink.Meaning.func_placed hf keep hg hx ht output (as_ h output) done

#print axioms emit_finished
#print axioms finished_stage
end WasmBody
