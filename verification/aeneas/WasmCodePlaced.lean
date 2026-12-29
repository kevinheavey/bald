import WasmPatchContents
import WasmBodySection
import WasmLinkPlace
import WasmLinkFrames

/-! The function bodies that the claim about whole links wants are in the module that `emit` writes. -/
open Aeneas Aeneas.Std Result
namespace WasmBody
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ τ : Type} [bald_wasm_patch.Foreign σ] [bald_wasm_patch.Calls σ] [bald_wasm_image_code.Foreign τ] [bald_wasm_image_code.Calls τ]

/-- The functions that `emit` calls on a patcher are those of `bald-wasm-patch`. Each translation has its own copy of these types. -/
structure Linked (patcher : bald_wasm_image_code.bald_wasm_patch.Patcher → bald_wasm_patch.Patcher)
    (source : bald_wasm_image_code.bald_wasm_patch.PatchSource → bald_wasm_patch.PatchSource)
    (offsets : bald_wasm_image_code.bald_wasm_compress.compress.locations.Locations →
      bald_wasm_patch.bald_wasm_compress.compress.locations.Locations) : Prop where
  code : ∀ p oi ci s, bald_wasm_image_code.bald_wasm_patch.Patcher.code p oi ci = ok s → bald_wasm_patch.Patcher.code (patcher p) oi ci = ok (source s)
  size : ∀ s n, bald_wasm_image_code.bald_wasm_patch.PatchSource.size s = ok n → bald_wasm_patch.PatchSource.size (source s) = ok n
  write : ∀ s o b r t, bald_wasm_image_code.bald_wasm_patch.PatchSource.write s o b = ok (r, t) →
    bald_wasm_patch.PatchSource.write (source s) (offsets o) b = ok (r, t)

/-! ### Which body is whose -/

section
variable {B : Type} {inst : bald_wasm_image_code.bodies.Bodies B} {b : B}

theorem Rows.length {at_ : Nat} {ks : List Key} {ts : List (List Std.U8)} (h : Rows inst b at_ ks ts) : ts.length = ks.length := by
  induction ks generalizing at_ ts with
  | nil => cases ts with | nil => rfl | cons => cases h
  | cons k ks ih => cases ts with | nil => cases h | cons t ts => simp [ih h.2]

theorem Rows.get {at_ : Nat} {ks : List Key} {ts : List (List Std.U8)} (h : Rows inst b at_ ks ts) {j : Nat} {k : Key} (is : ks[j]? = some k) :
    ∃ t place, ts[j]? = some t ∧ Body inst b k place t := by
  induction ks generalizing at_ ts j with
  | nil => simp at is
  | cons k' ks ih =>
    cases ts with | nil => cases h | cons t ts =>
    cases j with
    | zero => cases is; exact ⟨t, _, rfl, h.1⟩
    | succ j => exact ih h.2 (by simpa using is)
end

/-- The bodies that a section holds, as the Lean linker reads them. -/
def texts (ts : List (List Std.U8)) : List ByteArray := ts.map LinkBytes.bytes

theorem text_eq (ts : List (List Std.U8)) : text ts = CoreLink.putAll CoreLink.Codec.blob.put (texts ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [text_cons, ih, texts, texts, List.map_cons, CoreLink.putAll_cons, blob_size]

/-- What the linker adds around the bodies of the inputs, body by body. -/
structure Around (input : bald_wasm_image_code.Input) (first middle last : List (List Std.U8)) : Prop where
  before : LinkBytes.bytes input.code_prefix.val = text first
  between : LinkBytes.bytes input.code_middle.val = text middle
  after : LinkBytes.bytes input.code_tail.val = text last
  count : input.function_count.val = first.length+middle.length+last.length+input.functions.val.length
  short : ∀ t ∈ first ++ middle ++ last, t.length < 2^32

theorem Rows.short {B : Type} {inst : bald_wasm_image_code.bodies.Bodies B} {b : B} {at_ : Nat} {ks : List Key} {ts : List (List Std.U8)}
    (h : Rows inst b at_ ks ts) : ∀ t ∈ ts, t.length < 2^32 := by
  induction ks generalizing at_ ts with
  | nil => cases ts with | nil => nofun | cons => cases h
  | cons k ks ih =>
    cases ts with | nil => cases h | cons t ts =>
    intro u mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1.1
    · exact ih h.2 u mem

/-- **The section reads as all bodies**, in the order in which layout numbers the functions. -/
theorem contents_read {input : bald_wasm_image_code.Input} {base : Std.Usize} {c : ByteArray} (contents : Contents input base c)
    {first middle last} (around : Around input first middle last) :
    ∃ ts us padded, bald_wasm_image_code.padding input.patcher = ok padded ∧
      WasmLink.Tables.codeSection.get c = .ok (texts (first ++ ts ++ middle ++ us ++ last)).toArray ∧
      (∃ at_, Rows natives (host input padded base) at_ (input.functions.val.take input.signature_prefix.val) ts) ∧
      ∃ at_, Rows natives (host input padded base) at_ (input.functions.val.drop input.signature_prefix.val) us := by
  obtain ⟨ts, us, padded, hp, c_, _, rows1, rows2⟩ := contents
  refine ⟨ts, us, padded, hp, ?_, ⟨_, rows1⟩, _, rows2⟩
  have count : input.function_count.val = (texts (first ++ ts ++ middle ++ us ++ last)).length := by
    have one := rows1.length
    have two := rows2.length
    have := around.count
    simp only [texts, List.length_map, List.length_append, List.length_take, List.length_drop] at *
    omega
  have small := input.function_count.hBounds
  have := WasmLink.Meaning.code_section (bodies := texts (first ++ ts ++ middle ++ us ++ last)) (by rw [← count]; exact small) (by
    intro x mem
    obtain ⟨t, mem, rfl⟩ := List.mem_map.mp mem
    replace mem : t ∈ first ++ ts ++ middle ++ us ++ last := by assumption
    rw [LinkBytes.bytes_size]
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · rcases List.mem_append.mp mem with mem | mem
          · exact around.short t (List.mem_append_left _ (List.mem_append_left _ mem))
          · exact rows1.short t mem
        · exact around.short t (List.mem_append_left _ (List.mem_append_right _ mem))
      · exact rows2.short t mem
    · exact around.short t (List.mem_append_right _ mem))
  rw [← this, c_, around.before, around.between, around.after, count, ← text_eq]
  simp only [text_append, ByteArray.append_assoc]

/-! ### The room of each body -/

private theorem empty_cut {P T : Type} (pred : core.ops.function.FnMut P T Bool) {s : Slice T} {p : P} {r} (none_ : s.val = [])
    (run : core.slice.Slice.partition_point pred s p = ok r) : r = 0#usize := by
  unfold core.slice.Slice.partition_point core.slice.Slice.partition_point.search at run
  have len : s.val.length = 0 := by rw [none_]; rfl
  simp only [len] at run
  simp at run
  exact UScalar.eq_of_val_eq (by rw [← run]; simp)

open bald_wasm_image_code in
private theorem coordinate {start : Std.U32} {none_ : Slice (Std.Usize × Std.I64)} {n : Std.I64} {r} (empty : none_.val = [])
    (low : 0 ≤ n.val ∧ n.val < 2^32) (run : bald_wasm_compress.compress.address start none_ n = ok (.Ok r)) : (r.val : Int) = start.val+n.val := by
  unfold bald_wasm_compress.compress.address bald_wasm_compress.compress.coordinate at run
  unbind run with r', hr
  unbind hr with gone, hg
  have gone_ : gone = 0#i64 := by
    split at hg
    · exact (same hg).symm
    · unbind hg with p, hp
      cases empty_cut _ empty hp
      unbind hg with o, ho
      have o_ : o = none := by
        rw [lifted ho]
        have := Std.Usize.checked_sub_bv_spec 0#usize 1#usize
        cases h : Std.Usize.checked_sub 0#usize 1#usize with
        | none => rfl
        | some x => rw [h] at this; simp at this
      subst o_
      exact (same hg).symm
  subst gone_
  unbind hr with i, hi
  unbind hr with i1, hi1
  unbind hr with i2, hi2
  unbind hr with i3, hi3
  unbind hr with i4, hi4
  have start_ := start.hBounds
  have i_ : i.val = start.val := by rw [lifted hi]; simp
  have i1_ : i1.val = n.val := by rw [lifted hi1]; simp
  have i3_ : i3.val = 0 := by rw [lifted hi3]; rfl
  have small : (start.val : Int) < 2^32 := by exact_mod_cast start_
  have i2_ := WasmPatch.plus_ok (x := i) (y := i1) (z := i2) (by constructor <;> omega) (by constructor <;> omega) (by first | exact .inl hi2 | exact .inr hi2)
  have i4_ := WasmPatch.minus_ok (x := i2) (y := i3) (z := i4) (by constructor <;> omega) (by constructor <;> omega) (by first | exact .inl hi4 | exact .inr hi4)
  obtain ⟨r'', run', fits, _⟩ := Straight.result (core.convert.num.TryFromU64I128.try_from.step_spec i4)
  cases same (run'.symm.trans hr)
  obtain ⟨y, rfl, y_⟩ := fits (by constructor; omega; scalar_tac)
  simp [core.result.Result.Insts.AnyhowContext.context] at run
  rw [← run, y_]; omega

open bald_wasm_image_code in
private theorem no_holes {table} {k : Key} {v} (run : bald_wasm_compress.compress.locations.Locations.get (.Simple table) k = ok (some v)) :
    v.removed.val = [] := by
  unfold bald_wasm_compress.compress.locations.Locations.get at run
  dsimp only at run
  unbind run with o, ho
  cases o with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual] at run
  | some row =>
  simp only [core.option.Try.branch, bind_ok] at run
  unbind run with o1, h1
  cases o1 with
  | none => simp [core.option.FromResidual.from_residual] at run
  | some x =>
  simp only [bind_ok] at run
  unbind run with s, hs
  have s_ : s.val = [] := by rw [lifted hs]; simp [Std.Array.empty]
  unfold core.bool.Bool.then_some at run
  split at run
  · have := Option.some.inj (same run)
    rw [← this]; exact s_
  · simp at run

open bald_wasm_image_code in
/-- Without fields of their own length and without room for later edits, a body has the place of its size. -/
theorem tight {n : Native} {oi ci : Std.Usize} {r} {table} (plain : n.code_offsets = .Simple table) (none_ : n.padded.val = [])
    (bits : 2^34 ≤ Std.Usize.max) (low : n.base.val < 2^32)
    {s size} (hs : bald_wasm_image_code.bald_wasm_patch.Patcher.code n.patcher oi ci = ok s)
    (hz : bald_wasm_image_code.bald_wasm_patch.PatchSource.size s = ok size) (few : size.val < 2^32)
    (run : natives.range n (oi, ci) = ok (.Ok r)) : r.end.val = r.start.val+size.val := by
  change Native.Insts.Bald_wasm_image_codeBodiesBodies.range n (oi, ci) = _ at run
  unfold Native.Insts.Bald_wasm_image_codeBodiesBodies.range at run
  unbind run with v, hv
  unbind run with v', hc
  rcases context_ok _ hc with ⟨v, rfl, rfl⟩ | rfl
  rotate_left
  · simp [residual] at run
  rw [plain] at hv
  have holes := no_holes hv
  simp only [branch_ok, bind_ok] at run
  unbind run with s', hs'
  cases same (hs.symm.trans hs')
  unbind run with size', hz'
  cases same (hz.symm.trans hz')
  unbind run with i, hi
  unbind run with start, hst
  unbind run with o1, ho
  unbind run with q, hq
  have q_ : q = false := by
    have : o1 = none := by
      have d : (alloc.vec.Vec.deref n.padded).val = [] := (Slice.from_val _ _).trans none_
      change ok (alloc.vec.Vec.deref n.padded).val[oi.val]? = _ at ho
      rw [d] at ho
      simpa [eq_comm] using ho
    subst this
    simpa [core.option.PartialEqOption.eq, eq_comm] using hq
  subst q_
  simp only [Bool.false_eq_true, ite_false] at run
  unbind run with i1, hi1
  unbind run with r1, hr1
  cases r1 with
  | Err e => simp [residual] at run
  | Ok e =>
  simp only [branch_ok, bind_ok] at run
  have i_ : i.val = v.start.val := by rw [lifted hi]; exact wide _
  have small := v.start.hBounds
  have small : v.start.val < 2^32 := small
  have i1_ : i1.val = size.val := by
    rw [lifted hi1, UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
  have e_ := coordinate holes (by rw [i1_]; omega) hr1
  have start_ := plus (by first | exact .inl hst | exact .inr hst) (by omega)
  unbind run with r2, h2
  obtain ⟨r2', run2, fits, _⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec e)
  cases same (run2.symm.trans h2)
  obtain ⟨y, rfl, y_⟩ := fits (by omega)
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok y : core.result.Result Std.Usize core.num.error.TryFromIntError)
    = ok (.Continue y) from rfl] at run
  simp only [bind_ok] at run
  unbind run with stop, hstop
  have stop_ := plus (by first | exact .inl hstop | exact .inr hstop) (by omega)
  have := same run
  cases this
  show stop.val = start.val+size.val
  omega

omit [bald_wasm_patch.Calls σ] in
theorem code_patcher {p : bald_wasm_patch.Patcher} {oi ci s} (h : bald_wasm_patch.Patcher.code p oi ci = ok s) : s.patcher = p := by
  unfold bald_wasm_patch.Patcher.code at h
  unbind h with v, hv
  unbind h with o, ho
  unbind h with c, hc
  rw [← same h]

theorem read_bytes (l : List Std.U8) : (LinkBytes.bytes l).toList = WasmField.bytes l := by
  rw [WasmLink.Meaning.toList_data]
  unfold LinkBytes.bytes WasmField.bytes
  rw [show (l.map LinkBytes.raw).toByteArray.data.toList = l.map LinkBytes.raw by simp]
  apply List.map_congr_left
  intro b _
  exact LinkBytes.raw_ofNat b b.val rfl

section
variable {patcher : bald_wasm_image_code.bald_wasm_patch.Patcher → bald_wasm_patch.Patcher}
  {source : bald_wasm_image_code.bald_wasm_patch.PatchSource → bald_wasm_patch.PatchSource}
  {offsets : bald_wasm_image_code.bald_wasm_compress.compress.locations.Locations →
    bald_wasm_patch.bald_wasm_compress.compress.locations.Locations}

/-- What fills the place of a function is the body that the patcher writes for it. -/
theorem body_from (linked : Linked patcher source offsets) (l : Lengths) {n : bald_wasm_image_code.Native} {oi ci : Std.Usize} {place : Nat}
    {t : List Std.U8} {table} (plain : n.code_offsets = .Simple table) (none_ : n.padded.val = []) (bits : 2^34 ≤ Std.Usize.max)
    (low : n.base.val < 2^32) (whole : bald_wasm_image_code.Native.names_segments n (oi, ci) = ok false)
    (body : Body natives n (oi, ci) place t) :
    ∃ s x x', bald_wasm_patch.Patcher.code (patcher n.patcher) oi ci = ok s ∧ bald_wasm_patch.PatchSource.write s (offsets n.code_offsets) x = ok (.Ok (), x') ∧
      x'.val = t := by
  obtain ⟨small, ⟨r, hr, start_, end_⟩, s, t', len, t_, run⟩ := body
  rcases native_write run with ⟨no, _⟩ | ⟨_, src, size, hs, hz, ⟨_, no, _⟩ | ⟨le, x, x', r', t'', x_, hw, join, rest⟩⟩
  · rw [whole] at no; simp at no
  · cases no
  have room := tight plain none_ bits low hs hz (by omega) hr
  have x_len : x'.val.length = size.val := by
    rw [l.write _ _ _ _ _ hw, x_, List.length_take]; omega
  have t''_ : t''.val = x'.val := by
    rw [join x_len, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rcases rest with ⟨_, no, _⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨_, _, more⟩⟩
  · cases no
  · exact ⟨source src, x, x', linked.code _ _ _ _ hs, linked.write _ _ _ _ _ hw, by rw [← t''_, t_]⟩
  · rw [t''_, x_len] at more; omega

/-- What is known of function `i` of file `f`, whose number is `n`. All but `read` and `number` is in the files or for the type section. -/
structure Known (p : bald_wasm_patch.Patcher) (object : Nat → Nat) (link : WasmLink.Meaning.Link) (out : WasmLink.Module) (im : WasmLink.Meaning.Image)
    (used : Nat → WasmLink.Fixup → Prop) (first middle signatures : Nat) (keys : List Key) (f i n : Nat) : Prop where
  file : ∃ o g type fixups, link.files[f]? = some o ∧ link.keeps f (.func i) = true ∧
    WasmLink.Meaning.defined? o.module WasmLink.Meaning.isFunc o.module.functions i = some g ∧
    WasmLink.Meaning.defined? o.module WasmLink.Meaning.isFunc o.code i = some fixups ∧ WasmLink.Meaning.typeAt o.module g.type = some type ∧
    (∀ h, WasmLink.Meaning.defined? out WasmLink.Meaning.isFunc out.functions n = some h → WasmLink.Meaning.typeAt out h.type = some type) ∧
    ∃ (j : Nat) (oi ci : Std.Usize), keys[j]? = some (oi, ci) ∧
      -- The number that layout gives a function: those before it are imported, or the linker's own, or other functions of the inputs.
      n = (WasmLink.Meaning.importsOf out WasmLink.Meaning.isFunc).size+(if j < signatures then first+j else first+middle+j) ∧
      ∀ s, bald_wasm_patch.Patcher.code p oi ci = ok s → WasmField.bytes s.chunk.bytes.val = g.body.toList ∧
        WasmPatch.Read p object link im used f s.owner s.chunk none fixups.toList

/-- **Code.** If Bald's section reads as the bodies of the module, then each kept function of an input has its number, its type and the body
that the claim asks for. -/
theorem code_placed (linked : Linked patcher source offsets) (l : Lengths) {input : bald_wasm_image_code.Input} {base : Std.Usize} {c : ByteArray}
    (contents : Contents input base c) {first middle last} (around : Around input first middle last) {table}
    (plain : input.code_offsets = .Simple table) (none_ : ∀ v, bald_wasm_image_code.padding input.patcher = ok v → v.val = [])
    (bits : 2^34 ≤ Std.Usize.max) (low : base.val < 2^32)
    (whole : ∀ padded k, bald_wasm_image_code.Native.names_segments (host input padded base) k = ok false)
    {object : Nat → Nat} {link : WasmLink.Meaning.Link} {out : WasmLink.Module} {im : WasmLink.Meaning.Image} {used : Nat → WasmLink.Fixup → Prop}
    (laid : WasmPatch.Laid (patcher input.patcher) object link out im used)
    (read : WasmLink.Tables.codeSection.get c = .ok (out.functions.map (·.body))) {f i n : Nat}
    (known : Known (patcher input.patcher) object link out im used first.length middle.length input.signature_prefix.val input.functions.val f i n) :
    link.Placed out im n (.func f i) := by
  obtain ⟨o, g, type, fixups, file, keep, given, fields, type_, same_, j, oi, ci, key_, n_, chunk⟩ := known.file
  obtain ⟨ts, us, padded, hp, reads, ⟨_, rows1⟩, _, rows2⟩ := contents_read contents around
  have bodies := Except.ok.inj (read.symm.trans reads)
  have found : ∃ t place, Body natives (host input padded base) (oi, ci) place t ∧
      (first ++ ts ++ middle ++ us ++ last)[if j < input.signature_prefix.val then first.length+j else first.length+middle.length+j]? = some t := by
    have inside := (List.getElem?_eq_some_iff.mp key_).1
    have one := rows1.length
    have two := rows2.length
    rw [List.length_take] at one
    rw [List.length_drop] at two
    by_cases early : j < input.signature_prefix.val
    · obtain ⟨t, place, is, body⟩ := rows1.get (j := j) (k := (oi, ci)) (by rw [List.getElem?_take_of_lt early]; exact key_)
      refine ⟨t, place, body, ?_⟩
      have := (List.getElem?_eq_some_iff.mp is).1
      rw [ite_eq_left early, List.append_assoc, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega), Nat.add_sub_cancel_left]
      exact is
    · obtain ⟨t, place, is, body⟩ := rows2.get (j := j-input.signature_prefix.val) (k := (oi, ci))
        (by rw [List.getElem?_drop, show input.signature_prefix.val+(j-input.signature_prefix.val) = j by omega]; exact key_)
      refine ⟨t, place, body, ?_⟩
      have := (List.getElem?_eq_some_iff.mp is).1
      rw [ite_eq_right early, List.append_assoc, List.getElem?_append_right (by simp only [List.length_append]; omega),
        List.getElem?_append_left (by simp only [List.length_append]; omega)]
      rw [← is]; congr 1; simp only [List.length_append]; omega
  obtain ⟨t, place, body, is⟩ := found
  generalize (if j < input.signature_prefix.val then first.length+j else first.length+middle.length+j) = k at n_ is
  obtain ⟨h, h_, body_⟩ : ∃ h, out.functions[k]? = some h ∧ h.body = LinkBytes.bytes t := by
    have := congrArg (·[k]?) bodies
    simp only [texts, Array.getElem?_map, List.getElem?_toArray, List.getElem?_map, is, Option.map_some] at this
    exact Option.map_eq_some_iff.mp this
  have output : WasmLink.Meaning.defined? out WasmLink.Meaning.isFunc out.functions n = some h := by
    unfold WasmLink.Meaning.defined?
    simp only [n_]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact h_
  obtain ⟨s, x, x', hs, hw, x_⟩ := body_from linked l plain (none_ _ hp) bits low (whole padded _) body
  obtain ⟨text_, chunk⟩ := chunk s hs
  have done := WasmPatch.write_ok laid (code_patcher hs) chunk hw
  rw [text_, x_, ← read_bytes, ← body_] at done
  exact WasmLink.Meaning.func_placed file keep given fields type_ output (same_ h output) done

#print axioms code_placed

end

end WasmBody
