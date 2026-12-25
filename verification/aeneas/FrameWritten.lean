import FrameFields
import FramePc

/-! What `render` of `bald-output-eh-record` writes for a CIE and for an FDE with any number of relocations, in every kind of output. -/
open Aeneas Aeneas.Std Result bald_output_eh_record
open LinkLayout FrameField
open FrameWriter (Static Here Ready fields relas after rest render_exact row)
open FrameFields
namespace FrameWritten
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The relocation `y` is row `k` of its section and lies in the record. -/
def Row (s : InputFrames (σ := σ)) (frag : bald_layout_script_types.Frag) (k : Nat) (y : bald_elf_abi.Rela) : Prop :=
  (FrameTake.held (relas s))[k]? = some y ∧ frag.in_off.val ≤ y.r_offset.val ∧ y.r_offset.val < frag.in_off.val+frag.len.val

/-- Each relocation of the record does what the plan says. The plan counts the rows of the section. -/
def Planned (c : FragContext (σ := σ)) (record : Std.Usize) (frag : bald_layout_script_types.Frag) (s : InputFrames (σ := σ)) (raw : Slice Std.U8)
    (place : Std.U64) (what : Plan) : Prop :=
  ∀ k y, Row s frag k y → match what k with
    | none => y.rtype = ok 0#u32
    | some (kind,at_,symbol,addend) => Names (fields false c record frag s raw place (relas s)) y kind at_ symbol addend

/-- No two relocations of the record store at the same place. -/
def Alone (s : InputFrames (σ := σ)) (frag : bald_layout_script_types.Frag) (what : Plan) : Prop :=
  ∀ i j x y, i < j → Row s frag i x → Row s frag j y → ∀ k at_ s a k' at' s' a', what i = some (k,at_,s,a) → what j = some (k',at',s',a') →
    at_.val+(width k).val ≤ at'.val ∨ at'.val+(width k').val ≤ at_.val

/-- The address of a field in the output. -/
def spotAt (place : Std.U64) (at_ : Std.Usize) : Std.U64 := core.num.U64.wrapping_add place (UScalar.cast .U64 at_)

/-- The record `out` at `place` has the bytes of `raw`, with the value of each relocation in its field. Nothing is said of the bytes that `free` names. -/
structure Wrote (s : InputFrames (σ := σ)) (frag : bald_layout_script_types.Frag) (place : Std.U64) (what : Plan) (free : Nat → Prop) (raw out : List Std.U8) : Prop where
  length : out.length = raw.length
  field : ∀ i y, Row s frag i y → ∀ k at_ s a, what i = some (k,at_,s,a) → ∃ g rel, form k = some (g,rel) ∧ g.admit (expression rel s a (spotAt place at_)) ∧
    Stub.unsigned ((out.drop at_.val).take (width k).val) = g.bits (expression rel s a (spotAt place at_))
  other : ∀ q, ¬free q → (∀ i y, Row s frag i y → ∀ k at_ s a, what i = some (k,at_,s,a) → ¬(at_.val ≤ q ∧ q < at_.val+(width k).val)) → out[q]? = raw[q]?

/-- What the relocations of a record do, before `render` finishes it. -/
theorem stored (linked : Stored σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag}
    {collect : Bool} {record : Std.Usize} {frag : bald_layout_script_types.Frag} (at_ : frags.val[record.val]? = some frag)
    {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : Here false c frag s raw place)
    (plain : ∀ k, frag.kind = .Cie k → k = 0#u32) {what : Plan} (planned : Planned c record frag s raw place what) (alone : Alone s frag what)
    (w : Renderer (σ := σ) false false false) (out : Slice Std.U8) (ready : Ready c frags collect w) (size : out.val.length = raw.val.length) :
    ∃ (w' : Renderer (σ := σ) false false false) (r : bald_reloc_records.Relocations) (cursor : bald_output_eh_record.bald_eh_frame_runs.relocs.Cursor)
      (q : core.result.Result Unit Halt) (o : Std.U32 × Option bald_output_eh_record.bald_output_eh_reloc.Field) (out' : Slice Std.U8), w'.written = w.written ∧
      out'.val.length = raw.val.length ∧ (∀ e, q = .Err e → ∃ x, e = .Failed x) ∧
      (q = .Ok () → Ready (E := false) c frags collect { w' with cursor := cursor, last_kind := o } ∧ Wrote s frag place what (fun _ => False) raw.val out'.val ∧
        Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = after frag s c place r w' o cursor out') ∧
      ∀ e, q = .Err e → ∃ w'', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (.Err e,w'',out') := by
  have len : raw.val.length = frag.len.val := by
    rw [here.raw,List.length_take,List.length_drop]; have := here.inside; omega
  obtain ⟨w',r,cursor,n,first,ready',entered,written,good,count,isN,same,all,run⟩ := render_exact linked.toLinked ready at_ here plain out
  -- The rows of the record.
  have mine (i : Nat) (lt : i < n.val) : ∃ y, (FrameTake.held r)[i]? = some y ∧ Row s frag (first+i) y := by
    have get : (FrameTake.held r)[i]? = some ((FrameTake.held r)[i]'(by omega)) := List.getElem?_eq_getElem _
    have was := (same i lt).symm.trans get
    exact ⟨_,get,was,(all _ _ was).mp ⟨by omega,by omega⟩⟩
  have back (k : Nat) (y : bald_elf_abi.Rela) (h : Row s frag k y) : ∃ i < n.val, k = first+i := by
    have := (all k y h.1).mpr h.2
    exact ⟨k-first,by omega,by omega⟩
  have follows : Follows (fields false c record frag s raw place r) n.val (fun i => what (first+i)) := by
    intro i lt
    obtain ⟨y,get,row_⟩ := mine i.val lt
    refine ⟨y,(FrameTake.rows r).at_ i _ get,?_⟩
    have := planned _ y row_
    show match what (first+i.val) with | none => _ | some (k,at_,s,a) => _
    cases plan : what (first+i.val) with
    | none => simpa only [plan] using this
    | some x =>
      obtain ⟨k,p,s',a⟩ := x
      simp only [plan] at this
      exact ⟨this.kind,this.relative,this.inside,this.known⟩
  have apart : Apart n.val (fun i => what (first+i)) := by
    intro i j lt upto k p s1 a k' p' s2 a' h h'
    obtain ⟨x,_,rx⟩ := mine i (by omega)
    obtain ⟨y,_,ry⟩ := mine j upto
    exact alone _ _ x y (by omega) rx ry _ _ _ _ _ _ _ _ h h'
  obtain ⟨q,v,out',ran,size',bad,held⟩ := relocated linked (f := fields false c record frag s raw place r) ⟨fixed.arch,here.machine,rfl⟩ follows apart
    (raw := raw) (by change _ = raw.val.length; rfl) (by change raw.val.length+8 < 2^64; have := frag.len.hBounds; rw [len]; scalar_tac)
    { fields := fields false c record frag s raw place r, last_kind := w'.last_kind } ⟨rfl,ready'.kind⟩ out size
  refine ⟨w',r,cursor,q,v.last_kind,out',written,size',bad,fun h =>
    ⟨⟨ready'.context,ready'.frags,ready'.collect,fun t h => ?_,(held h).1.2⟩,⟨size',?_,?_⟩,?_⟩,?_⟩
  · have h : w'.section = some t := h
    rw [entered] at h
    obtain rfl := Option.some.inj h
    exact ⟨here.opened,good⟩
  · intro k y ry k' p s1 a plan
    obtain ⟨i,lt,rfl⟩ := back k y ry
    exact (held h).2.field i lt _ _ _ _ plan
  · intro b _ none_
    refine (held h).2.other b fun i lt k p s1 a plan => ?_
    obtain ⟨y,_,ry⟩ := mine i lt
    exact none_ _ y ry _ _ _ _ plan
  · subst h
    rw [run,rest,ran]
    simp only [bind_ok,uncurry_apply_pair]
  · rintro e rfl
    rw [run,rest,ran]
    simp only [bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl⟩

/-- **`render` of a CIE**: its input's bytes with the value of each relocation, such as that of the personality routine. -/
theorem cie_written (linked : Stored σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag}
    {collect : Bool} {record : Std.Usize} {frag : bald_layout_script_types.Frag} (at_ : frags.val[record.val]? = some frag)
    {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : Here false c frag s raw place) (kind : frag.kind = .Cie 0#u32)
    {what : Plan} (planned : Planned c record frag s raw place what) (alone : Alone s frag what)
    (w : Renderer (σ := σ) false false false) (out : Slice Std.U8) (ready : Ready c frags collect w) (size : out.val.length = raw.val.length) :
    ∃ q w' out', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (q,w',out') ∧ out'.val.length = raw.val.length ∧
      (∀ e, q = .Err e → ∃ x, e = .Failed x) ∧
      (q = .Ok () → Ready c frags collect w' ∧ Wrote s frag place what (fun _ => False) raw.val out'.val ∧ w'.written = w.written) := by
  obtain ⟨w',r,cursor,q,o,out',written,size',bad,good,wrong⟩ := stored linked fixed at_ here
    (fun k h => by rw [kind] at h; cases h; rfl) planned alone w out ready size
  cases q with
  | Err e =>
    obtain ⟨w'',run⟩ := wrong e rfl
    exact ⟨_,_,_,run,size',bad,fun h => by cases h⟩
  | Ok u =>
    obtain ⟨ready',wrote,run⟩ := good rfl
    refine ⟨.Ok (),{ w' with cursor := cursor, last_kind := o },out',by rw [run]; simp only [after,kind],size',bad,fun _ => ⟨ready',wrote,written⟩⟩

/-- What an FDE holds: its input's bytes with the value of each relocation, and the distance back to its CIE. -/
structure Described (s : InputFrames (σ := σ)) (frag : bald_layout_script_types.Frag) (place : Std.U64) (what : Plan) (back : Std.U32) (raw out : List Std.U8) : Prop where
  wrote : Wrote s frag place what (fun q => 4 ≤ q ∧ q < 8) raw out
  points : (out.drop 4).take 4 = (LeFields.bytes back).val

omit [Calls σ] in
theorem linking {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan} {raw : List Std.U8} {out : Slice Std.U8}
    (wrote : Wrote s frag place what (fun _ => False) raw out.val) (long_ : 8 ≤ raw.length)
    (behind : ∀ i y, Row s frag i y → ∀ k at_ s a, what i = some (k,at_,s,a) → 8 ≤ at_.val) (back : Std.U32) :
    ∃ done_ : Slice Std.U8, _root_.bald_eh_frame_runs.stores.link false out back = ok done_ ∧ Described s frag place what back raw done_.val := by
  obtain ⟨done_,run,is⟩ := FrameStores.word_exact false out 4#usize back (by rw [wrote.length]; exact long_)
  have four := LeFields.bytes_length back
  have is : done_.val = out.val.setSlice! 4 (LeFields.bytes back).val := is
  have size := wrote.length
  have others : ∀ q, ¬(4 ≤ q ∧ q < 8) → done_.val[q]? = out.val[q]? := by
    intro q free
    rw [is]
    simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take,four]
    grind
  have len : done_.val.length = out.val.length := by rw [is]; simp
  refine ⟨done_,by simpa only [_root_.bald_eh_frame_runs.stores.link] using run,⟨by rw [len,size],fun i y ry k p s' a plan => ?_,fun q free none_ => ?_⟩,?_⟩
  · obtain ⟨g,rel,isForm,admits,value⟩ := wrote.field i y ry k p s' a plan
    refine ⟨g,rel,isForm,admits,?_⟩
    have := behind i y ry k p s' a plan
    rw [show (done_.val.drop p.val).take (width k).val = (out.val.drop p.val).take (width k).val from ?_]
    · exact value
    · refine List.ext_getElem? fun n => ?_
      simp only [List.getElem?_take,List.getElem?_drop]
      split
      · exact others _ (by omega)
      · rfl
  · rw [others q free]
    exact wrote.other q id none_
  · refine List.ext_getElem? fun n => ?_
    rw [is]
    simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take,four]
    grind

/-- **`render` of an FDE**: its input's bytes with the value of each relocation, such as those of its code and of its exception table, and the distance to its
CIE. The table gets one row with the code address that the Lean linker reads there. -/
theorem fde_written (linked : Stored σ) {c : FragContext (σ := σ)} (fixed : Static c) {frags : Slice bald_layout_script_types.Frag}
    {collect : Bool} {record : Std.Usize} {frag : bald_layout_script_types.Frag} (at_ : frags.val[record.val]? = some frag)
    {s : InputFrames (σ := σ)} {raw : Slice Std.U8} {place : Std.U64} (here : Here false c frag s raw place)
    {cie : bald_layout_script_types.EhFrameFragmentId} {enc : Std.U8} (kind : frag.kind = .Fde cie enc) {g : bald_layout_script_types.Frag}
    (owner : c.layout.eh.frags.val[cie.val]? = some g) {what : Plan} (planned : Planned c record frag s raw place what) (alone : Alone s frag what)
    (behind : ∀ i y, Row s frag i y → ∀ k at_ s a, what i = some (k,at_,s,a) → 8 ≤ at_.val)
    {cieAddr : Std.U64} (isCie : cieAddr.val = c.osec.addr.val+c.layout.eh.base.val+g.out_off.val) {back : Std.U32}
    (points : _root_.bald_output_eh_reloc.cie_pointer place cieAddr = ok (some back)) (room : place.val+8 < 2^64)
    {start : Std.U64} {size n : Nat} (bytes_ : SystemLink.Frames.pointerSize .x86 enc.val = some n) (long_ : 8+2*n ≤ raw.val.length)
    (reads : ∀ out, Described s frag place what back raw.val out →
      SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) enc.val 0 (place.val+8) = .ok start.val ∧
      SystemLink.Frames.extent (LinkBytes.bytes (out.drop 8)) enc.val 0 = .ok size)
    (w : Renderer (σ := σ) false false false) (out : Slice Std.U8) (ready : Ready c frags collect w) (len : out.val.length = raw.val.length)
    (space : w.written.fdes.val.length < Std.Usize.max) :
    ∃ q w' out', Renderer.Insts.Bald_eh_frame_runsRenderHalt.render w record out = ok (q,w',out') ∧ out'.val.length = raw.val.length ∧
      (∀ e, q = .Err e → ∃ x, e = .Failed x) ∧
      (q = .Ok () → Ready c frags collect w' ∧ Described s frag place what back raw.val out'.val ∧
        w'.written.fdes.val = w.written.fdes.val ++ row collect size start place) := by
  obtain ⟨w',r,cursor,q,o,out',written,size',bad,good,wrong⟩ := stored linked fixed at_ here
    (fun k h => by rw [kind] at h; cases h) planned alone w out ready len
  cases q with
  | Err e =>
    obtain ⟨w'',run⟩ := wrong e rfl
    exact ⟨_,_,_,run,size',bad,fun h => by cases h⟩
  | Ok u =>
    obtain ⟨ready',wrote,run⟩ := good rfl
    obtain ⟨done_,link_,described⟩ := linking wrote (by omega) behind back
    have doneLen := described.wrote.length
    obtain ⟨tail,_,isTail⟩ := FrameFinish.tail_from done_ (by omega)
    obtain ⟨a,isA⟩ : ∃ a : Std.U64, a.val = place.val+8 := ⟨⟨BitVec.ofNat 64 (place.val+8)⟩,Nat.mod_eq_of_lt room⟩
    obtain ⟨first,second⟩ := reads _ described
    rw [← isTail] at first second
    rw [← isA] at first
    obtain ⟨pc,decode,isPc⟩ := FramePc.decodes tail enc a _ _ n first second bytes_ (by rw [isTail,List.length_drop]; omega)
    obtain rfl : pc = start := UScalar.eq_of_val_eq isPc
    have loc := FrameFinish.location_exact linked.toLinked { obj := s.obj, relas := r, frag, pc_enc := enc, addr := place, copied := true } done_ tail
      (by omega) isTail a isA decode
    obtain ⟨fdes,finish,isFdes⟩ := FrameFinish.finish_exact linked.toLinked { obj := s.obj, relas := r, frag, pc_enc := enc, addr := place, copied := true } c
      (UScalar.cast .Usize cie) w'.collect_fdes w'.written out' done_ fixed.arch fixed.kept fixed.alone
      (by rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)]; exact owner) isCie points link_ loc (by rw [written]; exact space)
    have gave : after frag s c place r w' o cursor out' =
        ok (.Ok (),{ w' with written := { w'.written with fdes := fdes }, cursor := cursor, last_kind := o },done_) := by
      simp only [after,kind,finish,bind_ok,uncurry_apply_pair]
    refine ⟨_,_,_,run.trans gave,doneLen,(fun _ h => by cases h),fun _ => ⟨⟨ready'.context,ready'.frags,ready'.collect,ready'.section_,ready'.kind⟩,described,?_⟩⟩
    have collects : w'.collect_fdes = collect := ready'.collect
    rw [isFdes,written,collects,row]
    by_cases zero : size = 0 <;> cases collect <;> simp [zero]

omit [Calls σ] in
/-- **The Lean linker reads back the address of the code** in the encoding of all usual compilers, `DW_EH_PE_pcrel | DW_EH_PE_sdata4`, and the size that the
input has. This is what `fde_written` asks for. -/
theorem reads_code {s : InputFrames (σ := σ)} {frag : bald_layout_script_types.Frag} {place : Std.U64} {what : Plan} {back : Std.U32} {raw : List Std.U8}
    {i : Nat} {y : bald_elf_abi.Rela} (code : Row s frag i y) {symbol : Std.U64} {addend : Std.I64} (stores : what i = some (.Pc32,8#usize,symbol,addend))
    (room : place.val+8 < 2^64) (long_ : 16 ≤ raw.length)
    (untouched : ∀ i y, Row s frag i y → ∀ k at_ s a, what i = some (k,at_,s,a) → at_.val+(width k).val ≤ 12 ∨ 16 ≤ at_.val)
    {start : Std.U64} (isStart : (start.val : Int) = ((symbol.val : Int)+addend.val) % 2^64) :
    ∀ out, Described s frag place what back raw out →
      SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) 0x1b 0 (place.val+8) = .ok start.val ∧
      SystemLink.Frames.extent (LinkBytes.bytes (out.drop 8)) 0x1b 0 = .ok (Stub.unsigned ((raw.drop 12).take 4)) := by
  intro out d
  have size := d.wrote.length
  obtain ⟨g,rel,isForm,admits,value⟩ := d.wrote.field i y code _ _ _ _ stores
  cases isForm
  have spot : (spotAt place 8#usize).val = place.val+8 := by
    have eight : (UScalar.cast .U64 8#usize : Std.U64).val = 8 := by simp
    unfold spotAt
    rw [core.num.U64.wrapping_add_val_eq,eight]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have first : Relr.Elf.number (LinkBytes.bytes (out.drop 8)) 0 4 = Form.signed.bits (expression true symbol addend (spotAt place 8#usize)) := by
    rw [LinkFields.number_unsigned _ _ _ (by rw [List.length_drop]; omega),Stub.field,List.drop_drop]
    exact value
  have second : Relr.Elf.number (LinkBytes.bytes (out.drop 8)) 4 4 = Stub.unsigned ((raw.drop 12).take 4) := by
    rw [LinkFields.number_unsigned _ _ _ (by rw [List.length_drop]; omega),Stub.field,List.drop_drop]
    refine congrArg Stub.unsigned (List.ext_getElem? fun n => ?_)
    simp only [List.getElem?_take,List.getElem?_drop]
    split
    · refine d.wrote.other _ (by omega) fun j z rz k p s' a plan h => ?_
      have := untouched j z rz k p s' a plan
      omega
    · rfl
  refine ⟨?_,congrArg Except.ok second⟩
  generalize wide : Form.signed.bits (expression true symbol addend (spotAt place 8#usize)) = v at first
  have reads : SystemLink.Machine.x86.read (LinkBytes.bytes (out.drop 8)) 0 4 = v := first
  have ran : SystemLink.Frames.address (LinkBytes.bytes (out.drop 8)) 0x1b 0 (place.val+8) =
      .ok (((if 2147483648 ≤ v then v+18446744073709551616-4294967296 else v)+(place.val+8))%18446744073709551616) := by
    by_cases c : 2147483648 ≤ v
    · simp only [SystemLink.Frames.address,SystemLink.Frames.pointerSize,reads,c]; rfl
    · simp only [SystemLink.Frames.address,SystemLink.Frames.pointerSize,reads,c]; rfl
  refine ran.trans (congrArg Except.ok ?_)
  simp only [expression,ite_true,spot] at admits wide
  simp only [Form.admit,signed64,modulus,decide_eq_true_eq] at admits
  have wide : v = (((symbol.val : Int)+addend.val-(place.val+8 : Nat)) % 4294967296).toNat := wide.symm
  have low := start.hBounds
  split <;> split at admits <;> omega

#print axioms cie_written
#print axioms fde_written
#print axioms reads_code
end FrameWritten
