import ContentsHeader
import ReaderRows
import LinkZlibBound
import ParLaws

/-! The parser refuses the contents of a section only if the reference cannot restore them. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf (number)
open Stub (field)
open Relr.Elf.Objects (readInfoAs FileInfo sectionNames sectionCount)
open LinkObjects (bind_read)
open LinkReference.Equivalence (Malformed headerField label packed Restored)
open bald_elf_abi (Shdr)
open bald_input_decompress (Stream compressed_stream)
open bald_input_decompress.sections (Overrides Rewriter Contents)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The reference expands the stream to as many bytes as the header says. -/
def Expands (tag : Nat) (payload : ByteArray) (size : Nat) : Prop :=
  (tag = 1 ∧ ∃ out, LinkZlib.inflate payload size = .ok out) ∨
  (tag = 2 ∧ ∃ out, LinkZstd.inflate payload size = .ok out)

private theorem zlib_size_ok {s : Stream} {out} (expanded : LinkZlib.inflate (bytes s.bytes.val) s.size.val = .ok out) :
    Every (bald_input_decompress.check_zlib_size s.size s.bytes) fun r => ∃ v, r = .Ok v := by
  have bound := LinkZlib.inflate_bound expanded
  rw [bytes_size] at bound
  unfold bald_input_decompress.check_zlib_size
  refine .step fun i1 wide => .step fun i2 most => .step fun i3 more => .either (fun high => ?_) fun _ => .value ⟨_,rfl⟩
  exfalso
  have := s.size.hBounds
  rw [← same more,← same most,← same wide] at high
  change (UScalar.saturating_add (UScalar.saturating_mul (UScalar.cast UScalarTy.U64 s.bytes.len) 1032#u64) 64#u64).val < s.size.val at high
  have added (x : Std.U64) : (UScalar.saturating_add x 64#u64).val = min (UScalar.max .U64) (x.val + 64) := by
    change (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + (64#u64 : Std.U64).val))).toNat = _
    rw [show UScalar.max .U64 = 2^64-1 by rw [UScalar.max]; rfl,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by omega))
  rw [added,UScalar.saturating_mul_val_eq,widened64] at high
  have len : s.bytes.len.val = s.bytes.val.length := rfl
  have most_ : UScalar.max .U64 = 2^64-1 := by rw [UScalar.max]; rfl
  rw [len,most_] at high
  simp at high this
  omega

theorem size_ok {s : Stream} (gnu : s.lld = false) (small : s.size.val ≤ 2^32)
    (good : Expands s.ch_type.val (bytes s.bytes.val) s.size.val) :
    Every (Stream.check_size s) fun r => ∃ v, r = .Ok v := by
  unfold Stream.check_size
  refine .either (fun no => by rw [gnu] at no; cases no) fun _ => .either (fun zlib => ?_) fun _ => ?_
  · obtain ⟨_,out,expanded⟩ | ⟨two,_⟩ := good
    · exact zlib_size_ok (s := s) expanded
    · rw [zlib] at two
      simp [bald_elf_types.ELFCOMPRESS_ZLIB] at two
  · unfold bald_input_decompress.check_size
    refine .step fun _ _ => .step fun limit top => .either (fun high => ?_) fun _ => .value ⟨_,rfl⟩
    have eq : limit = 4294967296#u64 := (same top).symm
    rw [eq] at high
    exact absurd (show 2^32 < s.size.val from high) (Nat.not_lt.mpr small)

theorem branch_fine {α ε : Type} {r : core.result.Result α ε} (h : ∃ v, r = .Ok v) :
    Every (core.result.Result.Insts.CoreOpsTry.branch r) fun cf => ∃ v, cf = .Continue v := by
  obtain ⟨v,rfl⟩ := h
  exact .value ⟨v,rfl⟩

/-- What is known of the stream of a section that the reference can expand. -/
structure Sound (s : Stream) : Prop where
  gnu : s.lld = false
  small : s.size.val ≤ 2^32
  good : Expands s.ch_type.val (bytes s.bytes.val) s.size.val

/-- The decoder fails only for a stream that the reference cannot expand to at most 4 GiB. -/
def Decodes (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ {s e}, Stream.decode (σ := σ) s = ok (.Err e) → ¬Sound s

/-- The decoder that divides a stream among workers fails only if the ordinary one does. -/
theorem eager_fails {s : Stream} {par e} (h : Stream.decode_eager (σ := σ) s par = ok (.Err e)) : Stream.decode (σ := σ) s = ok (.Err e) := by
  unfold Stream.decode_eager at h
  peel h with o _o
  unfold core.option.Option.map_or_else at h
  cases o with
  | none => exact h
  | some _ => cases same h

theorem restore_ok (decodes : Decodes σ) {r : Rewriter (σ := σ)} {par raw x tail legacy}
    (stream : Every (compressed_stream raw x legacy r.inputs.elf32 r.inputs.lld) fun o => ∃ s a, o = .Ok (s,a) ∧ Sound s) :
    Every (Rewriter.restore r par raw x tail legacy) fun o => ∃ v, o = .Ok v := by
  unfold Rewriter.restore
  refine .next stream fun o ⟨s,a,is,sound⟩ => ?_
  subst is
  refine .step fun cf go => ?_
  cases same go
  dsimp only
  refine .step fun pending _ => ?_
  have held := size_ok sound.gnu sound.small sound.good
  have decoded : Every (Stream.decode_eager (σ := σ) s par) fun o => ∃ v, o = .Ok v := by
    intro o run
    cases o with
    | Ok v => exact ⟨v,rfl⟩
    | Err e => exact (decodes (eager_fails run) sound).elim
  repeat' first
    | with_reducible exact .value ⟨_,rfl⟩
    | (with_reducible_and_instances refine .next held fun _ fine => ?_
       refine .next (branch_fine fine) ?_
       rintro _ ⟨_,rfl⟩)
    | (with_reducible_and_instances refine .next decoded fun _ fine => ?_
       refine .next (branch_fine fine) ?_
       rintro _ ⟨_,rfl⟩)
    | with_reducible_and_instances refine .step fun _ _ => ?_
    | with_reducible_and_instances refine .either (fun _ => ?_) (fun _ => ?_)

/-- The parser finds the contents that the reference looks at. -/
theorem data_ok {d : Slice Std.U8} {l : Slice Shdr} {i : Std.Usize} {nm : Str} {x : Shdr} {s : Relr.Elf.Objects.Section} {nm'}
    (at_ : l.val[i.val]? = some x) (some_ : x.sh_type.val ≠ 0) (kind : x.sh_type.val = s.kind) (start : x.sh_offset.val = s.start)
    (size : x.sh_size.val = s.size) (inside : s.kind = 0 ∨ s.kind = 8 ∨ s.start + s.size ≤ d.val.length) :
    Every (bald_input_decompress.section_data d l i nm) fun r => ∃ raw, r = .Ok raw ∧ bytes raw.val = (LinkReference.Equivalence.filled (bytes d.val) s nm').data := by
  unfold bald_input_decompress.section_data
  dsimp only
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine .either (fun high => ?_) fun _ => .step fun y index => ?_
  · exact absurd lt (by have : l.len.val ≤ i.val := high; simpa using this)
  cases (at_ok index).symm.trans at_
  refine .either (fun none_ => ?_) fun no => .step fun o cut => ?_
  · refine .step fun e empty => .value ⟨e,rfl,?_⟩
    have : s.kind = 8 := by rw [← kind,none_]; simp [bald_elf_types.SHT_NOBITS]
    rw [← same empty]
    simp [LinkReference.Equivalence.filled,this,Std.Array.empty,Array.to_slice]
  · have not8 : s.kind ≠ 8 := fun e => no (UScalar.eq_of_val_eq (by rw [kind,e]; simp [bald_elf_types.SHT_NOBITS]))
    have not0 : s.kind ≠ 0 := by rw [← kind]; exact some_
    cases o with
    | none => have := slice64_none cut; omega
    | some raw =>
      refine fun r run => ⟨raw,(same run).symm,?_⟩
      obtain ⟨_,eq⟩ := slice64_ok cut
      rw [eq,start,size,← LinkFields.bytes_extract]
      simp [LinkReference.Equivalence.filled,not8,not0]

theorem extract_drop {l : List Std.U8} {n : Nat} : (bytes l).extract n l.length = bytes (l.drop n) := by
  by_cases le : n ≤ l.length
  · rw [show l.length = n + (l.length - n) by omega,LinkFields.bytes_extract]
    simp [field,List.take_of_length_le]
  · rw [List.drop_eq_nil_of_le (by omega)]
    apply ByteArray.ext
    simp [bytes_size]
    omega

private theorem passed {b : Bool} {reason : String} {u : Unit} (ok : Relr.Elf.need b reason = .ok u) : b := by
  cases b
  · cases ok
  · rfl

private theorem plain_format (b : ByteArray) (p n : Nat) : ({} : Relr.Elf.Format).number b p n = number b p n :=
  Relr.Elf.Format.number_little _ b p n rfl

theorem flagged_holds {b : ByteArray} {s : Relr.Elf.Objects.Section} {nm'} (flag : s.flags &&& 0x800 ≠ 0)
    (good : Restored (LinkReference.Equivalence.filled b s nm')) : s.kind ≠ 8 := by
  intro e
  obtain ⟨_,t,run,_⟩ := good
  unfold LinkFinish.expand at run
  have same_flags : (LinkReference.Equivalence.filled b s nm').flags = s.flags := rfl
  have none_ : (LinkReference.Equivalence.filled b s nm').data = .empty := by simp [LinkReference.Equivalence.filled,e]
  generalize LinkReference.Equivalence.filled b s nm' = D at *
  rw [ite_eq_left (by simpa [same_flags] using flag)] at run
  obtain ⟨_,long,_⟩ := bind_read run
  have long := passed long
  have header : ({} : Relr.Elf.Format).compression = 24 := rfl
  rw [none_] at long
  simp [header] at long

/-- The reference can restore this section, which has the flag. -/
theorem flagged_streamed {b : ByteArray} {s : Relr.Elf.Objects.Section} {nm'} {raw : Slice Std.U8} {x : Shdr} {legacy lld}
    (gnu : lld = false) (kind : x.sh_type.val = s.kind) (flags : x.sh_flags.val = s.flags) (flag : s.flags &&& 0x800 ≠ 0)
    (data : bytes raw.val = (LinkReference.Equivalence.filled b s nm').data) (good : Restored (LinkReference.Equivalence.filled b s nm')) :
    Every (compressed_stream raw x legacy false lld) fun o => ∃ s a, o = .Ok (s,a) ∧ Sound s ∧ s.size.val = number (bytes raw.val) 8 8 := by
  subst gnu
  obtain ⟨_,t,run,small,n,few,align⟩ := good
  unfold LinkFinish.expand at run
  have same_flags : (LinkReference.Equivalence.filled b s nm').flags = s.flags := rfl
  have none_ (e : s.kind = 8) : (LinkReference.Equivalence.filled b s nm').data = .empty := by simp [LinkReference.Equivalence.filled,e]
  generalize LinkReference.Equivalence.filled b s nm' = D at *
  rw [ite_eq_left (by simpa [same_flags] using flag)] at run
  obtain ⟨_,long,run⟩ := bind_read run
  dsimp only at run
  have header : ({} : Relr.Elf.Format).compression = 24 := rfl
  replace long := passed long
  simp only [plain_format,header,Nat.reduceMul,Nat.reduceSub,decide_eq_true_eq,← data,extract_drop,bytes_size,ge_iff_le] at long run
  have restored : Expands (number (bytes raw.val) 0 4) (bytes (raw.val.drop 24)) (number (bytes raw.val) 8 8) ∧
      number (bytes raw.val) 8 8 ≤ 2^32 ∧ max 1 (number (bytes raw.val) 16 8) = 2^n := by
    generalize number (bytes raw.val) 0 4 = tag at run ⊢
    split at run
    · obtain ⟨out,expands,run⟩ := bind_read run
      injection run with is
      subst is
      exact ⟨.inl ⟨rfl,out,expands⟩,small,align⟩
    · obtain ⟨out,expands,run⟩ := bind_read run
      injection run with is
      subst is
      exact ⟨.inr ⟨rfl,out,expands⟩,small,align⟩
    · cases run
  obtain ⟨expanded,bound,alignment⟩ := restored
  have supported := expanded.imp And.left And.left
  have kind' : x.sh_type.val ≠ 8 := by
    intro e
    rw [kind] at e
    rw [none_ e] at data
    have := congrArg ByteArray.size data
    simp at this
    rw [this] at long
    simp at long
  have round : Round (number (bytes raw.val) 16 8) := by
    by_cases zero : number (bytes raw.val) 16 8 = 0
    · exact .inl zero
    · exact .inr ⟨n,few,by omega⟩
  refine fun r run => ?_
  obtain ⟨w,a,is,mode,tag,size,rest⟩ := flagged_ok kind' (by rw [flags]; exact flag) long supported round run
  exact ⟨w,a,is,⟨mode,by rw [size]; exact bound,by rw [size,rest,tag]; exact expanded⟩,size⟩

theorem flagged_sound {b : ByteArray} {s : Relr.Elf.Objects.Section} {nm'} {raw : Slice Std.U8} {x : Shdr} {legacy lld}
    (gnu : lld = false) (kind : x.sh_type.val = s.kind) (flags : x.sh_flags.val = s.flags) (flag : s.flags &&& 0x800 ≠ 0)
    (data : bytes raw.val = (LinkReference.Equivalence.filled b s nm').data) (good : Restored (LinkReference.Equivalence.filled b s nm')) :
    Every (compressed_stream raw x legacy false lld) fun o => ∃ s a, o = .Ok (s,a) ∧ Sound s :=
  fun r run => by obtain ⟨s,a,is,sound,_⟩ := flagged_streamed gnu kind flags flag data good r run; exact ⟨s,a,is,sound⟩

/-- The same for the older form. -/
theorem legacy_sound {b : ByteArray} {s : Relr.Elf.Objects.Section} {nm'} {raw : Slice Std.U8} {x : Shdr} {lld}
    (gnu : lld = false) (kind : x.sh_type.val = s.kind) (flags : x.sh_flags.val = s.flags) (flag : s.flags &&& 0x800 = 0)
    (mark : zlibMark <+: raw.val) (aligned : ∀ n < 32, headerField b s 48 8 = 2^n → Round x.sh_addralign.val)
    (data : bytes raw.val = (LinkReference.Equivalence.filled b s nm').data) (named : LinkFinish.hasPrefix nm' ".zdebug" = true)
    (good : Restored (LinkReference.Equivalence.filled b s nm')) :
    Every (compressed_stream raw x true false lld) fun o => ∃ s a, o = .Ok (s,a) ∧ Sound s := by
  subst gnu
  obtain ⟨long,t,run,small,n,few,align⟩ := good
  replace long := long.resolve_left fun no => no flag
  unfold LinkFinish.expand at run
  have same_flags : (LinkReference.Equivalence.filled b s nm').flags = s.flags := rfl
  have same_name : (LinkReference.Equivalence.filled b s nm').name = nm' := rfl
  have same_align : (LinkReference.Equivalence.filled b s nm').align = headerField b s 48 8 := rfl
  have none_ (e : s.kind = 8) : (LinkReference.Equivalence.filled b s nm').data = .empty := by simp [LinkReference.Equivalence.filled,e]
  generalize LinkReference.Equivalence.filled b s nm' = D at *
  have four : raw.val.take 4 = zlibMark := by
    have := List.prefix_iff_eq_take.mp mark
    exact this.symm
  rw [ite_eq_right (by simp [same_flags,flag])] at run
  unfold LinkFinish.legacyName? at run
  rw [ite_eq_left (by
    rw [Bool.and_eq_true,Bool.and_eq_true,same_name]
    refine ⟨⟨named,by simpa using long⟩,?_⟩
    rw [beq_iff_eq,← data,show (4 : Nat) = 0 + 4 from rfl,LinkFields.bytes_extract]
    unfold field
    rw [List.drop_zero,four]
    decide)] at run
  dsimp only at run
  obtain ⟨out,expands,run⟩ := bind_read run
  injection run with is
  subst is
  simp only [← data,extract_drop,bytes_size] at long expands small align
  have kind' : x.sh_type.val ≠ 8 := by
    intro e
    rw [kind] at e
    rw [none_ e] at data
    have := congrArg ByteArray.size data
    simp at this
    rw [this] at long
    simp at long
  refine fun r run => ?_
  obtain ⟨w,a,is,mode,zlib,size,rest⟩ := legacy_ok kind' (by rw [flags]; exact flag) long four (aligned n few (by rw [← same_align]; exact align)) run
  exact ⟨w,a,is,mode,by rw [size]; exact small,.inl ⟨zlib,out,by rw [size,rest]; exact expands⟩⟩

theorem starts_ok {l p : Slice Std.U8} {b} (h : core.slice.Slice.starts_with core.cmp.PartialEqU8 l p = ok b) (yes : b = true) : p.val <+: l.val := by
  subst yes
  unfold core.slice.Slice.starts_with at h
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · rw [core.slice.cmp.PartialEqSlice.eq_u8] at h
    have := same h
    rw [beq_iff_eq] at this
    have := List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) this
    rw [List.prefix_iff_eq_take]
    simpa using this
  · cases same h

theorem context_fine {α C F : Type} {i1 : anyhow.context.ext.StdError anyhow.Error} {i2 : core.fmt.Display C} {i3 : core.ops.function.FnOnce F Unit C}
    {r : core.result.Result α anyhow.Error} {f : F} (h : ∃ v, r = .Ok v) :
    Every (core.result.Result.Insts.AnyhowContext.with_context i1 i2 i3 r f) fun o => ∃ v, o = .Ok v := by
  obtain ⟨v,rfl⟩ := h
  exact .value ⟨v,rfl⟩

/-- What the parser has when it reads the contents of the sections. -/
structure Rewrites (d : Slice Std.U8) (f : FileInfo) (r : Rewriter (σ := σ)) : Prop where
  data : r.inputs.data = d
  narrow : r.inputs.elf32 = false
  gnu : r.inputs.lld = false
  agree : Agree r.inputs.headers.val f
  names : NamesAt d (number (bytes d.val) 40 8) (sectionCount (bytes d.val)) (sectionNames (bytes d.val)) r.inputs.names
  tables : LinkObjects.Tables (bytes d.val) f
  inside : ∀ s ∈ f.sections, s.kind = 0 ∨ s.kind = 8 ∨ s.start + s.size ≤ d.val.length
  labels : ∀ (i : Nat) x s, r.inputs.headers.val[i]? = some x → f.sections[i]? = some s → x.sh_name.val = headerField (bytes d.val) s 0 4
  aligned : ∀ (i : Nat) x s, r.inputs.headers.val[i]? = some x → f.sections[i]? = some s →
    ∀ n < 32, headerField (bytes d.val) s 48 8 = 2^n → Round x.sh_addralign.val

/-- The parser takes the names from this offset on. -/
theorem from_at {l t : Slice Std.U8} {n : Std.Usize} {o}
    (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) l { start := n } = ok o)
    (some_ : core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o = ok t) : t.val = l.val.drop n.val := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at get
  split at get
  · rw [← same get] at some_
    rw [← same some_]
    simp
  · rw [← same get] at some_
    simp only [core.option.Option.unwrap_or_default,Shared0Slice.Insts.CoreDefaultDefault.default] at some_
    rw [List.drop_eq_nil_of_le (by have : ¬n.val ≤ l.val.length := ‹_›; omega),← same some_]
    rfl

theorem known_step {α β : Type} {v : β} {k : β → Result α} {P : α → Prop} (h : Every (k v) P) : Every (Bind.bind (ok v) k) P :=
  .step fun _ e => by cases same e; exact h

theorem fine_step {α β ε : Type} {v : β} {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) β → Result α} {P : α → Prop} (h : Every (k (.Continue v)) P) :
    Every (Bind.bind (core.result.Result.Insts.CoreOpsTry.branch (.Ok v)) k) P :=
  .step fun _ e => by cases same e; exact h

/-- The parser takes this stream from this section. -/
structure Opens (r : Rewriter (σ := σ)) (i : Nat) (x : Shdr) (raw : Slice Std.U8) (legacy : Bool) : Prop where
  header : r.inputs.headers.val[i]? = some x
  some_ : x.sh_type.val ≠ 0
  taken : ∃ nm k, k.val = i ∧ bald_input_decompress.section_data r.inputs.data r.inputs.headers k nm = ok (.Ok raw)
  form : (x.sh_flags &&& 0x800#u64 != 0#u64) = true ∨ (x.sh_flags &&& 2#u64 = 0#u64 ∧ ¬(x.sh_flags &&& 0x800#u64 != 0#u64) = true ∧
    legacy = true ∧ [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8] <+: r.inputs.names.val.drop x.sh_name.val ∧ zlibMark <+: raw.val)

omit [Calls σ] in
/-- Every stream of an object that is not malformed is sound. -/
theorem opens_sound {d : Slice Std.U8} {f : FileInfo} {r : Rewriter (σ := σ)} (known : Rewrites d f r) (fine : ¬Malformed (bytes d.val) f)
    {i x raw legacy} (opens : Opens r i x raw legacy) :
    Every (compressed_stream raw x legacy r.inputs.elf32 r.inputs.lld) fun o => ∃ s a, o = .Ok (s,a) ∧ Sound s := by
  obtain ⟨at_,some_,⟨nm,k,is,taken⟩,form⟩ := opens
  subst is
  obtain ⟨s,there,_,kind,start,size,_,_,_,flags⟩ := known.agree.rows _ _ at_
  have mem := Array.mem_of_getElem? there
  have label_ := known.labels _ _ _ at_ there
  rw [known.data] at taken
  obtain ⟨_,same_,content⟩ := data_ok (nm := nm) (nm' := label (bytes d.val) f s) at_ some_ kind start size (known.inside s mem) _ taken
  cases same_
  rw [known.narrow]
  rcases form with flag | ⟨loaded,flag,rfl,dotted,mark_⟩
  · have flag' : s.flags &&& 0x800 ≠ 0 := by
      rw [← flags]
      simpa [UScalar.eq_equiv] using flag
    refine flagged_sound known.gnu kind flags flag' content ?_
    by_contra bad
    refine fine (.contents mem ?_ bad)
    unfold packed
    rw [Bool.or_eq_true]
    exact .inl (by simpa [LinkReference.Equivalence.filled] using flag')
  · have flag' : s.flags &&& 0x800 = 0 := by
      rw [← flags]
      simpa [UScalar.eq_equiv] using flag
    have loaded' : s.flags &&& 2 = 0 := by
      rw [← flags]
      simpa [UScalar.eq_equiv] using loaded
    have named (text : String) (pre : List Std.U8) (shape : text.toUTF8 = bytes pre) (two : 2 ≤ pre.length)
        (begins : pre <+: [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8]) :
        LinkFinish.hasPrefix (label (bytes d.val) f s) text = true :=
      label_prefix shape two known.names known.tables label_ (begins.trans dotted)
    refine legacy_sound known.gnu kind flags flag' mark_ (known.aligned _ _ _ at_ there) content
      (named ".zdebug" [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8] (by decide) (by decide) (by decide)) ?_
    by_contra bad
    refine fine (.contents mem ?_ bad)
    unfold packed
    rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨by simpa [LinkReference.Equivalence.filled] using loaded',named ".zdebug_" _ (by decide) (by decide) (List.prefix_refl _)⟩,?_⟩
    rw [← content]
    obtain ⟨rest,eq⟩ := mark_
    unfold LinkFinish.hasPrefix
    dsimp only
    rw [← eq,bytes_append,show ("ZLIB" : String).toUTF8 = bytes zlibMark by decide,Bool.and_eq_true]
    constructor
    · simp
    · rw [beq_iff_eq,ByteArray.extract_append_eq_left rfl]

/-- The parser refuses a section only for its contents. -/
theorem rewrite_refuses (decodes : Decodes σ) {d : Slice Std.U8} {f : FileInfo} {r : Rewriter (σ := σ)} (known : Rewrites d f r) {par i e}
    (h : Rewriter.rewrite r par i = ok (.Err e)) : Malformed (bytes d.val) f := by
  by_contra fine
  revert h
  suffices Every (Rewriter.rewrite r par i) fun o => ∃ v, o = .Ok v by
    intro h
    obtain ⟨_,no⟩ := this _ h
    cases no
  unfold Rewriter.rewrite
  refine .step fun x index => ?_
  have at_ := at_ok index
  obtain ⟨s,there,_,kind,start,size,_,_,_,flags⟩ := known.agree.rows _ _ at_
  have mem := Array.mem_of_getElem? there
  refine .either (fun _ => .value ⟨_,rfl⟩) fun no => ?_
  have some_ : x.sh_type.val ≠ 0 := fun e => no (UScalar.eq_of_val_eq (by rw [e]; simp [bald_elf_types.SHT_NULL]))
  have data {nm} : Every (bald_input_decompress.section_data r.inputs.data r.inputs.headers i nm) fun o => ∃ raw, o = .Ok raw ∧
      bald_input_decompress.section_data r.inputs.data r.inputs.headers i nm = ok (.Ok raw) := by
    intro o run
    have run' := run
    rw [known.data] at run'
    obtain ⟨raw,rfl,_⟩ := data_ok (nm' := label (bytes d.val) f s) at_ some_ kind start size (known.inside s mem) _ run'
    exact ⟨raw,rfl,run⟩
  have dotted {t dot : Slice Std.U8} {o b}
      (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) r.inputs.names { start := UScalar.cast .Usize x.sh_name } = ok o)
      (got : core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o = ok t)
      (name1 : core.slice.Slice.starts_with core.cmp.PartialEqU8 t dot = ok b) (yes : b = true) (is : dot.val = [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8]) :
      [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8] <+: r.inputs.names.val.drop x.sh_name.val := by
    have := starts_ok name1 yes
    rwa [from_at get got,widened,is] at this
  have marked {l mark : Slice Std.U8} {b} (starts : core.slice.Slice.starts_with core.cmp.PartialEqU8 l mark = ok b) (yes : b = true)
      (is : mark.val = zlibMark) : zlibMark <+: l.val := is ▸ starts_ok starts yes
  have opens (raw legacy) (h : Opens r i.val x raw legacy) := opens_sound known fine h
  simp only [loaded_flag,compressed_flag,lift]
  repeat' first
    | with_reducible exact .value ⟨_,rfl⟩
    | (with_reducible_and_instances refine .next data fun _ got => ?_
       obtain ⟨raw,got,taken⟩ := got
       subst got)
    | with_reducible_and_instances refine known_step ?_
    | (with_reducible_and_instances refine fine_step ?_; dsimp only)
    | (with_reducible_and_instances refine .next (restore_ok decodes ?_) fun _ done => ?_
       case' refine_2 =>
         refine .next (context_fine done) fun _ done => .next (branch_fine done) ?_
         rintro _ ⟨_,rfl⟩
         dsimp only)
    | with_reducible_and_instances refine .step fun _ _ => ?_
    | with_reducible_and_instances refine .either (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | exact opens _ _ ⟨at_,some_,⟨_,_,rfl,‹_›⟩,.inl ‹_›⟩
    | exact opens _ _ ⟨at_,some_,⟨_,_,rfl,‹_›⟩,.inr ⟨‹_›,‹_›,‹_›,dotted ‹_› ‹_› ‹_› ‹_› rfl,marked ‹_› ‹_› rfl⟩⟩

/-- The parser makes no new contents for a loaded section without SHF_COMPRESSED. -/
theorem loaded_kept {r : Rewriter (σ := σ)} {par i x} (at_ : r.inputs.headers.val[i.val]? = some x) (loaded : x.sh_flags.val &&& 2 ≠ 0)
    (plain : x.sh_flags.val &&& 0x800 = 0) : Every (Rewriter.rewrite r par i) fun o => o = .Ok none := by
  unfold Rewriter.rewrite
  refine .step fun y index => ?_
  cases (at_ok index).symm.trans at_
  refine .either (fun _ => .value rfl) fun _ => .step fun b kept => .either (fun _ => .value rfl) fun no => absurd ?_ no
  unfold bald_input_decompress.sections.kept at kept
  rw [loaded_flag,compressed_flag] at kept
  peel kept with m1 c1
  cases same c1
  peel kept with m2 c2
  cases same c2
  peel kept with m c3
  cases same c3
  peel kept with cut c4
  cases same c4
  rw [← same kept,decide_eq_true_eq,UScalar.eq_equiv]
  simp only [UScalar.val_and,UScalar.val_or]
  show x.sh_flags.val &&& (2 ||| 0x800) = 2
  rw [Nat.and_or_distrib_left,plain,Nat.or_zero]
  have := Nat.and_two_pow x.sh_flags.val 1
  cases h : x.sh_flags.val.testBit 1 <;> simp [h] at this <;> omega

/-- The new contents that the parser has collected from this object. -/
inductive Collected (r : Rewriter (σ := σ)) : Overrides → Prop
  | none {o} : Overrides.Insts.CoreDefaultDefault.default = ok o → Collected r o
  | more {o o' par i p} : Collected r o → Rewriter.rewrite r par i = ok (.Ok (some p)) → Overrides.set o p = ok o' → Collected r o'

/-- The check of the streams that are kept for later fails for one that cannot be read. -/
theorem check_tells {r : Rewriter (σ := σ)} {o} : Every (Rewriter.check_deferred r o) fun z => ∀ e, z = .Err e → ∃ i e, Overrides.bytes o i = ok (some (.Err e)) := by
  unfold Rewriter.check_deferred
  refine .step fun v _ => .step fun it _ z run => ?_
  unfold Rewriter.check_deferred_loop at run
  refine loop_ok (fun _ => True) (fun it => it.val.length) (fun z => ∀ e, z = .Err e → ∃ i e, Overrides.bytes o i = ok (some (.Err e))) ?_ ?_ _ _ trivial run
  · intro it y _ step
    refine ⟨trivial,?_⟩
    unfold Rewriter.check_deferred_loop.body at step
    peel step with n next
    obtain ⟨o,it'⟩ := n
    obtain rfl | ⟨i,rfl,cut⟩ := vec_next next
    · cases same step
    peel step with b read
    have shorter : it'.val.length < it.val.length := by rw [cut]; simp
    cases b with
    | none => cases same step; exact shorter
    | some b =>
      peel step with c named
      peel step with cf went
      cases cf with
      | Continue _ => cases same step; exact shorter
      | Break _ => peel step with _r _e; cases same step
  · intro it z _ step
    unfold Rewriter.check_deferred_loop.body at step
    peel step with n next
    obtain ⟨o,it'⟩ := n
    obtain rfl | ⟨i,rfl,cut⟩ := vec_next next
    · cases same step; exact nofun
    peel step with b read
    cases b with
    | none => cases same step
    | some b =>
      peel step with c named
      peel step with cf went
      cases b with
      | Err e => exact fun _ _ => ⟨i,e,read⟩
      | Ok v => cases same named; cases same went; cases same step

/-- What `rewrite` returned for a section. -/
def Rewrote (r : Rewriter (σ := σ)) (one : core.result.Result (Option (Std.U32 × (bald_input_decompress.sections.Contents × Std.U64))) anyhow.Error) : Prop :=
  ∃ par i, Rewriter.rewrite r par i = ok one

/-- Every entry of the table is what `rewrite` returned for some section. -/
theorem collected_from {r : Rewriter (σ := σ)} {o} (had : Collected r o) : ∀ p ∈ o.entries, Rewrote r (.Ok (some p)) := by
  induction had with
  | none made =>
    unfold Overrides.Insts.CoreDefaultDefault.default std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at made
    peel made with m fresh
    rw [← same made,← same fresh]; simp
  | @more o o' par i p _ made put ih =>
    obtain ⟨index,c,a⟩ := p
    unfold Overrides.set at put
    peel put with q placed
    unfold std.collections.hash.map.HashMap.insert at placed
    peel placed with old _old
    cases same placed
    cases same put
    intro p at_
    obtain rfl | at_ := List.mem_cons.mp at_
    · exact ⟨par,i,made⟩
    · exact ih p at_

theorem search_in {V : Type} {q : Std.U32} {v : V} : ∀ {l : List (Std.U32 × V)},
    std.collections.hash.map.search (core.borrow.Borrow.Blanket Std.U32) core.cmp.EqU32 q l = ok (some v) → ∃ k, (k,v) ∈ l
  | [], h => by cases same h
  | (k,w) :: l, h => by
    unfold std.collections.hash.map.search at h
    peel h with k' _k
    peel h with b _b
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · cases same h; exact ⟨k,by simp⟩
    · obtain ⟨k,at_⟩ := search_in h
      exact ⟨k,by simp [at_]⟩

/-- A stream that is kept for later is that of a section, and nobody has decoded it yet. -/
def Postponed (r : Rewriter (σ := σ)) (c : Contents) : Prop :=
  ∀ d, c = .Deferred d → d.decoded = ⟨none⟩ ∧ ∃ i x raw legacy a, Opens r i x raw legacy ∧
    compressed_stream raw x legacy r.inputs.elf32 r.inputs.lld = ok (.Ok (d.stream,a))

theorem branch_step {α β ε : Type} {r : core.result.Result β ε} {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) β → Result α} {P : α → Prop}
    (good : ∀ v, r = .Ok v → Every (k (.Continue v)) P) (bad : ∀ e, r = .Err e → Every (k (.Break (.Err e))) P) :
    Every (Bind.bind (core.result.Result.Insts.CoreOpsTry.branch r) k) P :=
  .step fun _ go => by
    obtain ⟨v,is,rfl⟩ | ⟨e,is,rfl⟩ := branched.mp go
    · exact good v is
    · exact bad e is

theorem residual_every {β ε ε' : Type} {inst : core.convert.From ε' ε} {r : core.result.Result Never ε} {P : core.result.Result β ε' → Prop}
    (h : ∀ o, (∀ v, o ≠ .Ok v) → P o) : Every (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst r) P :=
  fun o back => h o fun v is => by subst is; exact residual_any back

theorem deferred_is {s : Stream} {c} (h : Contents.deferred s = ok c) : c = .Deferred ⟨s,⟨none⟩⟩ := by
  unfold Contents.deferred at h
  peel h with o new
  cases same new
  peel h with a shared
  cases same shared
  exact (same h).symm

theorem restore_keeps {r : Rewriter (σ := σ)} {par raw x tail legacy i} (opens : Opens r i x raw legacy) :
    Every (Rewriter.restore r par raw x tail legacy) fun o => ∀ c a, o = .Ok (c,a) → Postponed r c := by
  unfold Rewriter.restore
  refine .step fun o stream => branch_step (fun p is => ?_) fun e _ => ?_
  case refine_2 => exact residual_every fun _ no _ _ is => (no _ is).elim
  subst is
  obtain ⟨s,a⟩ := p
  dsimp only
  refine .step fun pending _ => ?_
  have later : Every (do let c ← Contents.deferred s; ok (core.result.Result.Ok (c,a) : core.result.Result _ anyhow.Error)) fun o => ∀ c a, o = .Ok (c,a) → Postponed r c :=
    .step fun c made => .value fun _ _ is => by
      cases is
      cases deferred_is made
      exact fun _ is => by cases is; exact ⟨rfl,_,_,_,_,_,opens,stream⟩
  repeat' first
    | with_reducible exact later
    | (with_reducible_and_instances refine branch_step (fun _ _ => ?_) fun _ _ => ?_)
    | dsimp only
    | with_reducible_and_instances refine .step fun _ _ => ?_
    | with_reducible_and_instances refine .either (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | (refine residual_every ?_
       exact fun _ no _ _ is => (no _ is).elim)
    | exact .value fun _ _ is => by cases is; exact fun _ no => nomatch no

theorem context_back {α C F : Type} {i1 : anyhow.context.ext.StdError anyhow.Error} {i2 : core.fmt.Display C} {i3 : core.ops.function.FnOnce F Unit C}
    {r : core.result.Result α anyhow.Error} {f : F} {v} (h : core.result.Result.Insts.AnyhowContext.with_context i1 i2 i3 r f = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok w => cases same h; rfl
  | Err e => cases same h

theorem rewrite_keeps {r : Rewriter (σ := σ)} {par i} : Every (Rewriter.rewrite r par i) fun o => ∀ j c a, o = .Ok (some (j,c,a)) → Postponed r c := by
  unfold Rewriter.rewrite
  refine .step fun x index => ?_
  have at_ := at_ok index
  refine .either (fun _ => .value fun _ _ _ is => by cases is) fun no => ?_
  have some_ : x.sh_type.val ≠ 0 := fun e => no (UScalar.eq_of_val_eq (by rw [e]; simp [bald_elf_types.SHT_NULL]))
  have dotted {t dot : Slice Std.U8} {o b}
      (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) r.inputs.names { start := UScalar.cast .Usize x.sh_name } = ok o)
      (got : core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o = ok t)
      (name1 : core.slice.Slice.starts_with core.cmp.PartialEqU8 t dot = ok b) (yes : b = true) (is : dot.val = [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8]) :
      [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8] <+: r.inputs.names.val.drop x.sh_name.val := by
    have := starts_ok name1 yes
    rwa [from_at get got,widened,is] at this
  have marked {l mark : Slice Std.U8} {b} (starts : core.slice.Slice.starts_with core.cmp.PartialEqU8 l mark = ok b) (yes : b = true)
      (is : mark.val = zlibMark) : zlibMark <+: l.val := is ▸ starts_ok starts yes
  simp only [loaded_flag,compressed_flag,lift]
  repeat' first
    | with_reducible_and_instances refine known_step ?_
    | (with_reducible_and_instances refine branch_step (fun _ is => ?_) (fun _ is => ?_)) <;> cases is <;> dsimp only
    | (with_reducible_and_instances refine .next (restore_keeps (i := i.val) ?_) fun _ keeps => .step fun _ passed => ?_
       case' refine_2 =>
         refine branch_step (fun _ is => ?_) (fun _ is => ?_) <;> cases is <;> dsimp only)
    | with_reducible_and_instances refine Every.step fun _ _ => ?_
    | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | exact ⟨at_,some_,⟨_,_,rfl,‹_›⟩,.inl ‹_›⟩
    | exact ⟨at_,some_,⟨_,_,rfl,‹_›⟩,.inr ⟨‹_›,‹_›,‹_›,dotted ‹_› ‹_› ‹_› ‹_› rfl,marked ‹_› ‹_› rfl⟩⟩
    | (refine residual_every ?_
       exact fun _ no _ _ _ is => (no _ is).elim)
    | (refine .value fun _ _ _ is => ?_
       cases is
       done)
    | (refine .value fun _ _ _ is => ?_
       cases is
       intro _ no
       cases no
       done)
    | (refine .value fun _ _ _ is => ?_
       cases is
       have back := context_back ‹core.result.Result.Insts.AnyhowContext.with_context _ _ _ _ _ = _›
       exact ‹∀ c a, _ = core.result.Result.Ok (c,a) → Postponed r c› _ _ back)

theorem deferred_refuses (decodes : Decodes σ) {d : Slice Std.U8} {f : FileInfo} {r : Rewriter (σ := σ)} (known : Rewrites d f r) {o e}
    (had : Collected r o) (h : Rewriter.check_deferred r o = ok (.Err e)) : Malformed (bytes d.val) f := by
  by_contra fine
  obtain ⟨i,e,unread⟩ := check_tells _ h _ rfl
  unfold Overrides.bytes at unread
  peel unread with v found
  peel unread with cf went
  cases v with
  | none => cases same went; cases same unread
  | some p =>
    cases same went
    obtain ⟨c,a⟩ := p
    obtain ⟨k,at_⟩ := search_in found
    obtain ⟨par,j,made⟩ := collected_from had _ at_
    cases c with
    | Ready _ => cases same unread
    | Deferred w =>
      obtain ⟨new,i',x,raw,legacy,a',opens,run⟩ := rewrite_keeps _ made _ _ _ rfl w rfl
      peel unread with w' shared
      cases same (show ok _ = ok w' from shared)
      peel unread with v got
      unfold bald_par.Once.get_or_init at got
      rw [new] at got
      dsimp only at got
      unfold Overrides.bytes.closure.Insts.CoreOpsFunctionFnOnceTupleResultVecU8String.call_once at got
      peel got with w' shared
      cases same (show ok _ = ok w' from shared)
      peel got with z decoded
      cases z with
      | Err e' =>
        obtain ⟨_,_,is,sound⟩ := opens_sound known fine opens _ run
        cases is
        exact decodes decoded sound
      | Ok _ =>
        cases same got
        peel unread with r1 first
        unfold core.result.Result.as_deref at first
        peel first with b _b
        cases same first
        peel unread with r2 second
        cases same second
        cases same unread

/-- After a section that is accepted, the table holds what the parser collected. -/
theorem accept_keeps {r : Rewriter (σ := σ)} {o par i one} (had : Collected r o) (made : Rewriter.rewrite r par i = ok one) :
    Every (Rewriter.accept r o one) fun p => ∀ v, p.1 = .Ok v → Collected r p.2 := by
  unfold Rewriter.accept
  paths
  all_goals first
    | exact fun _ _ => had
    | (obtain ⟨v,rfl,is⟩ | ⟨_,_,no⟩ := branched.mp ‹core.result.Result.Insts.CoreOpsTry.branch one = _›
       · cases is
         exact fun _ _ => .more had made ‹_›
       · cases no)

theorem accept_tells (decodes : Decodes σ) {d : Slice Std.U8} {f : FileInfo} {r : Rewriter (σ := σ)} (known : Rewrites d f r) {o par i one}
    (had : Collected r o) (made : Rewriter.rewrite r par i = ok one) :
    Every (Rewriter.accept r o one) fun p => (∀ e, p.1 = .Err e → Malformed (bytes d.val) f) ∧ (∀ v, p.1 = .Ok v → Collected r p.2) := by
  have ends : Every (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch one
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none => ok (core.result.Result.Ok (), o)
        | some p => do
          let sections1 ← Overrides.set o p
          ok (core.result.Result.Ok (), sections1)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
        ok (r, o)) fun p => (∀ e, p.1 = .Err e → Malformed (bytes d.val) f) ∧ (∀ v, p.1 = .Ok v → Collected r p.2) := by
    refine .step fun cf go => ?_
    obtain ⟨val,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases val with
      | none => exact .value ⟨nofun,fun _ _ => had⟩
      | some p => exact .step fun o' put => .value ⟨nofun,fun _ _ => .more had made put⟩
    · exact .step fun r1 back => .value ⟨fun _ _ => rewrite_refuses decodes known made,fun v is => by
        dsimp only at is; subst is; exact (residual_any back).elim⟩
  unfold Rewriter.accept
  refine .either (fun _ => .step fun b _ => .either (fun _ => ?_) fun _ => ends) fun _ => ends
  refine .step fun r1 checked => .step fun cf go => ?_
  obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · exact ends
  · exact .step fun r1 back => .value ⟨fun _ _ => deferred_refuses decodes known had checked,fun v is => by
      dsimp only at is; subst is; exact (residual_any back).elim⟩

/-- The parallel path keeps only what `rewrite` returned. -/
theorem group_makes {r : Rewriter (σ := σ)} {par g} : Every (Rewriter.rewrite_group r par g) fun v => ∀ one ∈ v.val, Rewrote r one := by
  unfold Rewriter.rewrite_group Rewriter.rewrite_group_loop
  intro v run
  have body (q : core.ops.range.Range Std.Usize × alloc.vec.Vec _) (had : ∀ one ∈ q.2.val, Rewrote r one) :
      Every (Rewriter.rewrite_group_loop.body r.storage r.name r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32 r.inputs.lld
        r.inputs.has_rewrites r.defer_debug r.overlap par q.1 q.2) fun
      | .cont y => (∀ one ∈ y.2.val, Rewrote r one) ∧ y.1.end.val - y.1.start.val < q.1.end.val - q.1.start.val
      | .done z => ∀ one ∈ z.val, Rewrote r one := by
    unfold Rewriter.rewrite_group_loop.body
    refine .step fun p took => ?_
    obtain ⟨i,it⟩ := p
    obtain ⟨rfl,_⟩ | ⟨rfl,lt,stop,next⟩ := ParseRun.range_ok took
    · exact .value had
    refine .step fun one made => ?_
    have shorter : it.end.val - it.start.val < q.1.end.val - q.1.start.val := by rw [stop,next]; omega
    have more {w : alloc.vec.Vec _} (put : alloc.vec.Vec.push q.2 one = ok w) : ∀ x ∈ w.val, Rewrote r x := by
      rw [push_is put]
      intro x at_
      obtain at_ | at_ := List.mem_append.mp at_
      · exact had x at_
      · cases List.mem_singleton.mp at_
        exact ⟨_,_,made⟩
    have ends {it' : core.ops.range.Range Std.Usize} {w : alloc.vec.Vec _} {b : Bool} (is : it' = it) (all : ∀ x ∈ w.val, Rewrote r x) :
        Every (if b = true then ok (ControlFlow.cont (it',w)) else ok (ControlFlow.cont (it',w)) : Result (ControlFlow _ (alloc.vec.Vec _))) fun
        | .cont y => (∀ one ∈ y.2.val, Rewrote r one) ∧ y.1.end.val - y.1.start.val < q.1.end.val - q.1.start.val
        | .done z => ∀ one ∈ z.val, Rewrote r one := by
      subst is
      exact .either (fun _ => .value ⟨all,shorter⟩) fun _ => .value ⟨all,shorter⟩
    rcases one with (_ | p) | e <;> refine .step fun w is => ?_
    · peel is with x inner
      cases same inner
      cases same is
      exact .step fun w is => ends rfl (by cases same (show ok q.2 = ok w from is); exact had)
    · peel is with x inner
      cases same inner
      cases same is
      exact .step fun w put => ends rfl (more put)
    · cases same is
      exact .step fun w put => ends rfl (more put)
  exact loop_ok (fun q => ∀ one ∈ q.2.val, Rewrote r one) (fun q => q.1.end.val - q.1.start.val) (fun v => ∀ one ∈ v.val, Rewrote r one)
    (fun q y had step => body q had _ step) (fun q z had step => body q had _ step) _ _ (by simp) run

/-- The parallel path, for a file of 2 MiB with two large streams, fails for one of the reasons of the serial path. -/
theorem groups_refuse (decodes : Decodes σ) {d : Slice Std.U8} {f : FileInfo} {r : Rewriter (σ := σ)} (known : Rewrites d f r) {par gs o}
    (had : Collected r o) : Every (Rewriter.rewrite_groups r par gs o) fun p => ∀ e, p.1 = .Err e → Malformed (bytes d.val) f := by
  have inner (it : alloc.vec.into_iter.IntoIter _) (o : Overrides) (all : ∀ one ∈ it.val, Rewrote r one) (had : Collected r o) :
      Every (Rewriter.rewrite_groups_loop0_loop0 it r.storage r.name r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32 r.inputs.lld
        r.inputs.has_rewrites r.defer_debug r.overlap o) fun p => (p.2 = none → Collected r p.1) ∧ ∀ x, p.2 = some x → Malformed (bytes d.val) f := by
    unfold Rewriter.rewrite_groups_loop0_loop0
    have body (q : alloc.vec.into_iter.IntoIter _ × Overrides) (inv : (∀ one ∈ q.1.val, Rewrote r one) ∧ Collected r q.2) :
        Every (Rewriter.rewrite_groups_loop0_loop0.body r.storage r.name r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32
          r.inputs.lld r.inputs.has_rewrites r.defer_debug r.overlap q.1 q.2) fun
        | .cont y => ((∀ one ∈ y.1.val, Rewrote r one) ∧ Collected r y.2) ∧ y.1.val.length < q.1.val.length
        | .done z => (z.2 = none → Collected r z.1) ∧ ∀ x, z.2 = some x → Malformed (bytes d.val) f := by
      obtain ⟨all,had⟩ := inv
      unfold Rewriter.rewrite_groups_loop0_loop0.body
      refine .step fun n next => ?_
      obtain ⟨o,it⟩ := n
      obtain rfl | ⟨one,rfl,cut⟩ := vec_next next
      · exact .value ⟨fun _ => had,nofun⟩
      obtain ⟨_,_,made⟩ := all one (by rw [cut]; simp)
      refine .next (accept_tells decodes known had made) fun p tells => ?_
      obtain ⟨r1,o'⟩ := p
      dsimp only [Std.uncurry] at tells ⊢
      refine .step fun cf go => ?_
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · exact .value ⟨⟨fun x at_ => all x (by rw [cut]; simp [at_]),tells.2 _ rfl⟩,by rw [cut]; simp⟩
      · exact .step fun _ _ => .value ⟨nofun,fun _ _ => tells.1 e rfl⟩
    intro z run
    exact loop_ok (fun q => (∀ one ∈ q.1.val, Rewrote r one) ∧ Collected r q.2) (fun q => q.1.val.length) _
      (fun q y inv step => body q inv _ step) (fun q z inv step => body q inv _ step) _ _ ⟨all,had⟩ run
  unfold Rewriter.rewrite_groups
  refine .step fun i1 a => .step fun i2 b => .step fun i3 c => .step fun rows ran => .step fun it turn => ?_
  cases same (show ok _ = ok i1 from a)
  cases same (show ok _ = ok i2 from b)
  cases same (show ok _ = ok i3 from c)
  have calls := ParLaws.collect_map_par (inst := rayon.iter.len.MaxLen.Insts.RayonIterParallelIterator
    (rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator _)) (xs := gs.val) (ParLaws.gives_vec par gs) _ r ran
  have made : ∀ v ∈ it.val, ∀ one ∈ v.val, Rewrote r one := by
    cases same turn
    intro v at_
    obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem at_
    obtain ⟨_,call⟩ := (List.forall₂_iff_get.mp calls).2 n (by rw [calls.length_eq]; exact lt) lt
    exact group_makes _ call
  unfold Rewriter.rewrite_groups_loop0
  have body (q : alloc.vec.into_iter.IntoIter (alloc.vec.Vec _) × Overrides)
      (inv : (∀ v ∈ q.1.val, ∀ one ∈ v.val, Rewrote r one) ∧ Collected r q.2) :
      Every (Rewriter.rewrite_groups_loop0.body r.storage r.name r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32
        r.inputs.lld r.inputs.has_rewrites r.defer_debug r.overlap q.1 q.2) fun
      | .cont y => ((∀ v ∈ y.1.val, ∀ one ∈ v.val, Rewrote r one) ∧ Collected r y.2) ∧ y.1.val.length < q.1.val.length
      | .done z => ∀ e, z.1 = .Err e → Malformed (bytes d.val) f := by
    obtain ⟨all,had⟩ := inv
    unfold Rewriter.rewrite_groups_loop0.body
    refine .step fun n next => ?_
    obtain ⟨o,it⟩ := n
    obtain rfl | ⟨v,rfl,cut⟩ := vec_next next
    · exact .value nofun
    refine .step fun it' turn => ?_
    cases same turn
    refine .next (inner _ _ (all v (by rw [cut]; simp)) had) fun p tells => ?_
    obtain ⟨o',x⟩ := p
    cases x with
    | none => exact .value ⟨⟨fun x at_ => all x (by rw [cut]; simp [at_]),tells.1 rfl⟩,by rw [cut]; simp⟩
    | some x => exact .value fun _ _ => tells.2 x rfl
  intro z run
  peel run with p ran
  obtain ⟨_,_⟩ := p
  cases same run
  exact loop_ok (fun q => (∀ v ∈ q.1.val, ∀ one ∈ v.val, Rewrote r one) ∧ Collected r q.2) (fun q => q.1.val.length)
    (fun z => ∀ e, z.1 = .Err e → Malformed (bytes d.val) f)
    (fun q y inv step => body q inv _ step) (fun q z inv step => body q inv _ step) _ _ ⟨made,had⟩ ran

theorem all_refuses (decodes : Decodes σ) {d : Slice Std.U8} {f : FileInfo} {r : Rewriter (σ := σ)} (known : Rewrites d f r) {par o}
    (had : Collected r o) : Every (Rewriter.rewrite_all r par o) fun p => ∀ e, p.1 = .Err e → Malformed (bytes d.val) f := by
  unfold Rewriter.rewrite_all
  dsimp only
  refine .step fun _ _ => .step fun _ _ => .step fun gs _ => .step fun b _ => .either (fun _ => ?_) fun _ => ?_
  · intro p run
    unfold Rewriter.rewrite_all_loop at run
    have body (q : core.ops.range.Range Std.Usize × Overrides) (had : Collected r q.2) :
        Every (Rewriter.rewrite_all_loop.body r.storage r.name r.inputs.data r.inputs.headers r.inputs.names r.inputs.elf32 r.inputs.lld
          r.inputs.has_rewrites r.defer_debug r.overlap par q.1 q.2) fun
        | .cont y => Collected r y.2 ∧ y.1.end.val - y.1.start.val < q.1.end.val - q.1.start.val
        | .done z => ∀ e, z.1 = .Err e → Malformed (bytes d.val) f := by
      unfold Rewriter.rewrite_all_loop.body
      refine .step fun p took => ?_
      obtain ⟨i,it⟩ := p
      dsimp only [Std.uncurry]
      obtain ⟨rfl,_⟩ | ⟨rfl,lt,stop,next⟩ := ParseRun.range_ok took
      · exact .value nofun
      dsimp only
      refine .step fun one made => ?_
      refine .next (accept_tells decodes known had made) fun p tells => ?_
      obtain ⟨r1,o'⟩ := p
      dsimp only [Std.uncurry] at tells ⊢
      refine .step fun cf go => ?_
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · exact .value ⟨tells.2 _ rfl,by dsimp only; rw [stop,next]; omega⟩
      · exact .step fun _ _ => .value fun _ _ => tells.1 e rfl
    peel run with p ran
    obtain ⟨_,_⟩ := p
    cases same run
    exact loop_ok (fun q => Collected r q.2) (fun q => q.1.end.val - q.1.start.val) (fun p => ∀ e, p.1 = .Err e → Malformed (bytes d.val) f)
      (fun q y had step => body q had _ step) (fun q z had step => body q had _ step) _ _ had ran
  · exact groups_refuse decodes known had

/-- `parse_for_link` returns an error only for a malformed object. -/
theorem contents_refuse (decodes : Decodes σ) {par storage nm inputs expansion e} {d : Slice Std.U8} {f : FileInfo}
    (known : ∀ defer_debug overlap, Rewrites d f ⟨storage,nm,inputs,defer_debug,overlap⟩)
    (h : bald_input_decompress.sections.parse_for_link (σ := σ) par storage nm inputs expansion = ok (.Err e)) : Malformed (bytes d.val) f := by
  revert h
  suffices Every (bald_input_decompress.sections.parse_for_link (σ := σ) par storage nm inputs expansion) fun p => ∀ e, p = .Err e → Malformed (bytes d.val) f from
    fun h => this _ h _ rfl
  unfold bald_input_decompress.sections.parse_for_link
  refine .either (fun _ => ?_) fun _ => .value nofun
  refine .step fun overlap _ => .step fun defer _ => .step fun o made => ?_
  refine .next (all_refuses decodes (known defer overlap) (.none made)) fun p bad => ?_
  obtain ⟨r1,o'⟩ := p
  dsimp only [Std.uncurry] at bad ⊢
  refine .step fun cf go => ?_
  obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · exact .step fun _ _ => .either (fun _ => .value nofun) fun _ => .step fun _ _ => .value nofun
  · exact fun _ _ _ _ => bad e rfl

/-- The headers that the parser reads the contents with, and those of the reference. -/
theorem headers_at {d : Slice Std.U8} {hs f} {l : List Shdr} (headers : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (repaired : List.Forall₂ (fun x y => y = x ∨ Repaired x y) hs.sections.val l) {i : Nat} {y s} (at_ : l[i]? = some y) (there : f.sections[i]? = some s) :
    y.sh_name.val = headerField (bytes d.val) s 0 4 ∧ ∀ n < 32, headerField (bytes d.val) s 48 8 = 2^n → Round y.sh_addralign.val := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have lt' : i < hs.sections.val.length := by rw [repaired.length_eq]; exact lt
  have here := List.getElem?_eq_getElem lt'
  obtain ⟨s',get,index,row⟩ := (rows_agree headers tables).2 i _ here
  cases there.symm.trans get
  have keeps := (List.forall₂_iff_get.mp repaired).2 i lt' lt
  simp only [List.get_eq_getElem] at keeps
  have value (offset n : Nat) : headerField (bytes d.val) s offset n = number (bytes d.val) (number (bytes d.val) 40 8 + i*64 + offset) n := by
    unfold headerField
    rw [index,Nat.mul_comm 64 i]
  constructor
  · rw [(same_kind keeps).1,row.label,value,Nat.add_zero]
  · intro n few is
    rw [value,← row.align] at is
    have : l[i] = hs.sections.val[i] := keeps.elim id fun r => r.kept (.inr ⟨n,is⟩)
    rw [this]
    exact .inr ⟨n,few,is⟩

#print axioms eager_fails
#print axioms collected_from
#print axioms loaded_kept
#print axioms contents_refuse

end bald_input_parse
