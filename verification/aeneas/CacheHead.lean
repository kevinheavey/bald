import CacheChecks
import CacheDigest
import CacheRows
import CacheClaims
import RevisionStamp

/-! The header of a cache, decoded by the shipped code. -/
open Aeneas Aeneas.Std Result
namespace CacheHead
open CacheImage CacheClaims CacheFields CacheChecks CacheRows CacheDigest bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

def headOf (h : CacheHeader) : Header where
  generation := h.generation.val
  root := h.code_root.val
  state := (_root_.bald_input_cache_check.number h.elf_state).val
  count := h.entry_count.val
  strict := h.args_hash.val
  rename := h.rename_args_hash.val
  churn := match h.strict_churn with | none => 0 | some c => c.inner.val.val
  output := [h.output.size.val,h.output.mtime_ns.val,h.output.ctime_ns.val,h.output.inode.val,h.output.device.val]
  digest := h.output.digest.map digestOf
  notesAt := h.notes_offset.val
  notesLength := h.notes_len.val
  idAt := h.build_id_offset.val
  idLength := h.build_id_len.val
  idKind := h.build_id_kind.val
  incremental := h.incremental
  recent := h.recent_relink
  sizes := h.size_relocations

/-- Everything that `decode_prefix` asks for. `length` is the size of the whole file. -/
structure Good (hash : Checksum) (exe symbol : Nat) (d : Bytes) (length : Nat) : Prop where
  prefix_ : 8456 ≤ d.length
  sealed_ : (headerCheck hash d).toNat = num d 60 4
  ours : Ours exe symbol d length
  state : num d 232 16 = 2 ^ 128 - 1 - num d 216 16
  digest : ∃ g, DigestAt (part d 160 40) g
  places : num d 16 8 ≤ Std.Usize.max ∧ num d 72 8 ≤ Std.Usize.max ∧ num d 80 8 ≤ Std.Usize.max
  room : entryAt (num d 16 8) ≤ length

private theorem revision_same : _root_.bald_input_cache_writer.bald_input_cache_check.read_revision = _root_.bald_input_cache_check.read_revision := rfl
private theorem place_same (c : Std.Usize) : CacheHeader.data_offset c = entry_offset c := rfl

private theorem sixteen (d : Slice Std.U8) (a b : Std.Usize) (h : b.val = a.val + 16) (room : b.val ≤ d.val.length) : ∃ (s : Slice Std.U8) (x : Std.Array Std.U8 16#usize),
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,b⟩ = ok (some s) ∧
    core.array.TryFromArrayCopySlice.try_from 16#usize core.marker.CopyU8 s = ok (.Ok x) ∧ x.val = part d.val a.val 16 := by
  obtain ⟨o,get,spec⟩ := get_exact d a b
  rw [ite_eq_left (by omega),h,Nat.add_sub_cancel_left] at spec
  obtain ⟨s,rfl,sv⟩ := spec
  obtain ⟨x,copy,xv⟩ := Stub.array (n := 16#usize) s (by rw [sv]; exact part_length _ _ _ (by omega))
  exact ⟨s,x,get,copy,xv.trans sv⟩

private theorem byte (d : Slice Std.U8) (k : Std.Usize) (h : k.val < d.val.length) : ∃ b, Slice.index_usize d k = ok b ∧ b.val = num d.val k.val 1 := by
  obtain ⟨b,run,is⟩ := Straight.result (Slice.index_usize_spec d k h)
  refine ⟨b,run,?_⟩
  rw [num,part,Stub.single _ _ h,is]; simp [Stub.unsigned]

private theorem churn_exact (v : Std.U64) : ∃ c : recorded.StrictChurn, recorded.StrictChurn.decode v = ok c ∧
    (match c with | none => 0 | some c => c.inner.val.val) = v.val := by
  by_cases z : v.val = 0
  · exact ⟨none,by simp [recorded.StrictChurn.decode,core.num.nonzero.NonZero.new,z],z.symm⟩
  · exact ⟨some ⟨⟨v,z⟩⟩,by simp [recorded.StrictChurn.decode,core.num.nonzero.NonZero.new,z],rfl⟩

theorem header_read {hash : Checksum} (is : Checks σ hash) {exe : Std.U64} (self : bald_running_build_id.exe_identity (σ := σ) = ok exe) {symbol : Std.Usize}
    (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol) (d : Slice Std.U8) (len : Std.Usize) :
    ∃ o, CacheHeader.decode_prefix (σ := σ) d len = ok o ∧
      ((∃ h, o = some h ∧ Good hash exe.val symbol.val d.val len.val ∧ Holds d.val (headOf h)) ∨ o = none ∧ ¬ Good hash exe.val symbol.val d.val len.val) := by
  unfold CacheHeader.decode_prefix
  simp only [global_simps]
  have entries := entries_offset
  simp only [global_simps] at entries
  by_cases long : 8456 ≤ d.val.length
  swap
  · have lt : Slice.len d < 8456#usize := by change (Slice.len d).val < 8456; simpa using long
    exact ⟨none,by follow [↓known entries,lt,↓reduceIte],.inr ⟨rfl,fun g => long g.prefix_⟩⟩
  have ge : ¬ Slice.len d < 8456#usize := by change ¬ (Slice.len d).val < 8456; simpa using long
  obtain ⟨m,cut,mv⟩ := Stub.head d 8#usize (by scalar_tac)
  have mp : m.val = part d.val 0 8 := by rw [mv]; simp [part,Stub.field]
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨8#usize⟩ = ok m := cut
  have word : (Array.make 8#usize [66#u8,65#u8,76#u8,68#u8,72#u8,67#u8,71#u8,0#u8]).val = magic := by simp [Array.make,magic]
  have test := Stub.differ m (Array.make 8#usize [66#u8,65#u8,76#u8,68#u8,72#u8,67#u8,71#u8,0#u8])
  rw [word,mp] at test
  have test : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray 8#usize core.cmp.PartialEqU8) m
      (Array.make 8#usize [66#u8,65#u8,76#u8,68#u8,72#u8,67#u8,71#u8,0#u8]) = ok (decide (part d.val 0 8 ≠ magic)) := test
  by_cases c1 : part d.val 0 8 = magic
  swap
  · have t : decide (part d.val 0 8 ≠ magic) = true := by simpa using c1
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t],.inr ⟨rfl,fun g => c1 g.ours.magic⟩⟩
  have t1 : decide (part d.val 0 8 ≠ magic) = false := by simpa using c1
  have check := header_exact is d long
  by_cases c2 : w32 d 60 = ⟨headerCheck hash d.val⟩
  swap
  · have t : (w32 d 60 != ⟨headerCheck hash d.val⟩) = true := by simpa using c2
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t],
      .inr ⟨rfl,fun g => c2 (UScalar.eq_of_val_eq (by rw [w32_val]; exact g.sealed_.symm))⟩⟩
  have t2 : (w32 d 60 != ⟨headerCheck hash d.val⟩) = false := by simpa using c2
  by_cases c3 : UScalar.cast .Usize (w32 d 8) = 152#usize
  swap
  · have t : (UScalar.cast .Usize (w32 d 8) != 152#usize) = true := by simpa using c3
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t],.inr ⟨rfl,fun g => c3 (UScalar.eq_of_val_eq (by rw [count_val,w32_val]; exact g.ours.entry))⟩⟩
  have t3 : (UScalar.cast .Usize (w32 d 8) != 152#usize) = false := by simpa using c3
  by_cases c4 : UScalar.cast .Usize (w32 d 12) = symbol
  swap
  · have t : (UScalar.cast .Usize (w32 d 12) != symbol) = true := by simpa using c4
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t],.inr ⟨rfl,fun g => c4 (UScalar.eq_of_val_eq (by rw [count_val,w32_val]; exact g.ours.symbol))⟩⟩
  have t4 : (UScalar.cast .Usize (w32 d 12) != symbol) = false := by simpa using c4
  by_cases c5 : (w64 d 24).val ≤ Std.Usize.max
  swap
  · exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5],
      .inr ⟨rfl,fun g => c5 (by rw [w64_val]; have := g.ours.length; have := len.hBounds; scalar_tac)⟩⟩
  by_cases c6 : CacheFields.size (w64 d 24) = len
  swap
  · have t : (CacheFields.size (w64 d 24) != len) = true := by simpa using c6
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t],
      .inr ⟨rfl,fun g => c6 (UScalar.eq_of_val_eq (by rw [size_val c5,w64_val]; exact g.ours.length))⟩⟩
  have t6 : (CacheFields.size (w64 d 24) != len) = false := by simpa using c6
  by_cases c7 : exe = 0#u64
  · exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7],.inr ⟨rfl,fun g => g.ours.known (by rw [c7]; rfl)⟩⟩
  by_cases c8 : w64 d 104 = exe
  swap
  · have t : (w64 d 104 != exe) = true := by simpa using c8
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t],
      .inr ⟨rfl,fun g => c8 (UScalar.eq_of_val_eq (by rw [w64_val]; exact g.ours.exe))⟩⟩
  have t8 : (w64 d 104 != exe) = false := by simpa using c8
  have ours : Ours exe.val symbol.val d.val len.val :=
    ⟨c1,by have := congrArg UScalar.val c3; rw [count_val,w32_val] at this; exact this,by rw [← c4,count_val,w32_val],
      by rw [← c6,size_val c5,w64_val],fun h => c7 (UScalar.eq_of_val_eq h),by rw [← c8,w64_val]⟩
  have base := part_length d.val 216 32 (by omega)
  -- The revision of the replacement state.
  obtain ⟨r,rcut,rv⟩ := Stub.middle d 216#usize 248#usize (by decide) (by scalar_tac)
  have rcut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨216#usize,248#usize⟩ = ok r := rcut
  have rp : r.val = part d.val 216 32 := rv
  obtain ⟨state,rev,rspec⟩ := _root_.bald_input_cache_check.revision_exact r (by rw [rp]; exact base)
  have rev : _root_.bald_input_cache_writer.bald_input_cache_check.read_revision r = ok state := rev
  have low : Stub.unsigned (r.val.take 16) = num d.val 216 16 := by
    rw [rp,num,← part_part d.val 216 32 0 16 (by omega)]; simp [part,Stub.field]
  have high : Stub.unsigned (r.val.drop 16) = num d.val 232 16 := by
    rw [rp,num,← part_part d.val 216 32 16 16 (by omega)]
    simp only [part,Stub.field]; rw [List.take_of_length_le (l := List.drop 16 _) (by simp)]
  rw [low,high] at rspec
  split_ifs at rspec with c9
  swap
  · subst rspec
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev],.inr ⟨rfl,fun g => c9 g.state⟩⟩
  obtain ⟨state,rfl,sv⟩ := rspec
  obtain ⟨g1,root,get1,copy1,rootv⟩ := sixteen d 200#usize 216#usize (by rfl) (by scalar_tac)
  obtain ⟨g2,gen,get2,copy2,genv⟩ := sixteen d 44#usize 60#usize (by rfl) (by scalar_tac)
  obtain ⟨e60,add60,wadd60,v60⟩ := Straight.plusSize 44#usize 16#usize (by scalar_tac)
  obtain rfl : e60 = 60#usize := UScalar.eq_of_val_eq (by rw [v60]; rfl)
  have wadd60 : lift (Std.Usize.wrapping_add 44#usize 16#usize) = ok 60#usize := congrArg ok wadd60
  by_cases c10 : (w64 d 16).val ≤ Std.Usize.max
  swap
  · exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev,↓known get1,↓known copy1,↓known add60,↓known wadd60,↓known get2,↓known copy2,c10],
      .inr ⟨rfl,fun g => c10 (by rw [w64_val]; exact g.places.1)⟩⟩
  obtain ⟨churn,cdec,cv⟩ := churn_exact (w64 d 64)
  obtain ⟨o,get3,dspec⟩ := get_exact d 160#usize 200#usize
  rw [ite_eq_left ⟨by decide,by scalar_tac⟩] at dspec
  obtain ⟨f,rfl,fv⟩ := dspec
  have fp : f.val = part d.val 160 40 := fv
  have fl : f.val.length = 40 := by rw [fp]; exact part_length _ _ _ (by omega)
  obtain ⟨field,copy3,fieldv⟩ : ∃ a : Std.Array Std.U8 40#usize, core.array.TryFromSharedArraySlice.try_from 40#usize f = ok (.Ok a) ∧ a.val = f.val := by
    have : f.len = 40#usize := UScalar.eq_of_val_eq (by simpa using fl)
    exact ⟨.from f.val (by simp [fl]),by simp only [core.array.TryFromSharedArraySlice.try_from]; rw [dite_eq_left this],by simp⟩
  obtain ⟨o,ddec,dspec⟩ := CacheDigest.digest_read field
  rw [fieldv,fp] at dspec
  rcases dspec with ⟨g,rfl,gv⟩ | ⟨rfl,no⟩
  swap
  · exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev,↓known get1,↓known copy1,↓known add60,↓known wadd60,↓known get2,↓known copy2,c10,↓known cdec,bald_cache_output_identity.CacheOutputIdentity.new,↓known get3,↓known copy3,↓known ddec],
      .inr ⟨rfl,fun h => h.digest.elim no⟩⟩
  by_cases c11 : (w64 d 72).val ≤ Std.Usize.max
  swap
  · exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev,↓known get1,↓known copy1,↓known add60,↓known wadd60,↓known get2,↓known copy2,c10,↓known cdec,bald_cache_output_identity.CacheOutputIdentity.new,↓known get3,↓known copy3,↓known ddec,
        bald_cache_output_identity.CacheOutputIdentity.with_digest,c11],.inr ⟨rfl,fun g => c11 (by rw [w64_val]; exact g.places.2.1)⟩⟩
  by_cases c12 : (w64 d 80).val ≤ Std.Usize.max
  swap
  · exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev,↓known get1,↓known copy1,↓known add60,↓known wadd60,↓known get2,↓known copy2,c10,↓known cdec,bald_cache_output_identity.CacheOutputIdentity.new,↓known get3,↓known copy3,↓known ddec,
        bald_cache_output_identity.CacheOutputIdentity.with_digest,c11,c12],.inr ⟨rfl,fun g => c12 (by rw [w64_val]; exact g.places.2.2)⟩⟩
  obtain ⟨b0,i0,v0⟩ := byte d 100#usize (by scalar_tac)
  obtain ⟨b1,i1,v1⟩ := byte d 101#usize (by scalar_tac)
  obtain ⟨b2,i2,v2⟩ := byte d 102#usize (by scalar_tac)
  obtain ⟨b3,i3,v3⟩ := byte d 103#usize (by scalar_tac)
  obtain ⟨o,place,pspec⟩ := entry_place (CacheFields.size (w64 d 16))
  have place : CacheHeader.data_offset (CacheFields.size (w64 d 16)) = ok o := place
  rw [size_val c10,w64_val] at pspec
  split_ifs at pspec with c13
  swap
  · subst pspec
    exact ⟨none,by follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev,↓known get1,↓known copy1,↓known add60,↓known wadd60,↓known get2,↓known copy2,c10,↓known cdec,bald_cache_output_identity.CacheOutputIdentity.new,↓known get3,↓known copy3,↓known ddec,
        bald_cache_output_identity.CacheOutputIdentity.with_digest,c11,c12,↓known i0,↓known i1,↓known i2,↓known i3,↓known place],
      .inr ⟨rfl,fun g => c13 (g.room.trans (by have := len.hBounds; scalar_tac))⟩⟩
  obtain ⟨a,rfl,av⟩ := pspec
  have truth : ∀ b : Std.U8, ∀ k, b.val = num d.val k 1 → (b != 0#u8) = flag d.val k := fun b k h => by
    simp only [flag,← h]
    by_cases z : b = 0#u8
    · subst z; rfl
    · have : b.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      simp [z,this]
  refine ⟨_,by
    follow [↓known entries,ge,↓reduceIte,↓known cut,↓known test,t1,Bool.false_eq_true,↓long32 long,↓known check,t2,↓known self,t3,↓known size,t4,↓long64 long,c5,t6,c7,t8,↓known rcut,↓known rev,↓known get1,↓known copy1,↓known add60,↓known wadd60,↓known get2,↓known copy2,c10,↓known cdec,bald_cache_output_identity.CacheOutputIdentity.new,↓known get3,↓known copy3,↓known ddec,
      bald_cache_output_identity.CacheOutputIdentity.with_digest,c11,c12,↓known i0,↓known i1,↓known i2,↓known i3,↓known place,core.bool.Bool.then_some]
    rfl,?_⟩
  by_cases c14 : a ≤ len
  swap
  · have : ¬ entryAt (num d.val 16 8) ≤ len.val := by rw [← av]; exact c14
    exact .inr ⟨by simp only [c14,decide_false,Bool.false_eq_true,ite_false],fun g => this g.room⟩
  have room : entryAt (num d.val 16 8) ≤ len.val := by rw [← av]; exact c14
  refine .inl ⟨_,by simp only [c14,decide_true,ite_true]; rfl,
    ⟨long,(congrArg UScalar.val c2).symm.trans (w32_val d 60),ours,c9,⟨_,gv⟩,⟨by rw [← w64_val]; exact c10,by rw [← w64_val]; exact c11,by rw [← w64_val]; exact c12⟩,room⟩,?_⟩
  exact { generation := genv.symm, root := rootv.symm, state := sv.symm, inverse := by rw [c9,← sv]; rfl
          count := by simp only [headOf]; rw [size_val c10,w64_val]
          strict := (w64_val d 32).symm, rename := (w64_val d 112).symm, churn := by rw [← w64_val,← cv]; rfl
          output := by simp only [headOf,w64_val]; rfl
          digest := gv
          notesAt := by simp only [headOf]; rw [size_val c11,w64_val]
          notesLength := by simp only [headOf]; rw [size_val c12,w64_val]
          idAt := (w64_val d 88).symm, idLength := (w32_val d 96).symm, idKind := v0.symm
          incremental := (truth b1 101 v1).symm, recent := (truth b2 102 v2).symm, sizes := (truth b3 103 v3).symm }

#print axioms header_read
end CacheHead
