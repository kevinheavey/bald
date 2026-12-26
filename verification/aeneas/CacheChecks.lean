import CacheFields

/-! The checksums of a cache, for any hash function. `twox-hash` is outside the translation: it is only assumed to
return for any bytes. -/
open Aeneas Aeneas.Std Result
namespace CacheChecks
open CacheImage CacheFields bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The hash function returns. -/
def Returns (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ s, ∃ w, twox_hash.xxhash3_128.Hasher.oneshot (σ := σ) s = ok w

/-- `hash` is the 32-bit checksum that Bald makes of the 128 bits. -/
def Checks (σ : Type) [Foreign σ] [Calls σ] (hash : Checksum) : Prop :=
  ∀ s : Slice Std.U8, bald_input_cache_check.blob_check (σ := σ) s = ok ⟨hash s.val⟩

private theorem fold_returns (w : Std.U128) : ∃ v, bald_input_cache_check.fold w = ok v := by
  have a := Straight.shr w 32#i32 (by decide)
  have b := Straight.shr w 64#i32 (by decide)
  have c := Straight.shr w 96#i32 (by decide)
  exact ⟨_,by simp only [bald_input_cache_check.fold,lift,bind_ok,bind_tc_ok,a,b,c]; rfl⟩

theorem checks (returns : Returns σ) : ∃ hash, Checks σ hash := by
  have all : ∀ s : Slice Std.U8, ∃ v, bald_input_cache_check.blob_check (σ := σ) s = ok v := fun s => by
    obtain ⟨w,run⟩ := returns s
    obtain ⟨v,fold⟩ := fold_returns w
    exact ⟨v,by simp only [bald_input_cache_check.blob_check,run,fold,bind_ok,bind_tc_ok]⟩
  choose f run using all
  refine ⟨fun b => if h : b.length ≤ Std.Usize.max then (f (.from b h)).bv else 0,fun s => ?_⟩
  have fits : s.val.length ≤ Std.Usize.max := s.property
  rw [run s]
  have same : Slice.from s.val fits = s := (Slice.eq_iff _ _).mpr (by simp)
  have : (if h : s.val.length ≤ Std.Usize.max then (f (.from s.val h)).bv else 0) = (f s).bv := by rw [dite_eq_left fits,same]
  exact congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr this.symm)

private theorem chain_loop {n : Std.Usize} {hash : Checksum} (is : Checks σ hash) (l : List (Slice Std.U8)) : ∀ c : Std.U32,
    bald_input_cache_check.chain_loop (σ := σ) (⟨l⟩ : core.array.iter.IntoIter _ n) c = ok ⟨chain hash c.bv (l.map (·.val))⟩ := by
  induction l with
  | nil =>
    intro c
    rw [bald_input_cache_check.chain_loop,loop.eq_def]
    simp only [bald_input_cache_check.chain_loop.body,core.array.iter.IntoIter.next,uncurry,bind_ok,bind_tc_ok]; rfl
  | cons s l ih =>
    intro c
    have step : bald_input_cache_check.chain_loop.body (σ := σ) (⟨s :: l⟩ : core.array.iter.IntoIter _ n) c =
        ok (.cont (⟨l⟩,core.num.U32.rotate_left c 5#u32 ^^^ ⟨hash s.val⟩)) := by
      simp only [bald_input_cache_check.chain_loop.body,core.array.iter.IntoIter.next,uncurry,bind_ok,bind_tc_ok,lift,is s]
    rw [bald_input_cache_check.chain_loop,loop.eq_def]
    simp only [step,bind_ok,bind_tc_ok]
    exact ih _

theorem chain_exact {n : Std.Usize} {hash : Checksum} (is : Checks σ hash) (c : Std.U32) (a : Array (Slice Std.U8) n) :
    bald_input_cache_check.chain (σ := σ) c a = ok ⟨chain hash c.bv (a.val.map (·.val))⟩ := by
  simp only [bald_input_cache_check.chain,core.array.iter.IntoIter.into_iter,bind_ok,bind_tc_ok]
  exact chain_loop is _ c

theorem names_exact {hash : Checksum} (is : Checks σ hash) (a b c : Slice Std.U8) :
    bald_input_cache_check.names_check (σ := σ) (Array.make 3#usize [a,b,c]) = ok ⟨namesCheck hash [a.val,b.val,c.val]⟩ :=
  chain_exact is _ _

theorem tables_exact {hash : Checksum} (is : Checks σ hash) (names : List Bytes) (keys : Bytes) (a b : Slice Std.U8) :
    bald_input_cache_check.table_check (σ := σ) ⟨namesCheck hash names⟩ ⟨hash keys⟩ (Array.make 2#usize [a,b]) =
      ok ⟨tableCheck hash keys names [a.val,b.val]⟩ := by
  simp only [bald_input_cache_check.table_check,lift,bind_ok,bind_tc_ok]
  exact chain_exact is _ _

private theorem fields_loop {n : Std.Usize} {hash : Checksum} (is : Checks σ hash) (l : List (Slice Std.U8)) : ∀ c : Std.U32,
    bald_input_cache_check.fields_check_loop (σ := σ) (⟨l⟩ : core.array.iter.IntoIter _ n) c =
      ok ⟨(l.map (·.val)).foldl (fun (c : BitVec 32) p => c.rotateLeft 7 ^^^ hash p) c.bv⟩ := by
  induction l with
  | nil =>
    intro c
    rw [bald_input_cache_check.fields_check_loop,loop.eq_def]
    simp only [bald_input_cache_check.fields_check_loop.body,core.array.iter.IntoIter.next,uncurry,bind_ok,bind_tc_ok]; rfl
  | cons s l ih =>
    intro c
    have step : bald_input_cache_check.fields_check_loop.body (σ := σ) (⟨s :: l⟩ : core.array.iter.IntoIter _ n) c =
        ok (.cont (⟨l⟩,core.num.U32.rotate_left c 7#u32 ^^^ ⟨hash s.val⟩)) := by
      simp only [bald_input_cache_check.fields_check_loop.body,core.array.iter.IntoIter.next,uncurry,bind_ok,bind_tc_ok,lift,is s]
    rw [bald_input_cache_check.fields_check_loop,loop.eq_def]
    simp only [step,bind_ok,bind_tc_ok]
    exact ih _

/-- The checksum of the header is the one of the fields that no link rewrites. -/
theorem header_exact {hash : Checksum} (is : Checks σ hash) (d : Slice Std.U8) (room : 8456 ≤ d.val.length) :
    CacheHeader.static_check (σ := σ) d = ok ⟨headerCheck hash d.val⟩ := by
  obtain ⟨a,ra,av⟩ := Stub.head d 32#usize (by scalar_tac)
  obtain ⟨b,rb,bv⟩ := Stub.middle d 64#usize 102#usize (by decide) (by scalar_tac)
  obtain ⟨c,rc,cv⟩ := Stub.middle d 103#usize 112#usize (by decide) (by scalar_tac)
  obtain ⟨e,re,ev⟩ := Stub.middle d 248#usize 8456#usize (by decide) (by scalar_tac)
  have entries : ENTRIES_OFFSET = ok 8456#usize := entries_offset
  simp only [CacheHeader.static_check,entries,global_simps,core.slice.index.Slice.index,ra,rb,rc,re,bind_ok,bind_tc_ok,
    bald_input_cache_check.fields_check,core.array.iter.IntoIter.into_iter,fields_loop is]
  congr 3
  simp only [Array.make,Array.from_val,List.map_cons,List.map_nil,av,bv,cv,ev,fixed,part,Stub.field,headerLength,keysLength,UScalar.ofNatCore_val_eq,List.drop_zero]

#print axioms tables_exact
#print axioms header_exact
end CacheChecks
