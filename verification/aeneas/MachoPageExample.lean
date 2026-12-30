import MachoPagePairs
import MachoSealAccepted
import Batteries.Tactic.OpenPrivate

/-! The hypotheses of `signature_accepted` and `paired_are` hold together, for any SHA-256 that is right: a signed file of 16 bytes, and one without pages. -/
open Aeneas Aeneas.Std Result bald_macho_sign
open MachoBytes (raw)
open MachoSeal (digest)
open MachoPageHash (bytes Agrees)
open private rounds block initial from CoreLinkSha
namespace MachoPageExample
set_option linter.unusedSimpArgs false
open CoreLink.Sha (sha256 pad)

theorem rounds_long (h w : _root_.Array UInt32) : ∀ n a b c d e f g x, (rounds h w n a b c d e f g x).size = 8 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intros; exact ih ..
theorem block_long (h : _root_.Array UInt32) (m : ByteArray) (p : Nat) : (block h m p).size = 8 := by
  unfold block
  simp only [Id.run,pure,Bind.bind]
  exact rounds_long ..

/-- A hash has 32 bytes. -/
theorem sha_long (m : ByteArray) : (sha256 m).size = 32 := by
  have go : ∀ (l : List Nat) (h : _root_.Array UInt32), h.size = 8 → (l.foldl (fun h i => block h (pad m) (64*i)) h).size = 8 := by
    intro l
    induction l with
    | nil => intro h e; exact e
    | cons i l ih => intro h _; exact ih _ (block_long ..)
  have out : ∀ (l : List UInt32) (o : ByteArray), (l.foldl (fun (o : ByteArray) (x : UInt32) => (((o.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push x.toUInt8) o).size =
      o.size+4*l.length := by
    intro l
    induction l with
    | nil => intro o; rfl
    | cons x l ih => intro o; rw [List.foldl_cons,ih]; simp [ByteArray.size_push]; omega
  unfold sha256
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',← Array.forIn_toList,List.forIn_pure_yield_eq_foldl,Id.run_pure,pure_bind]
  rw [out]
  have := go (List.range' 0 [:(pad m).size/64].size) initial rfl
  rw [Array.length_toList,this]; rfl
/-- A hash as Bald's array. -/
def hashed (m : ByteArray) : Std.Array Std.U8 32#usize := Array.make 32#usize ((sha256 m).data.toList.map fun b => ⟨b.toBitVec⟩) (by
  have := sha_long m
  simp; exact this)

theorem hashed_is (m : ByteArray) : digest (hashed m) = sha256 m := by
  unfold digest hashed raw
  have same : ((fun b : Std.U8 => (UInt8.ofBitVec b.bv)) ∘ fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) = id := rfl
  simp only [Array.make,Array.from_val,List.map_map]
  rw [show ((sha256 m).data.toList.map _) = (sha256 m).data.toList from (congrArg (List.map · _) same).trans (List.map_id _)]

def few {α : Type} (l : List α) (h : l.length ≤ 100 := by decide) : Slice α := .from l (by scalar_tac)

instance : Foreign Unit where
  function0 s := ok (hashed (bytes s))
  function1 p := ok (Array.make 2#usize [hashed (bytes (p.val.headD (few []))),hashed (bytes ((p.val[1]?).getD (few [])))] (by simp))

theorem agrees : Agrees := fun s => ⟨_,by unfold bald_sha256.sha256; rfl,hashed_is _⟩
theorem twice : MachoPagePairs.Twice := by
  intro a b r run
  unfold bald_sha256.sha256_pair at run
  obtain rfl := LoopInverse.got (show ok _ = ok r from run)
  exact ⟨hashed (bytes a),hashed (bytes b),by simp [Array.make],hashed_is _,hashed_is _⟩

/-! ## A signature -/

/-- The bytes that are signed. -/
def start : List UInt8 := List.replicate 16 1
def hashes : Slice (Std.Array Std.U8 32#usize) := few [hashed ⟨start.toArray⟩]

theorem accepted : ∃ (out : alloc.vec.Vec Std.U8) (b : ByteArray) (h : MachoLink.Runtime.Header) (d : MachoLink.Runtime.Directory), d.Valid b h ⟨16,out.val.length⟩ := by
  have wrote := MachoSeal.written (few []) 16#u64 0#u64 16#u64 false hashes (by simp [hashes,few]; decide) (by simp [few,raw]) (by decide) (by simp [hashes,few])
  have signs := MachoSeal.encode_signs (few []) 16#usize 16#u64 0#u64 16#u64 false hashes (by decide)
  rw [wrote] at signs
  obtain ⟨out,run,same⟩ := signs
  let b : ByteArray := MachoLink.Tables.file (start ++ raw out.val)
  let text : MachoLink.Segment := ⟨⟨"__TEXT",0,16,0,16,true,false,true⟩,5,0⟩
  let h : MachoLink.Runtime.Header := { (default : MachoLink.Runtime.Header) with segments := #[text], kind := 8 }
  refine ⟨out,b,h,MachoSealAccepted.signature_accepted run (by decide) (b := b) ?_ ?_ (by decide) ?_ (t := text) (by rfl) ⟨rfl,rfl⟩ (by rfl)⟩
  · exact (MachoLink.Tables.holds_append.mp (MachoLink.Tables.holds_file (start ++ raw out.val))).2
  · show _ = (MachoLink.Tables.file (start ++ raw out.val)).size
    rw [MachoLink.Tables.file_size,List.length_append,MachoBytes.raw_length]; rfl
  · have front : b.extract 0 16 = ⟨start.toArray⟩ := by
      show (MachoLink.Tables.file (start ++ raw out.val)).extract 0 16 = _
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      simp [MachoLink.Tables.file,start]
    show _ = (_root_.Array.range 1).map fun i => sha256 (b.extract (i*4096) (min 16 ((i+1)*4096)))
    rw [show (_root_.Array.range 1) = #[0] from rfl]
    simp only [List.map_toArray,List.map_cons,List.map_nil]
    show _ = #[sha256 (b.extract 0 16)]
    rw [front]
    simp [hashes,few,hashed_is]

/-! ## The hashes of a file -/

theorem hashed_file : ∃ out : alloc.vec.Vec MachoPagePairs.Hash, (out.val.map digest).toArray = MachoLink.Tables.pageHashes (bytes (few [])) 0 4096 := by
  have run : ∃ out, paired_page_hashes .alone (few []) = ok out := by
    obtain ⟨page,shift,wshift,is⟩ := MachoPageHash.page_size
    obtain ⟨n,n_,low,high⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds (Slice.len (few [] : Slice Std.U8)) page (by omega))
    have n0 : n = 0#usize := UScalar.eq_of_val_eq (by rw [is] at high low; simp [few] at high low; show n.val = 0; omega)
    subst n0
    have made : ∃ v : alloc.vec.Vec MachoPagePairs.Hash, alloc.vec.from_elem_global (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) 0#usize = ok v ∧ v.val = [] := by
      obtain ⟨v,run,are,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) 0#usize (by
        obtain ⟨v,run,is⟩ := Straight.result (core.array.CloneArray.clone_spec core.clone.CloneU8 (Array.repeat 32#usize 0#u8) (fun _ _ => rfl))
        show core.array.CloneArray.clone _ _ = _
        rw [run,← is]))
      exact ⟨v,run,by rw [are]; rfl⟩
    obtain ⟨v,made,none_⟩ := made
    have run16 : HASH_RUN.val = 16 := by unfold HASH_RUN; rfl
    obtain ⟨w,checked,wrapped,w_⟩ := Straight.timesSize HASH_RUN page (by rw [run16,is]; scalar_tac)
    have w_ : w.val = 16*4096 := by rw [w_,run16,is]
    unfold paired_page_hashes
    simp only [shift,wshift,lift,bind_ok,n_,made,checked,wrapped]
    generalize lent : v.deref_mut = d
    obtain ⟨t,back⟩ := d
    have t_ : t.val = [] := by rw [← none_,show t = v.slice from (congrArg Prod.fst lent).symm]; rfl
    simp only [uncurry]
    rw [ParLaws.chunks_mut_ok .alone _ (by rw [run16]; decide)]
    simp only [bind_ok]
    rw [ParLaws.chunks_ok .alone _ (by omega)]
    simp only [bind_ok,uncurry]
    rw [ParLaws.zip_parallel (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice MachoPagePairs.Hash)
      (into := rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Std.U8) (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
      _ (ParLaws.gives_chunks_mut .alone _ HASH_RUN)]
    simp only [bind_ok,uncurry]
    have no1 : bald_par.pieces HASH_RUN.val t = [] := by simp [bald_par.pieces,t_,run16]
    have g := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice MachoPagePairs.Hash)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8) (ParLaws.gives_chunks_mut .alone t HASH_RUN) (ParLaws.gives_chunks .alone (few []) w)
    rw [no1] at g
    obtain ⟨c,put⟩ : ∃ c, bald_par.Lends.put (⟨.alone,t,HASH_RUN⟩ : rayon.slice.chunks.ChunksMut MachoPagePairs.Hash) [] = ok c := by
      refine ⟨_,dite_eq_left (show _ ∧ _ from ⟨?_,?_⟩)⟩
      · show _ = (bald_par.pieces HASH_RUN.val t).map _
        rw [no1]
      · show _ = t.val.length
        rw [t_]; rfl
    have done_ := ParLaws.for_each_ok (fn := paired_page_hashes.closure.Insts.CoreOpsFunctionFnTuplePairMut2SliceArrayU832Shared3SliceU8Tuple) page g (out := [])
      (after := ⟨c,⟨.alone,few [],w⟩⟩) rfl (by simp only [bald_par.Lends.put] at put ⊢; rw [put]; simp only [bind_ok])
    exact ⟨_,(Straight.pass done_ _).trans rfl⟩
  obtain ⟨out,run⟩ := run
  exact ⟨out,by simpa [few] using MachoPagePairs.paired_are agrees twice run⟩

#print axioms accepted
#print axioms hashed_file
end MachoPageExample
