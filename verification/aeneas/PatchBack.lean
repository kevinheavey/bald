import PatchSplit

/-! **A patch blob reads back as it was written.** What a later link decodes from the blob of an object
is the object's fingerprint and its place in the output, table by table. -/
open Aeneas Aeneas.Std Result
namespace PatchBack
open CacheImage CacheFields CacheWrites CacheBytes CacheEncode PatchHead PatchRows PatchTables PatchWrite PatchSections PatchSnapshots PatchLayout PatchCounts PatchJobs PatchPlan PatchSaved PatchSplit
open bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header bald_input_cache_fingerprint.bald_input_window_proof
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-! ### The marks of the jobs leave the rest of a flag alone -/

private theorem mark_keeps : ∀ b : Std.U8, (b = 128#u8 ∨ b = 64#u8) → ∀ f : Std.U8, kind (f ||| b) = kind f ∧ windowed (f ||| b) = windowed f := by
  have all : ∀ b : BitVec 8, (b = 128#8 ∨ b = 64#8) → ∀ f : BitVec 8, (f ||| b) &&& 56#8 = f &&& 56#8 ∧ ((f ||| b) &&& 4#8 = 0#8 ↔ f &&& 4#8 = 0#8) := by decide
  rintro b h f
  have h : b.bv = 128#8 ∨ b.bv = 64#8 := h.imp (congrArg _) (congrArg _)
  obtain ⟨x,y⟩ := all b.bv h f.bv
  refine ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat x),?_⟩
  have y : (f ||| b) &&& 4#u8 = 0#u8 ↔ f &&& 4#u8 = 0#u8 := ⟨fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat (y.mp (congrArg UScalar.bv h))),fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat (y.mpr (congrArg UScalar.bv h)))⟩
  simp only [windowed,ne_eq,y]

theorem marked_map {α : Type} (g : Std.U8 → α) (same : ∀ b : Std.U8, (b = 128#u8 ∨ b = 64#u8) → ∀ f, g (f ||| b) = g f) (l : List Section) : ∀ (js : List Job) (fs : Bytes),
    (marked l fs js).map g = fs.map g
  | [], _ => rfl
  | j :: js, fs => by
    have or_ : ∀ (l : Bytes) i b, (b = 128#u8 ∨ b = 64#u8) → (orAt l i b).map g = l.map g := fun l i b h => by
      apply List.ext_getElem?
      intro k
      simp only [orAt,List.getElem?_map,List.getElem?_modify]
      cases l[k]? <;> simp
      split <;> simp [same b h]
    change (marked l (mark l fs j) js).map g = _
    rw [marked_map g same l js]
    unfold mark; dsimp only
    split <;> split <;> simp only [or_ _ _ _ (.inl rfl),or_ _ _ _ (.inr rfl)]

theorem flag_kind (s : Section) : (hashed (flagOf s) = isHashed s.check ∧ sized (flagOf s) = stores s.check ∧ windowed (flagOf s) = s.relocated) ∧ Known (flagOf s) := by
  unfold flagOf
  cases s.eligible <;> cases s.pad <;> cases s.relocated <;> cases s.check <;> simp +decide [hashed,sized,windowed,Known,kind,stores,isHashed]

private theorem counted_by {T : Type} (g : Std.U8 → Bool) (same : ∀ b : Std.U8, (b = 128#u8 ∨ b = 64#u8) → ∀ f, g (f ||| b) = g f) (row : Section → List T)
    (has : ∀ s, (row s).length = if g (flagOf s) then 1 else 0) (l : List Section) (js : List Job) : (l.flatMap row).length = (marked l (flagsOf l) js).countP g := by
  have : (marked l (flagsOf l) js).countP g = (flagsOf l).countP g := by
    have := congrArg (List.countP id) (marked_map g same l js (flagsOf l))
    simpa [List.countP_map] using this
  rw [this]
  unfold flagsOf
  generalize l = k
  induction k with
  | nil => rfl
  | cons x k ih =>
    rw [List.flatMap_cons,List.length_append,ih,has,List.map_cons,List.countP_cons]; omega

/-- The tables of an input agree with its header. -/
theorem fits {i : Input σ} {h : PatchBlobHeader} (head : Heads i h) (inside : ∀ j ∈ i.jobs.val, (j.section : Std.U32).val < (secs i).length) : Fits h (tablesOf i) := by
  have k1 : ∀ b : Std.U8, (b = 128#u8 ∨ b = 64#u8) → ∀ f, sized (f ||| b) = sized f := fun b h f => by simp only [sized,(mark_keeps b h f).1]
  have k2 : ∀ b : Std.U8, (b = 128#u8 ∨ b = 64#u8) → ∀ f, hashed (f ||| b) = hashed f := fun b h f => by simp only [hashed,(mark_keeps b h f).1]
  have k3 : ∀ b : Std.U8, (b = 128#u8 ∨ b = 64#u8) → ∀ f, windowed (f ||| b) = windowed f := fun b h f => (mark_keeps b h f).2
  constructor
  · rw [tablesOf,flags_length,head.sections]
  · intro f mem
    have := marked_map Known (fun b h f => by simp only [Known,(mark_keeps b h f).1]) (secs i) i.jobs.val (flagsOf (secs i))
    have mem : Known f ∈ (marked (secs i) (flagsOf (secs i)) i.jobs.val).map Known := List.mem_map_of_mem mem
    rw [this,flagsOf,List.map_map] at mem
    obtain ⟨s,_,e⟩ := List.mem_map.mp mem
    exact e.mp (flag_kind s).2
  · exact counted_by sized k1 _ (fun s => by rw [(flag_kind s).1.2.1]; unfold PatchSections.sizeOf; split <;> rfl) _ _
  · exact counted_by hashed k2 _ (fun s => by rw [(flag_kind s).1.1]; unfold hashOf; split <;> rfl) _ _
  · exact counted_by windowed k3 _ (fun s => by rw [(flag_kind s).1.2.2]; unfold windowOf; split <;> rfl) _ _
  · change (starts _ (recordsKept i)).length = _; rw [starts_length,recordsKept_length,head.incremental,head.sections]
  · change (lens (recordsKept i)).length = _; rw [lens_length,recordsKept_length,head.incremental,head.sections]
  · exact head.sizes.symm
  · change (i.symtab_slots.val.map _).length = _; rw [List.length_map,head.slots]
  · change (i.dynsym_slots.val.map _).length = _; rw [List.length_map,head.dynamic]
  · change ((framesKept i).map _).length = _; rw [List.length_map,head.frames]
  · change (i.jobs.val.map _).length = _; rw [List.length_map,head.jobs]
  · intro x mem
    obtain ⟨j,here,rfl⟩ := List.mem_map.mp mem
    rw [head.sections]; exact inside j here

/-- Every record ends before the window proofs. -/
theorem records_inside : ∀ (l : List (Option Bytes)) (p : Nat), finish p l ≤ Std.U32.max → ∀ x ∈ (starts p l).zip (lens l), x.1.val + x.2.val ≤ finish p l
  | [], _, _, x, mem => by simp [starts] at mem
  | none :: l, p, small, x, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · have := finish_le l p
      change (word 0).val + (word 0).val ≤ _
      rw [word_val (by omega)]; omega
    · exact records_inside l p small x mem
  | some r :: l, p, small, x, mem => by
    have a := finish_le l (up (p + r.length)); have b := up_le (p + r.length)
    simp only [finish] at small ⊢
    rcases List.mem_cons.mp mem with rfl | mem
    · change (word p).val + (word r.length).val ≤ _
      rw [word_val (by omega),word_val (by omega)]; omega
    · exact records_inside l _ small x mem

private theorem proofs_bit : ∀ i o p : Bool, ∀ v : Std.U8, v.val = bit i + 2 * bit o + 4 * bit p → ((v &&& 4#u8) != 0#u8) = p := by
  have all : ∀ i o p : Bool, ∀ v : BitVec 8, v.toNat = bit i + 2 * bit o + 4 * bit p → (v &&& 4#8 = 0#8 ↔ p = false) := by decide
  intro i o p v h
  have := all i o p v.bv h
  have : v &&& 4#u8 = 0#u8 ↔ p = false := ⟨fun h => this.mp (congrArg UScalar.bv h),fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat (this.mpr h))⟩
  cases p <;> simp_all

variable [Calls σ]

/-- The tables and the window proofs come apart where the writer put them together. -/
theorem taken_apart {i : Input σ} {h : PatchBlobHeader} (head : Heads i h) {d : Slice Std.U8} (first : ∃ b, b.length = 112 ∧ Stores b h ∧ At d.val 0 b)
    (last : At d.val (proofsAt i) i.fingerprint.window_proofs.val) (length : d.val.length = proofsAt i + i.fingerprint.window_proofs.val.length)
    (whole : whole_proofs (σ := σ) (alloc.vec.Vec.deref i.fingerprint.window_proofs) (alloc.vec.Vec.len i.fingerprint.secs) = ok true) :
    ∃ b w, split_payload (σ := σ) d h.section_count = ok (some (b,w)) ∧ b.val = d.val.take (proofsAt i) ∧
      (if i.fingerprint.window_proofs.val = [] then w.entries.val = [] else
        ∃ z, WindowProofs.split (σ := σ) (alloc.vec.Vec.deref i.fingerprint.window_proofs) h.section_count = ok (some (z,w)) ∧ z.val = []) := by
  obtain ⟨m,ml,ms,here⟩ := first
  obtain ⟨o,mode⟩ := ms.mode
  have long := here.2; rw [ml] at long
  have dv : (alloc.vec.Vec.deref i.fingerprint.window_proofs).val = i.fingerprint.window_proofs.val := by simp [alloc.vec.Vec.deref]
  have count : alloc.vec.Vec.len i.fingerprint.secs = h.section_count := UScalar.eq_of_val_eq (by rw [head.sections]; simp)
  have at24 : d.val[24]? = some (d.val[24]'(by omega)) := List.getElem?_eq_getElem _
  generalize (d.val[24]'(by omega)) = v at at24
  have mv : v.val = num m 24 1 := by
    have same : m[24]? = some v := by rw [← at_get here (by omega)]; exact at24
    have : part m 24 1 = [v] := by
      apply List.ext_getElem?
      intro k
      simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
      cases k with
      | zero => simpa using same
      | succ k => simp
    rw [num,this]; simp [Stub.unsigned]
  have bit_ := proofs_bit _ _ _ v (mv.trans mode)
  have off : PATCH_MODE_OFFSET = 24#usize := by simp only [global_simps]
  have four : PATCH_WINDOW_PROOFS = 4#u8 := by simp only [global_simps]
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) d 24#usize = ok (some v) := by
    have at_ : d[24#usize]? = some v := at24
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,at_]
  have mask : core.ops.bit.BitAndSharedU8.bitand v 4#u8 = ok (v &&& 4#u8) := rfl
  have a_ := last; have l_ := length
  rw [head.proofs] at bit_
  by_cases none_ : i.fingerprint.window_proofs.val = []
  · have bit_ : (v &&& 4#u8 != 0#u8) = false := by rw [bit_]; simp [none_]
    obtain ⟨w,dw,we⟩ : ∃ w, WindowProofs.Insts.CoreDefaultDefault.default = ok w ∧ w.entries.val = [] :=
      ⟨⟨Slice.new _⟩,by simp [WindowProofs.Insts.CoreDefaultDefault.default,Shared0Slice.Insts.CoreDefaultDefault.default],rfl⟩
    refine ⟨d,w,?_,?_,by rw [ite_eq_left none_]; exact we⟩
    · unfold split_payload
      follow [off,four,↓known got,↓known (some_try v),↓known mask,bit_,Bool.false_eq_true,↓reduceIte,↓known dw]
    · rw [none_] at l_; rw [List.take_of_length_le (by simp at l_; omega)]
  · have bit_ : (v &&& 4#u8 != 0#u8) = true := by rw [bit_]; simp [none_]
    rw [count] at whole
    have some_ : core.slice.Slice.is_empty (alloc.vec.Vec.deref i.fingerprint.window_proofs) = ok false := by
      simp [core.slice.Slice.is_empty,dv,none_]
    unfold whole_proofs at whole
    simp only [some_,bind_ok,bind_tc_ok,Bool.false_eq_true,↓reduceIte] at whole
    obtain ⟨o,apart,whole⟩ := bound whole
    cases o with
    | none => simp [core.option.Option.is_some_and] at whole
    | some x =>
      obtain ⟨z,w⟩ := x
      have ze : z.val = [] := by
        simpa [core.option.Option.is_some_and,whole_proofs.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1SliceU8WindowProofsBool.call_once,core.slice.Slice.is_empty] using whole
      have cut : d.val = d.val.take (proofsAt i) ++ (alloc.vec.Vec.deref i.fingerprint.window_proofs).val := by
        have e := a_.1
        rw [part,Stub.field,List.take_of_length_le (by simp; omega)] at e
        rw [dv,← e,List.take_append_drop]
      obtain ⟨b,run,bv,_⟩ := split_suffix cut apart
      refine ⟨b,w,?_,by rw [bv,ze,List.append_nil],by rw [ite_eq_right none_]; exact ⟨z,apart,ze⟩⟩
      unfold split_payload
      follow [off,four,↓known got,↓known (some_try v),↓known mask,bit_,↓reduceIte]
      exact run

theorem at_take {d : Bytes} {k n : Nat} {x : Bytes} (h : At d k x) (room : k + x.length ≤ n) : At (d.take n) k x := by
  have := h.2
  refine ⟨?_,by rw [List.length_take]; omega⟩
  conv => rhs; rw [← h.1]
  simp only [part,Stub.field]
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
theorem saved_take {d : Bytes} {n : Nat} : ∀ (l : List (Option Bytes)) (p : Nat), finish p l ≤ n → Saved d p l → Saved (d.take n) p l
  | [], _, _, _ => trivial
  | none :: l, p, room, h => saved_take l p room h
  | some r :: l, p, room, h => by
    have a := finish_le l (up (p + r.length)); have b := up_le (p + r.length)
    simp only [finish] at room
    exact ⟨at_take h.1 (by omega),saved_take l _ room h.2⟩
omit [Calls σ] in
theorem tables_end (i : Input σ) : (tablesOf i).stop = (tablesOf i).jobsAt + 16 * (tablesOf i).jobs.length ∧ (tablesOf i).stop ≤ recordsAt i := ⟨rfl,by rw [stop_up]; exact up_le _⟩

/-- **What the writer makes of an object, the reader gives back.** -/
theorem read_back {i : Input σ} {p : PatchBlobPlan (σ := σ)} (made : PatchBlobPlan.new i = ok (some p)) (native : i.fingerprint.arch ≠ .Riscv64)
    (inside : ∀ j ∈ i.jobs.val, (j.section : Std.U32).val < (secs i).length) (frame : ∀ s, framesSection i = some s → (s : Std.U32).val ≠ 2 ^ 32 - 1)
    (buf : Slice Std.U8) (len : buf.len = p.layout.encoded_len) :
    ∃ e v, PatchBlobPlan.encode_into p buf = ok (some (),e) ∧ decode_patch_blob (σ := σ) e = ok (some v) ∧ Heads i p.header ∧ View p.header (tablesOf i) v ∧
      Saved v.blob.val (recordsAt i) (recordsKept i) ∧
      (if i.fingerprint.window_proofs.val = [] then v.window_proofs.entries.val = [] else
        ∃ z, WindowProofs.split (σ := σ) (alloc.vec.Vec.deref i.fingerprint.window_proofs) p.header.section_count = ok (some (z,v.window_proofs)) ∧ z.val = []) := by
  obtain ⟨e,run,holds⟩ := encoded made native inside frame buf len
  obtain ⟨s,plan⟩ := planned made
  have head := plan.heads
  have other : p.header.arch ≠ .Riscv64 := fun e => by
    have := head.arch; rw [e] at this
    exact native (ok_injective this).symm
  obtain ⟨b,w,split_,bv,proofs⟩ := taken_apart head holds.head holds.proofs holds.length plan.proofs
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := in_order i
  have small := (agree plan other).small; have total := (agree plan other).length
  have l_ := holds.length
  have bl : b.val.length = proofsAt i := by rw [bv,List.length_take]; omega
  have order := tables_end i
  have st := holds.tables
  have cut : ∀ {k : Nat} {x : Bytes}, At e.val k x → k + x.length ≤ (tablesOf i).stop → At b.val k x := fun h room => by rw [bv]; exact at_take h (by omega)
  have stored : Stored (tablesOf i) b.val := by
    refine ⟨cut st.flags ?_,cut st.sizes ?_,cut st.hashes ?_,cut st.windows ?_,cut st.offsets ?_,cut st.lengths ?_,cut st.symbols ?_,cut st.slots ?_,cut st.dynamic ?_,cut st.frames ?_,cut st.jobs ?_⟩
    · have fl : (tablesOf i).flags.length = (secs i).length := flags_length _ i
      rw [fl]; omega
    all_goals simp only [CacheGc.words4_length,CacheGc.words8_length,pairs_length,triples_length]
    all_goals omega
  obtain ⟨m,ml,ms,here⟩ := holds.head
  have first : e.val.take 112 = m := by have := here.1; rwa [ml,part,Stub.field,List.drop_zero] at this
  have records : ∀ x ∈ (tablesOf i).offsets.zip (tablesOf i).lengths, x.1.val + x.2.val ≤ b.val.length := fun x mem => by
    rw [bl]; exact records_inside (recordsKept i) (recordsAt i) (by change proofsAt i ≤ _; omega) x mem
  obtain ⟨v,decode,view,wv,blob⟩ := read_exact (by have := here.2; omega) (first ▸ ms) other head.small.1 split_ (fits head inside) stored records
  refine ⟨e,v,run,decode,head,view,?_,by rw [wv]; exact proofs⟩
  rw [blob,bv]
  exact saved_take _ _ (Nat.le_refl _) holds.records

#print axioms read_back
