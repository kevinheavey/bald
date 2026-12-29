import WasmLinkFrames

/-! Room for later edits doesn't change what a module is. For `--incremental`, Bald spells the sizes of sections that may grow with five
bytes, and puts custom sections of zeros after them (`bald_wasm_room::reserve`). `Roomed` says which files can come of
that, and `decode_roomed` that they hold the same module, but for those custom sections. -/
namespace WasmLink.Tables
open CoreLink

/-! ## Readers don't look back -/

/-- What `g` reads depends only on what follows, not on what stands before it. -/
def Slides (g : Get α) : Prop :=
  ∀ a b s i v q, g (a ++ s) (a.size+i) = .ok (v, q) → ∃ k, q = a.size+k ∧ g (b ++ s) (b.size+i) = .ok (v, b.size+k)

private theorem same_byte (a b s : ByteArray) (i : Nat) : (a ++ s)[a.size+i]? = (b ++ s)[b.size+i]? := by
  by_cases h : i < s.size
  · rw [getElem?_pos _ _ (by simp; omega), getElem?_pos _ _ (by simp; omega), ByteArray.getElem_append_right (by omega),
      ByteArray.getElem_append_right (by omega)]
    simp
  · rw [getElem?_neg _ _ (by simp; omega), getElem?_neg _ _ (by simp; omega)]

theorem Slides.pure (v : α) : Slides (Pure.pure v) := by
  intro a b s i w q h
  simp only [Pure.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨i, rfl, rfl⟩

theorem Slides.fail : Slides (Get.fail reason : Get α) := by intro a b s i w q h; simp [Get.fail] at h

theorem Slides.bind {g : Get α} {f : α → Get β} (h : Slides g) (k : ∀ v, Slides (f v)) : Slides (g >>= f) := by
  intro a b s i w q r
  simp only [Bind.bind] at r ⊢
  split at r
  · rename_i v j e
    obtain ⟨n, rfl, e'⟩ := h a b s i v j e
    rw [e']
    exact k v a b s n w q r
  · simp at r

theorem Slides.check : Slides (Get.check test reason) := by
  unfold Get.check; split
  · exact .pure _
  · exact .fail

theorem Slides.byte : Slides Get.byte := by
  intro a b s i v q h
  have same := same_byte a b s i
  unfold Get.byte at h ⊢
  split at h
  · rename_i l
    have l' : b.size+i < (b ++ s).size := by simp at l ⊢; omega
    rw [getElem?_pos (a ++ s) _ l, getElem?_pos (b ++ s) _ l'] at same
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨i+1, by omega, by rw [dite_eq_left l', Option.some.inj same, Nat.add_assoc]⟩
  · simp at h

theorem Slides.bytes (n : Nat) : Slides (Get.bytes n) := by
  intro a b s i v q h
  unfold Get.bytes at h ⊢
  split at h
  · rename_i l
    have l' : b.size+i+n ≤ (b ++ s).size := by simp at l ⊢; omega
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨i+n, by omega, ?_⟩
    rw [ite_eq_left l', Nat.add_assoc, Nat.add_assoc, ByteArray.extract_append_size_add, ByteArray.extract_append_size_add]
  · simp at h

theorem Slides.unsigned (bits : Nat) : Slides (getUnsigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    unfold getUnsigned
    refine .bind .byte fun c => ?_
    dsimp only
    split
    · exact .bind .check fun _ => .pure _
    · split
      · exact .fail
      · exact .bind (ih _ (by omega)) fun _ => .pure _

theorem Slides.signed (bits : Nat) : Slides (getSigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    unfold getSigned
    refine .bind .byte fun c => ?_
    dsimp only
    split
    · exact .bind .check fun _ => .pure _
    · split
      · exact .fail
      · exact .bind (ih _ (by omega)) fun _ => .pure _

theorem Slides.fixed (n : Nat) : Slides (getFixed n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact .bind .byte fun _ => .bind ih fun _ => .pure _

theorem Slides.form {c : Codec α} (h : Slides c.get) : Slides (c.form f g k).get := .bind h fun _ => .pure _

theorem Slides.filter {c : Codec α} (h : Slides c.get) : Slides (c.filter test reason).get :=
  .bind h fun _ => .bind .check fun _ => .pure _

theorem Slides.pair {c : Codec α} {d : Codec β} (h : Slides c.get) (k : Slides d.get) : Slides (c.pair d).get :=
  .bind h fun _ => .bind k fun _ => .pure _

theorem Slides.blob : Slides Codec.blob.get := .bind (.unsigned 32) fun _ => .bytes _

theorem Slides.many {g : Get α} (h : Slides g) (n : Nat) (found : Array α) : Slides (g.many n found) := by
  induction n generalizing found with
  | zero => exact .pure _
  | succ n ih => exact .bind h fun _ => ih _

theorem Slides.constant : Slides constant.get := by
  refine .bind .byte fun c => ?_
  unfold constantArm
  split
  · exact .form (.signed 32)
  · exact .form (.signed 64)
  · exact .form (.fixed 4)
  · exact .form (.fixed 8)
  · exact .form (.bind (.filter (.unsigned 32)) fun _ => .bind (.fixed 16) fun _ => .pure _)
  · exact .form (.unsigned 32)
  · exact .form (.filter (.signed 33))
  · exact .form (.unsigned 32)
  · split
    · exact .pure _
    · exact .fail

theorem Slides.constants (n : Nat) (found : List Constant) : Slides (getConstants n found) := by
  induction n generalizing found with
  | zero => exact .fail
  | succ n ih =>
    intro a b s i v q r
    unfold getConstants at r ⊢
    simp only [← same_byte a b s i]
    split at r
    · rename_i h
      simp only [Except.ok.injEq, Prod.mk.injEq] at r
      obtain ⟨rfl, rfl⟩ := r
      exact ⟨i+1, by omega, by simp [h, Nat.add_assoc]⟩
    · rename_i h
      rw [ite_eq_right h]
      exact Slides.bind .constant (fun _ => ih _) a b s i v q r

theorem Slides.expr : Slides expr.get := by
  intro a b s i v q r
  have fuel : (b ++ s).size-(b.size+i) = (a ++ s).size-(a.size+i) := by simp; omega
  unfold Tables.expr Tables.constants at r ⊢
  dsimp only at r ⊢
  rw [fuel]
  split at r
  · rename_i is j e
    obtain ⟨k, rfl, e'⟩ := Slides.constants _ _ a b s i is j e
    simp only [Except.ok.injEq, Prod.mk.injEq] at r
    obtain ⟨rfl, rfl⟩ := r
    exact ⟨k, rfl, by simp only [e', ByteArray.extract_append_size_add]⟩
  · simp at r

theorem Slides.placement (flags : Nat) : Slides (placement flags).get := by
  unfold Tables.placement
  split
  · exact .form .expr
  · exact .pure _
  · exact .form (.pair (.unsigned 32) .expr)
  · exact .pure _

theorem Slides.dataEntry : Slides dataEntry.get := by
  refine .bind (.unsigned 32) fun flags => ?_
  dsimp only
  split
  · exact .bind (.pair (.placement _) .blob) fun _ => .pure _
  · exact .fail

/-- The number before a list of data segments can be spelled in another way. -/
theorem data_recounted {n : Nat} {short long rest : ByteArray} {ds : Array Data} (a : Reads Codec.u32.get short n)
    (b : Reads Codec.u32.get long n) (h : dataSection.get (short ++ rest) = .ok ds) : dataSection.get (long ++ rest) = .ok ds := by
  have read (c : ByteArray) (r : Reads Codec.u32.get c n) :
      Tables.dataEntry.vec.get (c ++ rest) 0 = Tables.dataEntry.get.many n #[] (c ++ rest) (c.size+0) := by
    simp only [Codec.vec, Bind.bind, r (c ++ rest) 0 (At.whole _).left, Nat.zero_add, Nat.add_zero]
  unfold dataSection Codec.block at h ⊢
  dsimp only at h ⊢
  obtain ⟨⟨v, stop⟩, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, h2, h⟩ := bind_ok.mp h
  cases h
  rw [read _ a] at h1
  obtain ⟨k, rfl, h1'⟩ := Slides.many .dataEntry n #[] short long rest 0 v stop h1
  have h2 := require_ok.mp h2
  refine bind_ok.mpr ⟨(v, long.size+k), (read _ b).trans h1', bind_ok.mpr ⟨(), require_ok.mpr ?_, rfl⟩⟩
  simp only [ByteArray.size_append, beq_iff_eq] at h2 ⊢
  omega

private theorem stands_of_spelled {b : ByteArray} {p : Nat} {s : List UInt8} (h : Spelled b p s) (le : p ≤ b.size) : At b p s.toByteArray := by
  induction s generalizing p with
  | nil =>
    refine ⟨b.extract 0 p, b.extract p b.size, ?_, by simp; omega⟩
    simp only [List.toByteArray_nil, ByteArray.append_empty, ByteArray.extract_append_extract]
    simp [Nat.max_eq_right le]
  | cons c cs ih =>
    obtain ⟨⟨lt, e⟩, rest⟩ := h
    obtain ⟨pre, post, same, size⟩ := ih rest lt
    have split : (c :: cs).toByteArray = single c ++ cs.toByteArray := by apply ByteArray.ext; simp [single]
    have cut : pre = b.extract 0 p ++ single c := by
      have : pre = b.extract 0 (p+1) := by rw [same, ByteArray.append_assoc, ← size, ByteArray.extract_append_eq_left rfl]
      rw [this, ← e]
      apply ByteArray.ext
      simp only [ByteArray.data_extract, ByteArray.data_append, single, List.data_toByteArray]
      apply Array.ext'
      have lt' : p < b.data.size := lt
      simp only [Array.toList_extract, Array.toList_append, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      rw [List.take_add_one]
      simp only [Array.getElem?_toList, Array.getElem?_eq_getElem lt']
      rfl
    refine ⟨b.extract 0 p, post, ?_, by simp; omega⟩
    rw [split, ← ByteArray.append_assoc, ← cut]
    exact same

/-- The number of data segments, and what follows it. -/
theorem counted_data {c : ByteArray} {ds : Array Data} (h : dataSection.get c = .ok ds) :
    ∃ n short rest, Reads Codec.u32.get short n ∧ c = short ++ rest ∧ getUnsigned 32 c 0 = .ok (n, short.size) := by
  unfold dataSection Codec.block Codec.vec at h
  obtain ⟨⟨v, stop⟩, h, _⟩ := bind_ok.mp h
  simp only [Bind.bind] at h
  split at h
  · rename_i n q read
    have read : getUnsigned 32 c 0 = .ok (n, q) := read
    obtain ⟨fits, k, pos, le, rfl, bound, spelled⟩ := (getUnsigned_iff 32 (by decide) _ _ _ _).mp read
    obtain ⟨pre, rest, same, size⟩ := stands_of_spelled spelled (Nat.zero_le _)
    obtain rfl : pre = .empty := ByteArray.size_eq_zero_iff.mp size
    refine ⟨n, (padded k n).toByteArray, rest, fun b p a => ?_, by simpa using same, by simpa using read⟩
    exact (getUnsigned_iff 32 (by decide) _ _ _ _).mpr ⟨fits, k, pos, le, by simp, bound, Frame.spelled_at a⟩
  · cases h

/-! ## Files with room -/

def roomName : String := "bald.room"

/-- `g` holds what `f` does, though the number of data segments may be spelled in another way. -/
structure Like (f g : Frame) : Prop where
  id : g.id = f.id
  good : g.Good
  contents : g.contents = f.contents ∨ f.id = 11 ∧ ∃ n short long rest, Reads Codec.u32.get short n ∧ Reads Codec.u32.get long n ∧
    f.contents = short ++ rest ∧ g.contents = long ++ rest

/-- A custom section of Bald's own. -/
structure IsRoom (g : Frame) : Prop where
  id : g.id = 0
  good : g.Good
  reads : ∃ data, customSection.get g.contents = .ok ⟨roomName, data⟩

/-- An empty data section, for an edit to add segments to. -/
structure IsEmpty (g : Frame) : Prop where
  id : g.id = 11
  good : g.Good
  reads : dataSection.get g.contents = .ok #[]

/-- The second list has the sections of the first, and room among them. If `bare`, the code gets an empty data section too. -/
inductive Roomed (bare : Bool) : List Frame → List Frame → Prop where
  | done : Roomed bare [] []
  | keep {f g fs gs} : Like f g → (f.id = 10 → bare = false) → Roomed bare fs gs → Roomed bare (f :: fs) (g :: gs)
  | room {g fs gs} : IsRoom g → Roomed bare fs gs → Roomed bare fs (g :: gs)
  | code {f g r d fs gs} : bare = true → f.id = 10 → Like f g → IsRoom r → IsEmpty d → Roomed bare fs gs →
      Roomed bare (f :: fs) (g :: r :: d :: gs)

theorem Roomed.good {bare fs gs} (h : Roomed bare fs gs) : ∀ g ∈ gs, g.Good := by
  induction h with
  | done => simp
  | keep l _ _ ih => simpa using ⟨l.good, ih⟩
  | room r _ ih => simpa using ⟨r.good, ih⟩
  | code _ _ l r d _ ih => simpa using ⟨l.good, r.good, d.good, ih⟩

private def standard (fs : List Frame) : List Part := (fs.map Frame.part).filter (·.1 != 0)

private theorem standard_cons (f : Frame) (fs : List Frame) :
    standard (f :: fs) = if f.id = 0 then standard fs else f.part :: standard fs := by
  by_cases h : f.id = 0 <;> simp [standard, Frame.part, h]

/-- An 11 after each 10. -/
private def follow (ids : List UInt8) : List UInt8 := ids.flatMap fun i => if i = 10 then [10, 11] else [i]

private theorem follow_sub {s t : List UInt8} (h : s.Sublist t) : (follow s).Sublist (follow t) := by
  induction h with
  | slnil => exact .refl _
  | cons a _ ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons a _ ih => exact .append (.refl _) ih

private theorem Roomed.ids {bare fs gs} (h : Roomed bare fs gs) :
    (standard gs).map (·.1) = if bare then follow ((standard fs).map (·.1)) else (standard fs).map (·.1) := by
  induction h with
  | done => cases bare <;> rfl
  | @keep f g fs gs l c _ ih =>
    simp only [standard_cons, l.id]
    split
    · exact ih
    · cases bare with
      | false => simpa [Frame.part, l.id] using ih
      | true =>
        have : f.id ≠ 10 := fun e => Bool.noConfusion (c e)
        simpa [Frame.part, l.id, follow, this] using ih
  | room r _ ih => simpa [standard_cons, r.id] using ih
  | code b c l r d _ ih =>
    subst b
    simpa [standard_cons, l.id, r.id, d.id, c, Frame.part, follow] using ih

private theorem Roomed.order {bare fs gs} (h : Roomed bare fs gs) (none_ : bare = true → ∀ f ∈ fs, f.id ≠ 11)
    (o : ((standard fs).map (·.1)).isSublist Tables.order = true) : ((standard gs).map (·.1)).isSublist Tables.order = true := by
  rw [List.isSublist_iff_sublist] at o ⊢
  rw [h.ids]
  cases bare with
  | false => exact o
  | true =>
    have kept : ((standard fs).map (·.1)).filter (· != 11) = (standard fs).map (·.1) := by
      rw [List.filter_eq_self]
      intro i mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
      simpa [Frame.part] using none_ rfl f hf
    have := follow_sub (o.filter (· != 11))
    rw [kept] at this
    exact this

private theorem label_iff {r : Result α} {v : α} : label w r = .ok v ↔ r = .ok v := by
  cases r <;> simp [label, Except.mapError]

private theorem Roomed.lookup {bare fs gs} (h : Roomed bare fs gs) (none_ : bare = true → ∀ f ∈ fs, f.id ≠ 11) (k : UInt8) :
    (∃ f g, f ∈ fs ∧ Like f g ∧ f.id = k ∧ (standard fs).lookup k = some f.contents ∧ (standard gs).lookup k = some g.contents) ∨
    (standard fs).lookup k = none ∧ ((standard gs).lookup k = none ∨
      k = 11 ∧ ∃ d, IsEmpty d ∧ (standard gs).lookup k = some d.contents) := by
  induction h with
  | done => exact .inr ⟨rfl, .inl rfl⟩
  | @keep f g fs gs l c _ ih =>
    have ih := (ih fun b f m => none_ b f (.tail _ m)).imp_left fun ⟨a, b, m, e⟩ => (⟨a, b, List.Mem.tail f m, e⟩ : ∃ a b, a ∈ f :: fs ∧ Like a b ∧ a.id = k ∧
      (standard fs).lookup k = some a.contents ∧ (standard gs).lookup k = some b.contents)
    simp only [standard_cons, l.id]
    by_cases zero : f.id = 0
    · simpa only [zero, ite_true] using ih
    · simp only [zero, ite_false, Frame.part, List.lookup_cons, l.id]
      by_cases same : k = f.id
      · exact .inl ⟨f, g, .head _, l, same.symm, by simp [same], by simp [same]⟩
      · simpa only [beq_eq_false_iff_ne.mpr same] using ih
  | room r _ ih => simpa [standard_cons, r.id] using ih none_
  | @code f g r d fs gs b c l r' d' _ ih =>
    have ih := (ih fun b f m => none_ b f (.tail _ m)).imp_left fun ⟨a, b, m, e⟩ => (⟨a, b, List.Mem.tail f m, e⟩ : ∃ a b, a ∈ f :: fs ∧ Like a b ∧ a.id = k ∧
      (standard fs).lookup k = some a.contents ∧ (standard gs).lookup k = some b.contents)
    simp only [standard_cons, l.id, r'.id, d'.id, c, ite_true, show (10 : UInt8) ≠ 0 by decide, show (11 : UInt8) ≠ 0 by decide,
      ite_false, Frame.part, List.lookup_cons]
    by_cases ten : k = 10
    · exact .inl ⟨f, g, .head _, l, c.trans ten.symm, by simp [ten], by simp [ten]⟩
    · simp only [beq_eq_false_iff_ne.mpr ten]
      by_cases eleven : k = 11
      · subst eleven
        rcases ih with ⟨f, _, m, _, id, _⟩ | ⟨n, _⟩
        · exact absurd id (none_ b f m)
        · exact .inr ⟨n, .inr ⟨rfl, d, d', by simp⟩⟩
      · simpa only [beq_eq_false_iff_ne.mpr eleven] using ih

theorem Holds.of_tables {parts : List Part} {customs m} (h : Tables.tables parts customs = .ok m) : Holds parts customs m := by
  unfold Tables.tables at h
  obtain ⟨_, h0, h⟩ := bind_ok.mp h
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, h2, h⟩ := bind_ok.mp h
  obtain ⟨ss, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, h4, h⟩ := bind_ok.mp h
  obtain ⟨_, h5, h⟩ := bind_ok.mp h
  obtain ⟨_, h13, h⟩ := bind_ok.mp h
  obtain ⟨_, h6, h⟩ := bind_ok.mp h
  obtain ⟨_, h7, h⟩ := bind_ok.mp h
  obtain ⟨_, h8, h⟩ := bind_ok.mp h
  obtain ⟨_, h9, h⟩ := bind_ok.mp h
  obtain ⟨n, h12, h⟩ := bind_ok.mp h
  obtain ⟨bs, h10, h⟩ := bind_ok.mp h
  obtain ⟨_, h11, h⟩ := bind_ok.mp h
  obtain ⟨fs, joined, h⟩ := bind_ok.mp h
  obtain ⟨_, count, h⟩ := bind_ok.mp h
  cases h
  obtain ⟨_, size, joined⟩ := bind_ok.mp joined
  cases joined
  have size : ss.size = bs.size := by simpa using require_ok.mp size
  exact {
    order := require_ok.mp h0, types := h1, imports := h2, tables := h4, memories := h5, tags := h13, globals := h6, exports := h7
    start := h8, elements := h9, count := ⟨n, h12, require_ok.mp count⟩, data := h11, customs := rfl
    signatures := h3.trans (congrArg _ (by apply Array.ext <;> simp [size]))
    bodies := h10.trans (congrArg _ (by apply Array.ext <;> simp [size])) }

/-- What a decoded file consists of. -/
theorem of_decode_file {fs : List Frame} {m : Module} (good : ∀ f ∈ fs, f.Good) (h : decode (file fs) = .ok m) :
    ((fs.map Frame.part).filter (·.1 == 0)).mapM (fun p => customSection.get p.2) = .ok m.customs.toList ∧
      Holds (standard fs) m.customs m := by
  unfold decode file at h
  rw [ByteArray.extract_append_eq_left rfl, ByteArray.extract_append_eq_right rfl (by simp)] at h
  simp only [ByteArray.size_append, Nat.le_add_right, decide_true, beq_self_eq_true, Bool.and_self, frames_file good, require,
    ite_true] at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, same, h⟩ := bind_ok.mp h
  cases same
  obtain ⟨cs, customs, h⟩ := bind_ok.mp h
  have holds := Holds.of_tables h
  have e : m.customs = cs.toArray := holds.customs
  exact ⟨by simpa [e] using customs, by rw [e]; exact holds⟩

/-- `more` has the custom sections of `old` in their order, and besides them only room. -/
def Roomier (old more : List Custom) : Prop := old.Sublist more ∧ ∀ c ∈ more, c ∈ old ∨ c.name = roomName

private theorem Roomed.customs {bare fs gs} (h : Roomed bare fs gs) (none_ : bare = true → ∀ f ∈ fs, f.id ≠ 11) {cs}
    (read : ((fs.map Frame.part).filter (·.1 == 0)).mapM (fun p => customSection.get p.2) = .ok cs) :
    ∃ more, ((gs.map Frame.part).filter (·.1 == 0)).mapM (fun p => customSection.get p.2) = .ok more ∧ Roomier cs more := by
  induction h generalizing cs with
  | done => exact ⟨cs, read, .refl _, fun _ => .inl⟩
  | @keep f g fs gs l c _ ih =>
    have ih := @ih fun b f m => none_ b f (.tail _ m)
    by_cases zero : f.id = 0
    · have same : g.contents = f.contents := l.contents.resolve_right fun ⟨e, _⟩ => by simp [zero] at e
      simp only [List.map_cons, Frame.part, zero, l.id, same, BEq.rfl, List.filter_cons_of_pos, List.mapM_cons] at read ⊢
      obtain ⟨c, hc, read⟩ := bind_ok.mp read
      obtain ⟨rest, hr, read⟩ := bind_ok.mp read
      cases read
      obtain ⟨more, hm, sub, all⟩ := ih hr
      refine ⟨c :: more, bind_ok.mpr ⟨c, hc, bind_ok.mpr ⟨more, hm, rfl⟩⟩, .cons_cons c sub, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact .inl (.head _)
      · exact (all d hd).imp (.tail _) id
    · simpa [Frame.part, l.id, zero] using ih (by simpa [Frame.part, zero] using read)
  | @room g fs gs r _ ih =>
    obtain ⟨data, hd⟩ := r.reads
    obtain ⟨more, hm, sub, all⟩ := ih none_ read
    refine ⟨⟨roomName, data⟩ :: more, ?_, .cons _ sub, ?_⟩
    · simp only [List.map_cons, Frame.part, r.id, BEq.rfl, List.filter_cons_of_pos, List.mapM_cons]
      exact bind_ok.mpr ⟨_, hd, bind_ok.mpr ⟨more, hm, rfl⟩⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr rfl
      · exact all c hc
  | @code f g r d fs gs b c l r' d' _ ih =>
    obtain ⟨data, hd⟩ := r'.reads
    obtain ⟨more, hm, sub, all⟩ := ih (fun b f m => none_ b f (.tail _ m)) (by simpa [Frame.part, c] using read)
    refine ⟨⟨roomName, data⟩ :: more, ?_, .cons _ sub, ?_⟩
    · simp only [List.map_cons, Frame.part, l.id, c, r'.id, d'.id]
      simp only [show ((10 : UInt8) == 0) = false by decide, show ((11 : UInt8) == 0) = false by decide, BEq.rfl, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, List.filter_cons_of_pos, List.mapM_cons]
      exact bind_ok.mpr ⟨_, hd, bind_ok.mpr ⟨more, hm, rfl⟩⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr rfl
      · exact all c hc

/-- **A file with room holds the same module,** but for the custom sections that are the room. -/
theorem decode_roomed {bare fs gs m} (h : Roomed bare fs gs) (none_ : bare = true → ∀ f ∈ fs, f.id ≠ 11)
    (good : ∀ f ∈ fs, f.Good) (read : decode (file fs) = .ok m) :
    ∃ more, decode (file gs) = .ok {m with customs := more.toArray} ∧ Roomier m.customs.toList more := by
  obtain ⟨customs, holds⟩ := of_decode_file good read
  obtain ⟨more, hm, roomier⟩ := h.customs none_ customs
  refine ⟨more, decode_file h.good hm ?_, roomier⟩
  -- Every section but that of the data is the same.
  have found (k : UInt8) (hk : k ≠ 11) : (standard gs).lookup k = (standard fs).lookup k := by
    rcases h.lookup none_ k with ⟨f, g, _, l, id, a, b⟩ | ⟨a, b | ⟨e, _⟩⟩
    · rw [a, b, l.contents.resolve_right fun ⟨e, _⟩ => hk (id.symm.trans e)]
    · rw [a, b]
    · exact absurd e hk
  exact {
    order := h.order none_ holds.order
    types := (congrArg _ (found 1 (by decide))).trans holds.types
    imports := (congrArg _ (found 2 (by decide))).trans holds.imports
    signatures := (congrArg _ (found 3 (by decide))).trans holds.signatures
    tables := (congrArg _ (found 4 (by decide))).trans holds.tables
    memories := (congrArg _ (found 5 (by decide))).trans holds.memories
    tags := (congrArg _ (found 13 (by decide))).trans holds.tags
    globals := (congrArg _ (found 6 (by decide))).trans holds.globals
    exports := (congrArg _ (found 7 (by decide))).trans holds.exports
    start := (congrArg _ (found 8 (by decide))).trans holds.start
    elements := (congrArg _ (found 9 (by decide))).trans holds.elements
    count := by
      obtain ⟨n, hn, all⟩ := holds.count
      exact ⟨n, (congrArg _ (found 12 (by decide))).trans hn, all⟩
    bodies := (congrArg _ (found 10 (by decide))).trans holds.bodies
    data := by
      have old := holds.data
      show dataSection.find _ ((standard gs).lookup 11) = _
      rcases h.lookup none_ 11 with ⟨f, g, _, l, _, a, b⟩ | ⟨a, b | ⟨_, d, hd, b⟩⟩
      · rw [a] at old
        rw [b]
        rcases l.contents with same | ⟨_, n, short, long, rest, hs, hl, ef, eg⟩
        · rw [same]; exact old
        · refine label_iff.mpr ?_
          rw [eg]
          exact data_recounted hs hl (ef ▸ label_iff.mp old)
      · rw [a] at old; rw [b]; exact old
      · rw [a] at old
        rw [b]
        refine (label_iff.mpr hd.reads).trans ?_
        exact old
    customs := rfl }

theorem mem_of_laid {s : Section} {p : Nat} {fs : List Frame} (h : s ∈ laid p fs) :
    ∃ f ∈ fs, s.id = f.id ∧ s.contents = f.contents := by
  induction fs generalizing p with
  | nil => cases h
  | cons g fs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨g, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨f, m, h⟩ := ih h
      exact ⟨f, List.mem_cons_of_mem _ m, h⟩

private theorem Roomed.mem {bare fs gs f} (h : Roomed bare fs gs) (mem : f ∈ fs) (id : f.id = 10) :
    ∃ g ∈ gs, g.id = 10 ∧ g.contents = f.contents := by
  have same {f g : Frame} (l : Like f g) (id : f.id = 10) : g.id = 10 ∧ g.contents = f.contents :=
    ⟨l.id.trans id, l.contents.resolve_right fun ⟨e, _⟩ => by simp [id] at e⟩
  induction h with
  | done => cases mem
  | keep l _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, same l id⟩
    · obtain ⟨g, m, h⟩ := ih mem
      exact ⟨g, .tail _ m, h⟩
  | room _ _ ih =>
    obtain ⟨g, m, h⟩ := ih mem
    exact ⟨g, .tail _ m, h⟩
  | code _ _ l _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, same l id⟩
    · obtain ⟨g, m, h⟩ := ih mem
      exact ⟨g, .tail _ (.tail _ (.tail _ m)), h⟩

/-- Room moves no function within its section. -/
theorem located_roomed {bare fs gs m joins p cs} (h : Roomed bare fs gs) (good : ∀ f ∈ fs, f.Good)
    (read : decode (file gs) = .ok {m with customs := cs}) (located : Meaning.Located (file fs) m joins p) :
    Meaning.Located (file gs) {m with customs := cs} joins p := by
  obtain ⟨imported, parts, sections, layout, code⟩ := located
  have e := layout_file good (readLayout_ok layout).1
  cases layout.symm.trans e
  refine located_file h.good read imported parts (code.imp id ?_)
  rintro ⟨s, hs, id, size, stands⟩
  obtain ⟨f, mem, same, contents⟩ := mem_of_laid (by simpa using hs)
  obtain ⟨g, hg, id', contents'⟩ := h.mem mem (same.symm.trans id)
  exact ⟨g, hg, id', size, by rw [contents', ← contents]; exact stands⟩

end WasmLink.Tables
