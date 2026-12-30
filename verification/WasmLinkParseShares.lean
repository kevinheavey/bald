import WasmLinkParseNumbers

/-! What the Lean linker gives each function, segment and custom section of a file that it accepts. -/
namespace WasmLink.Parse
open CoreLink
open _root_.WasmLink.Tables

private theorem ending_many {g : Get α} {bytes : α → ByteArray} {b : ByteArray} (n : Nat) : ∀ {p q : Nat} {found ws : Array (Nat × α)},
    (located g bytes).many n found b p = .ok (ws, q) → (ending g bytes).many n (found.map (·.1)) b p = .ok (ws.map (·.1), q) := by
  induction n with
  | zero =>
    intro p q found ws h
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    rfl
  | succ n ih =>
    intro p q found ws h
    obtain ⟨x, r, one, h⟩ := get_bind.1 h
    obtain ⟨one, start⟩ := located_ok (s := x.1) (v := x.2) one
    refine get_bind.2 ⟨x.1, r, ?_, by simpa using ih h⟩
    unfold ending
    rw [one, start]

/-- Where items start, from the items with their places. -/
theorem starts_of {g : Get α} {bytes : α → ByteArray} {contents : ByteArray} {ws : Array (Nat × α)} {items : Array ByteArray} {starts : Array Nat}
    (placed : vec (located g bytes) contents 0 = .ok (ws, contents.size)) (h : itemStarts (ending g bytes) contents items = .ok starts) :
    starts.toList = ws.toList.map (·.1) := by
  obtain ⟨n, r, a, run⟩ := get_bind.1 placed
  have run := ending_many n run
  have all : vec (ending g bytes) contents 0 = .ok (ws.map (·.1), contents.size) := get_bind.2 ⟨n, r, a, by simpa using run⟩
  unfold itemStarts at h
  obtain ⟨found, w, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  cases h
  unfold whole at w
  rw [all] at w
  simp only [ite_true, Except.ok.injEq] at w
  rw [← w]; simp

/-- The items `at_` of the section with id `n`, if there is one, which are `items`. Without a section there are none. -/
def Stand (ss : Array Section) (n : UInt8) (g : Get α) (bytes : α → ByteArray) (at_ : Array (Nat × α)) (items : List α) : Prop :=
  at_.toList.map (·.2) = items ∧ (∀ (t : Nat) s, ss[t]? = some s → s.id = n → vec (located g bytes) s.contents 0 = .ok (at_, s.contents.size)) ∧
    ((∀ (t : Nat) s, ss[t]? = some s → s.id ≠ n) → at_ = #[])

theorem stand_apart {ss : Array Section} {n : UInt8} {g : Get α} {bytes : α → ByteArray} (ends : ∀ b p v q, g b p = .ok (v, q) → p+(bytes v).size ≤ q)
    {at_ : Array (Nat × α)} {items : List α} (h : Stand ss n g bytes at_ items) :
    Apart (at_.toList.map fun w => ⟨w.1, (bytes w.2).size⟩) ∧ ∀ w ∈ at_, ∃ s ∈ ss, w.1+(bytes w.2).size ≤ s.contents.size := by
  by_cases some_ : ∃ (t : Nat) (s : Section), ss[t]? = some s ∧ s.id = n
  · obtain ⟨t, s, at', e⟩ := some_
    obtain ⟨a, b⟩ := located_apart ends (h.2.1 t s at' e)
    exact ⟨List.pairwise_map.2 a, fun w mem => ⟨s, Array.mem_of_getElem? at', b w (by simpa using mem)⟩⟩
  · rw [h.2.2 fun t s a e => some_ ⟨t, s, a, e⟩]
    exact ⟨.nil, by simp⟩

theorem stand_shares {t : Numbered} {n : UInt8} {g : Get α} {bytes : α → ByteArray} (ends : ∀ b p v q, g b p = .ok (v, q) → p+(bytes v).size ≤ q)
    (single : ∀ a b, isId t.sections n a = true → isId t.sections n b = true → a = b) {lists : List Listed}
    (nodup : (lists.map (·.1)).Nodup) (known : ∀ l ∈ lists, ∀ f ∈ l.2, (rule f.kind).isSome = true) (up : ∀ l ∈ lists, Increasing l.2)
    {items : Array α} {at_ : Array (Nat × α)} (stand : Stand t.sections n g bytes at_ items.toList) {all : Array (Array Fixup)}
    (no : (∀ l ∈ lists, isId t.sections n l.1 = false) → all = items.map fun _ => #[])
    (yes : ∀ l ∈ lists, isId t.sections n l.1 = true → ∃ s starts, t.sections[l.1]? = some s ∧
      itemStarts (ending g bytes) s.contents (items.map bytes) = .ok starts ∧ divide starts l.2.toArray = .ok all)
    {file : ObjectFile} (fields : ∀ x ∈ items.toList.zip all.toList, Fields file (bytes x.1).size 0 x.2.toList) :
    all.toList = (at_.toList.map fun w => ((⟨w.1, (bytes w.2).size⟩ : Item).share (part (isId t.sections n) lists)).toArray) ∧
      Spaced (part (isId t.sections n) lists) := by
  by_cases some_ : ∃ l ∈ lists, isId t.sections n l.1 = true
  · obtain ⟨l, mem, is⟩ := some_
    have := shares single nodup known up (items := at_.toList.map fun w => ⟨w.1, (bytes w.2).size⟩) (stand_apart ends stand).1 (all := all)
      (fun none_ => by rw [none_ l mem] at is; cases is) (fun a ma ia => by
        obtain ⟨s, starts, at', st, div⟩ := yes a ma ia
        refine ⟨starts, ?_, div⟩
        have id_ : s.id = n := by unfold isId at ia; rw [at'] at ia; simpa using ia
        rw [starts_of (stand.2.1 _ s at' id_) st, List.map_map]
        rfl) (file := file) (fun i item xs hi hx => by
        rw [List.getElem?_map] at hi
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hi
        have same : items.toList[i]? = some w.2 := by rw [← stand.1, List.getElem?_map, hw]; rfl
        refine fields (w.2, xs) (List.mem_of_getElem? (i := i) ?_)
        rw [List.getElem?_zip_eq_some]
        exact ⟨same, by simpa using hx⟩)
    simpa [List.map_map, Function.comp_def] using this
  · have none_ : ∀ l ∈ lists, isId t.sections n l.1 = false := fun l mem => by
      cases h : isId t.sections n l.1 with
      | false => rfl
      | true => exact absurd ⟨l, mem, h⟩ some_
    have len := congrArg List.length stand.1
    simp only [List.length_map, Array.length_toList] at len
    rw [part_none none_, no none_]
    refine ⟨?_, .nil⟩
    simp only [Item.share, List.filter_nil, List.map_nil, Array.toList_map, List.map_const', Array.length_toList, len]

/-- `g` does not go back. -/
def Onward (g : Get α) : Prop := ∀ b p v q, g b p = .ok (v, q) → p ≤ q

theorem Onward.pure (v : α) : Onward (Pure.pure v) := fun _ _ _ _ h => by obtain ⟨_, rfl⟩ := get_pure.1 h; exact Nat.le_refl _
theorem Onward.fail {reason : String} : Onward (Get.fail reason : Get α) := fun _ _ _ _ h => (get_fail h).elim
theorem Onward.bind {g : Get α} {f : α → Get β} (h : Onward g) (k : ∀ v, Onward (f v)) : Onward (g >>= f) := fun b p v q r => by
  obtain ⟨x, m, one, rest⟩ := get_bind.1 r
  exact Nat.le_trans (h _ _ _ _ one) (k _ _ _ _ _ rest)
theorem Onward.check {test : Bool} {reason : String} : Onward (Get.check test reason) := by
  unfold Get.check; split
  · exact .pure _
  · exact .fail
theorem Onward.byte : Onward Get.byte := fun _ _ _ _ h => by have := (byte_moves h).2; omega
theorem Onward.unsigned (bits : Nat) : Onward (getUnsigned bits) := fun _ _ _ _ h => unsigned_moves bits h
theorem Onward.signed (bits : Nat) : Onward (getSigned bits) := fun _ _ _ _ h => signed_moves bits h

theorem Onward.fixed (n : Nat) : Onward (getFixed n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact .bind .byte fun _ => .bind ih fun _ => .pure _

theorem Onward.form {c : Codec α} (h : Onward c.get) : Onward (c.form f g k).get := .bind h fun _ => .pure _
theorem Onward.filter {c : Codec α} (h : Onward c.get) : Onward (c.filter test reason).get := .bind h fun _ => .bind .check fun _ => .pure _

theorem Onward.constant : Onward constant.get := by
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

theorem Onward.constants (n : Nat) : ∀ found, Onward (getConstants n found) := by
  induction n with
  | zero => exact fun _ => .fail
  | succ n ih =>
    intro found b p v q h
    unfold getConstants at h
    split at h
    · cases h; omega
    · exact Onward.bind .constant (fun _ => ih _) _ _ _ _ h

theorem Onward.expr : Onward Tables.expr.get := fun b p v q h => by
  unfold Tables.expr at h
  dsimp only at h
  split at h
  · rename_i got
    cases h
    exact Onward.constants _ _ _ _ _ _ got
  · cases h

theorem data_ends {b : ByteArray} {p q : Nat} {v : Data} (h : dataEntry.get b p = .ok (v, q)) : p+v.bytes.size ≤ q := by
  unfold dataEntry at h
  obtain ⟨flags, r, one, h⟩ := get_bind.1 h
  have first := unsigned_moves 32 one
  dsimp only at h
  split at h
  · obtain ⟨⟨place, bytes⟩, r1, two, h⟩ := get_bind.1 h
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    obtain ⟨_, r2, a, two⟩ := get_bind.1 two
    obtain ⟨_, r3, c, two⟩ := get_bind.1 two
    obtain ⟨e, rfl⟩ := get_pure.1 two
    cases e
    have := blob_ends c
    have : r ≤ r2 := by
      refine (?_ : Onward (placement flags).get) _ _ _ _ a
      unfold placement
      split
      · exact .form .expr
      · exact .pure _
      · exact .form (.bind (.unsigned 32) fun _ => .bind .expr fun _ => .pure _)
      · exact .pure _
    simp only
    omega
  · cases h

/-- **The relocations of a file as the Lean linker reads them.** Those of a section are one list. It gives each item of the section the entries in it. -/
structure Lists (file : ObjectFile) (ss : Array Section) (lists : List Listed) : Prop where
  nodup : (lists.map (·.1)).Nodup
  up : ∀ l ∈ lists, Increasing l.2
  kind : ∀ l ∈ lists, isId ss 10 l.1 = true ∨ isId ss 11 l.1 = true ∨ isId ss 0 l.1 = true ∧
    ∃ i c, (number file.module ss).customs[l.1]? = some (some i) ∧ file.module.customs[i]? = some c
  code : ∀ at_, Stand ss 10 Codec.blob.get id at_ (file.module.functions.map (·.body)).toList →
    file.code.toList = (at_.toList.map fun w => ((⟨w.1, w.2.size⟩ : Item).share (part (isId ss 10) lists)).toArray) ∧ Spaced (part (isId ss 10) lists)
  data : ∀ at_, Stand ss 11 dataEntry.get (·.bytes) at_ file.module.data.toList →
    file.data.toList = (at_.toList.map fun w => ((⟨w.1, w.2.bytes.size⟩ : Item).share (part (isId ss 11) lists)).toArray) ∧ Spaced (part (isId ss 11) lists)
  custom : ∀ t i, (number file.module ss).customs[t]? = some (some i) → ∀ c, file.module.customs[i]? = some c →
    ∃ fs, file.custom[i]? = some fs ∧ fs.toList = (⟨0, c.data.size⟩ : Item).share (part (· == t) lists) ∧ Spaced (part (· == t) lists)

theorem share_whole {size : Nat} {fs : List Fixup} (inside : ∀ f ∈ fs, f.offset+width f.kind ≤ size) : (⟨0, size⟩ : Item).share fs = fs := by
  unfold Item.share
  rw [List.filter_eq_self.2 fun f mem => by simp [Item.holds, inside f mem]]
  simp

/-- The relocations of an object file of the Lean linker come from its lists. -/
theorem decoded_lists {path : String} {m : Module} {ss : Array Section} {file : ObjectFile} (h : decodeObject path m ss = .ok file) :
    file.module = m ∧ ∃ found, m.customs.toList.foldlM (addRelocs (number m ss)) {
      code := m.functions.map fun _ => #[], data := m.data.map fun _ => #[], custom := m.customs.map fun _ => #[] } = .ok found ∧
      file.code = found.code ∧ file.data = found.data ∧ file.custom = found.custom := by
  unfold decodeObject at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨parts, _, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨found, run, h⟩ := bind_ok.1 h
      iterate 6 obtain ⟨_, _, h⟩ := bind_ok.1 h
      cases h
      exact ⟨rfl, found, by rw [Array.foldlM_toList]; exact run, rfl, rfl, rfl⟩
    · obtain ⟨found, run, h⟩ := bind_ok.1 h
      iterate 6 obtain ⟨_, _, h⟩ := bind_ok.1 h
      cases h
      exact ⟨rfl, found, by rw [Array.foldlM_toList]; exact run, rfl, rfl, rfl⟩
  · cases h

/-- What a part of the linking section has: `vs`, or `absent` if it is not there. -/
def PartOf (parts : List WasmLink.Tables.Part) (id : UInt8) (absent : Array α) (g : Get α) (vs : Array α) : Prop :=
  match parts.lookup id with
  | some b => whole (vec g) b = .ok vs
  | none => vs = absent

/-- What the linking section says is in the object file. -/
theorem decoded_linking {path : String} {m : Module} {ss : Array Section} {file : ObjectFile} (h : decodeObject path m ss = .ok file) :
    ∃ linking start parts cs is, m.customs.find? (·.name == "linking") = some linking ∧ Codec.u32.get linking.data 0 = .ok (2, start) ∧
      frames.get (linking.data.extract start linking.data.size) = .ok parts ∧ PartOf parts.toList 8 #[] (symbolEntry (number m ss)) file.symbols ∧
      PartOf parts.toList 5 (m.data.map fun _ => { name := "", align := 0, flags := 0 }) segmentEntry file.segments ∧
      PartOf parts.toList 7 #[] (comdatEntry (number m ss)) cs ∧ file.comdats = cs.toList ∧
      PartOf parts.toList 6 #[] (do return (← Codec.u32.get, ← Codec.u32.get)) is ∧ file.inits = is.toList := by
  unfold decodeObject at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · rename_i linking there
    obtain ⟨parts, read, h⟩ := bind_ok.1 h
    have read := label_ok read
    obtain ⟨⟨version, start⟩, first, read⟩ := bind_ok.1 read
    obtain ⟨_, two, read⟩ := bind_ok.1 read
    obtain ⟨all, frames_, read⟩ := bind_ok.1 read
    have same : all.toList = parts := by
      dsimp only at read
      split at read
      · obtain ⟨_, bad, _⟩ := bind_ok.1 read
        cases bad
      · split at read
        · obtain ⟨_, bad, _⟩ := bind_ok.1 read
          cases bad
        · cases read; rfl
    subst same
    have two : version = 2 := by simpa using require_ok.1 two
    subst two
    have part {α : Type} {id : UInt8} {absent vs : Array α} {g : Get α} (h : (match all.toList.lookup id with
        | some b => label s!"linking subsection {id}" (whole (vec g) b)
        | none => .ok absent) = Except.ok vs) : PartOf all.toList id absent g vs := by
      unfold PartOf
      split at h
      · exact label_ok h
      · cases h; rfl
    dsimp only at h
    have finish {f : Fixups → Result ObjectFile} {x : Result Fixups} (h : (x >>= f) = Except.ok file) : ∃ y, f y = .ok file := by
      obtain ⟨y, _, h⟩ := bind_ok.1 h; exact ⟨y, h⟩
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨found, h⟩ := finish h
      iterate 2 obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨symbols, a, h⟩ := bind_ok.1 h
      obtain ⟨segments, b, h⟩ := bind_ok.1 h
      obtain ⟨comdats, c, h⟩ := bind_ok.1 h
      obtain ⟨inits, d, h⟩ := bind_ok.1 h
      cases h
      exact ⟨linking, start, all, comdats, inits, there, first, frames_, part a, part b, part c, rfl, part d, rfl⟩
    · obtain ⟨found, h⟩ := finish h
      iterate 2 obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨symbols, a, h⟩ := bind_ok.1 h
      obtain ⟨segments, b, h⟩ := bind_ok.1 h
      obtain ⟨comdats, c, h⟩ := bind_ok.1 h
      obtain ⟨inits, d, h⟩ := bind_ok.1 h
      cases h
      exact ⟨linking, start, all, comdats, inits, there, first, frames_, part a, part b, part c, rfl, part d, rfl⟩
  · cases h

private theorem many_all {g : Get α} {P : α → Prop} (each_ : ∀ b p v q, g b p = .ok (v, q) → P v) (n : Nat) : ∀ {b : ByteArray} {p q : Nat} {found vs : Array α},
    (∀ v ∈ found, P v) → g.many n found b p = .ok (vs, q) → ∀ v ∈ vs, P v := by
  induction n with
  | zero => intro b p q found vs old h; cases h; exact old
  | succ n ih =>
    intro b p q found vs old h
    obtain ⟨v, r, one, h⟩ := get_bind.1 h
    exact ih (fun w mem => (Array.mem_push.1 mem).elim (old w) fun e => e ▸ each_ _ _ _ _ one) h

theorem vec_all {g : Get α} {P : α → Prop} (each_ : ∀ b p v q, g b p = .ok (v, q) → P v) {b : ByteArray} {p q : Nat} {vs : Array α}
    (h : vec g b p = .ok (vs, q)) : ∀ v ∈ vs, P v := by
  obtain ⟨n, r, -, h⟩ := get_bind.1 h
  exact many_all each_ n (by simp) h

private theorem indexed_flags {t : Numbered} {kind : SymbolKind} {imports : Array Nat} {flags : Nat} {b : ByteArray} {p q : Nat} {s : WasmLink.Symbol}
    (h : WasmLink.indexed t kind imports flags b p = .ok (s, q)) : s.flags = flags := by
  unfold WasmLink.indexed at h
  obtain ⟨index, _, _, h⟩ := get_bind.1 h
  split at h
  all_goals
    obtain ⟨name, _, _, h⟩ := get_bind.1 h
    dsimp only at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases e : imports[index]? with
        | none => rw [e] at h; cases h
        | some i => rw [e] at h; cases h; rfl

/-- No symbol is both weak and local. -/
theorem symbol_flags {t : Numbered} {b : ByteArray} {p q : Nat} {s : Symbol} (h : symbolEntry t b p = .ok (s, q)) : s.flags &&& 3 ≠ 3 := by
  unfold symbolEntry at h
  obtain ⟨kind, _, _, h⟩ := get_bind.1 h
  obtain ⟨flags, _, _, h⟩ := get_bind.1 h
  obtain ⟨_, _, good, h⟩ := get_bind.1 h
  have good : flags &&& 3 ≠ 3 := by
    unfold Get.check at good
    split at good
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; exact c.2
    · cases good
  suffices s.flags = flags from this ▸ good
  split at h
  · exact indexed_flags h
  · obtain ⟨name, _, _, h⟩ := get_bind.1 h
    split at h
    · cases h; rfl
    · obtain ⟨_, _, _, h⟩ := get_bind.1 h
      obtain ⟨_, _, _, h⟩ := get_bind.1 h
      obtain ⟨_, _, _, h⟩ := get_bind.1 h
      cases h; rfl
  · exact indexed_flags h
  · obtain ⟨_, _, _, h⟩ := get_bind.1 h
    obtain ⟨index, _, _, h⟩ := get_bind.1 h
    obtain ⟨i, _, _, h⟩ := get_bind.1 h
    cases h; rfl
  · exact indexed_flags h
  · exact indexed_flags h
  · cases h

theorem written_decoded {path : String} {b : ByteArray} {file : ObjectFile} (h : readWritten path b = .ok file) {ss : Array Section}
    (layout : readLayout b = .ok (file.module, ss)) : decodeObject path file.module ss = .ok file := by
  obtain ⟨⟨m, ss'⟩, l, h⟩ := bind_ok.1 (label_ok h)
  cases l.symm.trans layout
  obtain ⟨f, dec, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  cases h
  exact dec

theorem decoded_flags {path : String} {m : Module} {ss : Array Section} {file : ObjectFile} (h : decodeObject path m ss = .ok file) :
    ∀ s ∈ file.symbols, s.flags &&& 3 ≠ 3 := by
  obtain ⟨_, _, parts, _, _, _, _, _, symbols, _⟩ := decoded_linking h
  unfold PartOf at symbols
  split at symbols
  · unfold whole at symbols
    split at symbols
    · rename_i read
      split at symbols
      · cases symbols
        exact vec_all (fun _ _ _ _ => symbol_flags) read
      · cases symbols
    · cases symbols
  · rw [symbols]; simp

theorem object_lists {path : String} {b : ByteArray} {file : ObjectFile} (h : readWritten path b = .ok file) :
    ∃ ss, readLayout b = .ok (file.module, ss) ∧ (∀ c ∈ file.module.customs, isList c = true → ReadsList c (listOf c)) ∧
      Lists file ss ((file.module.customs.toList.filter isList).map listOf) := by
  have good := readWritten_wellFormed h
  have h := label_ok h
  obtain ⟨⟨m, ss⟩, layout, h⟩ := bind_ok.1 h
  obtain ⟨file', dec, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  cases h
  obtain ⟨rfl, found, run, code, data, custom⟩ := decoded_lists dec
  have single := single_of layout
  obtain ⟨reads, is⟩ := lists_read single rfl run
  have known : ∀ l ∈ (file.module.customs.toList.filter isList).map listOf, ∀ f ∈ l.2, (rule f.kind).isSome = true := by
    intro l mem
    obtain ⟨c, mc, rfl⟩ := List.mem_map.1 mem
    obtain ⟨mc, yes⟩ := List.mem_filter.1 mc
    exact (reads c mc yes).known
  refine ⟨ss, layout, fun c mem => reads c (by simpa using mem), is.nodup, is.up, fun l mem => ?_, fun at_ stand => ?_, fun at_ stand => ?_, fun t i at_ c hc => ?_⟩
  · rcases is.kind l mem with k | k | ⟨_, _, i, k⟩
    · exact .inl k
    · exact .inr (.inl k)
    · refine .inr (.inr ?_)
      obtain ⟨-, s, hs, zero⟩ := counted_at (n := 0) (l := ss.toList) (t := l.1) (i := i) (by rw [← number_customs file.module, Array.getElem?_toList]; exact k)
      have hs : ss[l.1]? = some s := by simpa using hs
      obtain ⟨c, there, -⟩ := layout_customs layout k hs
      exact ⟨by simp [isId, hs, zero], i, c, k, there⟩
  · refine stand_shares (t := number file.module ss) (g := Codec.blob.get) (bytes := id) (fun b p v q h => blob_ends h) single.code is.nodup known is.up stand
      (fun no => by rw [code, is.code no]; simp) (fun l mem yes => ?_) (file := file) fun x mem => ?_
    · obtain ⟨s, starts, a, b, c⟩ := is.codes l mem yes
      exact ⟨s, starts, a, by rw [Array.map_map]; exact b, by rw [code]; exact c⟩
    · rw [Array.toList_map, List.zip_map_left] at mem
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 mem
      exact good.codeFields y my
  · refine stand_shares (t := number file.module ss) (g := dataEntry.get) (bytes := (·.bytes)) (items := file.module.data) (fun b p v q h => data_ends h) single.data is.nodup known is.up stand
      (fun no => by rw [data, is.data no]) (fun l mem yes => ?_) (file := file) good.dataFields
    obtain ⟨s, starts, a, b, c⟩ := is.datas l mem yes
    exact ⟨s, starts, a, b, by rw [data]; exact c⟩
  · have lt : i < file.module.customs.size := (Array.getElem?_eq_some_iff.1 hc).1
    have field {fs : Array Fixup} (h : file.custom[i]? = some fs) : Fields file c.data.size 0 fs.toList :=
      good.customFields (c, fs) (List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨by simpa using hc, by simpa using h⟩))
    by_cases some_ : ∃ l ∈ (file.module.customs.toList.filter isList).map listOf, l.1 = t
    · obtain ⟨l, mem, rfl⟩ := some_
      obtain ⟨ten, eleven⟩ := single.plain _ _ at_
      have here := is.customs l mem ten eleven i (by simpa using lt) at_
      rw [← custom] at here
      rw [part_one is.nodup mem (by simp) fun a _ e => by simpa using e]
      have fields := field here
      exact ⟨_, here, by rw [share_whole (Fields.inside fields)], (WasmLink.Parse.Fields.spaced fields).2⟩
    · rw [part_none fun l mem => by simpa using fun e => some_ ⟨l, mem, e⟩]
      refine ⟨#[], ?_, by simp [Item.share], .nil⟩
      rw [custom, is.custom i fun l mem e => some_ ⟨l, mem, single.custom _ _ _ e at_⟩]
      simp [lt]

#print axioms object_lists
#print axioms decoded_linking
#print axioms decoded_flags
end WasmLink.Parse
