import DsoReference
import DsoIdentity

/-! What LLD mode asks of the names in a library: an own name is not empty, and each version that a symbol asks for is in the table of needed versions. -/
open Aeneas Aeneas.Std Result LinkBytes HashedNames ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_gnu_hash (Lookup)
open bald_dso_tables
open bald_elf_abi (Shdr Dyn)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Machine SharedFile versionAsksFrom versionNeedsFrom versionNeeds)
variable {d : List Std.U8}

/-- What the reference makes of the records of one library: each index that they list, with a name from the string table. -/
theorem asks_are {strtab : List Std.U8} {s : Section} (is : strtab = field d s.start s.size) {stop : Nat} : ∀ (count q : Nat) {out out' : List (Nat × String)},
    versionAsksFrom number (bytes d) s stop count q out = .ok out' →
      (∀ p ∈ out', p ∈ out ∨ ∃ at_, p.2 = letters (spelled strtab at_)) ∧ (∀ p ∈ out, p ∈ out') ∧
        ∀ k ∈ SystemLink.Stages.listed (bytes d) stop count q, ∃ n, (k,n) ∈ out'
  | 0, _, _, _, run => by cases run; exact ⟨fun p h => .inl h,fun p h => h,fun k h => by simp [SystemLink.Stages.listed] at h⟩
  | count+1, q, out, out', run => by
    unfold versionAsksFrom at run
    obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨n,named,run⟩ := CoreLink.bind_ok.mp run
    have name_ := (text_ok is named).2
    dsimp only at run
    unfold SystemLink.Stages.listed
    dsimp only
    split at run
    · rename_i last
      cases run
      refine ⟨fun p h => ?_,fun p h => List.mem_cons_of_mem _ h,fun k h => ?_⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨_,name_⟩
        · exact .inl h
      · split at h
        · cases h
        · rw [List.mem_singleton] at h
          subst h; exact ⟨n,List.mem_cons_self⟩
    · rename_i more
      obtain ⟨a,b,c⟩ := asks_are is count _ run
      refine ⟨fun p h => ?_,fun p h => b p (List.mem_cons_of_mem _ h),fun k h => ?_⟩
      · rcases a p h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr ⟨_,name_⟩
          · exact .inl h
        · exact .inr h
      · split at h
        · cases h
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨n,b _ List.mem_cons_self⟩
          · exact c k h

/-- The same for the records of all libraries. -/
theorem needs_are {strtab : List Std.U8} {s : Section} (is : strtab = field d s.start s.size) {stop : Nat} : ∀ (count p : Nat) {out out' : List (Nat × String)},
    versionNeedsFrom number (bytes d) s stop count p out = .ok out' →
      (∀ p ∈ out', p ∈ out ∨ ∃ at_, p.2 = letters (spelled strtab at_)) ∧ (∀ p ∈ out, p ∈ out') ∧
        ∀ k ∈ SystemLink.Stages.asked (bytes d) stop count p, ∃ n, (k,n) ∈ out'
  | 0, _, _, _, run => by cases run; exact ⟨fun p h => .inl h,fun p h => h,fun k h => by simp [SystemLink.Stages.asked] at h⟩
  | count+1, p, out, out', run => by
    unfold versionNeedsFrom at run
    obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨out1,asks,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨a1,b1,c1⟩ := asks_are is _ _ asks
    unfold SystemLink.Stages.asked
    dsimp only
    split at run
    · rename_i last
      cases run
      refine ⟨a1,b1,fun k h => ?_⟩
      split at h
      · cases h
      · rw [List.append_nil] at h; exact c1 k h
    · rename_i more
      obtain ⟨a,b,c⟩ := needs_are is count _ run
      refine ⟨fun p h => ?_,fun p h => b p (b1 p h),fun k h => ?_⟩
      · rcases a p h with h | h
        · exact a1 p h
        · exact .inr h
      · split at h
        · cases h
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨n,h⟩ := c1 k h; exact ⟨n,b _ h⟩
          · exact c k h

theorem mem_lookup {β : Type} {k : Nat} : ∀ {l : List (Nat × β)} {n : β}, (k,n) ∈ l → ∃ m, l.lookup k = some m ∧ (k,m) ∈ l
  | (j,x) :: l, n, h => by
    rw [List.lookup_cons]
    by_cases e : k = j
    · subst e; exact ⟨x,by simp,List.mem_cons_self⟩
    · rcases List.mem_cons.mp h with h | h
      · exact absurd (congrArg Prod.fst h) e
      · obtain ⟨m,a,b⟩ := mem_lookup h
        exact ⟨m,by rw [show (k == j) = false by simpa using e]; exact a,List.mem_cons_of_mem _ b⟩

structure WellNamed (b : ByteArray) (f : FileInfo) : Prop where
  own : ∀ d s, f.sections.toList.find? (·.kind == 6) = some d → f.sections[d.link]? = some s → ∀ t ∈ SharedFile.tags .x86 b d, t.1 = 14 →
    t.2 < s.size ∧ Relr.Elf.bytes b (s.start+t.2) ≠ 0
  asks : ∀ v, f.sections.toList.find? (·.kind == 0x6fffffff) = some v → ∀ i < f.symbols.size, f.symbols[i]!.sect = 0 →
    1 < number b (v.start+2*i) 2 % 32768 → ∃ n, f.sections.toList.find? (·.kind == 0x6ffffffe) = some n ∧
      number b (v.start+2*i) 2 % 32768 ∈ SystemLink.Stages.asked b (n.start+n.size) n.info n.start

theorem wellNamed_ok {b : ByteArray} {f : FileInfo} (info : (Machine.format .x86).readInfo 3 62 b 11 = .ok f)
    (ok : SystemLink.Stages.wellNamed b = true) : WellNamed b f := by
  unfold SystemLink.Stages.wellNamed at ok
  rw [info] at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨own,asks⟩ := ok
  constructor
  · intro d s hd hs t mem kind
    rw [hd,Option.all_some,hs,Option.all_some] at own
    simpa [kind] using List.all_eq_true.mp own t mem
  · intro v hv i inside none_ big
    rw [hv,Option.all_some] at asks
    have h := List.all_eq_true.mp asks i (List.mem_range.mpr inside)
    simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,decide_eq_true_eq] at h
    have h := h.resolve_left fun h => h.elim (fun h => h none_) fun h => by omega
    cases hn : f.sections.toList.find? (·.kind == 0x6ffffffe) with
    | none => rw [hn] at h; cases h
    | some n => rw [hn] at h; exact ⟨n,rfl,List.contains_iff_mem.mp h⟩

/-- Each version that a symbol asks for has a name. -/
theorem WellNamed.listed {f : FileInfo} (w : WellNamed (bytes d) f) {l : Lookup} {defs needs : List (Nat × String)}
    (same : Beside l .x86 (bytes d) f defs (f.sections.toList.find? (·.kind == 0x6fffffff))) {table : Section}
    (isNeeds : (f.sections.toList.find? (·.kind == 0x6ffffffe)).elim (pure []) (versionNeeds number (bytes d) table) = .ok needs)
    {i : Nat} (h : i < l.syms.val.length) (none_ : l.syms.val[i].st_shndx.val = 0) (big : 1 < versionOf l i) :
    ∃ t, needs.lookup (versionOf l i) = some t := by
  obtain ⟨raw,isRaw,named_,plain_,_,_⟩ := raw_ok same h
  have big' : 1 < raw % 32768 := by by_contra no; exact plain_ (by omega) big
  cases v_ : f.sections.toList.find? (·.kind == 0x6fffffff) with
  | none => rw [v_] at isRaw; subst isRaw; simp at big'
  | some v =>
    rw [v_] at isRaw
    have isRaw : number (bytes d) (v.start+2*i) 2 = raw := (Relr.Elf.Format.number_little {} _ _ _ rfl).symm.trans isRaw
    obtain ⟨n,hn,mem⟩ := w.asks v v_ i (by rw [same.count]; exact h) (by rw [(same.rows i h).sect]; exact none_) (by rw [isRaw]; exact big')
    rw [hn] at isNeeds
    rw [isRaw,named_ big'] at mem
    obtain ⟨_,_,c⟩ := needs_are rfl _ _ isNeeds
    obtain ⟨m,is,_⟩ := mem_lookup (c _ mem).choose_spec
    exact ⟨m,is⟩

/-- Without an empty own name, the entries of the dynamic section say the same in both modes. -/
theorem Says.all_same {strings : List Std.U8} {xs : List Dyn} (own : ∀ x ∈ xs.takeWhile fun x => x.d_tag.val ≠ 0, x.d_tag.val = 14 → spelled strings x.d_val.val ≠ [])
    (lld : Bool) (s : Says) : s.all lld strings xs = s.all false strings xs := by
  unfold Says.all
  generalize xs.takeWhile _ = ys at own
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    have one : s.with lld strings y.d_tag.val y.d_val.val = s.with false strings y.d_tag.val y.d_val.val := by
      unfold Says.with
      dsimp only
      by_cases k : y.d_tag.val = 14
      · simp [own y List.mem_cons_self k]
      · simp [k]
    rw [List.foldl_cons,List.foldl_cons,one]
    exact ih _ fun x mem => own x (List.mem_cons_of_mem _ mem)

/-- The own name of the library is not empty. -/
theorem WellNamed.spelt {f : FileInfo} (w : WellNamed (bytes d) f) {n k : Nat} {g t : Shdr} {xs : List Dyn} {strings : List Std.U8}
    (isDyn : f.sections.toList.find? (·.kind == 6) = some (section_ n g)) (linked : f.sections[g.sh_link.val]? = some (section_ k t))
    (count : xs.length * 16 = g.sh_size.val) (rows : Table 16 DynOf d g.sh_offset.val xs)
    (inside : t.sh_offset.val + t.sh_size.val ≤ d.length) (text : strings = field d t.sh_offset.val t.sh_size.val ∨ t.sh_size.val = 0) :
    ∀ x ∈ xs.takeWhile fun x => x.d_tag.val ≠ 0, x.d_tag.val = 14 → spelled strings x.d_val.val ≠ [] := by
  intro x mem kind none_
  obtain ⟨near,byte⟩ := w.own _ _ isDyn linked (tag x) (by rw [tags_same count rows]; exact List.mem_map_of_mem mem) ((tag_iff x 14 (by decide)).mp kind)
  change x.d_val.val < t.sh_size.val at near
  change Relr.Elf.bytes (bytes d) (t.sh_offset.val+x.d_val.val) ≠ 0 at byte
  obtain rfl := text.resolve_right (by omega)
  have far : t.sh_offset.val+x.d_val.val < d.length := by omega
  have here : x.d_val.val < (field d t.sh_offset.val t.sh_size.val).length := by
    simp only [field,List.length_take,List.length_drop]; omega
  unfold spelled at none_
  rw [List.drop_eq_getElem_cons here,List.takeWhile_cons] at none_
  split at none_
  · cases none_
  · rename_i zero
    have zero : d[t.sh_offset.val+x.d_val.val] = 0#u8 := UScalar.eq_of_val_eq (by simpa [field] using zero)
    refine byte ?_
    have one := LinkFields.number_unsigned d (t.sh_offset.val+x.d_val.val) 1 (by omega)
    have : number (bytes d) (t.sh_offset.val+x.d_val.val) 1 = Relr.Elf.bytes (bytes d) (t.sh_offset.val+x.d_val.val) := by simp [number,Relr.Store.read,Relr.value]
    rw [← this,one]
    simp only [field]
    rw [List.drop_eq_getElem_cons far,List.take_succ_cons,List.take_zero,zero]
    rfl

#print axioms wellNamed_ok
#print axioms WellNamed.listed
#print axioms WellNamed.spelt
#print axioms Says.all_same

end bald_dynamic
