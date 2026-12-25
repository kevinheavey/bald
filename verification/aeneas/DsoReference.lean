import DsoListed
import DsoNameText
import LibraryNames

/-! The names of a library's symbols, as the reference and as Bald read them. -/
open Aeneas Aeneas.Std Result HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_elf_abi (Sym)
open bald_dso_definitions bald_dso_tables
open SystemLink (Machine SharedSymbol SharedFile given)
open SystemLink.Stages (answers firsts)
open Relr.Elf.Objects (FileInfo Section)

/-- Both read this row of the symbol table. -/
structure Row (t : List Std.U8) (y : Sym) (s : Relr.Elf.Objects.Symbol) : Prop where
  spelt : s.name = (spelled t y.st_name.val).map (·.val)
  sect : s.sect = y.st_shndx.val
  info : s.info = y.st_info.val
  other : s.other = y.st_other.val
  value : s.value = y.st_value.val
  size : s.size = y.st_size.val

/-- A definition that the library hides. Nobody takes it. -/
def Hides (sect other : Nat) : Prop := sect ≠ 0 ∧ (other % 4 = 1 ∨ other % 4 = 2)

/-- Both read the same tables. The library also is as linkers write it: local symbols come first, others have a name and a
visibility that a library can show or are hidden definitions, and the version of a definition is not the local one. -/
structure Beside (l : Lookup) (m : Machine) (b : ByteArray) (f : FileInfo) (defs : List (Nat × String)) (versions : Option Section) : Prop where
  count : f.symbols.size = l.syms.val.length
  rows : ∀ i (h : i < l.syms.val.length), Row l.strtab.val l.syms.val[i] f.symbols[i]!
  sparc : l.sparc = (m == .sparc)
  index : ∀ i < l.syms.val.length, match versions with
    | none => l.versym = none
    | some v => m.read b (v.start+2*i) 2 = (version l i).val ∧ (l.syms.val[i]?.any (fun y => y.st_info.val / 16 ≠ 0 ∧ y.st_shndx.val ≠ 0 ∧ ¬ (y.st_other.val % 4 = 1 ∨ y.st_other.val % 4 = 2)) → versionOf l i ≠ 0)
  names : ∀ n, 1 < n → defs.lookup n = (called l n).map letters
  locals : ∀ i (h : i < l.syms.val.length), i < l.first_global.val → l.syms.val[i].st_info.val / 16 = 0
  others : ∀ i (h : i < l.syms.val.length), l.syms.val[i].st_info.val / 16 ≠ 0 → ¬ Hides l.syms.val[i].st_shndx.val l.syms.val[i].st_other.val →
    spelled l.strtab.val l.syms.val[i].st_name.val ≠ [] ∧ l.syms.val[i].st_other.val % 4 ≠ 1 ∧ l.syms.val[i].st_other.val % 4 ≠ 2

variable {l : Lookup} {m : Machine} {b : ByteArray} {f : FileInfo} {defs needs : List (Nat × String)} {versions : Option Section}

theorem low_two (x : Std.U8) (n : Nat) (c : Std.U8) (isC : c.val = n) : x &&& 3#u8 = c ↔ x.val % 4 = n := by
  have low : (x &&& 3#u8).val = x.val % 4 := by
    show (x.bv &&& 3#8).toNat = _
    rw [BitVec.toNat_and,show (3#8).toNat = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl
  rw [← low,← isC]
  exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩

theorem low_four (x : Std.U8) : x &&& 15#u8 = 13#u8 ↔ x.val % 16 = 13 := by
  have low : (x &&& 15#u8).val = x.val % 16 := by
    show (x.bv &&& 15#8).toNat = _
    rw [BitVec.toNat_and,show (15#8).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]; rfl
  rw [← low]
  exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩

theorem shown_iff (same : Beside l m b f defs versions) {i : Nat} (h : i < l.syms.val.length) :
    Shown l i l.syms.val[i] ↔ l.syms.val[i].st_info.val / 16 ≠ 0 ∧ ¬ (m = .sparc ∧ l.syms.val[i].st_info.val % 16 = 13) ∧
      l.syms.val[i].st_shndx.val ≠ 0 ∧ ¬ (l.syms.val[i].st_other.val % 4 = 1 ∨ l.syms.val[i].st_other.val % 4 = 2) := by
  have zero : l.syms.val[i].st_shndx ≠ 0#u16 ↔ l.syms.val[i].st_shndx.val ≠ 0 :=
    ⟨fun a b => a (UScalar.eq_of_val_eq b),fun a b => a (by rw [b]; rfl)⟩
  unfold Shown Eligible
  rw [zero,low_four,same.sparc,ne_eq,ne_eq (_ &&& _),ne_eq (_ &&& _),low_two _ 1 _ rfl,low_two _ 2 _ rfl,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,a,b,d,e,c⟩,_⟩; exact ⟨b,a,c,fun h => h.elim d e⟩
  · rintro ⟨a,b,c,open_⟩
    obtain ⟨p,q,r⟩ := same.others i h a fun h => open_ h.2
    refine ⟨⟨?_,b,a,q,r,c⟩,p⟩
    by_contra low; exact a (same.locals i h (by omega))

theorem letters_append (a c : List Std.U8) : letters (a ++ 64#u8 :: c) = letters a ++ "@" ++ letters c := by
  unfold letters CoreLink.ofLetters
  apply String.ext
  simp

/-- The version entry as the reference takes it, which reads 1 where there is no table and Bald reads 0. -/
theorem raw_ok (same : Beside l m b f defs versions) {i : Nat} (h : i < l.syms.val.length) :
    ∃ raw, (versions.map fun v => m.read b (v.start+2*i) 2).getD 1 = raw ∧ (1 < raw % 32768 → raw % 32768 = versionOf l i) ∧
      (raw % 32768 ≤ 1 → ¬ 1 < versionOf l i) ∧ (32768 ≤ raw ↔ version l i &&& 32768#u16 ≠ 0#u16) ∧
      (l.syms.val[i].st_info.val / 16 ≠ 0 → l.syms.val[i].st_shndx.val ≠ 0 → ¬ (l.syms.val[i].st_other.val % 4 = 1 ∨ l.syms.val[i].st_other.val % 4 = 2) →
        raw % 32768 ≠ 0) := by
  have at_ := same.index i h
  have top (x : Std.U16) : x &&& 32768#u16 ≠ 0#u16 ↔ 32768 ≤ x.val := by
    have : (x &&& 32768#u16 = 0#u16) ↔ x.bv &&& 32768#16 = 0#16 :=
      ⟨fun h => congrArg UScalar.bv h,fun h => by show (⟨x.bv &&& 32768#16⟩ : Std.U16) = ⟨0#16⟩; rw [h]⟩
    rw [ne_eq,this]
    show _ ↔ 32768 ≤ x.bv.toNat
    generalize x.bv = w
    constructor
    · intro a; by_contra c
      apply a; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      show w.toNat &&& 2^15 = 0
      rw [Nat.and_two_pow,Nat.testBit_lt_two_pow (by omega)]; rfl
    · intro a c
      have := congrArg BitVec.toNat c
      rw [BitVec.toNat_and] at this
      change w.toNat &&& 2^15 = 0 at this
      rw [Nat.and_two_pow] at this
      have bit : w.toNat.testBit 15 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; have := w.isLt; simp; omega
      rw [bit] at this; simp at this
  cases versions with
  | none =>
    have none_ : l.versym = none := at_
    refine ⟨1,rfl,by omega,fun _ => ?_,?_,fun _ _ => by omega⟩
    · simp [versionOf,version,none_]
    · rw [top]; simp [version,none_]
  | some v =>
    obtain ⟨is,used⟩ := at_
    refine ⟨(version l i).val,is,fun _ => rfl,fun a c => by unfold versionOf at c; omega,(top _).symm,fun z a o c => ?_⟩
    exact used (by rw [List.getElem?_eq_getElem h,Option.any_some]; exact decide_eq_true ⟨z,a,o⟩) c

/-- The reference reads a symbol of the program with the names that Bald's list has, or it is the definition of a version, or none. -/
theorem names_ok (same : Beside l m b f defs versions) {i : Nat} (h : i < l.syms.val.length) {z}
    (run : SharedFile.symbolAt m b f defs needs versions i = .ok z) :
    (Shown l i l.syms.val[i] ∧ z = none ∧ l.syms.val[i].st_shndx.val = 0xfff1 ∧ l.syms.val[i].st_info.val % 16 = 1 ∧ l.syms.val[i].st_size.val = 0 ∧
      1 < versionOf l i ∧ (called l (versionOf l i)).map letters = some (letters (spelled l.strtab.val l.syms.val[i].st_name.val))) ∨
    (Shown l i l.syms.val[i] ∧ ∃ r, z = some r ∧ r.defined = true ∧ answers r = (plainAt l i ++ versionedAt l i).map fun p => letters p.1) ∨
    (¬ Shown l i l.syms.val[i] ∧ ∀ r, z = some r → r.defined = false) := by
  have row := same.rows i h
  have shown := shown_iff same h
  unfold SharedFile.symbolAt at run
  dsimp only at run
  obtain ⟨raw,isRaw,named_,plain_,hides,used⟩ := raw_ok same h
  rw [isRaw,row.sect,row.size] at run
  have spelt : CoreLink.ofLetters f.symbols[i]!.name = letters (spelled l.strtab.val l.syms.val[i].st_name.val) := by rw [row.spelt]; rfl
  have binding : f.symbols[i]!.binding = l.syms.val[i].st_info.val / 16 := by unfold Relr.Elf.Objects.Symbol.binding; rw [row.info]
  have kind : f.symbols[i]!.kind = l.syms.val[i].st_info.val % 16 := by unfold Relr.Elf.Objects.Symbol.kind; rw [row.info]
  rw [spelt,binding,kind,row.other] at run
  have get : l.syms.val[i]? = some l.syms.val[i] := List.getElem?_eq_getElem h
  split at run
  · rename_i skip
    cases run
    refine .inr (.inr ⟨?_,fun _ h => nomatch h⟩)
    rw [shown]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at skip
    rintro ⟨x,y,_⟩; exact skip.elim x y
  rename_i kept
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,not_or] at kept
  split at run
  · rename_i skip
    cases run
    simp only [bne_iff_ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at skip
    exact .inr (.inr ⟨fun s => (shown.mp s).2.2.2 skip.2,fun _ h => nomatch h⟩)
  rename_i open_
  simp only [bne_iff_ne,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,not_and] at open_
  split at run
  · rename_i skip
    simp only [bne_iff_ne,Bool.and_eq_true,beq_iff_eq] at skip
    exact absurd skip.2 (used kept.1 skip.1 (open_ skip.1))
  obtain ⟨_,known,run⟩ := CoreLink.bind_ok.mp run
  have known := CoreLink.require_ok.mp known
  by_cases undef : l.syms.val[i].st_shndx.val = 0
  · refine .inr (.inr ⟨fun s => (shown.mp s).2.2.1 undef,?_⟩)
    rw [undef] at run
    cases run
    rintro r ⟨⟩; rfl
  have isShown : Shown l i l.syms.val[i] := shown.mpr ⟨kept.1,kept.2,undef,open_ undef⟩
  have isDefined : (l.syms.val[i].st_shndx.val != 0) = true := by simpa using undef
  rw [isDefined] at run known
  have version_ : (if raw % 32768 ≤ 1 then none else List.lookup (raw % 32768) (if true = true then defs else needs)) =
      if 1 < versionOf l i then (called l (versionOf l i)).map letters else none := by
    by_cases big : 1 < raw % 32768
    · rw [ite_eq_right (by omega),ite_eq_left rfl,same.names _ big,named_ big,ite_eq_left (by rw [← named_ big]; exact big)]
    · rw [ite_eq_left (by omega),ite_eq_right (plain_ (by omega))]
  rw [version_] at run
  generalize isVer : (if 1 < versionOf l i then (called l (versionOf l i)).map letters else none) = ver at run
  split at run
  · rename_i marker
    cases run
    simp only [Bool.true_and,Bool.and_eq_true,beq_iff_eq] at marker
    obtain ⟨⟨⟨a,c⟩,d⟩,e⟩ := marker
    rw [e] at isVer
    split at isVer
    · exact .inl ⟨isShown,rfl,a,c,d,by assumption,isVer⟩
    · cases isVer
  · cases run
    refine .inr (.inl ⟨isShown,_,rfl,rfl,?_⟩)
    unfold answers plainAt versionedAt
    rw [get]
    dsimp only [Option.elim]
    unfold plainOf versionedOf
    rw [List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · by_cases open_ : version l i &&& 32768#u16 = 0#u16
      · have : ¬ raw ≥ 32768 := fun h => hides.mp h open_
        have closed : decide (raw ≥ 32768) = false := decide_eq_false this
        simp only [closed]
        simp [isShown,open_]
      · have : raw ≥ 32768 := hides.mpr open_
        have closed : decide (raw ≥ 32768) = true := decide_eq_true this
        simp only [closed]
        simp [open_]
    · rw [← isVer]
      by_cases big : 1 < versionOf l i
      · cases called l (versionOf l i) <;> simp [isShown,big,letters_append]
      · simp [big]

theorem letters_inj {a c : List Std.U8} (h : letters a = letters c) : a = c := by
  unfold letters CoreLink.ofLetters at h
  have h := String.ofList_injective h
  rw [List.map_map,List.map_map] at h
  refine List.map_injective_iff.mpr (fun x y e => ?_) h
  have small (z : Std.U8) : (Char.ofNat z.val).toNat = z.val := by
    have : z.val < 256 := by scalar_tac
    rw [Char.toNat_ofNat,ite_eq_left (Or.inl (by omega))]
  have := congrArg Char.toNat e
  dsimp only [Function.comp] at this
  rw [small,small] at this
  exact UScalar.eq_of_val_eq this

/-- A symbol gets a name exactly if Bald's scan takes it for the name. -/
theorem owns_iff (plain : Plain l) {text : List Std.U8} (clean : 0#u8 ∉ text) (i : Nat) :
    text ∈ (plainAt l i ++ versionedAt l i).map (·.1) ↔ HashedNames.default l text i = true ∨ asked l text i = true := by
  have one := plain_at plain.ended clean i
  have mem (xs : List (List Std.U8 × Nat)) : text ∈ xs.map (·.1) ↔ (xs.filter fun r => r.1 = text).map (·.2) ≠ [] := by
    rw [ne_eq,List.map_eq_nil_iff,List.filter_eq_nil_iff,List.mem_map]
    simp
  rw [List.map_append,List.mem_append,mem,one,asked,decide_eq_true_eq]
  exact or_congr (by split <;> simp_all) Iff.rfl

/-- The definition that Bald finds for a name is the first symbol of the reference that answers to it, or the definition of a version,
which the reference leaves out. A name without a definition has none in the reference. -/
theorem first_ok (same : Beside l m b f defs versions) (plain : Plain l) {symbols : List SharedSymbol}
    (each : ∀ i ∈ (List.range f.symbols.size).tail, ∃ z, SharedFile.symbolAt m b f defs needs versions i = .ok z)
    (are : symbols = (List.range f.symbols.size).tail.filterMap fun i => given (SharedFile.symbolAt m b f defs needs versions i))
    (once : (symbols.flatMap answers).Nodup) {text : List Std.U8} (clean : 0#u8 ∉ text) :
    match named l text with
    | none => symbols.find? (fun s => letters text ∈ answers s) = none
    | some i => given (SharedFile.symbolAt m b f defs needs versions i) = none ∨
        ∃ r, given (SharedFile.symbolAt m b f defs needs versions i) = some r ∧ symbols.find? (fun s => letters text ∈ answers s) = some r := by
  have names (i : Nat) (mem : i ∈ (List.range f.symbols.size).tail) (r : SharedSymbol) (is : given (SharedFile.symbolAt m b f defs needs versions i) = some r)
      (n : String) : n ∈ answers r ↔ n ∈ (plainAt l i ++ versionedAt l i).map fun p => letters p.1 := by
    have h : i < l.syms.val.length := by
      rw [← same.count]; exact List.mem_range.mp (List.mem_of_mem_tail mem)
    obtain ⟨z,run⟩ := each i mem
    rw [run] at is
    change z = some r at is
    rcases names_ok same h run with ⟨_,none_,_⟩ | ⟨_,r',some_,_,eq⟩ | ⟨not,undef⟩
    · rw [none_] at is; cases is
    · rw [some_] at is; cases is; rw [eq]
    · have : answers r = [] := by unfold answers; rw [undef r is]; rfl
      have get : l.syms.val[i]? = some l.syms.val[i] := List.getElem?_eq_getElem h
      rw [this]
      simp [plainAt,versionedAt,get,plainOf,versionedOf,not]
  have text_ (i : Nat) : letters text ∈ ((plainAt l i ++ versionedAt l i).map fun p => letters p.1) ↔ text ∈ (plainAt l i ++ versionedAt l i).map (·.1) := by
    rw [List.mem_map,List.mem_map]
    exact ⟨fun ⟨p,at_,e⟩ => ⟨p,at_,letters_inj e⟩,fun ⟨p,at_,e⟩ => ⟨p,at_,by rw [e]⟩⟩
  have owns := fun i => owns_iff plain clean i
  cases found : named l text with
  | none =>
    dsimp only
    rw [List.find?_eq_none]
    intro r mem is
    rw [are] at mem
    obtain ⟨i,at_,given_⟩ := List.mem_filterMap.mp mem
    have := (names i at_ r given_ _).mp (of_decide_eq_true is)
    have own := (owns i).mp ((text_ i).mp this)
    have inside : i ∈ List.range l.syms.val.length := by rw [← same.count]; exact List.mem_of_mem_tail at_
    unfold named choice at found
    rw [Option.or_eq_none_iff,Option.or_eq_none_iff] at found
    obtain ⟨⟨_,first⟩,second⟩ := found
    rcases own with own | own
    · have := List.head?_eq_none_iff.mp first
      have : i ∈ ([] : List Nat) := this ▸ List.mem_filter.mpr ⟨inside,own⟩
      cases this
    · exact absurd own (List.find?_eq_none.mp second i inside)
  | some i =>
    dsimp only
    cases given_ : given (SharedFile.symbolAt m b f defs needs versions i) with
    | none => exact .inl rfl
    | some r =>
      refine .inr ⟨r,rfl,?_⟩
      have h := named_inside found
      have own : HashedNames.default l text i = true ∨ asked l text i = true := by
        unfold named choice at found
        rcases Option.or_eq_some_iff.mp found with found | ⟨_,found⟩
        · rcases Option.or_eq_some_iff.mp found with found | ⟨_,found⟩
          · exact .inl (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
          · exact .inl (List.mem_filter.mp (List.mem_of_head? found)).2
        · exact .inr (List.find?_some found)
      have at_ : i ∈ (List.range f.symbols.size).tail := by
        rw [same.count,List.range_eq_range']
        cases n : l.syms.val.length with
        | zero => omega
        | succ n' =>
          rw [List.range'_succ,List.tail_cons,List.mem_range'_1]
          refine ⟨?_,by omega⟩
          rcases Nat.eq_zero_or_pos i with rfl | pos
          · exfalso
            have none_ := plain.first _ (List.getElem?_eq_getElem h)
            rcases own with own | own
            · simp [HashedNames.default,entry_iff plain.ended clean (List.getElem?_eq_getElem h),none_] at own
            · simp [asked,versionedAt,List.getElem?_eq_getElem h,versionedOf,none_] at own
          · exact pos
      have mem : r ∈ symbols := by rw [are]; exact List.mem_filterMap.mpr ⟨i,at_,given_⟩
      have mine := (names i at_ r given_ _).mpr ((text_ i).mpr ((owns i).mpr own))
      cases other : symbols.find? (fun s => letters text ∈ answers s) with
      | none => exact absurd (decide_eq_true mine) (List.find?_eq_none.mp other r mem)
      | some r' =>
        have theirs : letters text ∈ answers r' := by have := List.find?_some other; simpa using this
        by_cases eq : r' = r
        · rw [eq]
        · have apart := (List.nodup_flatMap.mp once).2
          have : Std.Symm (Function.onFun List.Disjoint answers) := ⟨fun _ _ h => List.Disjoint.symm h⟩
          exact absurd theirs (fun x => (apart.forall mem (List.mem_of_find?_eq_some other) (Ne.symm eq)) mine x)

#print axioms names_ok
#print axioms first_ok
end bald_dynamic
