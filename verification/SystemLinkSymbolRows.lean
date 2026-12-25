import SystemLinkVersionBytes
import TablesStage

/-! What the claim's reader finds in one row of the dynamic symbols of an x86-64 file, from the bytes of the row, the name in the strings
and the version number. The conditions about one symbol in `TablesClaim` follow. -/
namespace SystemLink.SymbolRows
open Std Relr Relr.Elf Relr.Mapping SystemLink.Stages SystemLink.VersionBytes

/-- A row, as in the C structure `Elf64_Sym`. -/
structure Row where
  name : Nat
  info : Nat
  other : Nat
  place : Nat
  value : Nat
  size : Nat

def Row.bytes (r : Row) : List Nat := octets 4 r.name ++ octets 1 r.info ++ octets 1 r.other ++ octets 2 r.place ++ octets 8 r.value ++ octets 8 r.size

def Row.Small (r : Row) : Prop := r.name < 2^32 ∧ r.info < 2^8 ∧ r.other < 2^8 ∧ r.place < 2^16 ∧ r.value < 2^64 ∧ r.size < 2^64

theorem Row.bytes_length (r : Row) : r.bytes.length = 24 := by simp [Row.bytes,octets_length]

theorem rows_length : ∀ l : List Row, (l.flatMap Row.bytes).length = 24*l.length
  | [] => rfl
  | r :: l => by simp only [List.flatMap_cons,List.length_append,r.bytes_length,rows_length l,List.length_cons]; omega

theorem row_at : ∀ {l : List Row} {i : Nat} {r : Row}, l[i]? = some r → ∃ pre post, l.flatMap Row.bytes = pre ++ r.bytes ++ post ∧ pre.length = 24*i
  | x :: l, 0, r, h => by
    obtain rfl : x = r := by simpa using h
    exact ⟨[],l.flatMap Row.bytes,by simp,rfl⟩
  | x :: l, i+1, r, h => by
    obtain ⟨pre,post,eq,long⟩ := row_at (l := l) (i := i) (by simpa using h)
    exact ⟨x.bytes ++ pre,post,by simp [eq],by simp [x.bytes_length,long]; omega⟩

/-- A file with these tables: symbols, strings, and version numbers unless there are none. -/
structure Stored (t : LoadedTables) (rows : List Row) (names : Nat → Option (List Nat)) (numbers : List Nat) : Prop where
  machine : t.view.machine = .x86
  layout : layoutOk t.view.segments t.bytes.size = true
  symbols : ∃ first off, t.view.tags.lookup 6 = some first ∧ mapRange t.view.segments t.bytes.size first (24*rows.length) = some off ∧ Has t.bytes off (rows.flatMap Row.bytes)
  strings : ∀ r ∈ rows, t.view.string t.bytes r.name = names r.name
  versions : numbers = [] ∧ t.view.tags.lookup 0x6ffffff0 = none ∨ numbers.length = rows.length ∧ ∃ first off, t.view.tags.lookup 0x6ffffff0 = some first ∧
    mapRange t.view.segments t.bytes.size first (Dynamic.Writer.symbols numbers).length = some off ∧ Has t.bytes off (Dynamic.Writer.symbols numbers)

/-- What the reader makes of a version number. -/
def tag (own : List (Nat × List Nat)) (n : Nat) : Option (List Nat × Bool) :=
  if n == 0x8001 then some ([],true) else (own.lookup (n%0x8000)).map (·,n ≥ 0x8000)

theorem row_read {t : LoadedTables} {rows : List Row} {names : Nat → Option (List Nat)} {numbers : List Nat} (h : Stored t rows names numbers) {i : Nat} {r : Row}
    (at_ : rows[i]? = some r) (small : r.Small) {name : List Nat} (name_ : names r.name = some name) (each : ∀ n ∈ numbers, n < 2^16) :
    t.symbol i = some ⟨name,r.place != 0,r.value,t.view.versions.lookup (numbers[i]?.getD 0),tag t.view.own (numbers[i]?.getD 0)⟩ ∧
      t.attributes i = some (r.info,r.other,r.size) ∧ t.section_ i = some r.place ∧
      t.index i = some (if numbers = [] then none else numbers[i]?) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨first,off,tag_,mapped,has⟩ := h.symbols
  obtain ⟨pre,post,eq,long⟩ := row_at at_
  have here : Has t.bytes (off+24*i) r.bytes := by rw [eq] at has; rw [← long]; exact has.part
  have at_row : mapRange t.view.segments t.bytes.size (first+24*i) 24 = some (off+24*i) := mapRange_subrange h.layout mapped _ 24 (by omega) (by omega)
  have at_place : mapRange t.view.segments t.bytes.size (first+24*i+6) 2 = some (off+24*i+6) :=
    mapRange_subrange h.layout mapped (24*i+6) 2 (by omega) (by omega)
  obtain ⟨s0,s1,s2,s3,s4,s5⟩ := small
  have f0 : Elf.number t.bytes (off+24*i) 4 = r.name := here.field (k := 0) (pre := []) (by simp only [Row.bytes,List.append_assoc]; rfl) rfl (by omega)
  have f1 : Elf.number t.bytes (off+24*i+4) 1 = r.info := here.field (pre := octets 4 r.name) (by simp only [Row.bytes,List.append_assoc]; rfl)
    (by simp [octets_length]) (by omega)
  have f2 : Elf.number t.bytes (off+24*i+5) 1 = r.other := here.field (pre := octets 4 r.name ++ octets 1 r.info) (by simp only [Row.bytes,List.append_assoc]; rfl)
    (by simp [octets_length]) (by omega)
  have f3 : Elf.number t.bytes (off+24*i+6) 2 = r.place := here.field (pre := octets 4 r.name ++ octets 1 r.info ++ octets 1 r.other)
    (by simp only [Row.bytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have f4 : Elf.number t.bytes (off+24*i+8) 8 = r.value := here.field (pre := octets 4 r.name ++ octets 1 r.info ++ octets 1 r.other ++ octets 2 r.place)
    (by simp only [Row.bytes,List.append_assoc]; rfl) (by simp [octets_length]) (by omega)
  have f5 : Elf.number t.bytes (off+24*i+16) 8 = r.size := here.field (pre := octets 4 r.name ++ octets 1 r.info ++ octets 1 r.other ++ octets 2 r.place ++ octets 8 r.value)
    (post := []) (by simp [Row.bytes]) (by simp [octets_length]) (by omega)
  have string_ : t.view.string t.bytes r.name = some name := (h.strings r (List.mem_of_getElem? at_)).trans name_
  have read_ : t.view.machine.format.readSymbol t.bytes (off+24*i) = (r.name,r.info,r.other,r.place,r.value,r.size) := by
    rw [h.machine]
    change (Elf.number _ _ 4,Elf.number _ _ 1,Elf.number _ _ 1,Elf.number _ _ 2,Elf.number _ _ 8,Elf.number _ _ 8) = _
    rw [f0,f1,f2,f3,f4,f5]
  have size_ : t.view.machine.format.symbol = 24 := by rw [h.machine]; rfl
  have row_ : t.view.offset t.bytes (first+24*i) 24 = some (off+24*i) := at_row
  -- The version number, or 0 without the table.
  have number_ : (match t.view.tags.lookup 0x6ffffff0 with
      | none => some 0
      | some a => (t.view.offset t.bytes (a+2*i) 2).map fun p => t.view.machine.read t.bytes p 2) = some (numbers[i]?.getD 0) ∧
      t.index i = some (if numbers = [] then none else numbers[i]?) := by
    rcases h.versions with ⟨rfl,none_⟩ | ⟨same,a,o,tag',room,bytes⟩
    · refine ⟨by rw [none_]; rfl,?_⟩
      unfold LoadedTables.index LoadedTables.tag
      rw [none_]; rfl
    · obtain ⟨n,at_n⟩ : ∃ n, numbers[i]? = some n := ⟨_,List.getElem?_eq_getElem (by omega)⟩
      have found := number_read _ h.layout room bytes at_n (each n (List.mem_of_getElem? at_n))
      rw [at_n,ite_eq_right (by rintro rfl; cases at_n)]
      refine ⟨by rw [tag',h.machine]; exact found,?_⟩
      unfold LoadedTables.index LoadedTables.tag
      rw [tag']
      change (mapRange t.view.segments t.bytes.size (a+2*i) 2).map (fun p => some (Elf.number t.bytes p 2)) = _
      cases o' : mapRange t.view.segments t.bytes.size (a+2*i) 2 with
      | none => rw [o'] at found; cases found
      | some p => rw [o'] at found; simp only [Option.map_some,Option.some.injEq] at found ⊢; exact found
  refine ⟨?_,?_,?_,number_.2⟩
  · unfold LoadedTables.symbol View.symbol
    simp only [size_,tag_,row_,read_,string_,Option.bind_eq_bind,Option.bind_some]
    have := number_.1
    cases v : t.view.tags.lookup 0x6ffffff0 with
    | none =>
      rw [v] at this
      simp only [Option.some.injEq] at this
      rw [← this]; rfl
    | some a =>
      rw [v] at this
      dsimp only at this ⊢
      rw [this]; rfl
  · unfold LoadedTables.attributes View.attributes
    simp only [size_,tag_,row_,read_,Option.bind_eq_bind,Option.bind_some]; rfl
  · unfold LoadedTables.section_ LoadedTables.tag
    have : t.view.offset t.bytes (first+24*i+6) 2 = some (off+24*i+6) := at_place
    simp only [tag_,this,Option.bind_eq_bind,Option.bind_some,f3]; rfl

section
variable {t : LoadedTables} {rows : List Row} {names : Nat → Option (List Nat)} {numbers : List Nat} (h : Stored t rows names numbers) {i : Nat} {r : Row}
  (at_ : rows[i]? = some r) (small : r.Small) (each : ∀ n ∈ numbers, n < 2^16) (some_ : i ≠ 0)
include h at_ small each some_

/-- The number of a definition in this file. Without a table of versions there is none, and then nothing tells that `name@` is hidden. -/
def Numbered (t : LoadedTables) (numbers : List Nat) (i : Nat) (wanted : Option (List Nat × Bool)) : Prop :=
  if numbers = [] then (∀ v ∈ wanted, v.1 = []) ∧ t.view.own.lookup 0 = none ∧ t.view.versions.lookup 0 = none
  else ∃ n, numbers[i]? = some n ∧ tag t.view.own n = wanted ∧ t.view.versions.lookup n = none ∧ (wanted = none → n = 1)

/-- The condition "exports" for one definition. -/
theorem offers_right {o : Offer} (name_ : names r.name = some o.name) (kind : o.kind < 16) (info : r.info = 16*o.binding+o.kind) (seen : r.other % 4 = o.visibility)
    (size : r.size = o.size ∨ o.loose = true ∧ r.size = 0) (value : r.value = o.value) (defined : r.place ≠ 0) (moves : o.moves = true → o.kind = 6 ∨ r.place ≠ 0xfff1)
    (fixed : o.fixed = true → o.kind = 6 ∨ r.place = 0xfff1) (numbered : Numbered t numbers i o.tag) : t.offers o i = true := by
  obtain ⟨sym,attr,sect,index⟩ := row_read h at_ small name_ each
  unfold LoadedTables.offers
  rw [sym,attr,sect,index]
  have high : r.info/16 = o.binding := by omega
  have low : r.info%16 = o.kind := by omega
  have moves' : o.kind = 6 ∨ (o.moves = false ∨ ¬r.place = 0xfff1) ∧ (o.fixed = false ∨ r.place = 0xfff1) := by
    by_cases k : o.kind = 6
    · exact .inl k
    refine .inr ⟨?_,?_⟩
    · cases m : o.moves with
      | false => exact .inl rfl
      | true => exact .inr ((moves m).resolve_left k)
    · cases m : o.fixed with
      | false => exact .inl rfl
      | true => exact .inr ((fixed m).resolve_left k)
  have size' : (r.size == o.size || o.loose && r.size == 0) = true := by
    rcases size with h | ⟨a,b⟩
    · simp [h]
    · simp [a,b]
  have place : (r.place != 0) = true := by simpa using defined
  unfold Numbered at numbered
  by_cases bare : numbers = []
  · subst bare
    simp only [ite_true] at numbered
    obtain ⟨empty,own,versions⟩ := numbered
    have none_ : none = o.tag.filter fun v => !v.1.isEmpty := by
      cases o_ : o.tag with
      | none => rfl
      | some v => simp [Option.filter,empty v (by simp [o_])]
    simp [some_,tag,own,versions,high,low,seen,size',value,place]
    exact ⟨none_,moves'⟩
  · rw [ite_eq_right bare] at numbered
    obtain ⟨n,at_n,tag_,versions,one⟩ := numbered
    have one' : (o.tag.isSome || n == 1) = true := by
      cases o_ : o.tag with
      | none => simp [one o_]
      | some _ => rfl
    simp [some_,bare,at_n,tag_,versions,high,low,seen,size',value,place]
    exact ⟨by simpa using one',moves'⟩

/-- The condition "copied variables" for one of them. -/
theorem copies_right {o : Copied} (name_ : names r.name = some o.name) (kind : r.info % 16 = o.kind) (size : r.size = o.size) (value : r.value = o.value)
    (defined : r.place ≠ 0) (version : t.view.versions.lookup (numbers[i]?.getD 0) = o.version) (own : tag t.view.own (numbers[i]?.getD 0) = none)
    (plain : o.version = none → numbers = [] ∨ numbers[i]? = some 1) (found : t.visible i o.hidden = true) : t.copies o i = true := by
  obtain ⟨sym,attr,sect,index⟩ := row_read h at_ small name_ each
  unfold LoadedTables.copies
  rw [sym,attr,index]
  have place : (r.place != 0) = true := by simpa using defined
  have one : (o.version.isSome || Option.all (· == 1) (if numbers = [] then none else numbers[i]?)) = true := by
    cases o_ : o.version with
    | some _ => rfl
    | none =>
      rcases plain o_ with h | h
      · simp [h]
      · rw [h]; split <;> rfl
  simp only [found,version,own,kind,size,value,place,one,beq_self_eq_true,Option.isNone_none,Bool.and_self,Bool.and_true]
  simpa using some_

/-- The condition "requests" for one of them. -/
theorem asks_right {o : Asked} (name_ : names r.name = some o.name) (binding : r.info/16 = 2 ↔ o.optional = true) (value : r.value = o.value)
    (undefined : r.place = 0) (version : t.view.versions.lookup (numbers[i]?.getD 0) = o.version) (open_ : r.info/16 = 1 ∨ r.info/16 = 2) (seen : r.other % 4 = 0)
    (found : o.value = 0 ∨ t.visible i o.hidden = true) : t.asks o i = true := by
  obtain ⟨sym,attr,-,-⟩ := row_read h at_ small name_ each
  unfold LoadedTables.asks
  rw [sym,attr]
  have weak : ((r.info/16 == 2) == o.optional) = true := by
    cases o_ : o.optional with
    | true => simp [binding.mpr o_]
    | false => have : ¬r.info/16 = 2 := fun h => by simp [binding.mp h] at o_
               simp [this]
  have bound : [1,2].contains (r.info/16) = true := by rcases open_ with h | h <;> rw [h] <;> rfl
  have found' : (o.value == 0 || t.visible i o.hidden) = true := by rcases found with h | h <;> simp [h]
  simp only [found',version,value,undefined,weak,bound,seen,beq_self_eq_true,Bool.and_self,Bool.and_true,bne_self_eq_false,Bool.not_false]
  simpa using some_
end

#print axioms row_read
#print axioms offers_right
#print axioms copies_right
#print axioms asks_right
end SystemLink.SymbolRows
