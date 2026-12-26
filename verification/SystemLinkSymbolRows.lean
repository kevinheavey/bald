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

omit at_ small some_ in
/-- What `LoadedTables.number` gets from the table of versions. -/
theorem number_at {a : Nat} (tag_ : t.view.tags.lookup 0x6ffffff0 = some a) (lt : i < rows.length) : ∃ n, numbers[i]? = some n ∧ t.number (a+2*i) 2 = some n := by
  rcases h.versions with ⟨-,none_⟩ | ⟨same,first,off,tag',room,bytes⟩
  · rw [none_] at tag_; cases tag_
  · obtain rfl := Option.some.inj (tag'.symm.trans tag_)
    have at_n := List.getElem?_eq_getElem (show i < numbers.length by omega)
    exact ⟨_,at_n,number_read _ h.layout room bytes at_n (each _ (List.mem_of_getElem? at_n))⟩

omit some_ in
/-- A loader finds the symbol by its name: its binding, visibility and kind are among those that it knows, and its version has no mark, or whoever asks for it names the version. -/
theorem visible_right {hidden : Bool} (named : (names r.name).isSome) (binding : r.info/16 ∈ [1,2,10]) (seen : r.other%4 ∈ [0,3]) (kind : r.info%16 ∈ [0,1,2,5])
    (shown : ∀ n, numbers[i]? = some n → hidden = true ∨ n < 0x8000) : t.visible i hidden = true := by
  obtain ⟨name,name_⟩ := Option.isSome_iff_exists.mp named
  have attr := (row_read h at_ small name_ each).2.1
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  unfold LoadedTables.visible
  rw [attr,Bool.and_eq_true]
  refine ⟨by simp only [Option.any_some,Bool.and_eq_true,List.contains_iff_mem]; exact ⟨⟨binding,seen⟩,kind⟩,?_⟩
  unfold LoadedTables.tag
  cases tag_ : t.view.tags.lookup 0x6ffffff0 with
  | none => rfl
  | some a =>
    obtain ⟨n,at_n,read⟩ := number_at h each tag_ lt
    rw [Option.all_some,read]
    simpa using shown n at_n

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

/-! ## All symbols -/

/-- Each has its row, so the condition about all of them holds. -/
theorem paired_all {α : Type} {p : α → Nat → Bool} {xs : List α} {rows : List Nat} (long : xs.length = rows.length)
    (each : ∀ (k : Nat) x i, xs[k]? = some x → rows[k]? = some i → p x i = true) : Paired p xs rows = true := by
  unfold Paired
  rw [Bool.and_eq_true,List.all_eq_true]
  refine ⟨by simpa using long,?_⟩
  rintro ⟨x,i⟩ mem
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_zip_eq_some] at at_
  exact each k x i at_.1 at_.2

/-- The conditions about the three lists, from the conditions about each symbol in them. -/
theorem lists_right (w : Wanted) (q : Rows) (t : LoadedTables) (sizes : w.offers.length = q.offers.length ∧ w.copies.length = q.copies.length ∧ w.requests.length = q.requests.length)
    (offers : ∀ (k : Nat) o i, w.offers[k]? = some o → q.offers[k]? = some i → t.offers o i = true)
    (copies : ∀ (k : Nat) o i, w.copies[k]? = some o → q.copies[k]? = some i → t.copies o i = true)
    (requests : ∀ (k : Nat) o i, w.requests[k]? = some o → q.requests[k]? = some i → t.asks o i = true)
    (inside : ∀ i ∈ q.offers ++ q.copies ++ q.requests, i < q.count) :
    ("exports",true) ∈ w.parts q t ∧ ("copied variables",true) ∈ w.parts q t ∧ ("requests",true) ∈ w.parts q t ∧ ("rows",true) ∈ w.parts q t := by
  refine ⟨List.mem_of_getElem? (i := 0) ?_,List.mem_of_getElem? (i := 1) ?_,List.mem_of_getElem? (i := 2) ?_,List.mem_of_getElem? (i := 4) ?_⟩
  · exact congrArg (fun b => some ("exports",b)) (paired_all sizes.1 offers)
  · exact congrArg (fun b => some ("copied variables",b)) (paired_all sizes.2.1 copies)
  · exact congrArg (fun b => some ("requests",b)) (paired_all sizes.2.2 requests)
  · refine congrArg (fun b => some ("rows",b)) ?_
    rw [List.all_eq_true]
    exact fun i mem => decide_eq_true (inside i mem)

/-- What a row may be: a definition in the lists, one that linkers define without being asked, a name that relocations ask for, or an unused reference. -/
def Accounted (w : Wanted) (q : Rows) (t : LoadedTables) (i : Nat) (r : Row) : Prop :=
  if r.place = 0 then i ∈ q.requests ∨ r.value = 0
  else i ∈ q.offers ++ q.copies ∨ ∀ s, t.symbol i = some s → t.harmless w.versions (HashSet.ofList w.others) i s = true

/-- The condition "other symbols": nothing else is defined. -/
theorem others_right {t : LoadedTables} {rows : List Row} {names : Nat → Option (List Nat)} {numbers : List Nat} (h : Stored t rows names numbers)
    (w : Wanted) (q : Rows) (count : q.count = rows.length) (small : ∀ r ∈ rows, r.Small) (named : ∀ r ∈ rows, (names r.name).isSome)
    (each : ∀ n ∈ numbers, n < 2^16) (all_ : ∀ (i : Nat) r, i ≠ 0 → rows[i]? = some r → Accounted w q t i r) :
    ("other symbols",true) ∈ w.parts q t := by
  refine List.mem_of_getElem? (i := 3) ?_
  change some ("other symbols",_) = some ("other symbols",true)
  refine congrArg (fun b => some ("other symbols",b)) ?_
  rw [List.all_eq_true]
  intro i mem
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_tail] at at_
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.getElem_range] at is
  rw [List.length_range,count] at lt
  subst is
  have at_r := List.getElem?_eq_getElem lt
  generalize r_ : rows[j+1] = r at at_r
  have mem_r := List.mem_of_getElem? at_r
  obtain ⟨name,name_⟩ := Option.isSome_iff_exists.mp (named r mem_r)
  have sym := (row_read h at_r (small r mem_r) name_ each).1
  have good := all_ (j+1) r (by omega) at_r
  unfold Accounted at good
  rw [sym]
  by_cases zero : r.place = 0
  · rw [ite_eq_left zero] at good
    simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false,HashSet.contains_ofList,List.contains_iff_mem,Bool.or_eq_true,beq_iff_eq]
    exact good
  · rw [ite_eq_right zero] at good
    have defined : (r.place != 0) = true := by simpa using zero
    simp only [defined,ite_true,HashSet.contains_ofList,List.contains_iff_mem,Bool.or_eq_true]
    exact good.imp_right fun g => by have := g _ sym; rwa [defined] at this

/-- There is a file with these rows. Its strings are the bytes of the rows, and it has no versions. -/
theorem file_exists (rows : List Row) (some_ : rows ≠ []) (few : rows.length < 2^32) : ∃ t : LoadedTables,
    Stored t rows (t.view.string t.bytes) [] ∧ (t.view.tags.lookup 5 = some 0 ∧ mapRange t.view.segments t.bytes.size 0 1 = some 0 ∧ Has t.bytes 0 (rows.flatMap Row.bytes)) ∧
      (∀ n, (t.view.string t.bytes n).isSome) ∧ t.view.own = [] ∧ t.view.versions = [] := by
  have bytes_small : ∀ c ∈ rows.flatMap Row.bytes, c < 256 := by
    intro c mem
    obtain ⟨r,-,mem⟩ := List.mem_flatMap.mp mem
    simp only [Row.bytes,List.mem_append] at mem
    rcases mem with ((((m|m)|m)|m)|m)|m <;> exact validOctets _ _ c m
  have long := rows_length rows
  have pos : 0 < rows.length := List.length_pos_iff.mpr some_
  generalize data_ : rows.flatMap Row.bytes = data at bytes_small long
  let b : ByteArray := ⟨(data.map UInt8.ofNat).toArray⟩
  have size : b.size = 24*rows.length := by simp [b,ByteArray.size,long]
  have has : Has b 0 data := by
    intro i v h
    have lt := (List.getElem?_eq_some_iff.mp h).1
    have v_ := bytes_small v (List.mem_of_getElem? h)
    rw [Nat.zero_add,Elf.bytes,dite_eq_left (by omega)]
    change (((data.map UInt8.ofNat).toArray)[i]'_).toNat = v
    rw [List.getElem?_eq_getElem lt] at h
    simp only [List.getElem_toArray,List.getElem_map,Option.some.inj h]
    simpa using Nat.mod_eq_of_lt v_
  let ss : List Mapping.Segment := [⟨1,0,0,b.size,b.size⟩]
  have map_ : ∀ n, 0 < n → n ≤ b.size → mapRange ss b.size 0 n = some 0 := by
    intro n pos le
    have hit_ : hit 0 ⟨1,0,0,b.size,b.size⟩ = true := by simp [hit,limit]; omega
    simp [ss,mapRange,hit_,well,translate,limit]; omega
  let v : View := ⟨.x86,3,0,ss,[],[],[(5,0),(6,0)],none,[],{},[],[],[]⟩
  have strings_ : v.offset b 0 1 = some 0 := map_ 1 (by decide) (by omega)
  refine ⟨⟨b,v⟩,⟨rfl,?_,⟨0,0,rfl,map_ _ (by omega) (by omega),by rw [data_]; exact has⟩,fun _ _ => rfl,.inl ⟨rfl,rfl⟩⟩,
    ⟨rfl,strings_,has⟩,fun n => ?_,rfl,rfl⟩
  · simp [v,ss,layoutOk,well,limit]; omega
  · change (v.string b n).isSome = true
    unfold View.string
    rw [show v.tags.lookup 5 = some 0 from rfl]
    simp only [Option.bind_eq_bind,Option.bind_some,strings_]; rfl

/-- So the assumption `Stored` can hold. -/
theorem stored_exists (rows : List Row) (some_ : rows ≠ []) (few : rows.length < 2^32) : ∃ t : LoadedTables,
    Stored t rows (t.view.string t.bytes) [] ∧ (∀ n, (t.view.string t.bytes n).isSome) ∧ t.view.own = [] ∧ t.view.versions = [] := by
  obtain ⟨t,stored,-,rest⟩ := file_exists rows some_ few
  exact ⟨t,stored,rest⟩

#print axioms file_exists
#print axioms stored_exists
#print axioms paired_all
#print axioms lists_right
#print axioms others_right
#print axioms row_read
#print axioms offers_right
#print axioms visible_right
#print axioms copies_right
#print axioms asks_right
end SystemLink.SymbolRows

namespace SystemLink.SymbolRows
open Stages

/-- The five conclusions of the symbol writer, in the form given by ClaimedSymbols.claimed. -/
def SymbolsRight (w : Wanted) (q : Rows) (t : LoadedTables) : Prop :=
  ∀ part ∈ ["exports","copied variables","requests","other symbols","rows"], (part,true) ∈ w.parts q t

/-- The remaining conditions, grouped by the proofs about hashes, versions and tags. -/
structure Rest (w : Wanted) (q : Rows) (t : LoadedTables) : Prop where
  hashes : ("hash tables",true) ∈ w.parts q t
  needs : ("needed versions",true) ∈ w.parts q t
  defines : ("defined versions",true) ∈ w.parts q t
  strings : ("strings",true) ∈ w.parts q t
  tags : ∀ part ∈ ["needed libraries","own name","search paths","other names","binding time","search order","flags","places of other tables","known tags"],
    (part,true) ∈ w.parts q t
  records : ("records of versions",true) ∈ w.parts q t

private theorem unique_value {l : List (String × Bool)} {name : String} {b : Bool}
    (once : (l.map Prod.fst).Nodup) (mem : (name,b) ∈ l) (right : (name,true) ∈ l) : b = true := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp mem with eq | tailmem
    · subst x
      rcases List.mem_cons.mp right with eq | h
      · exact congrArg Prod.snd eq.symm
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) once.1
    · rcases List.mem_cons.mp right with eq | h
      · subst x
        exact absurd (List.mem_map_of_mem (f := Prod.fst) tailmem) once.1
      · exact ih once.2 tailmem h

/-- Membership of a successful check suffices because each name occurs only once. -/
theorem says {w : Wanted} {q : Rows} {t : LoadedTables} (symbols : SymbolsRight w q t) (rest : Rest w q t) : w.Says q t := by
  let names := ["exports","copied variables","requests","other symbols","rows"] ++
    ["hash tables","needed versions","defined versions","strings"] ++
    ["needed libraries","own name","search paths","other names","binding time","search order","flags","places of other tables","known tags"] ++
    ["records of versions"]
  have keys : (w.parts q t).map Prod.fst = names := rfl
  have once : ((w.parts q t).map Prod.fst).Nodup := by rw [keys]; decide
  rintro ⟨name,b⟩ mem
  have inside : name ∈ names := by rw [← keys]; exact List.mem_map_of_mem (f := Prod.fst) mem
  have right : (name,true) ∈ w.parts q t := by
    simp only [names,List.mem_append] at inside
    rcases inside with ((h | h) | h) | h
    · exact symbols name h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exact rest.hashes
      exact rest.needs
      exact rest.defines
      exact rest.strings
    · exact rest.tags name h
    · rw [List.mem_singleton.mp h]
      exact rest.records
  exact unique_value once mem right

/-- Recover the section test from any one of the three checks on a row. -/
theorem classified {t : LoadedTables} {i : Nat} {s : View.Symbol} (read : t.symbol i = some s) :
    (∀ o, t.offers o i = true → s.defined = true) ∧
    (∀ o, t.copies o i = true → s.defined = true) ∧
    (∀ o, t.asks o i = true → s.defined = false) := by
  refine ⟨?_,?_,?_⟩
  · intro o ok
    unfold LoadedTables.offers at ok
    rw [read] at ok
    split at ok <;> simp at ok <;> grind
  · intro o ok
    unfold LoadedTables.copies at ok
    rw [read] at ok
    split at ok <;> simp at ok <;> grind
  · intro o ok
    unfold LoadedTables.asks at ok
    rw [read] at ok
    split at ok <;> simp at ok <;> grind

#print axioms classified
#print axioms says
end SystemLink.SymbolRows

namespace SystemLink.SymbolRows
open Stages

/-- A selection in pre-sort order. The same index may be used by more than one request. -/
structure SelectionRows where
  exports : List (Nat × Offer)
  copies : List (Nat × Copied)
  requests : List (Nat × Asked)

namespace SelectionRows
variable (p : SelectionRows)

def keys := p.exports.map Prod.fst ++ p.copies.map Prod.fst ++ p.requests.map Prod.fst

def matchesWanted (w : Wanted) : Prop :=
  w.offers = p.exports.map Prod.snd ∧ w.copies = p.copies.map Prod.snd ∧ w.requests = p.requests.map Prod.snd

def rows (row : Nat → Nat) (count : Nat) : Rows :=
  ⟨(p.exports.map Prod.fst).map row,(p.copies.map Prod.fst).map row,(p.requests.map Prod.fst).map row,count+1⟩

/-- What the individual row proofs supply, with no hypotheses about unlisted rows. -/
structure Checked (t : LoadedTables) (row : Nat → Nat) : Prop where
  exports : ∀ k o, (k,o) ∈ p.exports → t.offers o (row k) = true
  copies : ∀ k o, (k,o) ∈ p.copies → t.copies o (row k) = true
  requests : ∀ k o, (k,o) ∈ p.requests → t.asks o (row k) = true

theorem pair {α : Type} {xs : List (Nat × α)} {j k : Nat} {o : α}
    (obj : (xs.map Prod.snd)[j]? = some o) (idx : (xs.map Prod.fst)[j]? = some k) : (k,o) ∈ xs := by
  rw [List.getElem?_map] at obj idx
  obtain ⟨⟨a,b⟩,at_,eq⟩ := Option.map_eq_some_iff.mp obj
  rw [at_,Option.map_some,Option.some.injEq] at idx
  rw [← idx,← eq]
  exact List.mem_of_getElem? at_

/-- If selection covers the symbols, the section numbers force the two side conditions of
`ClaimedSymbols.claimed`. An unrequested row must be defined, and an unexported, uncopied row undefined. -/
theorem accounted {t : LoadedTables} {row : Nat → Nat} (ok : p.Checked t row)
    {k : Nat} (member : k ∈ p.keys) {s : View.Symbol} (read : t.symbol (row k) = some s) :
    (s.defined = true → k ∈ p.exports.map Prod.fst ++ p.copies.map Prod.fst) ∧
    (s.defined = false → k ∈ p.requests.map Prod.fst) := by
  obtain ⟨off,copy,ask⟩ := classified read
  rcases List.mem_append.mp member with listed | requested
  · refine ⟨fun _ => listed,fun no => ?_⟩
    rcases List.mem_append.mp listed with h | h
    · obtain ⟨⟨a,o⟩,mem,rfl⟩ := List.mem_map.mp h
      exact absurd ((off o (ok.exports a o mem)).symm.trans no) (by decide)
    · obtain ⟨⟨a,o⟩,mem,rfl⟩ := List.mem_map.mp h
      exact absurd ((copy o (ok.copies a o mem)).symm.trans no) (by decide)
  · refine ⟨fun yes => ?_,fun _ => requested⟩
    obtain ⟨⟨a,o⟩,mem,rfl⟩ := List.mem_map.mp requested
    exact absurd (yes.symm.trans (ask o (ok.requests a o mem))) (by decide)

#print axioms accounted
end SelectionRows
end SystemLink.SymbolRows

namespace SystemLink.SymbolRows
open Stages

/-- All three roles can occur in one file, with the export and request exchanged by layout.
The names are read at three distinct offsets in the same string table. -/
theorem mixed_file : ∃ (t : LoadedTables) (a b c : List Nat),
    (SelectionRows.mk [(0,⟨a,none,1,0,1,8,false,4096,false,true⟩)]
      [(1,⟨b,none,false,1,4,8192⟩)] [(2,⟨c,none,false,0,false⟩)]).Checked t (fun k => 3-k) := by
  let rows : List Row := [⟨0,0,0,0,0,0⟩,⟨28,18,0,0,0,0⟩,⟨52,17,0,1,8192,4⟩,⟨76,17,0,0xfff1,4096,8⟩]
  obtain ⟨t,file,named,own,versions⟩ := stored_exists rows (by decide) (by decide)
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (named 76)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (named 52)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (named 28)
  refine ⟨t,a,b,c,?_,?_,?_⟩
  · intro k o mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact offers_right file (i := 3) (r := ⟨76,17,0,0xfff1,4096,8⟩) rfl (by unfold Row.Small; decide) (by simp) (by decide)
      ha (by simp) rfl rfl (.inl rfl) rfl (by decide) (by simp) (fun _ => .inr rfl) (by simp [Numbered,own,versions])
  · intro k o mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    have at_ : rows[2]? = some ⟨52,17,0,1,8192,4⟩ := rfl
    exact copies_right file at_ (by unfold Row.Small; decide) (by simp) (by decide) hb rfl rfl rfl (by decide)
      (by simp [versions]) (by simp [tag,own]) (fun _ => .inl rfl)
      (visible_right file at_ (by unfold Row.Small; decide) (by simp) (named 52) (by decide) (by decide) (by decide) (by simp))
  · intro k o mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact asks_right file (i := 1) (r := ⟨28,18,0,0,0,0⟩) rfl (by unfold Row.Small; decide) (by simp) (by decide)
      hc (by simp) rfl rfl (by simp [versions]) (.inl rfl) rfl (.inl rfl)

#print axioms mixed_file
end SystemLink.SymbolRows
