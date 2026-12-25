import BindRows
import BaldStage

/-! One object in both linkers. If the parser read an object as `ReadsTables` says, then Bald's walk sees the symbols that the
reference reads, also after it edited the object. The parser's type of objects and the walk's are copies of one Rust type. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_input_types (ObjectFile)
open LinkResolve (Defn)
open LinkReference.Targets (KeepsNames)
open LinkReference.Edited (Moved Lasts Global lasting base)
open Relr.Elf.Objects (FileInfo)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]

def sym (x : bald_elf_abi.Sym) : bald_output_apply_types.bald_elf_abi.Sym :=
  ⟨x.st_name,x.st_info,x.st_other,x.st_shndx,x.st_value,x.st_size⟩

/-- Both are the same object, as far as the walk can tell. -/
structure Carried (v : ObjectFile (σ := σ)) (u : bald_output_apply_types.bald_input_types.ObjectFile (σ := τ)) : Prop where
  symbols : u.symbols.val = v.symbols.val.map sym
  shndx_ext : u.shndx_ext = v.shndx_ext

/-- What the walk sees of a symbol. -/
def look (v : ObjectFile (σ := σ)) (mask : Option (Slice Bool)) (leaves : Bool) (a : Nat) (i : Nat) : Visit σ :=
  ⟨⟨(⟨BitVec.ofNat 32 a⟩ : Std.U32),(⟨BitVec.ofNat 32 i⟩ : Std.U32)⟩,v,(v.symbols.val[i]?).getD ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,lost v mask leaves i⟩

def blank : Relr.Elf.Objects.Symbol := ⟨[],0,0,0,0,0⟩

/-- The symbols of the edited object, by their old numbers. -/
def renewed (g : FileInfo) (symbol : Nat → Nat) (i : Nat) : Relr.Elf.Objects.Symbol := (g.symbols[symbol i]?).getD blank

theorem reading {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo} (reads : BaldStage.ReadsTables u b f)
    {v : ObjectFile (σ := σ)} (same : Carried v u.file) {i s} (here : f.symbols[i]? = some s) :
    ∃ x, v.symbols.val[i]? = some x ∧ BaldStage.SameSymbol u.file i (sym x) s := by
  obtain ⟨many,each⟩ := reads.symbols
  have lt := (Array.getElem?_eq_some_iff.mp here).1
  obtain ⟨y,at_⟩ : ∃ y, u.file.symbols.val[i]? = some y := ⟨_,List.getElem?_eq_getElem (by rw [many]; exact lt)⟩
  have rows := each i _ s at_ here
  rw [same.symbols,List.getElem?_map] at at_
  cases h : v.symbols.val[i]? with
  | none => rw [h] at at_; cases at_
  | some x =>
    rw [h,Option.map_some,Option.some.injEq] at at_
    exact ⟨x,rfl,at_ ▸ rows⟩

/-- The section of a symbol in both linkers. -/
theorem placed {v : ObjectFile (σ := σ)} {u : bald_output_apply_types.bald_input_types.ObjectFile (σ := τ)} (same : Carried v u)
    {i x s} (here : v.symbols.val[i]? = some x) (h : BaldStage.SameSymbol u i (sym x) s) :
    (x.st_shndx.val = 0xffff ∧ ∃ k : Std.U32, v.shndx_ext.val[i]? = some k ∧ s.sect = k.val) ∨
    (0xff00 ≤ x.st_shndx.val ∧ x.st_shndx.val ≠ 0xffff ∧ x.st_shndx.val ≠ 0xff02 ∧
      (s.sect = 0x100000000 + x.st_shndx.val ∨ s.sect = LinkIndex.inputLargeCommon ∧ x.st_shndx.val = 0xfff2)) ∨
    (x.st_shndx.val < 0xff00 ∧ s.sect = x.st_shndx.val) := by
  obtain ⟨n,k,rfl,ran,sect⟩ := h.sect
  have value := k.hBounds
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx at ran
  have inside : n.val < u.symbols.val.length := by
    rw [same.symbols,List.length_map]; exact (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec u.symbols n inside)
  rw [run] at ran
  simp only [bind_ok] at ran
  have y_ : y = sym x := by
    have : u.symbols.val[n.val]? = some y := by rw [is]; exact List.getElem?_eq_getElem inside
    rw [same.symbols,List.getElem?_map,here] at this; exact (Option.some.inj this).symm
  subst y_
  have large (e : 0x100000000 + k.val = if s.sect = LinkIndex.inputLargeCommon then LinkIndex.inputCommon else s.sect) :
      k.val ≠ 0xff02 ∧ (s.sect = 0x100000000 + k.val ∨ s.sect = LinkIndex.inputLargeCommon ∧ k.val = 0xfff2) := by
    split at e
    · rename_i h; unfold LinkIndex.inputCommon at e; exact ⟨by omega,.inr ⟨h,by omega⟩⟩
    · rename_i h; unfold LinkIndex.inputLargeCommon at h; exact ⟨by omega,.inl e.symm⟩
  have low (e : k.val = if s.sect = LinkIndex.inputLargeCommon then LinkIndex.inputCommon else s.sect) : s.sect = k.val := by
    have : k.val < 2^32 := by scalar_tac
    split at e
    · unfold LinkIndex.inputCommon at e; omega
    · exact e.symm
  have xindex : (sym x).st_shndx = bald_output_apply_types.bald_elf_types.SHN_XINDEX ↔ x.st_shndx.val = 0xffff := by
    have value : bald_output_apply_types.bald_elf_types.SHN_XINDEX.val = 0xffff := by
      unfold bald_output_apply_types.bald_elf_types.SHN_XINDEX; rfl
    constructor
    · intro h; exact (congrArg UScalar.val h).trans value
    · intro h; exact UScalar.eq_of_val_eq (h.trans value.symm)
  unfold BaldStage.index at sect
  split at ran
  · rename_i wide
    have wide := xindex.mp wide
    refine .inl ⟨wide,k,?_,?_⟩
    · rw [← same.shndx_ext]
      by_cases lt : n.val < u.shndx_ext.val.length
      · obtain ⟨z,run,is⟩ := Straight.result (Slice.index_usize_spec u.shndx_ext n lt)
        rw [run] at ran
        obtain rfl : z = k := by simpa using ran
        rw [is]; exact List.getElem?_eq_getElem lt
      · simp [Slice.index_usize,lt] at ran
    · rw [ite_eq_right (by rintro ⟨_,h⟩; exact h wide)] at sect
      exact low sect
  · rename_i narrow
    have narrow : x.st_shndx.val ≠ 0xffff := fun e => narrow (xindex.mpr e)
    have k_ : k.val = x.st_shndx.val := by
      have : UScalar.cast .U32 (sym x).st_shndx = k := by simpa using ran
      rw [← this]
      simp only [sym]
      have := x.st_shndx.hBounds
      simp [UScalar.cast_val_eq]
      scalar_tac
    by_cases high : 0xff00 ≤ x.st_shndx.val
    · rw [ite_eq_left ⟨high,narrow⟩] at sect
      rw [k_] at large sect
      exact .inr (.inl ⟨high,narrow,(large sect).1,(large sect).2⟩)
    · rw [ite_eq_right (by rintro ⟨h,_⟩; exact high h)] at sect
      exact .inr (.inr ⟨by omega,k_ ▸ low sect⟩)


/-- One object that Bald parsed as `u` and walks over as `v`. The reference reads it as `f`, or as `g` after its edits. -/
structure OneObject (v : ObjectFile (σ := σ)) (u : BaldStage.Parsed τ) (old new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat)
    (idx : Nat) (lost : List Nat) (mask : Option (Slice Bool)) (leaves : Bool) : Prop where
  carried : Carried v u.file
  reads : BaldStage.ReadsTables u old f
  /-- This is about links without --wrap. -/
  moved : Moved [] old new f g place symbol
  /-- No global name has a symbol version, which starts with `@`. The edits can change it. -/
  unversioned : (∀ i s, Global f i s → 64 ∉ s.name) ∧ ∀ i t, Global g i t → 64 ∉ t.name
  /-- A global symbol lies in an ordinary section, not in a table of symbols, names or relocations. -/
  housed : ∀ i s, Global f i s → s.sect ≠ 0 → Lasts f s.sect
  /-- A long section number is not zero. -/
  long : ∀ (i : Nat) x (k : Std.U32), v.symbols.val[i]? = some x → x.st_shndx.val = 0xffff → v.shndx_ext.val[i]? = some k → k.val ≠ 0
  /-- Both linkers dropped the same sections. The linker leaves out none that defines a name. -/
  masked : ∀ sec c, sec < 2^32 → f.sections[sec]? = some c → c.index = sec → lasting c = true → ((leaves && (v.sections.val[sec]?).any fun h => h.sh_flags.val.testBit 31) || mask.any (·.val.getD sec false)) =
    lost.contains (place sec + LinkIndex.stride * idx)
  /-- Only sections of the file belong to groups. -/
  real : ∀ n, 2^32 ≤ n → n < LinkIndex.stride → lost.contains (n + LinkIndex.stride * idx) = false

variable {v : ObjectFile (σ := σ)} {u : BaldStage.Parsed τ} {old new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat}
  {idx k a : Nat} {lost_ : List Nat} {mask : Option (Slice Bool)} {leaves : Bool} {row : Visit σ → Defn}

/-- The edits keep the global symbols with their names and order. -/
theorem OneObject.keeps (h : OneObject v u old new f g place symbol idx lost_ mask leaves) : KeepsNames f g symbol := by
  have whole : ∀ {n : List Nat}, 64 ∉ n → base n = n := by
    intro n
    induction n with
    | nil => intro _; rfl
    | cons x n ih =>
      intro no
      have ⟨ne,no⟩ : x ≠ 64 ∧ 64 ∉ n := by simpa [eq_comm] using no
      have := ih no
      unfold base at this ⊢
      simp [ne,this]
  have binds {i : Nat} {s t : Relr.Elf.Objects.Symbol} (at_ : f.symbols[i]? = some s) (there : g.symbols[symbol i]? = some t) : t.binding = s.binding := by
    obtain ⟨t',there',⟨info,_⟩ | ⟨touched,_⟩⟩ := h.moved.symbols i s at_
    · obtain rfl := Option.some.inj (there.symm.trans there')
      simp only [Relr.Elf.Objects.Symbol.binding,info]
    · simp [LinkReference.Edited.touches] at touched
  refine ⟨fun i s t at_ own there => ?_,fun j t at_ defines => ?_,fun i j s t at_ at' own own' lt => h.moved.rises rfl i j s t ⟨at_,own⟩ ⟨at',own'⟩ lt⟩
  · have same := (h.moved.names rfl i s t ⟨at_,own⟩ there).1
    rwa [whole (h.unversioned.1 i s ⟨at_,own⟩),whole (h.unversioned.2 _ t ⟨there,by rw [binds at_ there]; exact own⟩)] at same
  · simp only [LinkReference.Targets.Defines,Bool.and_eq_true,bne_iff_ne] at defines
    obtain ⟨i,s,⟨at',own⟩,e⟩ := h.moved.onto_symbols rfl j t ⟨at_,defines.1⟩
    exact ⟨i,s,at',own,e⟩

theorem OneObject.renews (h : OneObject v u old new f g place symbol idx lost_ mask leaves) {i s} (at_ : f.symbols[i]? = some s) :
    g.symbols[symbol i]? = some (renewed g symbol i) ∧ (renewed g symbol i).info = s.info ∧ (renewed g symbol i).value = s.value ∧
      (renewed g symbol i).size = s.size ∧ (s.binding ≠ 0 → (renewed g symbol i).sect = place s.sect ∧ (s.sect = 0 ↔ place s.sect = 0)) := by
  obtain ⟨t,there,⟨info,value,size,sect⟩ | ⟨touched,_⟩⟩ := h.moved.symbols i s at_
  case inr => simp [LinkReference.Edited.touches] at touched
  have same : renewed g symbol i = t := by rw [renewed,there]; rfl
  rw [same]
  refine ⟨there,info,value,size,fun own => ?_⟩
  by_cases empty : s.sect = 0
  · exact ⟨sect (.inl empty),by simp [empty,h.moved.fixed.1]⟩
  have home := h.housed i s ⟨at_,own⟩ empty
  refine ⟨sect (.inr home),⟨fun e => absurd e empty,?_⟩⟩
  rcases home with large | ⟨c,here,index,last⟩
  · rw [h.moved.fixed.2 _ large]; exact id
  · intro zero
    have := h.moved.own c (by simpa using Array.mem_of_getElem? here) last 0 (by rw [index,zero,h.moved.fixed.1])
    exact index ▸ this.symm

/-- Both linkers read the same definitions from this object. -/
theorem OneObject.same (h : OneObject v u old new f g place symbol idx lost_ mask leaves)
    (row_ : ∀ i s, (i,s) ∈ called f k → row (look v mask leaves a i) = LinkObjects.fromSymbol idx (symbol i) (renewed g symbol i)) :
    SameFile f g symbol (renewed g symbol) idx k lost_ row (look v mask leaves a) := by
  have mine {i s} (m : (i,s) ∈ called f k) : f.symbols[i]? = some s ∧ s.binding ≠ 0 := by
    obtain ⟨m,p⟩ := List.mem_filter.mp m
    rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at m
    simp only [Bool.and_eq_true,bne_iff_ne] at p
    exact ⟨m,p.1⟩
  have seen {i x} (at_ : v.symbols.val[i]? = some x) : (look v mask leaves a i).sym = x := by simp [look,at_]
  refine ⟨h.keeps,fun i s at_ own => ?_,fun i s at_ own => ?_,fun i s m => ?_,fun i s m _ => row_ i s m,fun i s m full => ?_⟩
  · obtain ⟨there,info,_⟩ := h.renews at_
    exact ⟨there,by simp only [Relr.Elf.Objects.Symbol.binding,info]⟩
  · obtain ⟨_,_,_,_,sect⟩ := h.renews at_
    rw [(sect own).1]; exact (sect own).2
  · obtain ⟨at_,own⟩ := mine m
    obtain ⟨x,here,same_⟩ := reading h.reads h.carried at_
    rw [seen here]
    rcases placed h.carried here same_ with ⟨wide,k,ext,sect⟩ | ⟨high,_,_,sect⟩ | ⟨_,sect⟩
    · have := h.long i x k here wide ext; omega
    · unfold LinkIndex.inputLargeCommon at sect; omega
    · omega
  · obtain ⟨at_,own⟩ := mine m
    obtain ⟨x,here,same_⟩ := reading h.reads h.carried at_
    obtain ⟨_,_,_,_,moved⟩ := h.renews at_
    have id : (LinkObjects.fromSymbol idx (symbol i) (renewed g symbol i)).sectionId = place s.sect + LinkIndex.stride * idx := by
      rw [← (moved own).1]; rfl
    rw [id]
    change lost v mask leaves i = _
    have home (lt : s.sect < 2^32) : ∃ c, f.sections[s.sect]? = some c ∧ c.index = s.sect ∧ lasting c = true :=
      (h.housed i s ⟨at_,own⟩ full).resolve_left (by omega)
    unfold lost sectionOf
    simp only [here,Option.bind_eq_bind,Option.bind_some]
    rcases placed h.carried here same_ with ⟨wide,k,ext,sect⟩ | ⟨high,narrow,_,sect⟩ | ⟨low,sect⟩
    · have := k.hBounds
      rw [ite_eq_left wide,ext,sect]
      have lt : s.sect < 2^32 := by rw [sect]; scalar_tac
      obtain ⟨c,there,index,last⟩ := home lt
      exact h.masked k.val c (sect ▸ lt) (sect ▸ there) (sect ▸ index) last
    · have := x.st_shndx.hBounds
      have large : 2^32 ≤ s.sect ∧ s.sect < LinkIndex.stride := by
        unfold LinkIndex.inputLargeCommon at sect; unfold LinkIndex.stride; scalar_tac
      rw [ite_eq_right narrow,ite_eq_left (.inr high),h.moved.fixed.2 _ large.1,h.real _ large.1 large.2]
      rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),sect]
      obtain ⟨c,there,index,last⟩ := home (by omega)
      exact h.masked x.st_shndx.val c (by omega) (sect ▸ there) (sect ▸ index) last

/-- The reference copies the fields of a symbol. -/
theorem OneObject.fields (h : OneObject v u old new f g place symbol idx lost_ mask leaves)
    (row_ : ∀ i s, (i,s) ∈ called f k → row (look v mask leaves a i) = LinkObjects.fromSymbol idx (symbol i) (renewed g symbol i)) {i s} (m : (i,s) ∈ called f k) :
    (row (look v mask leaves a i)).common.isSome = ((look v mask leaves a i).sym.st_shndx.val == 0xfff2) ∧
      (row (look v mask leaves a i)).size = (look v mask leaves a i).sym.st_size.val ∧
      (row (look v mask leaves a i)).value = (look v mask leaves a i).sym.st_value.val ∧
      (row (look v mask leaves a i)).binding = (look v mask leaves a i).sym.st_info.val / 16 := by
  rw [row_ i s m]
  obtain ⟨m,p⟩ := List.mem_filter.mp m
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at m
  simp only [Bool.and_eq_true,bne_iff_ne] at p
  obtain ⟨x,here,same_⟩ := reading h.reads h.carried m
  obtain ⟨_,info,value,size,moved⟩ := h.renews m
  have seen : (look v mask leaves a i).sym = x := by simp [look,here]
  rw [seen]
  refine ⟨?_,size.trans same_.size.symm,value.trans same_.value.symm,?_⟩
  · have sect := (moved p.1).1
    have kind : (LinkObjects.fromSymbol idx (symbol i) (renewed g symbol i)).common.isSome = LinkIndex.isCommon (place s.sect) := by
      rw [← sect]; simp only [LinkObjects.fromSymbol]; split <;> simp_all
    rw [kind,Bool.eq_iff_iff,LinkIndex.isCommon_iff,beq_iff_eq]
    have low (lt : s.sect < 2^32) := h.moved.small _ lt
    unfold LinkIndex.inputCommon LinkIndex.inputLargeCommon
    rcases placed h.carried here same_ with ⟨wide,k,ext,eq⟩ | ⟨high,narrow,no,eq⟩ | ⟨lt,eq⟩
    · have := low (by rw [eq]; scalar_tac); omega
    · rw [h.moved.fixed.2 _ (by unfold LinkIndex.inputLargeCommon at eq; omega)]
      unfold LinkIndex.inputLargeCommon at eq; omega
    · have := low (by omega); omega
  · have : (LinkObjects.fromSymbol idx (symbol i) (renewed g symbol i)).binding = s.info / 16 := by
      simp only [LinkObjects.fromSymbol,Relr.Elf.Objects.Symbol.binding,info]
    rw [this,← same_.info]; rfl

#print axioms OneObject.same
#print axioms OneObject.fields

/-! ## All objects -/

/-- What Bald's walk over a name has in common with the reference. File `a` of Bald is file `slots[a]` of `held`, the files of
the request. `after` and `symbols` say what the edits made of it. -/
structure Objects (τ : Type) [bald_output_apply_types.Foreign τ] (inputs : Inputs (σ := σ)) (on : Contents) (nm : Nat) (held : List ByteArray) (k : Nat)
    (lost : List Nat) (slots : List Nat) (note : Option Nat) (after : Nat → FileInfo) (symbols : Nat → Nat → Nat) : Prop where
  length : slots.length = inputs.files.val.length
  few : inputs.files.val.length ≤ 2^32
  once : (slots ++ note.toList).Nodup
  note : ∀ n, note = some n → reads held k lost n = []
  file : ∀ (a : Nat) n v, slots[a]? = some n → inputs.files.val[a]? = some v → ∃ (u : BaldStage.Parsed τ) (old new : ByteArray) (f : FileInfo) (place : Nat → Nat),
    held[n]? = some new ∧ Relr.Elf.Objects.readInfoAs 8 1 new = .ok (after a) ∧ f.symbols.size ≤ 2^32 ∧
    OneObject v u old new f (after a) place (symbols a) n lost (maskOf inputs a) (on.leaves a) ∧
    -- The walk visits each global symbol with this name once, in the order of the file.
    visited inputs on nm a = (called f k).map fun x => look v (maskOf inputs a) (on.leaves a) a x.1

/-- What the reference makes of a symbol that Bald visits. -/
def rowOf (slots : List Nat) (after : Nat → FileInfo) (symbols : Nat → Nat → Nat) (o : Visit σ) : Defn :=
  let a := (show Std.U32 from o.source.file).val
  let i := (show Std.U32 from o.source.sym).val
  LinkObjects.fromSymbol (slots.getD a 0) (symbols a i) (renewed (after a) (symbols a) i)

theorem called_small {f : FileInfo} (few : f.symbols.size ≤ 2^32) {k i s} (m : (i,s) ∈ called f k) : i < 2^32 := by
  have m := (List.mem_filter.mp m).1
  rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at m
  exact lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp m).1 few

theorem rowOf_look {slots : List Nat} {after : Nat → FileInfo} {symbols : Nat → Nat → Nat} {v : ObjectFile (σ := σ)} {mask leaves} {a n i : Nat}
    (ha : a < 2^32) (hi : i < 2^32) (slot : slots[a]? = some n) :
    rowOf slots after symbols (look v mask leaves a i) = LinkObjects.fromSymbol n (symbols a i) (renewed (after a) (symbols a) i) := by
  have ea : (BitVec.ofNat 32 a).toNat = a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]
  have ei : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  change LinkObjects.fromSymbol (slots.getD (BitVec.ofNat 32 a).toNat 0) (symbols (BitVec.ofNat 32 a).toNat (BitVec.ofNat 32 i).toNat)
    (renewed (after (BitVec.ofNat 32 a).toNat) (symbols (BitVec.ofNat 32 a).toNat) (BitVec.ofNat 32 i).toNat) = _
  rw [ea,ei,List.getD_eq_getElem?_getD,slot]; rfl

variable {inputs : Inputs (σ := σ)} {on : Contents} {nm : Nat} {held : List ByteArray} {slots : List Nat} {note : Option Nat}
  {after : Nat → FileInfo} {symbols : Nat → Nat → Nat}

theorem Objects.name (h : Objects τ inputs on nm held k lost_ slots note after symbols) :
    SameName inputs on nm held k lost_ slots note (rowOf slots after symbols) := by
  have pair {a n} (at_ : slots[a]? = some n) : ∃ v, inputs.files.val[a]? = some v :=
    ⟨_,List.getElem?_eq_getElem (h.length ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩
  have every {o} (m : o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm) :
      (rowOf slots after symbols o).common.isSome = (o.sym.st_shndx.val == 0xfff2) ∧ (rowOf slots after symbols o).size = o.sym.st_size.val ∧
        (rowOf slots after symbols o).value = o.sym.st_value.val ∧ (rowOf slots after symbols o).binding = o.sym.st_info.val / 16 := by
    rw [by_file] at m
    obtain ⟨a,here,m⟩ := List.mem_flatMap.mp m
    have lt := List.mem_range.mp here
    have at_ : slots[a]? = some (slots[a]'(h.length.symm ▸ lt)) := List.getElem?_eq_getElem _
    obtain ⟨v,file⟩ := pair at_
    obtain ⟨u,old,new,f,place,_,_,small,one,seen⟩ := h.file a _ v at_ file
    rw [seen] at m
    obtain ⟨⟨i,s⟩,mem,rfl⟩ := List.mem_map.mp m
    exact one.fields (a := a) (fun i s m => rowOf_look (lt_of_lt_of_le lt h.few) (called_small small m) at_) mem
  refine ⟨h.length,h.once,fun a n at_ => ?_,h.note,fun o m => (every m).1,fun o m => (every m).2.1,fun o m => (every m).2.2.1,fun o m => (every m).2.2.2⟩
  obtain ⟨v,file⟩ := pair at_
  obtain ⟨u,old,new,f,place,have_,read,small,one,seen⟩ := h.file a n v at_ file
  have lt := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp file).1 h.few
  exact ⟨new,f,after a,symbols a,_,_,have_,read,one.same (a := a) fun i s m => rowOf_look lt (called_small small m) at_,seen⟩

/-- The walk takes the symbols of a file in order. -/
theorem Objects.rising (h : Objects τ inputs on nm held k lost_ slots note after symbols) (a : Nat) :
    (visited inputs on nm a).Pairwise fun p o => (show Std.U32 from p.source.sym).val < (show Std.U32 from o.source.sym).val := by
  cases file : inputs.files.val[a]? with
  | none =>
    have : visited inputs on nm a = [] := by
      refine List.filterMap_eq_nil_iff.mpr fun p m => ?_
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
      simp [bald_resolve_walk.row,file]
    rw [this]; exact .nil
  | some v =>
    have lt := (List.getElem?_eq_some_iff.mp file).1
    obtain ⟨u,old,new,f,place,_,_,small,one,seen⟩ := h.file a _ v (List.getElem?_eq_getElem (h.length.symm ▸ lt)) file
    rw [seen,List.pairwise_map]
    have order : (called f k).Pairwise fun x y => x.1 < y.1 := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro i j hi hj lt
      simpa [List.getElem_indexed] using lt
    refine List.Pairwise.imp_of_mem ?_ order
    intro x y mx my lt
    have hx := called_small small (show (x.1,x.2) ∈ _ from mx)
    have hy := called_small small (show (y.1,y.2) ∈ _ from my)
    change (BitVec.ofNat 32 x.1).toNat < (BitVec.ofNat 32 y.1).toNat
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
    exact lt


open LinkObjects in
/-- After the walk over a shard, the global of a name has the definition that the reference picks from the same objects. If the
reference has two strong ones, Bald reports the name instead, unless --allow-multiple-definition was given. -/
theorem Objects.winner {T R : Type} {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {shows : T → Nat → Option (bald_resolve_types.Global (σ := σ))}
    {Inv : T → Option Nat → List Place → Prop} {Does : Place → bald_resolve_types.Global (σ := σ) → bald_resolve_types.Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    (few : inputs.files.val.length ≤ 2^32) {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out)
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {more : List Nat} {ps : List LinkObjects.Part} {xs}
    (static : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,xs))
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ slots ∨ note = some n)
    (single : ((LinkResolve.select i).map LinkResolve.Object.fileSlot).Nodup)
    (follows : ∀ files : List Nat, (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: files.map some → ∀ nm, Follows inputs on nm files slots) :
    ∃ ids, Heard hears r ids out.2.2.2 ∧ ∀ p ∈ places on inputs.files.val.length, ∀ k, external k = true →
      (∀ a ∈ opt.definitions, key a.name.bytes ≠ k) → Objects τ inputs on (nameAt on p) (reg ++ arc) k (LinkResolve.discarded i ++ more) slots note after symbols →
      (∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k) →
      (nameAt on p ∈ ids ↔ inputs.policy.allow_multiple_def = false ∧
        2 ≤ (LinkResolve.strong (LinkReference.Selector.rows (LinkResolve.ordinaryDefs (rest i more)) k)).length) ∧
      (inputs.policy.allow_multiple_def = true ∨ ¬2 ≤ (LinkResolve.strong (LinkReference.Selector.rows (LinkResolve.ordinaryDefs (rest i more)) k)).length →
        ∃ g c, shows out.1 (nameAt on p) = some g ∧ Holds g c ∧
          Agree (rowOf slots after symbols) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (rest i more) k c (LinkResolve.Visit.winnerOf (rest i more) k)) := by
  obtain ⟨ids,heard,all⟩ := shard_exact laws steady plain few inv empty ran
  refine ⟨ids,heard,fun p here k public_ free objects powers => ?_⟩
  obtain ⟨turn,named⟩ := objects.name.exact static decoded public_ free selected single few objects.rising
    (fun files order => follows files order _) powers
  exact all p here _ turn _ k named

#print axioms Objects.name
#print axioms Objects.winner
end bald_resolve_walk
