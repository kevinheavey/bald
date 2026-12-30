import MachoNamesRight
import MachoNameKinds
import MachoLinkGrown

/-! Bald's definitions are those of the files (`MachoNamesRight.Listed`), since what it reads from each object stands for the claim's file (`Held.Reads`). -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open MachoLink (ObjectFile Symbol)
open MachoLink.Read (Row readSymbol numbering numbering_kept)
open MachoLink.Bald (Selected Held)
open bald_macho_types (Nlist64)
open MachoNameChoice (Def Rows)
open MachoNamesRight (Defines Listed)
namespace MachoNamesListed

/-- The numbers of rows grow with the rows. -/
theorem numbers_grow : ∀ {rows : List Row} {next a b i j : Nat}, (numbering rows next)[a]? = some (some i) → (numbering rows next)[b]? = some (some j) → (a < b ↔ i < j)
  | [], _, _, _, _, _, h, _ => by simp [numbering] at h
  | r :: rest, next, a, b, i, j, h, h' => by
    have low : ∀ {n c k : Nat}, (numbering rest n)[c]? = some (some k) → n ≤ k := fun h => (numbering_kept h).1
    unfold numbering at h h'
    split at h
    · rename_i s
      rw [ite_eq_left s] at h'
      cases a with
      | zero => simp at h
      | succ a =>
        cases b with
        | zero => simp at h'
        | succ b => have := numbers_grow (rows := rest) (a := a) (b := b) (by simpa using h) (by simpa using h'); omega
    · rename_i s
      rw [ite_eq_right s] at h'
      cases a with
      | zero =>
        cases b with
        | zero => simp at h h'; omega
        | succ b => simp at h h'; have := low h'; omega
      | succ a =>
        cases b with
        | zero => simp at h h'; have := low h; omega
        | succ b => have := numbers_grow (rows := rest) (a := a) (b := b) (by simpa using h) (by simpa using h'); omega

/-- **Bald's objects.** `held o` is what it read of object `o`, whose rows are `sym o`. Each stands for its file, and they come in the order of reading. -/
structure Objects (x : Selected) (read : List ObjectFile) (to_ : Nat → Nat) (held : Nat → Held) (sym : Nat → Nat → Option Nlist64) : Prop where
  means : ∀ (i : Nat) (p : ObjectFile) o, read[i]? = some p → x.object (to_ i) = some o → (held o).Reads p
  rows : ∀ o k y, sym o k = some y ↔ ∃ r, (held o).rows[k]? = some r ∧ MachoNameKinds.Same y r ∧ sym o k = some y
  long : ∀ (o k : Nat) r, (held o).rows[k]? = some r → (sym o k).isSome = true
  order : ∀ i i' o o', i < i' → i' < read.length → x.object (to_ i) = some o → x.object (to_ i') = some o' → o < o'

variable {F : Type} {fn : core.ops.function.Fn F Unit Std.U8} {letter : Nat → Nat → F} {x : Selected} {read : List ObjectFile} {to_ : Nat → Nat} {held : Nat → Held}
  {sym : Nat → Nat → Option Nlist64} {id : String → Nat}

/-- What Bald notes of row `k` of object `o`. -/
def entry (fn : core.ops.function.Fn F Unit Std.U8) (letter : Nat → Nat → F) (held : Nat → Held) (sym : Nat → Nat → Option Nlist64) (id : String → Nat) (o k : Nat) : Def :=
  ⟨o,k,id (((held o).rows[k]?).elim "" (·.name)),match sym o k with
    | some y => match (choose.kind fn y (letter o k)).match with | .ok v => v.val | _ => 0
    | none => 0⟩

/-- **Bald's list of definitions.** Of each object, those rows that `defines` counts. -/
def Counts (fn : core.ops.function.Fn F Unit Std.U8) (letter : Nat → Nat → F) (x : Selected) (read : List ObjectFile) (to_ : Nat → Nat) (held : Nat → Held)
    (sym : Nat → Nat → Option Nlist64) (id : String → Nat) (ds : List Def) : Prop := ∀ d, d ∈ ds ↔
  ∃ i o k y, i < read.length ∧ x.object (to_ i) = some o ∧ sym o k = some y ∧ choose.defines y = ok true ∧ d = entry fn letter held sym id o k

/-- What no compiler makes: a weak number, and a visible weak symbol whose name begins with `l`. -/
structure Usual (fn : core.ops.function.Fn F Unit Std.U8) (letter : Nat → Nat → F) (x : Selected) (read : List ObjectFile) (to_ : Nat → Nat) (held : Nat → Held) : Prop where
  first : ∀ o k, ∃ v, fn.call (letter o k) () = ok v
  number : ∀ i j s, Defines read i j s → s.location = .absolute → s.weak = false
  label : ∀ i j s o k v, Defines read i j s → x.object (to_ i) = some o → (held o).number k = some j → fn.call (letter o k) () = ok v →
    v ≠ 108#u8 ∨ s.desc &&& 0x10 ≠ 0 ∨ s.hidden = true

/-- The row of the claim's symbol. -/
def rowOf (h : Held) (j : Nat) : Nat := (numbering h.rows 0).idxOf (some j)

theorem number_iff {h : Held} {k j : Nat} : h.number k = some j ↔ (numbering h.rows 0)[k]? = some (some j) := by
  unfold Held.number
  cases (numbering h.rows 0)[k]? <;> simp

theorem rowOf_is {h : Held} {k j : Nat} (at_ : h.number k = some j) : rowOf h j = k := by
  have at_ := number_iff.mp at_
  have mem := List.mem_of_getElem? at_
  have lt := List.idxOf_lt_length_iff.mpr mem
  have here : (numbering h.rows 0)[rowOf h j]? = some (some j) := by
    unfold rowOf; rw [List.getElem?_eq_getElem lt,List.getElem_idxOf]
  have a := numbers_grow here at_
  have b := numbers_grow at_ here
  omega

/-- The row of a symbol, and what Bald reads there. -/
theorem symbol_row (objs : Objects x read to_ held sym) {i j o : Nat} {p : ObjectFile} {s : Symbol} (hp : read[i]? = some p) (ob : x.object (to_ i) = some o) (hs : p.symbols[j]? = some s) (ext : s.external = true) :
    ∃ k r y, (held o).number k = some j ∧ (held o).rows[k]? = some r ∧ sym o k = some y ∧ MachoNameKinds.Same y r ∧ r.stab = false ∧ readSymbol r (held o).sections.toArray = .ok s ∧ r.name = s.name := by
  have means := objs.means i p o hp ob
  obtain ⟨k,hk⟩ := means.numbered hs (.inl ext)
  obtain ⟨_,r,hr,stab,_⟩ := numbering_kept (number_iff.mp hk)
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (objs.long o k r hr)
  obtain ⟨r',hr',same,_⟩ := (objs.rows o k y).mp hy
  rw [hr] at hr'; cases hr'
  obtain ⟨j',s',hj,hs',run⟩ := means.symbols hr stab
  rw [hk] at hj; cases hj
  rw [hs] at hs'; cases hs'
  refine ⟨k,r,y,hk,hr,hy,same,stab,run,?_⟩
  unfold readSymbol at run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp run
  cases run; rfl

theorem placed_same (s : Symbol) : MachoNamesRight.placed s = MachoNameKinds.placed s := rfl

/-- **Bald's definitions are those of the files.** -/
theorem listed_is (objs : Objects x read to_ held sym) {ds : List Def} (rows : Rows ds) (counts : Counts fn letter x read to_ held sym id ds) (usual : Usual fn letter x read to_ held) :
    Listed x read to_ id ds fun i j => entry fn letter held sym id ((x.object (to_ i)).getD 0) (rowOf (held ((x.object (to_ i)).getD 0)) j) := by
  have into : ∀ i j s o, Defines read i j s → x.object (to_ i) = some o → ∃ k y, (held o).number k = some j ∧ rowOf (held o) j = k ∧ sym o k = some y ∧
      entry fn letter held sym id o k ∈ ds ∧ (entry fn letter held sym id o k).named = id s.name ∧ ((entry fn letter held sym id o k).strong = true ↔ s.weak = false) := by
    rintro i j s o ⟨p,hp,hs,ext,pl⟩ ob
    obtain ⟨k,r,y,hk,hr,hy,same,stab,run,name_⟩ := symbol_row objs hp ob hs ext
    have def_ := MachoNameKinds.defines_is same run
    rw [stab,ext,← placed_same,pl] at def_
    obtain ⟨v,hv⟩ := usual.first o k
    obtain ⟨kind,c,hkind,claim,one,_⟩ := MachoNameKinds.kind_is same run ext (by rw [← placed_same]; exact pl) hv (usual.number i j s ⟨p,hp,hs,ext,pl⟩)
      (usual.label i j s o k v ⟨p,hp,hs,ext,pl⟩ ob hk hv)
    refine ⟨k,y,hk,rowOf_is hk,hy,(counts _).mpr ⟨i,o,k,y,(List.getElem?_eq_some_iff.mp hp).1,ob,hy,def_,rfl⟩,?_,?_⟩
    · simp [entry,hr,name_]
    · have : (entry fn letter held sym id o k).kind = kind.val := by simp [entry,hy,hkind]
      unfold Def.strong
      rw [this,beq_iff_eq,one]
      obtain ⟨_,h | ⟨⟨_,_,h⟩,_⟩ | ⟨_,h⟩⟩ := MachoNamesRight.claim_is claim
      · exact h.2.2
      · simp [MachoNamesRight.placed,h] at pl
      · simp [MachoNamesRight.placed,h] at pl
  refine ⟨fun i j s d ob => ?_,fun d hd => ?_,fun i j s i' j' s' d d' ob ob' lt => ?_⟩
  · obtain ⟨o,ob⟩ := Option.isSome_iff_exists.mp ob
    obtain ⟨k,y,_,row,_,mem,nm,st⟩ := into i j s o d ob
    simp only [ob,Option.getD_some,row]
    exact ⟨mem,nm,st,rfl⟩
  · obtain ⟨i,o,k,y,lt,ob,hy,def_,rfl⟩ := (counts d).mp hd
    have hp := List.getElem?_eq_getElem lt
    obtain ⟨r,hr,same,_⟩ := (objs.rows o k y).mp hy
    have means := objs.means i _ o hp ob
    have stab := MachoNameKinds.defines_plain same def_
    obtain ⟨j,s,hj,hs,run⟩ := means.symbols hr stab
    have := MachoNameKinds.defines_is same run
    rw [def_,stab] at this
    simp only [ok.injEq,Bool.not_false,Bool.true_and] at this
    have := (Bool.and_eq_true _ _).mp this.symm
    exact ⟨i,j,s,⟨_,hp,hs,this.1,by rw [placed_same]; exact this.2⟩,by rw [ob]; rfl,by simp only [ob,Option.getD_some,rowOf_is hj]⟩
  · obtain ⟨o,ob⟩ := Option.isSome_iff_exists.mp ob
    obtain ⟨o',ob'⟩ := Option.isSome_iff_exists.mp ob'
    obtain ⟨k,y,hk,row,_,mem,_⟩ := into i j s o d ob
    obtain ⟨k',y',hk',row',_,mem',_⟩ := into i' j' s' o' d' ob'
    simp only [ob,ob',Option.getD_some,row,row']
    have small := (rows.small _ mem).2
    have small : k < 2^32 := small
    unfold Def.place
    change o * 2^32 + k < o' * 2^32 + k'
    rcases lt with lt | ⟨rfl,lt⟩
    · obtain ⟨_,hp',_⟩ := d'
      have := objs.order i i' o o' lt (List.getElem?_eq_some_iff.mp hp').1 ob ob'; omega
    · rw [ob] at ob'; cases ob'
      have := (numbers_grow (number_iff.mp hk) (number_iff.mp hk')).mpr lt
      omega

#print axioms listed_is
end MachoNamesListed
