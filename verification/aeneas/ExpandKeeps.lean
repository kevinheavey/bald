import Batteries.Tactic.OpenPrivate
import LinkStaticRelocations
import LinkReferenceTables
import ParseReference

/-! The reference writes the RELA form of CREL tables behind the file. All
other sections stay as they are. -/
namespace LinkReference.StaticRelocations
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

open private append from LinkStaticRows

/-- The bytes at places with `P` are the same in both files. -/
def Same (P : Nat → Prop) (b c : ByteArray) : Prop := b.size ≤ c.size ∧ ∀ p < b.size, P p → Relr.Elf.bytes c p = Relr.Elf.bytes b p

theorem Same.refl {P b} : Same P b b := ⟨Nat.le_refl _,fun _ _ _ => rfl⟩

theorem Same.trans {P a b c} (x : Same P a b) (y : Same P b c) : Same P a c :=
  ⟨Nat.le_trans x.1 y.1,fun p lt h => (y.2 p (Nat.lt_of_lt_of_le lt x.1) h).trans (x.2 p lt h)⟩

theorem Same.weaken {P Q : Nat → Prop} {a b} (x : Same P a b) (h : ∀ p, Q p → P p) : Same Q a b :=
  ⟨x.1,fun p lt q => x.2 p lt (h p q)⟩

theorem Same.number {P b c} (h : Same P b c) {p n : Nat} (fits : p + n ≤ b.size) (all : ∀ i < n, P (p+i)) : number c p n = number b p n := by
  unfold Relr.Elf.number Relr.Store.read
  congr 1
  refine List.map_congr_left fun i mem => ?_
  have lt := List.mem_range.mp mem
  exact h.2 _ (by omega) (all i lt)

theorem Same.push {P} (b : ByteArray) (x : UInt8) : Same P b (b.push x) := by
  refine ⟨by simp,fun p lt _ => ?_⟩
  unfold Relr.Elf.bytes
  have lt' : p < (b.push x).size := by simp; omega
  rw [dite_eq_left lt,dite_eq_left lt']
  show (b.data.push x)[p].toNat = b.data[p].toNat
  rw [Array.getElem_push_lt]

theorem Same.set (b : ByteArray) (q : Nat) (x : UInt8) : Same (· ≠ q) b (b.set! q x) := by
  refine ⟨by simp,fun p lt no => ?_⟩
  unfold Relr.Elf.bytes
  have lt' : p < (b.set! q x).size := by simpa using lt
  rw [dite_eq_left lt,dite_eq_left lt']
  show ((b.data.set! q x)[p]'_).toNat = b.data[p].toNat
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds_ne _ (Ne.symm no)]

/-- A loop keeps what each of its steps keeps. -/
theorem Same.fold {α} {P : Nat → Prop} {l : List α} {step : ByteArray → α → ByteArray} (keeps : ∀ c, ∀ x ∈ l, Same P c (step c x)) :
    ∀ b, Same P b (l.foldl step b) := by
  induction l with
  | nil => exact fun b => .refl
  | cons x xs ih =>
    intro b
    exact (keeps b x (List.mem_cons_self ..)).trans (ih (fun c y mem => keeps c y (List.mem_cons_of_mem _ mem)) _)

theorem put_keeps (b : ByteArray) (p n v : Nat) : Same (fun q => q < p ∨ p + n ≤ q) b (StaticBytes.put b p n v) := by
  unfold StaticBytes.put
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.forIn_pure_yield_eq_foldl,pure_bind]
  refine Same.fold (fun c i mem => (Same.set c _ _).weaken fun q h => ?_) b
  simp at mem
  omega

theorem append_keeps {P} (b : ByteArray) (n v : Nat) : Same P b (append b n v) := by
  unfold append
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.forIn_pure_yield_eq_foldl,pure_bind]
  exact Same.fold (fun c i mem => .push ..) b

theorem Same.put {P : Nat → Prop} {a b} (h : Same P a b) {p n v : Nat} (out : ∀ q, P q → q < p ∨ p + n ≤ q) :
    Same P a (StaticBytes.put b p n v) := h.trans ((put_keeps ..).weaken out)

/-- A table changes its own header and the end of the file. -/
theorem write_keeps (sh : Nat) (b : ByteArray) (t : Section) (rs : List Record) :
    Same (fun q => q < sh + 64*t.index ∨ sh + 64*t.index + 64 ≤ q) b (write sh b t rs) := by
  unfold write
  simp only [Id.run,List.forIn_pure_yield_eq_foldl,pure_bind]
  refine Same.trans ?_ (Same.fold (fun c r _ => ((((append_keeps ..).trans (append_keeps ..)).trans (append_keeps ..)).trans (append_keeps ..))) _)
  exact ((((((append_keeps ..).put fun q h => by omega).put fun q h => by omega).put fun q h => by omega).put
    fun q h => by omega).put fun q h => by omega)

/-- The headers of the tables that the reference rewrites. -/
def Outside (b : ByteArray) (f : FileInfo) (q : Nat) : Prop :=
  ∀ t ∈ f.sections.toList, encoded t = true → q < number b 40 8 + 64*t.index ∨ number b 40 8 + 64*t.index + 64 ≤ q

theorem expand_same {b f c g} (read : readInfoAs 8 1 b = .ok f) (ok : expand b f = .ok (c,g)) :
    Same (Outside b f) b c ∧ readInfoAs 8 1 c = .ok g ∧ g.sections.size = f.sections.size ∧
      ((∃ t ∈ f.sections.toList, encoded t = true) → StaticBytes.directory b f = true) := by
  unfold expand at ok
  dsimp only at ok
  split at ok
  · rename_i empty
    cases ok
    refine ⟨.refl,read,rfl,fun ⟨t,mem,e⟩ => ?_⟩
    have := List.mem_filter.mpr ⟨mem,e⟩
    rw [List.isEmpty_iff.mp empty] at this
    cases this
  obtain ⟨_,apart,next⟩ := bind_read ok
  obtain ⟨decoded,all,next⟩ := bind_read next
  obtain ⟨g',again,next⟩ := bind_read next
  obtain ⟨_,valid,last⟩ := bind_read next
  obtain ⟨_,_,last⟩ := bind_read last
  obtain ⟨_,_,last⟩ := bind_read last
  obtain ⟨_,_,last⟩ := bind_read last
  cases last
  have valid := checked valid
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  refine ⟨Same.fold (fun a (t,rs) mem => ?_) b,again,valid.1.2,fun _ => checked apart⟩
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨len,slots⟩ := read_slots all
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨y,here,made⟩ := slots k _ (List.getElem?_eq_getElem (len ▸ lt))
  cases at_.symm.trans here
  obtain ⟨rs',_,made⟩ := bind_read made
  cases made
  have mem := List.mem_filter.mp (List.getElem_mem (len ▸ lt))
  exact (write_keeps ..).weaken fun q out => out _ mem.1 mem.2

/-- A section that the reference does not rewrite. -/
theorem expand_other {b f c g} (read : readInfoAs 8 1 b = .ok f) (ok : expand b f = .ok (c,g)) {i : Nat} {s : Section}
    (row : f.sections[i]? = some s) (plain : encoded s = false) : g.sections[i]? = some s := by
  obtain ⟨same,again,size,_⟩ := expand_same read ok
  have old := tables read
  have new := tables again
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp row
  have at_ := Array.getElem?_eq_getElem (size ▸ lt)
  rw [at_]
  obtain ⟨fits,a1,a2,a3,a4,a5,a6,a7,a8⟩ := old.2.2.1 _ _ row
  obtain ⟨_,b1,b2,b3,b4,b5,b6,b7,b8⟩ := new.2.2.1 _ _ at_
  have start : 64 ≤ number b 40 8 := (bald_input_parse.header_of read).1.start
  have base : number c 40 8 = number b 40 8 := same.number (by omega) fun k lt t mem _ => .inl (by omega)
  have keep (k n : Nat) (h : k + n ≤ 64) : number c (number b 40 8 + i*64 + k) n = number b (number b 40 8 + i*64 + k) n := by
    refine same.number (by omega) fun j lt t mem enc => ?_
    obtain ⟨m,here⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at here
    have index := (old.2.2.1 _ _ here).2.1
    have other : m ≠ i := fun e => by
      subst e; cases row.symm.trans here; rw [plain] at enc; cases enc
    omega
  rw [base] at b2 b3 b4 b5 b6 b7 b8
  rw [keep _ _ (by omega)] at b2 b3 b4 b5 b6 b7 b8
  generalize g.sections[i] = u at *
  cases s; cases u
  simp_all

/-- The bytes of a section. -/
theorem expand_bytes {b f c g} (read : readInfoAs 8 1 b = .ok f) (ok : expand b f = .ok (c,g)) {i : Nat} {s : Section}
    (row : f.sections[i]? = some s) (kind : s.kind ≠ 0 ∧ s.kind ≠ 8) {p n : Nat} (low : s.start ≤ p) (high : p + n ≤ s.start + s.size) :
    number c p n = number b p n := by
  obtain ⟨same,again,size,apart⟩ := expand_same read ok
  have old := tables read
  have inside : s.start + s.size ≤ b.size := by
    have := ((bald_input_parse.header_of read).2.2 s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? row))).2
    omega
  refine same.number (by omega) fun j lt t mem enc => ?_
  have dir := apart ⟨t,mem,enc⟩
  simp only [StaticBytes.directory,Bool.and_eq_true,Array.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at dir
  obtain ⟨m,here⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at here
  have index := (old.2.2.1 _ _ here).2.1
  have lt' := (Array.getElem?_eq_some_iff.mp here).1
  obtain ⟨lt'',e⟩ := Array.getElem?_eq_some_iff.mp row
  have := dir.2 i lt''
  rw [e] at this
  omega

#print axioms expand_other
#print axioms expand_bytes

end LinkReference.StaticRelocations
