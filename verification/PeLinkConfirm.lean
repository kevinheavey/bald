import PeLinkStages
import PeLinkPieces
import PeLinkJumps

/-! **Check the view of a file in the kernel**, for examples: `sound` and `formed` need only facts that `decide +kernel` proves. `inspect` finds the view itself, but the kernel can't run
its sort, and it would read each byte many times. So `Spot` and `Titles` say where the tables lead to, and `Piece` lets the kernel find a byte without a walk through the file. -/
namespace PeLink.Meaning.Confirm
open CoreLink
deriving instance DecidableEq for PeLink.Import, PeLink.View

private theorem there {α : Type} {r : Result α} (h : r.toOption.isSome = true) : ∃ x, r = .ok x := by
  cases r with
  | error => cases h
  | ok x => exact ⟨x,rfl⟩

private theorem found {α β : Type} {r : Result α} {f : α → β} {y : β} (h : (r.toOption.map f) = some y) : ∃ x, r = .ok x ∧ f x = y := by
  cases r with
  | error => cases h
  | ok x => exact ⟨x,rfl,Option.some.inj h⟩

instance : DecidableRel Apart := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-! ## Bytes -/

inductive Piece where
  | text (l : List UInt8)
  | run (n : Nat) (x : UInt8)

def Piece.bytes : Piece → List UInt8
  | .text l => l
  | .run n x => List.replicate n x

def join (ps : List Piece) : List UInt8 := ps.flatMap Piece.bytes
def fileOf (ps : List Piece) : ByteArray := ⟨(join ps).toArray⟩

/-- The byte at a place, and zero behind the end. -/
def look : List Piece → Nat → Nat
  | [], _ => 0
  | .text l :: ps, p => if p < l.length then (l.getD p 0).toNat else look ps (p-l.length)
  | .run n x :: ps, p => if p < n then x.toNat else look ps (p-n)

private theorem look_join : ∀ (ps : List Piece) (p : Nat), ((join ps).getD p 0).toNat = look ps p
  | [], _ => rfl
  | .text l :: ps, p => by
    simp only [look,← look_join ps]
    simp only [join,List.flatMap_cons,Piece.bytes,List.getD_eq_getElem?_getD,List.getElem?_append]
    split <;> rfl
  | .run n x :: ps, p => by
    simp only [look,← look_join ps]
    simp only [join,List.flatMap_cons,Piece.bytes,List.getD_eq_getElem?_getD,List.getElem?_append,List.length_replicate,List.getElem?_replicate]
    split <;> rfl

theorem bytes_look (ps : List Piece) : Relr.Elf.bytes (fileOf ps) = look ps := by
  funext p
  rw [← look_join]
  unfold Relr.Elf.bytes
  have size : (fileOf ps).size = (join ps).length := by simp [fileOf,ByteArray.size]
  split
  · next lt =>
    rw [size] at lt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    rfl
  · next ge =>
    rw [size] at ge
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    rfl

/-- One step of the checksum. -/
private def add (skip : Nat) (sum : Nat) (p : UInt8 × Nat) : Nat := if skip ≤ p.2 ∧ p.2 < skip+4 then sum else sum+p.1.toNat*(if p.2%2 = 0 then 1 else 256)

/-- The checksum in one walk. -/
def summed (l : List UInt8) (skip : Nat) : Nat :=
  let sum := l.zipIdx.foldl (add skip) 0
  (if sum = 0 then 0 else (sum-1)%65535+1)+l.length

private theorem fold_take (l : List UInt8) (skip : Nat) : ∀ (n : Nat) (le : n ≤ l.length),
    (n.fold (init := 0) fun i h sum => add skip sum (l[i],i)) = (l.take n).zipIdx.foldl (add skip) 0
  | 0, _ => by simp
  | n+1, le => by
    rw [Nat.fold_succ,fold_take l skip n (by omega),List.take_succ_eq_append_getElem (by omega),List.zipIdx_append,List.foldl_append]
    simp [Nat.min_eq_left (show n ≤ l.length by omega)]

theorem checksum_summed (ps : List Piece) (skip : Nat) : checksum (fileOf ps) skip = summed (join ps) skip := by
  have h := fold_take (join ps) skip (join ps).length (Nat.le_refl _)
  rw [List.take_length] at h
  unfold checksum summed
  have size : (fileOf ps).size = (join ps).length := by simp [fileOf,ByteArray.size]
  simp only [← h]
  congr 1

/-- The number that `n` bytes hold, from the lowest one on. -/
def num (g : Nat → Nat) (p n : Nat) : Nat := Relr.value (Relr.Store.read g p n)

/-- A byte of memory. -/
def byteAt (v : View) (g : Nat → Nat) (a : Nat) : Nat :=
  match (v.regions.toList.find? fun r => decide (r.address ≤ a ∧ a+1 ≤ r.address+r.size)).bind (·.position a 1) with
  | some p => g p
  | none => 0

theorem byte_at (v : View) (ps : List Piece) : (v.mapped (fileOf ps)).byte = byteAt v (look ps) := by rw [← bytes_look]; rfl

def Text (m : Mapped) (f : Nat → Nat) (a : Nat) (s : String) : Prop :=
  m.Covers a (s.length+1) ∧ s ≠ "" ∧ 0 ∉ s.toList.map Char.toNat ∧ Relr.Store.read f a (s.length+1) = s.toList.map Char.toNat ++ [0]
instance {m f a s} : Decidable (Text m f a s) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Tables -/

/-- `one'` implies `one` for the row at each address, given what is written about the row. -/
def Each {α β : Type} (one' : Nat → α → β → Prop) (last' : Nat → Prop) (stride : Nat) : Nat → List α → List β → Prop
  | a, [], [] => last' a
  | a, x :: xs, y :: ys => one' a x y ∧ Each one' last' stride (a+stride) xs ys
  | _, _, _ => False

instance eachDecidable {α β : Type} (one' : Nat → α → β → Prop) (last' : Nat → Prop) (stride : Nat) [∀ a x y, Decidable (one' a x y)] [DecidablePred last'] :
    (a : Nat) → (xs : List α) → (ys : List β) → Decidable (Each one' last' stride a xs ys)
  | a, [], [] => inferInstanceAs (Decidable (last' a))
  | a, _ :: xs, _ :: ys =>
    have := eachDecidable one' last' stride (a+stride) xs ys
    inferInstanceAs (Decidable (_ ∧ _))
  | _, [], _ :: _ | _, _ :: _, [] => isFalse id

theorem Each.rows {α β : Type} {one' : Nat → α → β → Prop} {last' : Nat → Prop} {stride : Nat} {one : Nat → α → Prop} {last : Nat → Prop}
    (each : ∀ a x y, one' a x y → ¬last a ∧ one a x) (stop : ∀ a, last' a → last a) :
    ∀ {a : Nat} {xs : List α} {ys : List β}, Each one' last' stride a xs ys → Rows one last stride a xs
  | _, [], [], h => stop _ h
  | _, _ :: _, _ :: _, h => ⟨(each _ _ _ h.1).1,(each _ _ _ h.1).2,Each.rows each stop h.2⟩

/-- The same for the bytes `f`, which `m` has. -/
def Ends (m : Mapped) (f : Nat → Nat) (n a : Nat) : Prop := m.Covers a n ∧ num f a n = 0
instance {m f n} : DecidablePred (Ends m f n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
def Stubs (m : Mapped) (f : Nat → Nat) (base w a : Nat) : Prop := m.Allows (·.write) a w ∧ base ≤ num f a w ∧ m.Allows (·.execute) (num f a w-base) 1
instance {m f base w} : DecidablePred (Stubs m f base w) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
theorem num_byte (m : Mapped) (a n : Nat) : num m.byte a n = m.number a n := rfl
theorem text_byte (m : Mapped) (a : Nat) (s : String) : Text m m.byte a s = m.Text a s := rfl

/-- The entry `h` of a lookup table at `a` asks for `x`. -/
def Asks (m : Mapped) (f : Nat → Nat) (w a : Nat) (x : ImportName) (h : Nat) : Prop :=
  h ≠ 0 ∧ m.Covers a w ∧ num f a w = h ∧ match x with
  | .ordinal n => n < 65536 ∧ h = 2^(8*w-1)+n
  | .named s hint => h < 2^(8*w-1) ∧ m.Covers h 2 ∧ num f h 2 = hint ∧ Text m f (h+2) s

instance (m : Mapped) (f : Nat → Nat) (w a : Nat) (x : ImportName) (h : Nat) : Decidable (Asks m f w a x h) := by unfold Asks; cases x <;> infer_instance

theorem Asks.wants {m : Mapped} {w a h : Nat} {x : ImportName} (k : Asks m m.byte w a x h) : ¬Ended m w a ∧ Wants m w a x := by
  unfold Asks at k
  simp only [num_byte,text_byte] at k
  obtain ⟨some_,c,n,k⟩ := k
  refine ⟨fun e => some_ (n.symm.trans e.2),c,?_⟩
  cases x with
  | ordinal => exact ⟨k.1,n.trans k.2⟩
  | named => dsimp only at k ⊢; rw [n]; exact ⟨k.1,k.2.1,k.2.2.1.symm,k.2.2.2⟩

/-- Where a row of an import directory leads to: the lookup table, its entries, and the name of the DLL. -/
structure Spot where
  lookup : Nat
  entries : List Nat
  title : Nat

def Filled (m : Mapped) (f : Nat → Nat) (w lookup table : Nat) (ready : Nat → Prop) (xs : List (Nat × ImportName)) (hs : List Nat) : Prop :=
  Each (fun a s h => s.1 = table+(a-lookup) ∧ ready s.1 ∧ Asks m f w a s.2 h) (Ends m f w) w lookup xs hs

instance {m f w lookup table ready xs hs} [DecidablePred ready] : Decidable (Filled m f w lookup table ready xs hs) := by unfold Filled; infer_instance

private theorem Filled.rows {m w lookup table ready xs hs} (h : Filled m m.byte w lookup table ready xs hs) : Rows (Slot m w lookup table ready) (Ended m w) w lookup xs :=
  Each.rows (fun _ _ _ k => ⟨k.2.2.wants.1,k.1,k.2.1,k.2.2.wants.2⟩) (fun _ => id) h

def Soon (m : Mapped) (f : Nat → Nat) (w : Nat) (t : Nat × Nat) (a : Nat) (x : Import) (p : Spot × Nat) : Prop :=
  p.1.title ≠ 0 ∧ p.1.lookup ≠ 0 ∧ m.Covers a 20 ∧ x.delayed = false ∧ num f a 4 = p.1.lookup ∧ num f (a+4) 4 = 0 ∧ num f (a+12) 4 = p.1.title ∧ Text m f p.1.title x.library ∧
    num f (a+16) 4 = p.2 ∧ Filled m f w p.1.lookup p.2 (Fillable m t w) x.slots.toList p.1.entries
instance {m f w t a x p} : Decidable (Soon m f w t a x p) := by unfold Soon; infer_instance

private theorem number_part {m : Mapped} {a : Nat} (h : m.number a 20 = 0) : m.number (a+12) 4 = 0 := by
  have s := number_split m a 12 8
  have t := number_split m (a+12) 4 4
  rw [show 12+8 = 20 from rfl,h] at s
  rw [show 4+4 = 8 from rfl] at t
  omega

private theorem number_front {m : Mapped} {a : Nat} (h : m.number a 32 = 0) : m.number a 4 = 0 := by
  have s := number_split m a 4 28
  rw [show 4+28 = 32 from rfl,h] at s
  omega

private theorem Soon.row {m w t a x p} (h : Soon m m.byte w t a x p) : ¬Ended m 20 a ∧ Startup m w t a x := by
  unfold Soon at h
  simp only [num_byte,text_byte] at h
  obtain ⟨title,full,row,now,lookup,unbound,name_,text,table,slots⟩ := h
  have is : lookupOf m a = p.1.lookup := by unfold lookupOf; rw [ite_eq_right (by rw [lookup]; exact full),lookup]
  exact ⟨fun e => title (name_.symm.trans (number_part e.2)),row,now,unbound,by rw [name_]; exact text,by rw [is,table]; exact slots.rows⟩

def Late (m : Mapped) (f : Nat → Nat) (base w a : Nat) (x : Import × Nat) (p : Spot × Nat) : Prop :=
  m.Covers a 32 ∧ num f a 4 = 1 ∧ x.1.delayed = true ∧ num f (a+4) 4 = p.1.title ∧ Text m f p.1.title x.1.library ∧ num f (a+8) 4 = x.2 ∧
    m.Allows (·.write) x.2 w ∧ num f x.2 w = 0 ∧ num f (a+28) 4 = 0 ∧ num f (a+16) 4 = p.1.lookup ∧ num f (a+12) 4 = p.2 ∧
    Filled m f w p.1.lookup p.2 (Stubs m f base w) x.1.slots.toList p.1.entries
instance {m f base w a x p} : Decidable (Late m f base w a x p) := by unfold Late; infer_instance

private theorem Late.row {m base w a x p} (h : Late m m.byte base w a x p) : ¬Ended m 32 a ∧ Delayed m base w a x := by
  unfold Late at h
  simp only [num_byte,text_byte] at h
  obtain ⟨row,relative,later,name_,text,handle,writable,zero,unbound,lookup,table,slots⟩ := h
  exact ⟨fun e => (by rw [number_front e.2] at relative; cases relative),row,relative,later,by rw [name_]; exact text,handle.symm,by rw [handle]; exact ⟨writable,zero⟩,unbound,by
    rw [lookup,table]; exact slots.rows⟩

theorem Each.at {α β : Type} {one' : Nat → α → β → Prop} {last' : Nat → Prop} {stride : Nat} : ∀ {a : Nat} {xs : List α} {ys : List β}, Each one' last' stride a xs ys →
    (∀ (k : Nat) x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ one' (a+stride*k) x y) ∧ last' (a+stride*xs.length)
  | _, [], [], h => ⟨by simp,h⟩
  | a, x :: xs, y :: ys, h => by
    obtain ⟨each,stop⟩ := Each.at h.2
    refine ⟨fun k z at_ => ?_,by rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ stride,← Nat.add_assoc]; exact stop⟩
    cases k with
    | zero => cases Option.some.inj at_; exact ⟨y,rfl,h.1⟩
    | succ k =>
      obtain ⟨u,there,is⟩ := each k z at_
      exact ⟨u,there,by rw [Nat.mul_succ,Nat.add_comm _ stride,← Nat.add_assoc]; exact is⟩

/-- **A row that the kernel checked is one of `Offered`,** which the theorems about import tables ask for. -/
theorem Soon.offered {m w t a x p} (h : Soon m m.byte w t a x p) : Offered m w a x.library p.2 (x.slots.toList.map (·.2)) ∧ m.number a 20 ≠ 0 ∧ m.Covers a 20 := by
  have some_ := h.row.1
  unfold Soon at h
  simp only [num_byte,text_byte] at h
  obtain ⟨title,full,row,now,lookup,unbound,name_,text,table,slots⟩ := h
  obtain ⟨each,stop⟩ := Each.at slots
  refine ⟨⟨by rw [lookup]; exact full,by rw [name_]; exact text,table,fun k y at_ => ?_,by rw [lookup,List.length_map]; exact stop⟩,fun zero => some_ ⟨row,zero⟩,row⟩
  rw [List.getElem?_map] at at_
  obtain ⟨s,there,rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨_,_,_,_,asks⟩ := each k s there
  rw [lookup]
  exact ⟨asks.wants.2,fun zero => asks.wants.1 ⟨asks.2.1,zero⟩⟩

/-- The rows of an import directory, with the place that each leads to and that of its first slot. -/
def Table {α : Type} (one' : Nat → α → Spot × Nat → Prop) (m : Mapped) (f : Nat → Nat) (stride : Nat) (d : Nat × Nat) (xs : List α) (ps : List (Spot × Nat)) : Prop :=
  if d = (0,0) then xs = [] else Each one' (fun a => Ends m f stride a ∧ a+stride ≤ d.1+d.2) stride d.1 xs ps

instance {α : Type} {one' : Nat → α → Spot × Nat → Prop} {m f stride d ps} [∀ a x y, Decidable (one' a x y)] {xs : List α} : Decidable (Table one' m f stride d xs ps) :=
  if h : d = (0,0) then if k : xs.isEmpty then isTrue (by unfold Table; rw [ite_eq_left h]; simpa using k) else isFalse (by unfold Table; rw [ite_eq_left h]; simpa using k)
  else decidable_of_iff (Each one' (fun a => Ends m f stride a ∧ a+stride ≤ d.1+d.2) stride d.1 xs ps) (by unfold Table; rw [ite_eq_right h])

/-- One of the rows. -/
theorem Table.at {α : Type} {one' : Nat → α → Spot × Nat → Prop} {m f stride d ps} {xs : List α} (h : Table one' m f stride d xs ps) (there : d ≠ (0,0)) {k : Nat} {x : α}
    (at_ : xs[k]? = some x) : ∃ p, ps[k]? = some p ∧ one' (d.1+stride*k) x p := by
  unfold Table at h
  rw [ite_eq_right there] at h
  exact (Each.at h).1 k x at_

private theorem Table.listed {α : Type} {one' : Nat → α → Spot × Nat → Prop} {one : Nat → α → Prop} {m stride d ps} {xs : List α} (h : Table one' m m.byte stride d xs ps)
    (each : ∀ a x p, one' a x p → ¬Ended m stride a ∧ one a x) : Listed m one stride d xs := by
  unfold Table at h
  unfold Listed
  split
  · next none_ => rwa [ite_eq_left none_] at h
  · next some_ =>
    rw [ite_eq_right some_] at h
    exact Each.rows (fun a x p k => ⟨fun e => (each a x p k).1 e.1,(each a x p k).2⟩) (fun _ => id) h

/-! ## Exports -/

/-- What an export directory says: the first ordinal, and where its name and its three tables are, with what is in them. -/
structure Titles where
  base : Nat
  title : Nat
  addresses : Nat
  targets : List (Option ExportTarget × Nat)
  names : Nat
  places : Nat
  /-- Each name with its place in the table of addresses, and where the name is. -/
  rows : List ((String × Nat) × Nat)

def Points (m : Mapped) (f : Nat → Nat) (d : Nat × Nat) (a : Nat) (t : Option ExportTarget) (r : Nat) : Prop :=
  m.Covers a 4 ∧ num f a 4 = r ∧ match t with
  | none => r = 0
  | some (.address x) => x = r ∧ r ≠ 0 ∧ ¬(d.1 ≤ r ∧ r < d.1+d.2) ∧ m.Covers r 1
  | some (.forward s) => (d.1 ≤ r ∧ r < d.1+d.2) ∧ r ≠ 0 ∧ Text m f r s ∧ '.' ∈ s.toList
instance {m f d a t r} : Decidable (Points m f d a t r) := by
  unfold Points
  match t with
  | none => infer_instance
  | some (.address _) => infer_instance
  | some (.forward _) => infer_instance

private theorem Points.leads {m d a t r} (h : Points m m.byte d a t r) : Leads m d a t := by
  unfold Points at h
  simp only [num_byte,text_byte] at h
  obtain ⟨c,is,h⟩ := h
  refine ⟨c,?_⟩
  match t with
  | none => exact is.trans h
  | some (.address _) => dsimp only at h ⊢; rw [is]; exact ⟨h.1,by rw [h.1]; exact h.2.1,by rw [h.1]; exact h.2.2⟩
  | some (.forward _) => dsimp only at h ⊢; rw [is]; exact h

def Named (m : Mapped) (f : Nat → Nat) (names places a : Nat) (p : String × Nat) (r : Nat) : Prop :=
  m.Covers a 4 ∧ num f a 4 = r ∧ Text m f r p.1 ∧ m.Covers (places+(a-names)/2) 2 ∧ p.2 = num f (places+(a-names)/2) 2
instance {m f n l a p r} : Decidable (Named m f n l a p r) := by unfold Named; infer_instance

private theorem Named.titled {m n l a p r} (h : Named m m.byte n l a p r) : Titled m n l a p := by
  unfold Named at h
  simp only [num_byte,text_byte] at h
  exact ⟨h.1,by rw [h.2.1]; exact h.2.2.1,h.2.2.2⟩

def Exporting (m : Mapped) (f : Nat → Nat) (d : Nat × Nat) (title : String) (xs : List Export) (t : Titles) : Prop :=
  d ≠ (0,0) ∧ m.Covers d.1 40 ∧ 40 ≤ d.2 ∧ num f (d.1+12) 4 = t.title ∧ Text m f t.title title ∧ num f (d.1+16) 4 = t.base ∧ num f (d.1+20) 4 = t.targets.length ∧
    num f (d.1+24) 4 = t.rows.length ∧ num f (d.1+28) 4 = t.addresses ∧ num f (d.1+32) 4 = t.names ∧ num f (d.1+36) 4 = t.places ∧
    t.base+t.targets.length ≤ 65536 ∧ Each (Points m f d) (· = t.addresses+4*t.targets.length) 4 t.addresses (t.targets.map (·.1)) (t.targets.map (·.2)) ∧
    Each (Named m f t.names t.places) (· = t.names+4*t.rows.length) 4 t.names (t.rows.map (·.1)) (t.rows.map (·.2)) ∧
    Ascending (fun p q : String × Nat => p.1 < q.1) (t.rows.map (·.1)) ∧ (∀ p ∈ t.rows.map (·.1), ((t.targets.map (·.1))[p.2]?.join).isSome) ∧
    xs = exportsOf t.base (t.targets.map (·.1)) (t.rows.map (·.1))
instance {m f d title xs t} : Decidable (Exporting m f d title xs t) := by unfold Exporting; infer_instance

/-- Rows of a table with a known end come before it. -/
private theorem Each.before {α β : Type} {one' : Nat → α → β → Prop} {one : Nat → α → Prop} (each : ∀ a x y, one' a x y → one a x) :
    ∀ {a : Nat} {xs : List α} {ys : List β} {stop : Nat}, Each one' (· = stop) 4 a xs ys → stop = a+4*xs.length ∧ Rows one (· = stop) 4 a xs
  | _, [], [], _, h => ⟨by rw [← h]; rfl,h⟩
  | a, x :: xs, y :: ys, stop, h => by
    obtain ⟨is,rest⟩ := Each.before each h.2
    rw [List.length_cons]
    exact ⟨by omega,by omega,each _ _ _ h.1,rest⟩

private theorem Exporting.exports {m d title xs t} (h : Exporting m m.byte d title xs t) : ∃ targets names, PeLink.Exported m d title xs targets names := by
  unfold Exporting at h
  simp only [num_byte,text_byte] at h
  obtain ⟨_,c,size,e1,text,e2,e3,e4,e5,e6,e7,few,targets,names,sorted,used,is⟩ := h
  exact ⟨_,_,⟨c,size⟩,by rw [e1]; exact text,by rw [e5,e3]; exact (Each.before (one' := Points m m.byte d) (one := Leads m d) (fun _ _ _ k => k.leads) targets).2,by
    rw [e6,e4,e7]
    exact (Each.before (one' := Named m m.byte t.names t.places) (one := Titled m t.names t.places) (fun _ _ _ k => k.titled) names).2,sorted,by simpa using used,by
    rw [e2,e3]; exact few,by rw [e2]; exact is⟩

/-! ## The whole file -/

/-- The headers for the bytes `g`. The file gives the names of sections. -/
def headed (g : Nat → Nat) (b : ByteArray) (m : Machine) : View :=
  let l := num g 0x3c 4
  let o := l+24
  let w := m.width
  let flags := num g (l+22) 2
  let entry := num g (o+16) 4
  { machine := m, library := flags.testBit 13, characteristics := flags, base := num g (o+32-w) w, entry := if entry = 0 then none else some entry
    sectionAlign := num g (o+32) 4, fileAlign := num g (o+36) 4, imageSize := num g (o+56) 4, headerSize := num g (o+60) 4
    subsystem := num g (o+68) 2, protections := num g (o+70) 2, stack := (num g (o+72) w,num g (o+72+w) w), heap := (num g (o+72+2*w) w,num g (o+72+3*w) w)
    directories := (Array.range (num g (o+76+4*w) 4)).map fun i => (num g (o+80+4*w+8*i) 4,num g (o+84+4*w+8*i) 4)
    regions := (Array.range (num g (l+6) 2)).map fun i =>
      let p := o+num g (l+20) 2+40*i
      let flags := num g (p+36) 4
      let size := num g (p+8) 4
      let stored := num g (p+16) 4
      { name := text b p 8, address := num g (p+12) 4, size := if size = 0 then stored else size, offset := num g (p+20) 4, stored
        execute := flags.testBit 29, read := flags.testBit 30, write := flags.testBit 31 }
    imports := #[], handles := #[], exportName := none, exports := #[], relocations := #[], unwind := #[], tls := none }

/-- What `Framed` asks of the bytes `g`, for a PE header at `l` that ends with a checksum at `l+88`. -/
def Frames (g : Nat → Nat) (l size : Nat) (file : List UInt8) (v : View) : Prop :=
  num g 0 2 = 0x5a4d ∧ num g 0x3c 4 = l ∧ 64 ≤ l ∧ 4 ∣ l ∧ num g l 4 = 0x4550 ∧ num g (l+4) 2 = v.machine.code ∧ num g (l+24) 2 = (if v.machine.width = 4 then 0x10b else 0x20b) ∧
    v.directories.size ≤ 16 ∧ 80+4*v.machine.width+8*v.directories.size ≤ num g (l+20) 2 ∧ v.characteristics.testBit 1 ∧ l+24+num g (l+20) 2+40*v.regions.size ≤ v.headerSize ∧
    v.headerSize ≤ size ∧ num g (l+24+52) 4 = 0 ∧ num g (l+24+72+4*v.machine.width) 4 = 0 ∧ (num g (l+24+64) 4 = 0 ∨ num g (l+24+64) 4 = summed file (l+24+64)) ∧ num g (l+12) 4 = 0
instance {g l size file v} : Decidable (Frames g l size file v) := by unfold Frames; infer_instance

private theorem number_num (ps : List Piece) (p n : Nat) : Relr.Elf.number (fileOf ps) p n = num (look ps) p n := by rw [← bytes_look]; rfl

private theorem Frames.framed {ps : List Piece} {l : Nat} {v : View} (h : Frames (look ps) l (fileOf ps).size (join ps) v) (head : v.frame = headers (fileOf ps) v.machine) :
    Framed (fileOf ps) v := by
  obtain ⟨dos,is,low,aligned,magic,machine,width,few,room,complete,fits,small,r1,r2,sum,symbols⟩ := h
  have at_ : signature (fileOf ps) = l := (number_num ..).trans is
  constructor <;> try simp only [optional,sectionTable,at_,number_num,checksum_summed]
  · exact dos
  · exact ⟨low,aligned⟩
  · exact magic
  · exact machine
  · exact width
  · exact ⟨few,room⟩
  · exact head
  · exact complete
  · exact ⟨fits,small⟩
  · exact ⟨r1,r2⟩
  · exact sum
  · exact .inl symbols

/-- The file is what `view` says. `l` is where its PE header begins. -/
theorem sound {ps : List Piece} {v : View} (l : Nat) (now : List Import) (later : List (Import × Nat)) (soon late : List (Spot × Nat)) (titles : Option Titles)
    (head : v.frame = headed (look ps) (fileOf ps) v.machine) (frame : Frames (look ps) l (fileOf ps).size (join ps) v)
    (aligns : Alignment 512 65536 v.fileAlign ∧ Alignment 4096 (2^31) v.sectionAlign ∧ v.fileAlign ≤ v.sectionAlign) (header : v.fileAlign ∣ v.headerSize)
    (adjacent : Adjacent v.sectionAlign (up v.sectionAlign v.headerSize) v.regions.toList v.imageSize)
    (stored : ∀ r ∈ v.regions.toList, r.stored = 0 ∨ v.fileAlign ∣ r.offset ∧ v.headerSize ≤ r.offset ∧ r.offset+r.stored ≤ (fileOf ps).size ∧ r.stored ≤ up v.fileAlign r.size)
    (separate : ((v.regions.toList.filter (·.stored ≠ 0)).map fun r => (r.offset,r.stored)).Pairwise Apart)
    (base : 65536 ∣ v.base ∧ v.base+v.imageSize ≤ 2^(8*v.machine.width)) (commits : v.stack.2 ≤ v.stack.1 ∧ v.heap.2 ≤ v.heap.1)
    (entry : match v.entry with
      | none => v.library = true
      | some a => (v.mapped (fileOf ps)).Allows (·.execute) a 1)
    (directories : (directed (fileOf ps) v).toOption.isSome = true)
    (one : Table (Soon (v.mapped (fileOf ps)) (byteAt v (look ps)) v.machine.width (v.directory 12)) (v.mapped (fileOf ps)) (byteAt v (look ps)) 20 (v.directory 1) now soon)
    (two : Table (Late (v.mapped (fileOf ps)) (byteAt v (look ps)) v.base v.machine.width) (v.mapped (fileOf ps)) (byteAt v (look ps)) 32 (v.directory 13) later late)
    (imports : v.imports.toList = now ++ later.map (·.1) ∧ v.handles.toList = later.map (·.2))
    (exports : match v.exportName, titles with
      | none, none => v.directory 0 = (0,0) ∧ v.exports.toList = []
      | some title, some t => Exporting (v.mapped (fileOf ps)) (byteAt v (look ps)) (v.directory 0) title v.exports.toList t
      | _, _ => False)
    (blocks_ : (blocks (v.mapped (fileOf ps)) ((v.directory 5).1+(v.directory 5).2) ((v.directory 5).2/8+1) (v.directory 5).1).toOption.map (·.1) = some v.relocations.toList)
    (pointers : ∀ r ∈ v.relocations.toList, r.2 = v.machine.rebase ∧ (((v.mapped (fileOf ps)).region r.1 v.machine.width).bind (·.position r.1 v.machine.width)).isSome)
    (fixed : v.fixed → v.relocations.toList = [] ∧ v.protections.testBit 6 = false)
    (writes : (v.startupWrites.map (·,v.machine.width)).Pairwise Apart) (slots : (v.pointers.map (·,v.machine.width)).Pairwise Apart)
    (rebased : v.fixed = false → ∀ a ∈ v.slots true, (a,v.machine.rebase) ∈ v.relocations.toList) : Sound (fileOf ps) v := by
  have head : v.frame = headers (fileOf ps) v.machine := by rw [head,← bytes_look]; rfl
  rw [← byte_at] at one two exports
  obtain ⟨⟨d⟩,_⟩ := there directories
  obtain ⟨⟨_,l⟩,_,rfl⟩ := found blocks_
  refine ⟨frame.framed head,⟨aligns,header,adjacent,stored,separate,base,commits,entry⟩,d,⟨_,_,imports.1,imports.2,one.listed fun _ _ _ => Soon.row,two.listed fun _ _ _ => Late.row⟩,?_,
    ⟨l,pointers,fixed⟩,writes,slots,rebased⟩
  unfold PeLink.Exports
  split at exports
  · next none_ => rw [none_]; exact exports
  · next some_ => rw [some_]; exact ⟨exports.1,exports.exports⟩
  · exact exports.elim

/-- What the system reads of a file without thread-local data, a load configuration or resources. -/
def runtime (v : View) : Runtime := ⟨v.unwind,none,none,none⟩

/-- What the claim reads of it. -/
def read (b : ByteArray) (v : View) : Output := {
  bytes := b, view := v, relocations := .ofList (v.relocations.toList.map (·.1))
  imports := .ofList (v.imports.toList.flatMap fun m => m.slots.toList.map fun s => (s.1,m.library.toLower,m.delayed,s.2))
  rows := .ofList (v.unwind.toList.map (rowKey v.machine)), functions := .ofList (v.unwind.toList.map (·.start)), handlers := [], resources := [] }

theorem formed {b : ByteArray} {v : View} (h : Sound b v) (frames : (v.memory b).checkFrames.toOption = some v.unwind) (tls : (v.memory b).directory 9 = none ∧ v.tls = none)
    (config : (v.memory b).directory 10 = none) (resources : (v.memory b).directory 2 = none) : Formed (read b v) (runtime v) b := by
  obtain ⟨_,run,rfl⟩ := found (f := id) (by simpa using frames)
  refine ⟨h,⟨Memory.checkFrames_sound run,?_,fun _ => rfl,?_,fun _ => rfl,?_,fun _ => rfl⟩,rfl,tls.2,rfl⟩
  · intro _ _ is; rw [show ((read b v).view.memory b) = v.memory b from rfl,tls.1] at is; cases is
  · intro _ _ is; rw [show ((read b v).view.memory b) = v.memory b from rfl,config] at is; cases is
  · intro _ _ is; rw [show ((read b v).view.memory b) = v.memory b from rfl,resources] at is; cases is

/-- **Code that a section of the file has**, from its bytes. -/
theorem coded {ps : List Piece} {v : View} {a : Nat} {l : List UInt8} {r : Region} (mem : r ∈ v.regions.toList) (run : r.execute = true) (low : r.address ≤ a)
    (room : a+l.length ≤ r.address+min r.size r.stored) (same : ∀ i (lt : i < l.length), look ps (r.offset+(a-r.address)+i) = l[i].toNat) : Coded (read (fileOf ps) v) a l := by
  refine ⟨r,mem,run,low,room,fun i b at_ => ?_⟩
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  change Relr.Elf.bytes (fileOf ps) _ = _
  rw [bytes_look]
  exact same i lt

/-- The base relocations that the claim reads. -/
theorem moves {b : ByteArray} {v : View} {a : Nat} (h : (v.relocations.toList.map (·.1)).contains a = true) : (read b v).relocations.contains a = true := by
  show (Std.HashSet.ofList _).contains a = true
  rw [Std.HashSet.contains_ofList]
  exact h

#print axioms sound
#print axioms formed
#print axioms coded
end PeLink.Meaning.Confirm
