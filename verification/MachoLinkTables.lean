import MachoLinkView

/-! Bytes and bit fields for the tables that dyld reads. Writers make lists
of bytes. Readers take a file and a position. `Holds` joins the two: each
table's theorem says that a file which holds the written bytes reads back
as the contents they were made from. -/
namespace MachoLink.Tables
open CoreLink

/-! Steps that can fail -/

attribute [simp] CoreLink.bind_ok CoreLink.require_ok

@[simp] theorem pure_ok {x y : α} : (pure x : Result α) = .ok y ↔ x = y := by
  simp [pure,Except.pure]

@[simp] theorem map_ok {f : α → β} {x : α} : f <$> (.ok x : Result α) = .ok (f x) := rfl

@[simp] theorem require_true {why : String} : require true why = .ok () := rfl

/-- If `g` undoes `f`, it undoes it for a whole list. -/
theorem mapM_back {f : α → Result β} {g : β → Result α} (back : ∀ {a b}, f a = .ok b → g b = .ok a) :
    ∀ {l : List α} {m : List β}, l.mapM f = .ok m → m.mapM g = .ok l
  | [], m, h => by simp only [List.mapM_nil,pure_ok] at h; subst h; simp
  | a :: l, m, h => by
    simp only [List.mapM_cons,bind_ok,pure_ok] at h
    obtain ⟨b,hb,n,hn,rfl⟩ := h
    simp only [List.mapM_cons,bind_ok,pure_ok]
    exact ⟨a,back hb,l,mapM_back back hn,rfl⟩

/-- Every result came from some element. -/
theorem mapM_from {f : α → Result β} : ∀ {l : List α} {m : List β}, l.mapM f = .ok m → ∀ b ∈ m, ∃ a ∈ l, f a = .ok b
  | [], m, h => by simp only [List.mapM_nil,pure_ok] at h; subst h; simp
  | a :: l, m, h => by
    simp only [List.mapM_cons,bind_ok,pure_ok] at h
    obtain ⟨b,hb,n,hn,rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a,by simp,hb⟩
    · have ⟨y,hy,e⟩ := mapM_from hn x hx
      exact ⟨y,by simp [hy],e⟩

/-- Undoing `f` on a list in another order gives that order of the originals. -/
theorem mapM_perm {f : α → Result β} {g : β → Result α} (back : ∀ {a b}, f a = .ok b → g b = .ok a)
    {l : List α} {m n : List β} (h : l.mapM f = .ok m) (p : n.Perm m) :
    ∃ r, n.mapM g = .ok r ∧ r.Perm l := by
  suffices ∀ {m n : List β}, n.Perm m → ∀ l, m.mapM g = .ok l → ∃ r, n.mapM g = .ok r ∧ r.Perm l from
    this p l (mapM_back back h)
  intro m n p
  induction p with
  | nil => exact fun l h => ⟨l,h,.refl _⟩
  | cons x _ ih =>
    intro l h
    simp only [List.mapM_cons,bind_ok,pure_ok] at h ⊢
    obtain ⟨a,ha,t,ht,rfl⟩ := h
    obtain ⟨r,hr,q⟩ := ih t ht
    exact ⟨a :: r,⟨a,ha,r,hr,rfl⟩,q.cons a⟩
  | swap x y _ =>
    intro l h
    simp only [List.mapM_cons,bind_ok,pure_ok] at h ⊢
    obtain ⟨a,ha,_,⟨b,hb,t,ht,rfl⟩,rfl⟩ := h
    exact ⟨b :: a :: t,⟨b,hb,_,⟨a,ha,t,ht,rfl⟩,rfl⟩,.swap a b t⟩
  | trans _ _ ih1 ih2 =>
    intro l h
    obtain ⟨r,hr,q⟩ := ih2 l h
    obtain ⟨s,hs,q'⟩ := ih1 r hr
    exact ⟨s,hs,q'.trans q⟩

/-- An address as a distance from the start of the image. -/
def offset (base address : Nat) : Result Nat := do
  require (base ≤ address && address < 2^64) s!"address {address} is outside the image"
  return address-base

theorem offset_ok (h : offset base a = .ok o) : base+o = a ∧ o < 2^64 := by
  simp only [offset,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨_,_⟩,rfl⟩ := h
  omega

/-! Files -/

/-- The bytes `l` lie in `b` from position `p`. -/
def Holds (b : ByteArray) : Nat → List UInt8 → Prop
  | p, [] => p ≤ b.size
  | p, c :: l => p < b.size ∧ Relr.Elf.bytes b p = c.toNat ∧ Holds b (p+1) l

theorem Holds.start : ∀ {l p}, Holds b p l → p ≤ b.size
  | [], _, h => h
  | _ :: _, _, h => Nat.le_of_lt h.1

theorem holds_append : ∀ {l p}, Holds b p (l ++ m) ↔ Holds b p l ∧ Holds b (p+l.length) m
  | [], p => by simp only [List.nil_append,Holds,List.length_nil,Nat.add_zero]
                exact ⟨fun h => ⟨h.start,h⟩,And.right⟩
  | c :: l, p => by
    simp only [List.cons_append,Holds,holds_append (l := l),List.length_cons,and_assoc]
    rw [show p+1+l.length = p+(l.length+1) by omega]

theorem Holds.end : ∀ {l p}, Holds b p l → p+l.length ≤ b.size
  | [], _, h => h
  | _ :: l, p, h => by have := Holds.end h.2.2; simp only [List.length_cons]; omega

/-- A file made of exactly these bytes. -/
def file (l : List UInt8) : ByteArray := ⟨l.toArray⟩

@[simp] theorem file_size (l : List UInt8) : (file l).size = l.length := by
  simp [file,ByteArray.size]

theorem file_byte {l : List UInt8} {p : Nat} (h : p < l.length) :
    Relr.Elf.bytes (file l) p = l[p].toNat := by
  have : p < (file l).size := by simpa using h
  simp only [Relr.Elf.bytes,this,dite_true]
  simp [file,ByteArray.get]

theorem holds_file (l : List UInt8) : Holds (file l) 0 l := by
  suffices h : ∀ m n, l = m ++ n → Holds (file l) m.length n from h [] l rfl
  intro m n e
  induction n generalizing m with
  | nil => simp [Holds,e]
  | cons c n ih =>
    have here : m.length < l.length := by simp [e]
    refine ⟨by simpa using here,?_,?_⟩
    · rw [file_byte here]; simp [e]
    · simpa using ih (m ++ [c]) (by simp [e])

theorem byte_getElem (h : i < b.size) : Relr.Elf.bytes b i = (b.data[i]'h).toNat := by
  simp [Relr.Elf.bytes,h,ByteArray.get]

theorem holds_getElem : ∀ {l p} (h : Holds b p l) (i) (hi : i < l.length),
    b.data[p+i]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi p) h.end) = l[i]
  | c :: l, p, h, 0, _ => by
    have := h.2.1
    rw [byte_getElem h.1] at this
    exact UInt8.toNat_inj.mp this
  | c :: l, p, h, i+1, hi => by
    have := holds_getElem h.2.2 i (by simpa using hi)
    simp only [List.getElem_cons_succ,← this]
    congr 1
    omega

theorem slice_holds (h : Holds b p l) : slice b p l.length = .ok (file l) := by
  have fit := h.end
  simp only [slice,fit,ite_true,file,Except.ok.injEq]
  apply ByteArray.ext
  apply Array.ext
  · have : b.data.size = b.size := rfl
    simp only [ByteArray.data_extract,Array.size_extract,List.size_toArray]; omega
  · intro i a c
    have hi : i < l.length := by simpa using c
    simp only [ByteArray.data_extract,Array.getElem_extract]
    rw [holds_getElem h i hi]
    simp

/-! Numbers -/

/-- `n` little-endian bytes. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => UInt8.ofNat (v%256) :: le n (v/256)

@[simp] theorem le_length : ∀ n v, (le n v).length = n
  | 0, _ => rfl
  | n+1, v => by simp [le,le_length n]

theorem byte_toNat (h : v < 256) : (UInt8.ofNat v).toNat = v := by simp; omega

theorem number_succ (b : ByteArray) (p n : Nat) :
    Relr.Elf.number b p (n+1) = Relr.Elf.bytes b p + 256*Relr.Elf.number b (p+1) n := by
  simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,
    List.map_map,Relr.value,Nat.add_zero]
  congr 4
  funext i
  simp only [Function.comp]
  congr 1
  omega

theorem number_le : ∀ {n v p}, Holds b p (le n v) → v < 256^n → Relr.Elf.number b p n = v
  | 0, v, p, _, h => by simp at h; simp [h,Relr.Elf.number,Relr.Store.read,Relr.value]
  | n+1, v, p, h, fit => by
    have small : v/256 < 256^n := by
      rw [Nat.pow_succ] at fit; exact Nat.div_lt_of_lt_mul (by omega)
    rw [number_succ,h.2.1,number_le h.2.2 small,byte_toNat (Nat.mod_lt _ (by omega))]
    omega

theorem field_le (h : Holds b p (le n v)) (fit : v < 256^n) : field b p n = .ok v := by
  have := h.end
  simp only [le_length] at this
  simp [field,this,number_le h fit]

/-- Numbers of the given widths in bytes, each checked to fit. -/
def record : List (Nat × Nat) → Result (List UInt8)
  | [] => .ok []
  | (n,v) :: r => do
    require (v < 256^n) s!"{v} does not fit {n} bytes"
    return le n v ++ (← record r)

theorem record_cons {r : List (Nat × Nat)} (h : record ((n,v) :: r) = .ok l) :
    v < 256^n ∧ ∃ m, record r = .ok m ∧ l = le n v ++ m := by
  simp only [record,bind_ok,require_ok,pure_ok,decide_eq_true_eq] at h
  obtain ⟨_,fit,m,rest,e⟩ := h
  exact ⟨fit,m,rest,e.symm⟩

/-- Reading back the first number of a record, and the rest of it. -/
theorem record_read {r : List (Nat × Nat)} (h : record ((n,v) :: r) = .ok l) (at_ : Holds b p l) :
    field b p n = .ok v ∧ ∃ m, record r = .ok m ∧ Holds b (p+n) m := by
  obtain ⟨fit,m,rest,rfl⟩ := record_cons h
  have := holds_append.mp at_
  exact ⟨field_le this.1 fit,m,rest,by simpa using this.2⟩

theorem record_length : ∀ {r l}, record r = .ok l → l.length = (r.map (·.1)).sum
  | [], l, h => by simp [record] at h; simp [← h]
  | (n,v) :: r, l, h => by
    obtain ⟨_,m,rest,rfl⟩ := record_cons h
    simp [record_length rest]

/-- `n` numbers of `w` bytes each. -/
def readMany (b : ByteArray) (w : Nat) : Nat → Nat → Result (List Nat)
  | 0, _ => .ok []
  | n+1, p => do return (← field b p w) :: (← readMany b w n (p+w))

theorem readMany_holds : ∀ {vs l p}, record (vs.map (w,·)) = .ok l → Holds b p l →
    readMany b w vs.length p = .ok vs
  | [], _, _, _, _ => rfl
  | v :: vs, l, p, h, at_ => by
    obtain ⟨f,m,hm,rest⟩ := record_read h at_
    simp [readMany,f,readMany_holds hm rest]

theorem many_size (w : Nat) : ∀ vs : List Nat, ((vs.map (w,·)).map (·.1)).sum = w*vs.length
  | [] => rfl
  | _ :: vs => by
    have := many_size w vs
    simp only [List.map_cons,List.sum_cons,List.length_cons,this,Nat.mul_add]
    omega

/-! Bit fields, from the lowest bit up -/

/-- Pack values with their widths in bits. -/
def pack : List (Nat × Nat) → Nat
  | [] => 0
  | (w,v) :: r => v + 2^w*pack r

def unpack : List Nat → Nat → List Nat
  | [], _ => []
  | w :: r, n => n%2^w :: unpack r (n/2^w)

def fits (r : List (Nat × Nat)) : Bool := r.all fun (w,v) => v < 2^w

@[simp] theorem fits_nil : fits [] = true := rfl

@[simp] theorem fits_cons {r : List (Nat × Nat)} :
    fits ((w,v) :: r) = true ↔ v < 2^w ∧ fits r = true := by
  simp [fits]

theorem unpack_pack : ∀ {r : List (Nat × Nat)}, fits r → unpack (r.map (·.1)) (pack r) = r.map (·.2)
  | [], _ => rfl
  | (w,v) :: r, h => by
    rw [fits_cons] at h
    have pos : 0 < 2^w := Nat.two_pow_pos w
    simp only [List.map_cons,unpack,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.1,
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h.1,Nat.zero_add]
    rw [unpack_pack (r := r) h.2]

theorem pack_lt : ∀ {r : List (Nat × Nat)}, fits r → pack r < 2^(r.map (·.1)).sum
  | [], _ => by simp [pack]
  | (w,v) :: r, h => by
    rw [fits_cons] at h
    have := pack_lt (r := r) h.2
    simp only [pack,List.map_cons,List.sum_cons,Nat.pow_add]
    calc v + 2^w*pack r < 2^w + 2^w*pack r := by omega
      _ = 2^w*(pack r+1) := by rw [Nat.mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ this

/-- Two's complement in `n` bits. -/
def twos (n : Nat) (x : Int) : Nat := if 0 ≤ x then x.toNat else (x+2^n).toNat

def untwos (n v : Nat) : Int := if v < 2^(n-1) then v else (v : Int)-2^n

def signedFits (n : Nat) (x : Int) : Bool := -2^(n-1) ≤ x && x < 2^(n-1)

theorem untwos_twos (n : Nat) (h : signedFits (n+1) x) :
    untwos (n+1) (twos (n+1) x) = x ∧ twos (n+1) x < 2^(n+1) := by
  simp only [signedFits,Nat.add_sub_cancel,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : (2 : Int)^(n+1) = 2*2^n := by rw [Int.pow_succ]; omega
  have e' : (2 : Nat)^(n+1) = 2*2^n := by rw [Nat.pow_succ]; omega
  have c : ((2^n : Nat) : Int) = 2^n := by simp
  simp only [untwos,twos,Nat.add_sub_cancel,e,e']
  rw [← c] at h ⊢
  generalize 2^n = k at *
  split <;> split <;> omega

/-! ULEB128 numbers -/

/-- `n` in `k+1` bytes of seven bits. A number may take more bytes than it
needs, which dyld accepts. -/
def wide : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat n]
  | k+1, n => UInt8.ofNat (n%128+128) :: wide k (n/128)

@[simp] theorem wide_length : ∀ k n, (wide k n).length = k+1
  | 0, _ => rfl
  | k+1, n => by simp [wide,wide_length k]

/-- As few bytes as `n` allows, at most ten. -/
def spare (n : Nat) : Nat := ((List.range 9).find? fun k => decide (n < 128^(k+1))).getD 9

def uleb (n : Nat) : List UInt8 := wide (spare n) n

def ulebFrom (b : ByteArray) : Nat → Nat → Result (Nat × Nat)
  | 0, _ => .error "a ULEB128 number is too long"
  | f+1, p =>
    if p < b.size then
      let c := Relr.Elf.bytes b p
      if c < 128 then .ok (c,p+1) else do
        let (v,q) ← ulebFrom b f (p+1)
        return (c-128+128*v,q)
    else .error "a ULEB128 number is cut short"

/-- A 64-bit number and the position after it. -/
def readUleb (b : ByteArray) (p : Nat) : Result (Nat × Nat) := do
  let (v,q) ← ulebFrom b 10 p
  require (v < 2^64) "a ULEB128 number exceeds 64 bits"
  return (v,q)

theorem ulebFrom_wide : ∀ {k f n p}, Holds b p (wide k n) → n < 128^(k+1) → k < f →
    ulebFrom b f p = .ok (n,p+k+1)
  | 0, f+1, n, p, h, fit, _ => by
    have : n < 128 := by simpa using fit
    have small := h.2.1
    rw [byte_toNat (by omega)] at small
    simp [ulebFrom,h.1,small,this]
  | k+1, f+1, n, p, h, fit, le_ => by
    have less : n/128 < 128^(k+1) := by
      rw [Nat.pow_succ] at fit; exact Nat.div_lt_of_lt_mul (by omega)
    have byte := h.2.1
    rw [byte_toNat (by omega)] at byte
    have rest := ulebFrom_wide (f := f) h.2.2 less (by omega)
    simp only [ulebFrom,h.1,byte,ite_true,show ¬ n%128+128 < 128 by omega,ite_false,rest,bind_ok,
      pure_ok,Except.ok.injEq]
    exact ⟨_,rfl,by simp; omega⟩

theorem readUleb_wide (h : Holds b p (wide k n)) (fit : n < 128^(k+1)) (short : k < 10)
    (bound : n < 2^64) : readUleb b p = .ok (n,p+k+1) := by
  simp only [readUleb,ulebFrom_wide h fit short,bind_ok,require_ok,pure_ok,Except.ok.injEq]
  exact ⟨_,rfl,(),by simpa using bound,rfl⟩

theorem spare_fits (h : n < 2^64) : n < 128^(spare n+1) ∧ spare n < 10 := by
  unfold spare
  cases e : (List.range 9).find? fun k => decide (n < 128^(k+1)) with
  | none => simp; omega
  | some k =>
    have a := List.find?_some e
    have c := List.mem_of_find?_eq_some e
    simp only [decide_eq_true_eq,List.mem_range] at a c
    simp only [Option.getD_some]
    exact ⟨a,by omega⟩

theorem readUleb_uleb (h : Holds b p (uleb n)) (bound : n < 2^64) :
    readUleb b p = .ok (n,p+(uleb n).length) := by
  have ⟨fit,short⟩ := spare_fits bound
  simpa [uleb,Nat.add_assoc] using readUleb_wide h fit short bound

/-! Names, which are bytes up to a NUL -/

def spelled (l : List UInt8) : String := spell (file l)

/-- The bytes of a name that can be stored. -/
def nameBytes (s : String) : Result (List UInt8) := do
  require ((letters s).all fun c => 0 < c && c < 256) s!"the name {s} cannot be stored"
  return (plain s).data.toList

theorem nameBytes_ok (h : nameBytes s = .ok l) : spelled l = s ∧ ∀ c ∈ l, c ≠ 0 := by
  simp only [nameBytes,bind_ok,require_ok,pure_ok,List.all_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨_,ok,rfl⟩ := h
  constructor
  · have same : (letters s).map (UInt8.toNat ∘ Nat.toUInt8) = letters s := by
      conv => rhs; rw [← List.map_id (letters s)]
      exact List.map_congr_left fun c hc => byte_toNat (ok c hc).2
    have text : ofLetters (letters s) = s := by simp [ofLetters,letters,Function.comp_def]
    simp only [spelled,spell,file,plain,Array.toList_map,List.map_map]
    exact (congrArg ofLetters same).trans text
  · intro c hc
    simp only [plain,Array.toList_map,List.mem_map] at hc
    obtain ⟨x,hx,rfl⟩ := hc
    intro e
    have := ok x hx
    have small : x.toUInt8.toNat = x := byte_toNat this.2
    rw [e] at small
    simp at small
    omega

/-- The bytes before the next NUL, and the position after it. -/
def readName (b : ByteArray) (p : Nat) (before : List UInt8 := []) : Result (List UInt8 × Nat) :=
  if h : p < b.size then
    let c := b.get p h
    if c = 0 then .ok (before.reverse,p+1) else readName b (p+1) (c :: before)
  else .error "a name has no end"
termination_by b.size-p

theorem readName_holds : ∀ {l p before}, Holds b p (l ++ [0]) → (∀ c ∈ l, c ≠ 0) →
    readName b p before = .ok (before.reverse ++ l,p+l.length+1)
  | [], p, before, h, _ => by
    have byte := h.2.1
    have size := h.1
    simp only [Relr.Elf.bytes,size,dite_true] at byte
    have : b.get p size = 0 := UInt8.toNat_inj.mp byte
    rw [readName]
    simp [size,this]
  | c :: l, p, before, h, clean => by
    have byte := h.2.1
    have size := h.1
    simp only [Relr.Elf.bytes,size,dite_true] at byte
    have e : b.get p size = c := UInt8.toNat_inj.mp byte
    have := readName_holds (before := c :: before) h.2.2 fun x hx => clean x (by simp [hx])
    rw [readName]
    simp only [size,dite_true,e,clean c (by simp),ite_false,this]
    simp; omega

/-! Changing a file in place -/

/-- Overwrite the bytes at `p`, which must exist. -/
def put (b : ByteArray) (p : Nat) : List UInt8 → ByteArray
  | [] => b
  | c :: l => put (b.set! p c) (p+1) l

theorem set_size (b : ByteArray) (p : Nat) (c : UInt8) : (b.set! p c).size = b.size := by
  simp only [ByteArray.set!,ByteArray.size,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds]

theorem set_bytes (b : ByteArray) (p q : Nat) (c : UInt8) (h : p < b.size) :
    Relr.Elf.bytes (b.set! p c) q = if q = p then c.toNat else Relr.Elf.bytes b q := by
  have : p < b.data.size := h
  unfold Relr.Elf.bytes
  simp only [set_size]
  by_cases e : q = p
  · subst e; simp [h,ByteArray.get,ByteArray.set!]
  · by_cases k : q < b.size
    · simp only [k,dite_true,e,ite_false,ByteArray.get,ByteArray.set!]
      exact congrArg _ (Array.getElem_setIfInBounds_ne (by exact k) (Ne.symm e))
    · simp [k,e]

@[simp] theorem put_size : ∀ (l) (b : ByteArray) (p), (put b p l).size = b.size
  | [], _, _ => rfl
  | c :: l, b, p => by rw [put,put_size l,set_size]

/-- Bytes outside the range stay as they were. -/
theorem put_other : ∀ {l p} {b : ByteArray}, p+l.length ≤ b.size → q < p ∨ p+l.length ≤ q →
    Relr.Elf.bytes (put b p l) q = Relr.Elf.bytes b q
  | [], _, _, _, _ => rfl
  | c :: l, p, b, fit, out => by
    simp only [List.length_cons] at fit out
    rw [put,put_other (by rw [set_size]; omega) (by omega),set_bytes _ _ _ _ (by omega),
      ite_eq_right (by omega)]

theorem holds_congr : ∀ {l p}, b.size = a.size →
    (∀ q, p ≤ q → q < p+l.length → Relr.Elf.bytes b q = Relr.Elf.bytes a q) →
    Holds a p l → Holds b p l
  | [], _, e, _, h => by simpa [Holds,e] using h
  | c :: l, p, e, same, h => by
    simp only [List.length_cons] at same
    exact ⟨e ▸ h.1,by rw [same p (by omega) (by omega)]; exact h.2.1,
      holds_congr e (fun q a b => same q (by omega) (by omega)) h.2.2⟩

theorem holds_put : ∀ {l p} {b : ByteArray}, p+l.length ≤ b.size → Holds (put b p l) p l
  | [], _, _, h => by simpa [Holds,put] using h
  | c :: l, p, b, fit => by
    simp only [List.length_cons] at fit
    refine ⟨by simp; omega,?_,?_⟩
    · rw [put,put_other (by rw [set_size]; omega) (by omega),set_bytes _ _ _ _ (by omega)]; simp
    · exact holds_put (b := b.set! p c) (by rw [set_size]; omega)

/-- Bytes to store at a position. -/
structure Write where
  position : Nat
  bytes : List UInt8
  deriving Inhabited

/-- Whether the writes come in order, apart from each other, and end by `size`. -/
def apart (size : Nat) : List Write → Bool
  | [] => true
  | [w] => w.position+w.bytes.length ≤ size
  | w :: x :: r => w.position+w.bytes.length ≤ x.position && apart size (x :: r)

def putAll (b : ByteArray) (r : List Write) : ByteArray :=
  r.foldl (fun b w => put b w.position w.bytes) b

theorem apart_tail (h : apart size (w :: r)) :
    apart size r ∧ w.position+w.bytes.length ≤ size ∧
    ∀ x ∈ r, w.position+w.bytes.length ≤ x.position := by
  induction r generalizing w with
  | nil => simpa [apart] using h
  | cons y r ih =>
    simp only [apart,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,b,c⟩ := ih h.2
    refine ⟨h.2,by omega,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · have := c x hx; omega

/-- Writes leave a file's length, and every byte that none of them covers. -/
theorem putAll_other : ∀ {r} {b : ByteArray}, apart b.size r →
    (putAll b r).size = b.size ∧ ∀ q, (∀ w ∈ r, q < w.position ∨ w.position+w.bytes.length ≤ q) →
      Relr.Elf.bytes (putAll b r) q = Relr.Elf.bytes b q
  | [], _, _ => ⟨rfl,fun _ _ => rfl⟩
  | w :: r, b, h => by
    obtain ⟨rest,fit,_⟩ := apart_tail h
    have ⟨s,o⟩ := putAll_other (r := r) (b := put b w.position w.bytes) (by simpa using rest)
    refine ⟨by simpa [putAll] using s,fun q out => ?_⟩
    have := o q fun x hx => out x (by simp [hx])
    rw [show putAll b (w :: r) = putAll (put b w.position w.bytes) r from rfl,this,
      put_other fit (out w (by simp))]

theorem putAll_holds : ∀ {r} {b : ByteArray}, apart b.size r →
    ∀ w ∈ r, Holds (putAll b r) w.position w.bytes
  | w :: r, b, h, x, hx => by
    obtain ⟨rest,fit,later⟩ := apart_tail h
    have rest : apart (put b w.position w.bytes).size r := by simpa using rest
    rw [show putAll b (w :: r) = putAll (put b w.position w.bytes) r from rfl]
    rcases List.mem_cons.mp hx with rfl | hx
    · have ⟨s,o⟩ := putAll_other rest
      refine holds_congr s (fun q _ _ => o q fun y hy => ?_) (holds_put fit)
      have := later y hy
      omega
    · exact putAll_holds rest x hx

end MachoLink.Tables
