import PeLinkRead
import PeLinkTablesMemory

/-! The object that Bald makes for merged resources, byte for byte, and what it says to a linker. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Wrapped
open CoreLink PeLink.Tables Relr

/-! ## Bytes at a place -/

/-- The bytes from `p` on begin with `x`. -/
def At (l : List UInt8) (p : Nat) (x : List UInt8) : Prop := ∃ post, l.drop p = x ++ post

theorem At.left {l : List UInt8} {p : Nat} {x y : List UInt8} (h : At l p (x ++ y)) : At l p x := by
  obtain ⟨post,h⟩ := h
  exact ⟨y ++ post,by rw [h,List.append_assoc]⟩

theorem At.right {l : List UInt8} {p : Nat} {x y : List UInt8} (h : At l p (x ++ y)) : At l (p+x.length) y := by
  obtain ⟨post,h⟩ := h
  exact ⟨post,by rw [← List.drop_drop,h,List.append_assoc,List.drop_left]⟩

theorem At.behind (x y : List UInt8) {p : Nat} {z : List UInt8} (h : At y p z) : At (x ++ y) (x.length+p) z := by
  obtain ⟨post,h⟩ := h
  exact ⟨post,by rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Nat.add_sub_cancel_left,h]⟩

theorem At.room {l : List UInt8} {p : Nat} {x : List UInt8} (h : At l p x) (some_ : x ≠ []) : p+x.length ≤ l.length := by
  obtain ⟨post,h⟩ := h
  have := congrArg List.length h
  rw [List.length_drop,List.length_append] at this
  have := List.length_pos_iff.mpr some_
  omega

variable {b : ByteArray}

theorem slice_at {p : Nat} {x : List UInt8} (h : At b.data.toList p x) (some_ : x ≠ []) : slice b p x.length = .ok ⟨x.toArray⟩ := by
  have room : p+x.length ≤ b.size := h.room some_
  obtain ⟨post,h⟩ := h
  unfold slice
  rw [ite_eq_left_iff.mpr fun n => absurd room n]
  congr 1
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract,Array.toList_extract]
  simp only [List.extract_eq_take_drop,h]
  rw [Nat.add_sub_cancel_left,List.take_left]

private theorem number_step (b : ByteArray) (p n : Nat) : Elf.number b p (n+1) = Elf.bytes b p+256*Elf.number b (p+1) n := by
  simp [Elf.number,Store.read,List.range_succ_eq_map,Relr.value,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

private theorem byte_at {p : Nat} {c : UInt8} {x : List UInt8} (h : b.data.toList.drop p = c :: x) : Elf.bytes b p = c.toNat := by
  have lt : p < b.data.toList.length := by
    refine Nat.lt_of_not_le fun ge => ?_
    rw [List.drop_eq_nil_of_le ge] at h; cases h
  have is : b.data.toList[p] = c := by
    have := List.drop_eq_getElem_cons lt
    rw [h] at this; exact (List.cons.inj this).1.symm
  unfold Elf.bytes
  have : p < b.size := lt
  simp only [this,dite_true]
  rw [← is]; rfl

theorem number_at : ∀ {n p v : Nat}, At b.data.toList p (leBytes n v) → v < 256^n → Elf.number b p n = v
  | 0, _, v, _, small => by simp at small; simp [Elf.number,Store.read,Relr.value,small]
  | n+1, p, v, ⟨post,h⟩, small => by
    rw [leBytes,List.cons_append] at h
    have rest : At b.data.toList (p+1) (leBytes n (v/256)) := ⟨post,by rw [← List.drop_drop,h]; rfl⟩
    rw [number_step,byte_at h,number_at rest (by rw [Nat.pow_succ] at small; exact Nat.div_lt_of_lt_mul (by omega))]
    simp
    omega

theorem field_at {n p v : Nat} (h : At b.data.toList p (leBytes n v)) (small : v < 256^n) (pos : 0 < n) : field b p n = .ok v := by
  unfold field
  have : p+(leBytes n v).length ≤ b.size := h.room (by intro e; have := congrArg List.length e; simp at this; omega)
  rw [leBytes_length] at this
  rw [ite_eq_left_iff.mpr fun n => absurd this n,number_at h small]

/-! ## The object -/

/-- One relocation of the tree. -/
def record (kind a : Nat) : List UInt8 := leBytes 4 a ++ (leBytes 4 0 ++ leBytes 2 kind)

def symbolRow (name : List UInt8) (value sect : Nat) : List UInt8 :=
  name ++ (leBytes 4 value ++ (leBytes 2 sect ++ (leBytes 2 0 ++ leBytes 2 3)))

def rsrc : List UInt8 := [0x2e,0x72,0x73,0x72,0x63,0,0,0]
def anchor : List UInt8 := [0x24,0x52,0x30,0x30,0x30,0x30,0x30,0x30]
def features : List UInt8 := [0x40,0x66,0x65,0x61,0x74,0x2e,0x30,0x30]

/-- IMAGE_FILE_MACHINE_*. -/
def code : Machine → Nat
  | .i386 => 0x14c
  | .x64 => 0x8664
  | .arm64 => 0xaa64

/-- The two headers, for `size` bytes of data and `count` relocations. -/
def headers (m : Machine) (stamp size count : Nat) : List UInt8 :=
  leBytes 2 (code m) ++ (leBytes 2 1 ++ (leBytes 4 stamp ++ (leBytes 4 (60+size+10*count) ++ (leBytes 4 (if m = .i386 then 2 else 1) ++ (leBytes 4 0 ++
  (rsrc ++ (leBytes 4 0 ++ (leBytes 4 0 ++ (leBytes 4 size ++ (leBytes 4 60 ++ (leBytes 4 (60+size) ++ (leBytes 4 0 ++ (leBytes 2 count ++
  (leBytes 2 0 ++ leBytes 4 0x40400040))))))))))))))

/-- The relocation type for the address in the image. -/
def kind : Machine → Nat
  | .arm64 => 2
  | .i386 => 7
  | .x64 => 3

/-- What comes behind the relocations. -/
def tail (m : Machine) : List UInt8 :=
  symbolRow anchor 0 1 ++ ((if m = .i386 then symbolRow features 0x11 0xffff else []) ++ leBytes 4 4)

/-- **All bytes of the object** for a tree `data` with relocations at `places`. -/
def wrapped (m : Machine) (stamp : Nat) (data : List UInt8) (places : List Nat) : List UInt8 :=
  headers m stamp data.length places.length ++ (data ++ (places.flatMap (record (kind m)) ++ tail m))

/-! ## What the Lean linker reads -/

private theorem req {p : Bool} {reason : String} (h : p = true) : require p reason = .ok () := require_ok.mpr h

private theorem list_loop (b : ByteArray) : ∀ (n i : Nat) (r : List UInt8), b.size-i = n → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    unfold ByteArray.toList.loop
    rw [ite_eq_right_iff.mpr fun lt => by omega,List.drop_eq_nil_of_le (by change b.data.size ≤ i; change b.data.size-i = 0 at h; omega),List.append_nil]
  | succ n ih =>
    intro i r h
    unfold ByteArray.toList.loop
    have lt : i < b.data.toList.length := by change i < b.data.size; change b.data.size-i = n+1 at h; omega
    rw [ite_eq_left_iff.mpr fun ge => absurd (show i < b.size from lt) ge,ih _ _ (by omega),List.drop_eq_getElem_cons lt]
    have : b.get! i = b.data.toList[i] := by
      have lt : i < b.data.size := lt
      show b.data[i]! = b.data[i]
      exact getElem!_pos b.data i lt
    simp [this]

theorem list_data (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList; rw [list_loop b _ 0 [] rfl]; simp

/-- What is read of the object. -/
def sectionOf (m : Machine) (data : List UInt8) (places : List Nat) : Section where
  name := ".rsrc"
  flags := 0x40000040
  align := some 8
  size := data.length
  data := ⟨data.toArray⟩
  fixups := (places.map fun a => { offset := a, kind := kind m, target := 0 }).toArray
  comdat := none

def symbolsOf (m : Machine) : Array Symbol :=
  #[⟨"$R000000",.inside 0,0,3,false,none⟩] ++ if m = .i386 then #[⟨"@feat.00",.absolute,0x11,3,false,none⟩] else #[]

def objectOf (path : String) (m : Machine) (data : List UInt8) (places : List Nat) : ObjectFile where
  path
  machine := some m
  sections := #[sectionOf m data places]
  symbols := symbolsOf m
  directives := []
  features := if m = .i386 then 0x11 else 0
  handlers := #[]

section
variable {m : Machine} {stamp : Nat} {data : List UInt8} {places : List Nat} (is : b.data.toList = wrapped m stamp data places)
  (total : 60+data.length+10*places.length < 2^32) (few : places.length < 2^16) (inside : ∀ a ∈ places, a ≤ data.length)

private theorem headers_length : (headers m stamp size count).length = 60 := by simp [headers,rsrc]

include is
private theorem size_is : b.size = 60+data.length+10*places.length+(tail m).length := by
  have := congrArg List.length is
  change b.size = _ at this
  rw [this,wrapped]
  simp only [List.length_append,headers_length]
  rw [flatMap_length (n := 10) (fun x _ => by simp [record])]
  omega

private theorem in_headers {p : Nat} {x : List UInt8} (h : At (headers m stamp data.length places.length) p x) : At b.data.toList p x := by
  rw [is]
  obtain ⟨post,h⟩ := h
  by_cases le : p ≤ (headers m stamp data.length places.length).length
  · exact ⟨post ++ _,by rw [wrapped,List.drop_append_of_le_length le,h,List.append_assoc]⟩
  · rw [List.drop_eq_nil_of_le (by omega)] at h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨_,rfl⟩

private theorem not_big : anonymous b = false := by
  have h : (b.extract 0 4).toList = b.data.toList.take 4 := by
    rw [list_data,ByteArray.data_extract,Array.toList_extract]; simp [List.extract_eq_take_drop]
  unfold anonymous
  rw [h,is]
  cases m <;> rfl

include total few
theorem header_is : header b = .ok ⟨some m,1,20,60+data.length+10*places.length,if m = .i386 then 2 else 1,18⟩ := by
  have big : isBig b = false := by unfold isBig; rw [not_big is]; rfl
  have f : ∀ {p n v : Nat}, At (headers m stamp data.length places.length) p (leBytes n v) → v < 256^n → 0 < n → field b p n = .ok v :=
    fun h => field_at (in_headers is h)
  have size := size_is is
  have tail_ : (if m = .i386 then 2 else 1)*18 ≤ (tail m).length := by cases m <;> decide
  unfold header
  rw [big]
  simp only [Bool.false_eq_true,ite_false,
    f (p := 0) (n := 2) (v := code m) ⟨_,rfl⟩ (by cases m <;> decide) (by omega),
    f (p := 2) (n := 2) (v := 1) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 16) (n := 2) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 8) (n := 4) (v := 60+data.length+10*places.length) ⟨_,rfl⟩ (by omega) (by omega),
    f (p := 12) (n := 4) (v := if m = .i386 then 2 else 1) ⟨_,rfl⟩ (by split <;> decide) (by omega),
    bind,Except.bind,pure,Except.pure]
  have word : (code m == 0) = false := by cases m <;> rfl
  have machine : machineOf (code m) = .ok m := by cases m <;> rfl
  have one : (if m = .i386 then 2 else 1 : Nat) ≤ 2 := by split <;> omega
  rw [word]
  simp only [Bool.false_eq_true,ite_false,machine,Functor.map,Except.map]
  rw [req (by simp; omega),req (by simp; omega),req (by simp; omega)]

/-! The section -/

omit total few in
private theorem name_is : sectionName b ⟨some m,1,20,60+data.length+10*places.length,if m = .i386 then 2 else 1,18⟩ 20 = .ok ".rsrc" := by
  have raw : slice b 20 8 = .ok ⟨rsrc.toArray⟩ := slice_at (in_headers is (p := 20) (x := rsrc) ⟨_,rfl⟩) (by simp [rsrc])
  unfold sectionName shortName
  rw [raw]
  simp only [bind,Except.bind,pure,Except.pure]
  have : spell (ByteArray.extract ⟨rsrc.toArray⟩ 0 (findZero ⟨rsrc.toArray⟩ 0 8)) = ".rsrc" := by decide +kernel
  rw [this]
  rfl

omit total few in
private theorem record_at {k : Nat} {a : Nat} (h : places[k]? = some a) : At b.data.toList (60+data.length+10*k) (record (kind m) a) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have here : At (places.flatMap (record (kind m)) ++ tail m) (10*k) (record (kind m) places[k]) := by
    have len : ((places.take k).flatMap (record (kind m))).length = 10*k := by
      rw [flatMap_length (n := 10) (fun x _ => by simp [record]),List.length_take,Nat.min_eq_left (by omega)]
    refine ⟨(places.drop (k+1)).flatMap (record (kind m)) ++ tail m,?_⟩
    conv => lhs; rw [← List.take_append_drop k places,List.drop_eq_getElem_cons lt]
    rw [List.flatMap_append,List.append_assoc,← len,List.drop_left,List.flatMap_cons,List.append_assoc]
  have := (here.behind data _).behind (headers m stamp data.length places.length) _
  rw [headers_length] at this
  rw [is,wrapped]
  simpa [Nat.add_assoc] using this

include inside
omit few in
private theorem fixups_are : ∀ (k : Nat) (done : Array Fixup), k ≤ places.length →
    (List.range' (places.length-k) k).foldlM (fun done k => addFixup b (some m) done (60+data.length+10*k)) done =
      .ok (done ++ ((places.drop (places.length-k)).map fun a => ({ offset := a, kind := kind m, target := 0 } : Fixup)).toArray)
  | 0, done, _ => by simp [pure,Except.pure]
  | k+1, done, le => by
    have lt : places.length-(k+1) < places.length := by omega
    have r := record_at is (List.getElem?_eq_getElem lt)
    have small := inside _ (List.getElem_mem lt)
    have at0 := field_at r.left (by omega) (by omega)
    have r := r.right
    rw [leBytes_length] at r
    have at4 := field_at r.left (by decide) (by omega)
    have r := r.right
    rw [leBytes_length] at r
    have at8 := field_at r (by cases m <;> decide) (by omega)
    rw [List.range'_succ,List.foldlM_cons]
    have pair : ((some m == some Machine.x64) && (kind m == 15)) = false := by cases m <;> rfl
    have step : addFixup b (some m) done (60+data.length+10*(places.length-(k+1))) = .ok (done.push { offset := places[places.length-(k+1)], kind := kind m, target := 0 }) := by
      unfold addFixup
      rw [at0,at4,at8]
      simp only [bind,Except.bind,pure,Except.pure,pair,Bool.false_eq_true,ite_false]
    rw [step]
    simp only [bind,Except.bind]
    rw [show places.length-(k+1)+1 = places.length-k by omega,fixups_are k _ (by omega),List.drop_eq_getElem_cons lt,
      show places.length-(k+1)+1 = places.length-k by omega]
    simp

/-- The section that holds the tree, with its relocations. -/
theorem section_is (some_ : data ≠ []) : sectionAt b ⟨some m,1,20,60+data.length+10*places.length,if m = .i386 then 2 else 1,18⟩ 0 = .ok (sectionOf m data places) := by
  have f : ∀ {p n v : Nat}, At (headers m stamp data.length places.length) p (leBytes n v) → v < 256^n → 0 < n → field b p n = .ok v :=
    fun h => field_at (in_headers is h)
  have size := size_is is
  have body : slice b 60 data.length = .ok ⟨data.toArray⟩ := by
    refine slice_at ?_ some_
    have : At (data ++ (places.flatMap (record (kind m)) ++ tail m)) 0 data := ⟨_,rfl⟩
    have := this.behind (headers m stamp data.length places.length) _
    rw [headers_length] at this
    rw [is,wrapped]
    exact this
  unfold sectionAt
  simp only [Nat.mul_zero,Nat.add_zero,name_is is,label]
  unfold relocations
  simp only [Nat.reduceAdd,
    f (p := 56) (n := 4) (v := 0x40400040) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 32) (n := 4) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 36) (n := 4) (v := data.length) ⟨_,rfl⟩ (by omega) (by omega),
    f (p := 40) (n := 4) (v := 60) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 28) (n := 4) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 44) (n := 4) (v := 60+data.length) ⟨_,rfl⟩ (by omega) (by omega),
    f (p := 52) (n := 2) (v := places.length) ⟨_,rfl⟩ (by omega) (by omega),
    bind,Except.bind,pure,Except.pure]
  have big : hasFlag 1077936192 16777216 = false := by decide
  have zero : (hasFlag 1077936192 128 || (60 : Nat) == 0) = false := by decide
  have al : alignment 1077936192 = .ok (some 8) := by rfl
  have all := fixups_are is total inside places.length #[] (Nat.le_refl _)
  rw [Nat.sub_self,List.drop_zero,← List.range_eq_range'] at all
  have most : (places.length == 0 || 60+data.length != 0 && decide (60+data.length+10*places.length ≤ b.size)) = true := by simp; omega
  rw [req (by decide),zero,big]
  simp only [Bool.false_eq_true,ite_false,body]
  rw [req most]
  have run : Array.foldlM (fun x y => addFixup b (some m) x (60+data.length+10*y)) (Array.mkEmpty places.length) (Array.range places.length) = .ok
      (places.map fun a => ({ offset := a, kind := kind m, target := 0 } : Fixup)).toArray := by
    rw [← Array.foldlM_toList,Array.toList_range]
    simpa using all
  simp only [run,al]
  rfl

/-! The symbols -/

omit total few inside in
private theorem in_tail {p : Nat} {x : List UInt8} (h : At (tail m) p x) : At b.data.toList (60+data.length+10*places.length+p) x := by
  have := (h.behind (places.flatMap (record (kind m))) _).behind data _
  have := this.behind (headers m stamp data.length places.length) _
  rw [headers_length,flatMap_length (n := 10) (fun x _ => by simp [record])] at this
  rw [is,wrapped]
  simpa [Nat.add_assoc] using this

omit total few inside in
private theorem row_first : rowAt b ⟨some m,1,20,60+data.length+10*places.length,if m = .i386 then 2 else 1,18⟩ 0 = .ok ⟨0,"$R000000",0,1,0,3,0⟩ := by
  have f : ∀ {p n v : Nat}, At (tail m) p (leBytes n v) → v < 256^n → 0 < n → field b (60+data.length+10*places.length+p) n = .ok v :=
    fun h => field_at (in_tail is h)
  have raw : slice b (60+data.length+10*places.length) 8 = .ok ⟨anchor.toArray⟩ := slice_at (in_tail is (p := 0) (x := anchor) ⟨_,rfl⟩) (by simp [anchor])
  have start := f (p := 0) (n := 4) (v := 0x30305224) ⟨_,rfl⟩ (by decide) (by omega)
  rw [Nat.add_zero] at start
  unfold rowAt shortName Header.row
  simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_self,raw,start,
    f (p := 8) (n := 4) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 12) (n := 2) (v := 1) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 14) (n := 2) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 16) (n := 1) (v := 3) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 17) (n := 1) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    bind,Except.bind,pure,Except.pure]
  have : spell (ByteArray.extract ⟨anchor.toArray⟩ 0 (findZero ⟨anchor.toArray⟩ 0 8)) = "$R000000" := by decide +kernel
  rw [this]
  rfl

omit total few inside in
private theorem row_second (i386 : m = .i386) : rowAt b ⟨some m,1,20,60+data.length+10*places.length,if m = .i386 then 2 else 1,18⟩ 1 = .ok ⟨1,"@feat.00",0x11,-1,0,3,0⟩ := by
  subst i386
  have f : ∀ {p n v : Nat}, At (tail .i386) p (leBytes n v) → v < 256^n → 0 < n → field b (60+data.length+10*places.length+p) n = .ok v :=
    fun h => field_at (in_tail is h)
  have raw : slice b (60+data.length+10*places.length+18) 8 = .ok ⟨features.toArray⟩ := slice_at (in_tail is (p := 18) (x := features) ⟨_,rfl⟩) (by simp [features])
  have start := f (p := 18) (n := 4) (v := 0x61656640) ⟨_,rfl⟩ (by decide) (by omega)
  unfold rowAt shortName Header.row
  simp only [Nat.one_mul,Nat.sub_self,Nat.add_assoc,Nat.reduceAdd] at raw start f ⊢
  simp only [raw,start,
    f (p := 26) (n := 4) (v := 0x11) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 30) (n := 2) (v := 0xffff) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 32) (n := 2) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 34) (n := 1) (v := 3) ⟨_,rfl⟩ (by decide) (by omega),
    f (p := 35) (n := 1) (v := 0) ⟨_,rfl⟩ (by decide) (by omega),
    bind,Except.bind,pure,Except.pure]
  have : spell (ByteArray.extract ⟨features.toArray⟩ 0 (findZero ⟨features.toArray⟩ 0 8)) = "@feat.00" := by decide +kernel
  rw [this]
  rfl

private def rowsOf (m : Machine) : Array Row :=
  #[⟨0,"$R000000",0,1,0,3,0⟩] ++ if m = .i386 then #[⟨1,"@feat.00",0x11,-1,0,3,0⟩] else #[]

omit total few inside in
private theorem rows_are : rowsFrom b ⟨some m,1,20,60+data.length+10*places.length,if m = .i386 then 2 else 1,18⟩ 0
    (Array.mkEmpty (if m = .i386 then 2 else 1)) = .ok (rowsOf m) := by
  unfold rowsFrom
  rw [ite_eq_left_iff.mpr fun h => absurd (show 0 < if m = .i386 then 2 else 1 by split <;> omega) h,row_first is]
  by_cases i386 : m = .i386
  · have second := row_second is i386
    subst i386
    simp only [label,Except.mapError,bind,Except.bind,ite_true] at second ⊢
    rw [req (by decide)]
    dsimp only
    unfold rowsFrom
    simp only [Nat.zero_add,Nat.add_zero,Nat.reduceLT,ite_true,second,label,Except.mapError,bind,Except.bind]
    rw [req (by decide)]
    dsimp only
    unfold rowsFrom
    simp [rowsOf]
  · simp only [i386,ite_false,label,Except.mapError,bind,Except.bind]
    rw [req (by decide)]
    dsimp only
    unfold rowsFrom
    simp [rowsOf,i386]

private def headOf (m : Machine) (table : Nat) : Header := ⟨some m,1,20,table,if m = .i386 then 2 else 1,18⟩

omit is total few inside in
private theorem numbers_are (m : Machine) (table : Nat) : numbering (headOf m table) (rowsOf m) = if m = .i386 then #[0,1] else #[0] := by
  cases m <;> rfl

omit is total few inside in
private theorem comdats_are (table : Nat) : (Array.range (rowsOf m).size).foldlM (addComdat b (headOf m table) #[sectionOf m data places] (rowsOf m)) (Array.replicate 1 none) =
    .ok (Array.replicate 1 none) := by
  have flag : hasFlag (sectionOf m data places).flags 0x1000 = false := by change hasFlag 0x40000040 0x1000 = false; decide
  have one : ∀ done, addComdat b (headOf m table) #[sectionOf m data places] (rowsOf m) done 0 = .ok done := by
    intro done
    have : (rowsOf m)[0]! = ⟨0,"$R000000",0,1,0,3,0⟩ := by cases m <;> rfl
    unfold addComdat
    simp only [this]
    simp [flag,pure,Except.pure]
  have two : m = .i386 → ∀ done, addComdat b (headOf m table) #[sectionOf m data places] (rowsOf m) done 1 = .ok done := by
    rintro rfl done
    have : (rowsOf .i386)[1]! = ⟨1,"@feat.00",0x11,-1,0,3,0⟩ := by rfl
    unfold addComdat
    simp only [this]
    simp [pure,Except.pure]
  rw [← Array.foldlM_toList,Array.toList_range]
  by_cases i386 : m = .i386
  · have size : (rowsOf m).size = 2 := by rw [i386]; rfl
    rw [size]
    simp [List.range_succ,one,two i386,bind,Except.bind,pure,Except.pure]
  · have size : (rowsOf m).size = 1 := by simp [rowsOf,i386]
    rw [size]
    simp [List.range_succ,one,bind,Except.bind,pure,Except.pure]

omit is total few inside in
private theorem symbols_are (table : Nat) (slots : Array Nat) : (Array.range (rowsOf m).size).mapM (symbolAt b (headOf m table) (rowsOf m)
    (numbering (headOf m table) (rowsOf m)) slots) = .ok (symbolsOf m) := by
  rw [Array.mapM_eq_mapM_toList,Array.toList_range]
  cases m <;>
    simp [rowsOf,symbolsOf,List.range_succ,symbolAt,locate,Row.declares,label,headOf,bind,Except.bind,pure,Except.pure,Functor.map,Except.map,Except.mapError]

omit is total few inside in
private theorem sections_are (table : Nat) : (Array.range 1).mapM (finishSection #[sectionOf m data places] (rowsOf m) (numbering (headOf m table) (rowsOf m)) (Array.replicate 1 none)) =
    .ok #[sectionOf m data places] := by
  have zero : symbolOf (rowsOf m) (numbering (headOf m table) (rowsOf m)) 0 = .ok 0 := by
    rw [numbers_are]; cases m <;> simp [symbolOf,rowsOf]
  have all : ∀ ps : List Nat, (ps.map fun a => ({ offset := a, kind := kind m, target := 0 } : Fixup)).mapM (fun f => do
      let t ← symbolOf (rowsOf m) (numbering (headOf m table) (rowsOf m)) f.target
      pure ({ f with target := t } : Fixup)) = .ok (ps.map fun a => ({ offset := a, kind := kind m, target := 0 } : Fixup)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      rw [List.map_cons,List.mapM_cons]
      simp only [zero,bind,Except.bind,pure,Except.pure] at ih ⊢
      rw [ih]
  have one : finishSection #[sectionOf m data places] (rowsOf m) (numbering (headOf m table) (rowsOf m)) (Array.replicate 1 none) 0 = .ok (sectionOf m data places) := by
    unfold finishSection
    have : (#[sectionOf m data places] : Array Section)[0]! = sectionOf m data places := rfl
    simp only [this]
    rw [Array.mapM_eq_mapM_toList]
    have := all places
    simp only [bind,Except.bind,pure,Except.pure] at this
    simp only [sectionOf,label,bind,Except.bind,pure,Except.pure,this,Functor.map,Except.map]
    rfl
  rw [Array.mapM_eq_mapM_toList,Array.toList_range]
  rw [show List.range 1 = [0] by rfl,List.mapM_cons,one]
  rfl

omit is total few inside in
private theorem handlers_are (numbers : Array Nat) : handlersOf #[sectionOf m data places] (rowsOf m) numbers = .ok #[] := by
  have : (#[sectionOf m data places] : Array Section).filter (·.name == ".sxdata") = #[] := by simp [sectionOf]
  unfold handlersOf
  rw [this]
  simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

omit is total few in
private theorem checked (path : String) : (objectOf path m data places).check = true := by
  have some_ : 0 < (symbolsOf m).size := by cases m <;> decide
  unfold ObjectFile.check
  simp only [Bool.and_eq_true,Array.all_eq_true']
  refine ⟨?_,?_⟩
  · intro s mem
    obtain rfl : s = sectionOf m data places := by simpa [objectOf] using mem
    refine ⟨⟨by simp [sectionOf,ByteArray.size],rfl⟩,?_⟩
    intro f mem
    obtain ⟨a,ha,rfl⟩ : ∃ a ∈ places, ({ offset := a, kind := kind m, target := 0 } : Fixup) = f := by simpa [sectionOf] using mem
    have := inside a ha
    simp [objectOf,some_,sectionOf,ByteArray.size,this]
  · cases m <;> simp [objectOf,symbolsOf]

/-- **The Lean linker reads the object as the tree with its relocations.** -/
theorem wrapped_reads (path : String) (some_ : data ≠ []) : readObject path b = .ok (objectOf path m data places) := by
  have found : (Array.range 1).mapM (sectionAt b (headOf m (60+data.length+10*places.length))) = .ok #[sectionOf m data places] := by
    rw [Array.mapM_eq_mapM_toList,Array.toList_range]
    rw [show List.range 1 = [0] by rfl,List.mapM_cons,show sectionAt b (headOf m (60+data.length+10*places.length)) 0 = _ from section_is is total few inside some_]
    rfl
  have rows : rowsFrom b (headOf m (60+data.length+10*places.length)) 0 (Array.mkEmpty (if m = .i386 then 2 else 1)) = .ok (rowsOf m) := rows_are is
  unfold readObject
  rw [show header b = .ok (headOf m (60+data.length+10*places.length)) from header_is is total few]
  simp only [bind,Except.bind]
  rw [show (headOf m (60+data.length+10*places.length)).sections = 1 from rfl,show (headOf m (60+data.length+10*places.length)).rows = if m = .i386 then 2 else 1 from rfl,found]
  simp only
  rw [rows]
  simp only
  rw [comdats_are (b := b) (60+data.length+10*places.length)]
  simp only
  rw [symbols_are (b := b) (60+data.length+10*places.length)]
  simp only
  rw [sections_are (60+data.length+10*places.length)]
  simp only
  rw [handlers_are]
  simp only
  have none_ : ((rowsOf m).filter Row.declares).map declared = #[] := by cases m <;> simp [rowsOf,Row.declares]
  have plain : ((#[sectionOf m data places] : Array Section).filter (·.name == ".drectve")).toList.map (fun s => spell s.data) = [] := by simp [sectionOf]
  have feat : (rowsOf m).foldl (fun v r => if (r.sect == -1 && r.name == "@feat.00") = true then r.value else v) 0 = if m = .i386 then 0x11 else 0 := by
    cases m <;> simp [rowsOf]
  rw [none_,plain,feat]
  have := checked (m := m) inside path
  unfold objectOf at this ⊢
  simp only [Array.append_empty,show (headOf m (60+data.length+10*places.length)).machine = some m from rfl]
  rw [this]
  rfl
end
end PeLink.Wrapped
