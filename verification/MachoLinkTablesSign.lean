import MachoLinkRuntimeSha
import MachoLinkTables

/-! The ad-hoc code signature that arm64 kernels require: a SuperBlob that
holds one CodeDirectory, with the SHA-256 hash of each page of the file up
to the signature. Its numbers are big-endian. -/
namespace MachoLink.Tables
open CoreLink Sha

/-- A signature, and the segment that the kernel lets the program execute. -/
structure Seal where
  signature : Signature
  /-- File offset and size of the segment. -/
  execBase : Nat
  execLimit : Nat
  /-- CS_EXECSEG_*. -/
  execFlags : Nat
  deriving Inhabited

/-! Big-endian numbers -/

def be : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => UInt8.ofNat (v/256^n%256) :: be n v

def bigNumber (b : ByteArray) : Nat → Nat → Nat
  | _, 0 => 0
  | p, n+1 => Relr.Elf.bytes b p*256^n+bigNumber b (p+1) n

def bigField (b : ByteArray) (p n : Nat) : Result Nat :=
  if p+n ≤ b.size then .ok (bigNumber b p n) else .error s!"truncated field at {p}"

@[simp] theorem be_length : ∀ n v, (be n v).length = n
  | 0, _ => rfl
  | n+1, v => by simp [be,be_length n]

theorem bigNumber_be : ∀ {n v p}, Holds b p (be n v) → bigNumber b p n = v%256^n
  | 0, v, p, _ => by simp [bigNumber,Nat.mod_one]
  | n+1, v, p, h => by
    have byte := h.2.1
    rw [byte_toNat (Nat.mod_lt _ (by omega))] at byte
    rw [bigNumber,byte,bigNumber_be h.2.2,Nat.pow_succ,Nat.mod_mul,Nat.mul_comm]
    omega

theorem bigField_be (h : Holds b p (be n v)) (fit : v < 256^n) : bigField b p n = .ok v := by
  have := h.end
  simp only [be_length] at this
  simp [bigField,this,bigNumber_be h,Nat.mod_eq_of_lt fit]

/-- Big-endian numbers of the given widths, each checked to fit. -/
def bigRecord : List (Nat × Nat) → Result (List UInt8)
  | [] => .ok []
  | (n,v) :: r => do
    require (v < 256^n) s!"{v} does not fit {n} bytes"
    return be n v ++ (← bigRecord r)

theorem bigRecord_read {r : List (Nat × Nat)} (h : bigRecord ((n,v) :: r) = .ok l) (at_ : Holds b p l) :
    bigField b p n = .ok v ∧ ∃ m, bigRecord r = .ok m ∧ Holds b (p+n) m := by
  simp only [bigRecord,bind_ok,require_ok,pure_ok,decide_eq_true_eq] at h
  obtain ⟨_,fit,m,rest,rfl⟩ := h
  have := holds_append.mp at_
  exact ⟨bigField_be this.1 fit,m,rest,by simpa using this.2⟩

theorem bigRecord_length : ∀ {r l}, bigRecord r = .ok l → l.length = (r.map (·.1)).sum
  | [], l, h => by simp [bigRecord] at h; simp [← h]
  | (n,v) :: r, l, h => by
    simp only [bigRecord,bind_ok,pure_ok] at h
    obtain ⟨_,_,m,rest,rfl⟩ := h
    simp [bigRecord_length rest]

/-! The tables -/

/-- Pages that `n` bytes take. -/
def pageCount (n page : Nat) : Nat := (n+page-1)/page

/-- Up to the page hashes: the CodeDirectory's fields and the identifier. -/
def directoryFields (s : Seal) (name : Nat) : List (Nat × Nat) :=
  let n := s.signature.hashes.size
  [(4,0xfade0c02),(4,88+name+1+32*n),(4,0x20400),(4,s.signature.flags),(4,88+name+1),(4,88),(4,0),(4,n),
    (4,s.signature.limit),(1,32),(1,2),(1,0),(1,s.signature.page.log2),(4,0),(4,0),(4,0),(4,0),(8,0),
    (8,s.execBase),(8,s.execLimit),(8,s.execFlags)]

def writeSignature (s : Seal) : Result (List UInt8) := do
  let sig := s.signature
  require (2^sig.page.log2 = sig.page) "the page size is not a power of two"
  require (sig.hashes.size = pageCount sig.limit sig.page) "wrong number of page hashes"
  require (sig.hashes.toList.all (·.size = 32)) "a page hash is not 32 bytes"
  let name ← nameBytes sig.identifier
  -- One blob, in the slot for the CodeDirectory, right after this header.
  let head ← bigRecord [(4,0xfade0cc0),(4,20+(88+name.length+1+32*sig.hashes.size)),(4,1),(4,0),(4,20)]
  let fields ← bigRecord (directoryFields s name.length)
  return head ++ (fields ++ ((name ++ [0]) ++ sig.hashes.toList.flatMap (·.data.toList)))

/-- Where the CodeDirectory starts. Other blobs may hold a certificate. -/
def findDirectory (b : ByteArray) : Nat → Nat → Result Nat
  | 0, _ => .error "the signature has no CodeDirectory"
  | n+1, p => do
    if (← bigField b p 4) = 0 then bigField b (p+4) 4 else findDirectory b n (p+8)

def readHashes (b : ByteArray) : Nat → Nat → Result (List ByteArray)
  | 0, _ => .ok []
  | n+1, p => do return (← slice b p 32) :: (← readHashes b n (p+32))

def readSignature (b : ByteArray) : Result Seal := do
  require ((← bigField b 0 4) = 0xfade0cc0) "not a code signature"
  let d ← findDirectory b (← bigField b 8 4) 12
  require ((← bigField b d 4) = 0xfade0c02) "not a CodeDirectory"
  require (0x20400 ≤ (← bigField b (d+8) 4)) "the CodeDirectory is too old"
  let flags ← bigField b (d+12) 4
  let hashes ← bigField b (d+16) 4
  let name ← bigField b (d+20) 4
  let count ← bigField b (d+28) 4
  let small ← bigField b (d+32) 4
  require ((← bigField b (d+36) 1) = 32 && (← bigField b (d+37) 1) = 2) "the hashes are not SHA-256"
  let page := 2^(← bigField b (d+39) 1)
  -- Files over 4 GiB state their size in the wider field.
  let large ← bigField b (d+56) 8
  let limit := if large = 0 then small else large
  require (count = pageCount limit page) "wrong number of page hashes"
  let base ← bigField b (d+64) 8
  let size ← bigField b (d+72) 8
  let kind ← bigField b (d+80) 8
  let (identifier,_) ← readName b (d+name)
  let pages ← readHashes b count (d+hashes)
  return ⟨⟨spelled identifier,flags,limit,page,pages.toArray⟩,base,size,kind⟩

theorem file_data (b : ByteArray) : file b.data.toList = b := by
  apply ByteArray.ext; simp [file]

theorem readHashes_holds : ∀ {r : List ByteArray} {p}, (∀ h ∈ r, h.size = 32) →
    Holds b p (r.flatMap (·.data.toList)) → readHashes b r.length p = .ok r
  | [], _, _, _ => rfl
  | h :: r, p, sizes, at_ => by
    have ⟨a,c⟩ := holds_append.mp (by simpa using at_ : Holds b p (h.data.toList ++ r.flatMap (·.data.toList)))
    have size : h.data.toList.length = 32 := sizes h (by simp)
    have first := slice_holds a
    rw [size] at first c
    rw [file_data] at first
    simp [readHashes,first,readHashes_holds (fun x hx => sizes x (by simp [hx])) c]

theorem readSignature_write (h : writeSignature s = .ok l) : readSignature (file l) = .ok s := by
  simp only [writeSignature,bind_ok,require_ok,pure_ok,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨_,power,_,count,_,sizes,name,hname,head,hhead,fields,hfields,rfl⟩ := h
  have ⟨same_name,clean⟩ := nameBytes_ok hname
  have ⟨a,rest⟩ := holds_append.mp (holds_file (head ++ (fields ++ ((name ++ [0]) ++
    s.signature.hashes.toList.flatMap (·.data.toList)))))
  have ⟨f,rest⟩ := holds_append.mp rest
  have ⟨n,hashes⟩ := holds_append.mp rest
  rw [bigRecord_length hhead] at f n hashes
  rw [bigRecord_length hfields] at n hashes
  simp only [directoryFields,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,
    List.length_append,List.length_singleton] at f n hashes
  generalize file _ = b at a f n hashes ⊢
  obtain ⟨h0,_,h1,a⟩ := bigRecord_read hhead a
  obtain ⟨_,_,h2,a⟩ := bigRecord_read h1 a
  obtain ⟨h3,_,h4,a⟩ := bigRecord_read h2 a
  obtain ⟨h5,_,h6,a⟩ := bigRecord_read h4 a
  obtain ⟨h7,_,_,_⟩ := bigRecord_read h6 a
  unfold directoryFields at hfields
  obtain ⟨f0,_,k,f⟩ := bigRecord_read hfields f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f2,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f3,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f4,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f5,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f7,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f8,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f9,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f10,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f12,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f17,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f18,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f19,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f20,_,_,_⟩ := bigRecord_read k f
  have nm := readName_holds (before := []) n clean
  have hs := readHashes_holds (by simpa using sizes) hashes
  simp only [Nat.zero_add,Nat.reduceAdd,Nat.add_assoc] at *
  rw [Array.length_toList] at hs
  have place : 20+(88+(name.length+1)) = 108+(name.length+1) := by omega
  simp [readSignature,findDirectory,← count,place,power,same_name,h0,h3,h5,h7,f0,f2,f3,f4,f5,f7,f8,f9,f10,
    f12,f17,f18,f19,f20,nm,hs]

/-- The hash of each page of the first `limit` bytes. -/
def pageHashes (b : ByteArray) (limit page : Nat) : Array ByteArray :=
  (Array.range (pageCount limit page)).map fun i => sha256 (b.extract (i*page) (min limit ((i+1)*page)))

/-- Sign a file that is complete except for its signature, which must
follow it directly. -/
def sign (image : ByteArray) (identifier : String) (flags execBase execLimit execFlags : Nat) :
    Result ByteArray := do
  require (image.size%16 = 0) "a signature must start at a multiple of 16"
  return file (← writeSignature
    ⟨⟨identifier,flags,image.size,4096,pageHashes image image.size 4096⟩,execBase,execLimit,execFlags⟩)

/-- What the kernel checks as it loads each page. -/
def sealed (b : ByteArray) (s : Signature) : Bool :=
  s.limit ≤ b.size && s.hashes = pageHashes b s.limit s.page

theorem sealed_append (image rest : ByteArray) (s : Signature) (limit : s.limit = image.size)
    (hashes : s.hashes = pageHashes image image.size s.page) : sealed (image ++ rest) s := by
  simp only [sealed,limit,hashes,Bool.and_eq_true,decide_eq_true_eq,ByteArray.size_append]
  refine ⟨by omega,?_⟩
  unfold pageHashes
  congr 1
  funext i
  congr 1
  apply ByteArray.ext
  simp only [ByteArray.data_extract,ByteArray.data_append]
  apply Array.ext
  · simp; omega
  · intro k hk _
    simp only [Array.size_extract] at hk
    rw [Array.getElem_extract,Array.getElem_extract,Array.getElem_append_left]

/-- The signature of a file reads back as the given one, and matches every
page of the file once it is appended. -/
theorem sign_ok (h : sign image identifier flags execBase execLimit execFlags = .ok l) :
    ∃ s, readSignature l = .ok s ∧ sealed (image ++ l) s.signature ∧
      s.signature.limit = image.size ∧ s.signature.identifier = identifier ∧
      s.signature.flags = flags ∧ s.execBase = execBase ∧ s.execLimit = execLimit ∧
      s.execFlags = execFlags := by
  simp only [sign,bind_ok,pure_ok] at h
  obtain ⟨_,_,m,hm,rfl⟩ := h
  exact ⟨_,readSignature_write hm,sealed_append _ _ _ rfl rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end MachoLink.Tables
