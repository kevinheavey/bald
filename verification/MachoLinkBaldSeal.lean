import MachoLinkRuntimeSign
import MachoLinkTablesSign

/-! The kernel accepts the signature that the Lean linker describes (`writeSignature`), if it follows the file that it is about.
See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Runtime
open CoreLink Tables Sha

theorem byte_is (b : ByteArray) (p : Nat) : Relr.Elf.bytes b p = (b.get! p).toNat := by
  unfold Relr.Elf.bytes ByteArray.get!
  by_cases h : p < b.size
  · have h' : p < b.data.size := h
    simp [h,ByteArray.get]
  · have h' : ¬ p < b.data.size := h
    simp only [h,dite_false,getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_lt h')]
    rfl

theorem big_from (b : ByteArray) : ∀ (n p v : Nat), (List.range' p n).foldl (fun v i => 256*v+(b.get! i).toNat) v = v*256^n+bigNumber b p n
  | 0, p, v => by simp [bigNumber]
  | n+1, p, v => by
    rw [List.range'_succ,List.foldl_cons,big_from b n (p+1) _]
    have byte : Relr.Elf.bytes b p = (b.get! p).toNat := by
      exact byte_is b p
    rw [bigNumber,byte,Nat.pow_succ,Nat.add_mul,Nat.mul_comm 256 v,Nat.mul_assoc v,Nat.mul_comm 256,← Nat.add_assoc]

theorem big_is (b : ByteArray) (p n : Nat) : big b p n = bigNumber b p n := by
  have := big_from b n p 0
  rw [Nat.zero_mul,Nat.zero_add] at this
  rw [← this]
  unfold big
  rw [List.range'_eq_map_range,List.foldl_map]

theorem big_read {b : ByteArray} {p n v : Nat} (h : bigField b p n = .ok v) : big b p n = v := by
  unfold bigField at h
  split at h
  · cases h; exact big_is b p n
  · cases h

theorem byte_read {b : ByteArray} {p v : Nat} (h : bigField b p 1 = .ok v) : (b.get! p).toNat = v := by
  have := big_read h
  simpa [big] using this

theorem listed_byte {b : ByteArray} {q : Nat} (less : q < b.size) (i : Nat) (r : List UInt8) (h : i ≤ q ∨ b.get! q ∈ r) : b.get! q ∈ ByteArray.toList.loop b i r := by
  induction i, r using ByteArray.toList.loop.induct (bs := b) with
  | case1 i r more ih =>
    rw [ByteArray.toList.loop,ite_eq_left more]
    refine ih ?_
    rcases h with h | h
    · by_cases e : i = q
      · exact .inr (by simp [e])
      · exact .inl (by omega)
    · exact .inr (by simp [h])
  | case2 i r done =>
    rw [ByteArray.toList.loop,ite_eq_right done]
    exact List.mem_reverse.mpr (h.resolve_left (by omega))

/-- Whether the zero behind a name is in a piece of the file. -/
theorem contains_zero {b : ByteArray} {p q e : Nat} (low : p ≤ q) (high : q < e) (fits : e ≤ b.size) (zero : b.get! q = 0) :
    (b.extract p e).toList.contains 0 = true := by
  have size : (b.extract p e).size = e-p := by rw [ByteArray.size_extract]; omega
  have less : q-p < (b.extract p e).size := by omega
  have here : (b.extract p e).get! (q-p) = 0 := by
    have inside : q < b.data.size := Nat.lt_of_lt_of_le high fits
    have less' : q-p < (b.data.extract p e).size := by have := less; rwa [← ByteArray.data_extract]
    refine Eq.trans ?_ zero
    show (b.extract p e).data[q-p]! = b.data[q]!
    have : (b.extract p e).data = b.data.extract p e := ByteArray.data_extract
    simp only [this,getElem!_def,Array.getElem?_eq_getElem less',Array.getElem?_eq_getElem inside,Array.getElem_extract]
    congr 1; omega
  rw [List.contains_iff_mem,← here]
  exact listed_byte less 0 [] (.inl (Nat.zero_le _))

theorem hash_at {b : ByteArray} : ∀ {r : List ByteArray} {p : Nat}, (∀ h ∈ r, h.size = 32) → Holds b p (r.flatMap (·.data.toList)) →
    ∀ (i : Nat) (h : i < r.length), b.extract (p+32*i) (p+32*i+32) = r[i]
  | h :: r, p, sizes, at_, i, less => by
    have ⟨a,c⟩ := holds_append.mp (by simpa using at_ : Holds b p (h.data.toList ++ r.flatMap (·.data.toList)))
    have size : h.data.toList.length = 32 := sizes h (by simp)
    cases i with
    | zero =>
      have first := (slice_ok (slice_holds a)).2
      rw [size,file_data] at first
      simpa using first.symm
    | succ i =>
      rw [size] at c
      have := hash_at (fun x hx => sizes x (by simp [hx])) c i (by simpa using less)
      rw [List.getElem_cons_succ,← this]
      congr 1 <;> omega

private theorem pass {c : Bool} {m : String} {f : Unit → Result β} {r : Result β} (h : c = true) (go : f () = r) : (require c m >>= f) = r := by
  have : require c m = .ok () := by simp [require,h]
  rw [this]; exact go

/-- The kernel's reader takes a directory whose numbers are the ones of `directoryFields`. -/
theorem directory_read {b : ByteArray} {h : Header} {p size length flags hashes count limit base stored kind : Nat} {main : Segment} (room : 88 ≤ size) (whole : length ≤ size)
    (f0 : big b p 4 = 0xfade0c02) (f1 : big b (p+4) 4 = length) (f2 : big b (p+8) 4 = 0x20400) (f3 : big b (p+12) 4 = flags) (f4 : big b (p+16) 4 = hashes)
    (f5 : big b (p+20) 4 = 88) (f6 : big b (p+24) 4 = 0) (f7 : big b (p+28) 4 = count) (f8 : big b (p+32) 4 = limit) (f9 : b.get! (p+36) = 32)
    (f10 : b.get! (p+37) = 2) (f11 : b.get! (p+38) = 0) (f12 : (b.get! (p+39)).toNat = 12) (f13 : big b (p+40) 4 = 0) (f14 : big b (p+44) 4 = 0)
    (f17 : big b (p+56) 8 = 0) (f18 : big b (p+64) 8 = base) (f19 : big b (p+72) 8 = stored) (f20 : big b (p+80) 8 = kind)
    (low : 88 < hashes) (high : hashes+32*count ≤ length) (zero : (b.extract (p+88) (p+length)).toList.contains 0 = true)
    (text : h.segments.find? (·.region.name == "__TEXT") = some main) (exec : base = main.region.offset ∧ stored = main.region.stored)
    (kind_ : kind%2 = if h.kind == Header.kindExecute then 1 else 0) :
    readDirectory b h p size = .ok ⟨p,length,0x20400,flags,p+hashes,count,limit,4096,
      CoreLink.text (b.extract (p+88) (p+length)) 0 (b.extract (p+88) (p+length)).size⟩ := by
  unfold readDirectory
  rw [f0]
  refine pass (by simpa using room) ?_
  dsimp only
  rw [f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f17,f18,f19,f20]
  refine pass (by simp; omega) (pass (by decide) (pass (by decide) (pass (by decide) (pass (by decide) (pass (by decide)
    (pass (by simp; omega) (pass (by simp; omega) (pass zero ?_))))))))
  rw [text]
  exact pass (by simp [exec.1,exec.2]) (pass (by rw [kind_]; exact beq_self_eq_true _) rfl)

/-- It finds the directory if that is the only part of a signature. -/
theorem directory_found {b : ByteArray} {h : Header} {p size length : Nat} {d : Directory} (place : p%16 = 0) (fits : p+size ≤ b.size) (whole : length ≤ size) (long : 28 ≤ length)
    (h0 : big b p 4 = 0xfade0cc0) (h1 : big b (p+4) 4 = length) (h2 : big b (p+8) 4 = 1) (h3 : big b (p+12) 4 = 0) (h4 : big b (p+16) 4 = 20)
    (inner : 20+big b (p+20+4) 4 ≤ length) (one : readDirectory b h (p+20) (length-20) = .ok d) : Directory.read b h p size = .ok d := by
  unfold Directory.read
  refine pass (by simp [place,fits]; omega) ?_
  rw [h0]
  refine pass (by decide) ?_
  dsimp only
  rw [h1,h2]
  refine pass (by simp; omega) ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,List.range'_one,List.forIn_cons,List.forIn_nil,Nat.mul_zero,Nat.add_zero]
  have c : (decide (12+8*1 ≤ 20) && decide (20+8 ≤ length) && decide (20+big b (p+20+4) 4 ≤ length)) = true := by simp; omega
  have h4' : big b (p+12+4) 4 = 20 := h4
  simp only [h4',h3,c,one,require,ite_true]
  rfl

/-- **The kernel accepts the signature**, and each byte in front of it. -/
theorem signature_valid {b : ByteArray} {h : Header} {blob : Blob} {s : Seal} {l : List UInt8} (wrote : writeSignature s = .ok l) (at_ : Holds b blob.offset l)
    (size : l.length ≤ blob.size) (place : blob.offset%16 = 0) (final : blob.offset+blob.size = b.size) (limit : s.signature.limit = blob.offset)
    (page : s.signature.page = 4096) (hashes : s.signature.hashes = pageHashes b blob.offset 4096) {main : Segment}
    (text : h.segments.find? (·.region.name == "__TEXT") = some main) (exec : s.execBase = main.region.offset ∧ s.execLimit = main.region.stored)
    (flags : s.execFlags%2 = if h.kind == Header.kindExecute then 1 else 0) : ∃ d : Directory, d.Valid b h blob := by
  simp only [writeSignature,bind_ok,require_ok,pure_ok,decide_eq_true_eq,List.all_eq_true] at wrote
  obtain ⟨_,_,_,count,_,sizes,name,hname,head,hhead,fields,hfields,rfl⟩ := wrote
  have long := bigRecord_length hhead
  have wide := bigRecord_length hfields
  have flat : (s.signature.hashes.toList.flatMap (·.data.toList)).length = 32*s.signature.hashes.size := by
    rw [← Array.length_toList]
    generalize s.signature.hashes.toList = r at sizes
    induction r with
    | nil => rfl
    | cons x r ih =>
      have : x.data.toList.length = 32 := sizes x (by simp)
      rw [List.flatMap_cons,List.length_append,ih fun y hy => sizes y (by simp [hy]),this,List.length_cons]; omega
  simp only [directoryFields,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd] at long wide
  simp only [List.length_append,long,wide,flat,List.length_singleton] at size
  have ⟨a,rest⟩ := holds_append.mp at_
  have ⟨f,rest⟩ := holds_append.mp rest
  have ⟨n,hs⟩ := holds_append.mp rest
  rw [long] at f n hs
  rw [wide] at n hs
  simp only [List.length_append,List.length_singleton] at hs
  obtain ⟨h0,_,k,a⟩ := bigRecord_read hhead a
  obtain ⟨h1,_,k,a⟩ := bigRecord_read k a
  obtain ⟨h2,_,k,a⟩ := bigRecord_read k a
  obtain ⟨h3,_,k,a⟩ := bigRecord_read k a
  obtain ⟨h4,_,_,_⟩ := bigRecord_read k a
  unfold directoryFields at hfields
  obtain ⟨f0,_,k,f⟩ := bigRecord_read hfields f
  obtain ⟨f1,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f2,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f3,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f4,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f5,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f6,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f7,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f8,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f9,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f10,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f11,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f12,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f13,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f14,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨_,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f17,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f18,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f19,_,k,f⟩ := bigRecord_read k f
  obtain ⟨f20,_,_,_⟩ := bigRecord_read k f
  replace h0 := big_read h0; replace h1 := big_read h1; replace h2 := big_read h2; replace h3 := big_read h3; replace h4 := big_read h4
  replace f0 := big_read f0; replace f1 := big_read f1; replace f2 := big_read f2; replace f3 := big_read f3; replace f4 := big_read f4
  replace f5 := big_read f5; replace f6 := big_read f6; replace f7 := big_read f7; replace f8 := big_read f8
  replace f9 := byte_read f9; replace f10 := byte_read f10; replace f11 := byte_read f11; replace f12 := byte_read f12
  replace f13 := big_read f13; replace f14 := big_read f14; replace f17 := big_read f17; replace f18 := big_read f18
  replace f19 := big_read f19; replace f20 := big_read f20
  have zero : b.get! (blob.offset+20+88+name.length) = 0 := by
    have z := holds_append.mp n
    have := z.2.2.1
    rw [byte_is] at this
    exact UInt8.toNat_inj.mp this
  have h9 : b.get! (blob.offset+20+36) = 32 := UInt8.toNat_inj.mp f9
  have h10 : b.get! (blob.offset+20+37) = 2 := UInt8.toNat_inj.mp f10
  have h11 : b.get! (blob.offset+20+38) = 0 := UInt8.toNat_inj.mp f11
  have shift : (b.get! (blob.offset+20+39)).toNat = 12 := by rw [f12,page]; decide +kernel
  have hashed := hash_at (by simpa using sizes) hs
  have named := contains_zero (b := b) (p := blob.offset+20+88) (q := blob.offset+20+88+name.length) (e := blob.offset+20+(88+name.length+1+32*s.signature.hashes.size))
    (by omega) (by omega) (by omega) zero
  have size_ : s.signature.hashes.toList.length = s.signature.hashes.size := Array.length_toList
  generalize s.signature.hashes.size = m at *
  have one := directory_read (b := b) (h := h) (p := blob.offset+20) (size := 20+(88+name.length+1+32*m)-20) (by omega) (by omega) f0 f1 f2 f3 f4 f5 f6 f7 f8 h9 h10 h11 shift f13 f14
    f17 f18 f19 f20 (by omega) (Nat.le_refl _) named text exec flags
  have read := directory_found (b := b) (p := blob.offset) (size := blob.size) place (by omega) (length := 20+(88+name.length+1+32*m)) (by omega) (by omega) h0 h1 h2 h3 h4
    (by rw [f1]; omega) one
  have count_ : m = (blob.offset+4096-1)/4096 := by rw [count,limit,page]; rfl
  refine ⟨_,read,fun q less => ?_,?_,final⟩
  · refine Directory.pages (show 0 < 4096 by decide) ?_ (fun i hi => ?_) ?_
    · show m = (s.signature.limit+4096-1)/4096; rw [limit]; exact count_
    · have hi : i < m := hi
      have at_ := hashed i (by simpa [size_] using hi)
      show b.extract (blob.offset+20+(88+name.length+1)+32*i) (blob.offset+20+(88+name.length+1)+32*i+32) = sha256 (b.extract (i*4096) (min s.signature.limit ((i+1)*4096)))
      rw [limit]
      have : blob.offset+20+(88+name.length+1) = blob.offset+20+88+(name.length+1) := by omega
      rw [this,at_]
      simp [hashes,pageHashes]
    · show q < s.signature.limit; rw [limit]; exact less
  · show m = (s.signature.limit+4096-1)/4096; rw [limit]; exact count_

#print axioms signature_valid

end MachoLink.Runtime
