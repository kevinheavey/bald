import Batteries
import MachoLinkRuntimeSha

/-! The reference's SHA-256 of a page of zeros. A block of zeros has a
message schedule of zeros, so that only its rounds are left to compute. -/
open private block constants rotr initial from MachoLinkRuntimeSha
open MachoLink.Sha
namespace MachoZeroPage

/-- The eight words of the state. -/
structure State where
  (a b c d e f g k : UInt32)
  deriving DecidableEq

def State.words (s : State) : Array UInt32 := #[s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.k]

private def round (s : State) (add : UInt32) : State :=
  let ⟨a,b,c,d,e,f,g,k⟩ := s
  let t1 := k+(rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25)+((e &&& f) ^^^ (~~~e &&& g))+add
  let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22)+((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  ⟨t1+t2,a,b,c,d+t1,e,f,g⟩

/-- The state after a block of zeros. -/
private def step (s : State) : State :=
  let t := constants.toList.foldl round s
  ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d,s.e+t.e,s.f+t.f,s.g+t.g,s.k+t.k⟩

private def fill (m : ByteArray) (p : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for i in [:16] do
    let q := p+4*i
    w := w.push (((m.get! q).toUInt32 <<< 24) ||| ((m.get! (q+1)).toUInt32 <<< 16) |||
      ((m.get! (q+2)).toUInt32 <<< 8) ||| (m.get! (q+3)).toUInt32)
  return w

private def extend (words : Array UInt32) : Array UInt32 := Id.run do
  let mut w := words
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]!+s0+w[i-7]!+s1)
  return w

private def schedule (m : ByteArray) (p : Nat) : Array UInt32 := extend (fill m p)

private def rounds (h w : Array UInt32) : Array UInt32 := Id.run do
  let mut (a,b,c,d) := (h[0]!,h[1]!,h[2]!,h[3]!)
  let mut (e,f,g,k) := (h[4]!,h[5]!,h[6]!,h[7]!)
  for i in [:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let t1 := k+s1+((e &&& f) ^^^ (~~~e &&& g))+constants[i]!+w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let t2 := s0+((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    (e,f,g,k) := (d+t1,e,f,g)
    (a,b,c,d) := (t1+t2,a,b,c)
  return #[h[0]!+a,h[1]!+b,h[2]!+c,h[3]!+d,h[4]!+e,h[5]!+f,h[6]!+g,h[7]!+k]

private theorem parts (h : Array UInt32) (m : ByteArray) (p : Nat) : block h m p = rounds h (schedule m p) := by
  unfold block; rfl

private theorem fold_same {α β : Type} {f g : β → α → β} : ∀ (l : List α) (b : β), (∀ b, ∀ a ∈ l, f b a = g b a) →
    l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons,List.foldl_cons,h b a (by simp),fold_same l _ fun b x hx => h b x (List.mem_cons_of_mem _ hx)]

private theorem schedule_local {m t : ByteArray} {p q : Nat} (same : ∀ j < 64, m.get! (p+j) = t.get! (q+j)) :
    schedule m p = schedule t q := by
  refine congrArg extend ?_
  unfold fill
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  refine congrArg pure (fold_same _ _ ?_)
  intro w i hi
  have small : i < 16 := by simpa [Std.Legacy.Range.size] using hi
  simp only [Nat.add_assoc]
  rw [same (4*i) (by omega),same (4*i+1) (by omega),same (4*i+2) (by omega),same (4*i+3) (by omega)]

private def zeros (n : Nat) : ByteArray := ⟨(List.replicate n 0).toArray⟩

private theorem schedule_zeros : schedule (zeros 64) 0 = Array.replicate 64 0 := by decide +kernel

private abbrev Tuple := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

private def State.tuple (s : State) : Tuple := (s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.k)

private def advance (t : Tuple) (i : Nat) : Tuple :=
  let (a,b,c,d,e,f,g,k) := t
  let t1 := k+(rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25)+((e &&& f) ^^^ (~~~e &&& g))+constants[i]!
  let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22)+((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  (t1+t2,a,b,c,d+t1,e,f,g)

private def finish (h : Array UInt32) (t : Tuple) : Array UInt32 :=
  let (a,b,c,d,e,f,g,k) := t
  #[h[0]!+a,h[1]!+b,h[2]!+c,h[3]!+d,h[4]!+e,h[5]!+f,h[6]!+g,h[7]!+k]

private theorem folded : ∀ (l : List Nat) (s : State),
    l.foldl advance s.tuple = ((l.map (constants[·]!)).foldl round s).tuple
  | [], _ => rfl
  | i :: l, s => folded l (round s constants[i]!)

private theorem all_constants : (List.range' 0 64).map (constants[·]!) = constants.toList := by decide +kernel

private theorem rounds_zeros (s : State) : rounds s.words (Array.replicate 64 0) = (step s).words := by
  have size : [:64].size = 64 := rfl
  have none (i : Nat) : (Array.replicate 64 (0 : UInt32))[i]! = 0 := by
    rw [getElem!_def]
    by_cases h : i < 64 <;> simp [h]; rfl
  unfold rounds
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,size,none,UInt32.add_zero]
  generalize whole : List.range' 0 64 = l
  change finish s.words (l.foldl advance s.tuple) = _
  rw [folded,← whole,all_constants]; rfl

private theorem get_zeros (n j : Nat) : (zeros n).get! j = 0 := by
  change (List.replicate n (0 : UInt8)).toArray[j]! = 0
  rw [getElem!_def]
  by_cases h : j < n <;> simp [h]; rfl

private theorem block_zeros {m : ByteArray} {p : Nat} (blank : ∀ j < 64, m.get! (p+j) = 0) (s : State) :
    block s.words m p = (step s).words := by
  rw [parts,schedule_local (t := zeros 64) (q := 0) fun j hj => by rw [blank j hj,get_zeros],schedule_zeros,rounds_zeros]

private def chain : State → List State → Bool
  | _, [] => true
  | s, t :: r => step s == t && chain t r

private theorem blocks_zeros {m : ByteArray} : ∀ (l : List State) (s : State) (n : Nat), chain s l = true →
    (∀ j < 64*(n+l.length), m.get! j = 0) →
    (List.range' n l.length).foldl (fun h i => block h m (64*i)) s.words = (l.getLastD s).words
  | [], _, _, _, _ => rfl
  | t :: l, s, n, h, blank => by
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at h
    simp only [List.length_cons] at blank
    rw [List.length_cons,List.range'_succ,List.foldl_cons,block_zeros (fun j hj => blank _ (by omega)),h.1,
      blocks_zeros l t (n+1) h.2 (fun j hj => blank j (by omega))]
    cases l <;> rfl

/-- The states after each block of the page. -/
private def states : List State := [
  ⟨0xda5698be,0x17b9b469,0x62335799,0x779fbeca,0x8ce5d491,0xc0d26243,0xbafef9ea,0x1837a9d8⟩,
  ⟨0x68819422,0x197e5f1d,0xdcc24903,0xa8459467,0x7c687e70,0x1c623cd2,0x82cd59d8,0xe5e4df2b⟩,
  ⟨0xe8772f54,0x36992211,0xaa7ddd4e,0x64434592,0xa8d6a974,0x252a072e,0x14920c25,0x34dc745c⟩,
  ⟨0xb267799a,0xcdcdfd12,0x8d459248,0xb4d32bd3,0x3fe931ba,0x4ede20d7,0x674520ee,0xbc38a21c⟩,
  ⟨0x530c4ee9,0x8b854926,0xaae6ec9a,0xa7302d0,0xfd23e299,0x4a5b7fbb,0x6deeea0d,0x1e05243e⟩,
  ⟨0x517eea90,0x5cb9569,0x6e8e3d6d,0xa3bdfa11,0xe505bec6,0xa03e2d17,0xc5c7fa5f,0xd2d1abb0⟩,
  ⟨0xfb145e8f,0xec859fd7,0x37964f46,0xb7b76fa0,0x59d7efd6,0x78c7d78c,0xe87ec665,0xf9003937⟩,
  ⟨0xd0043d7,0x60ec5f44,0x308a627c,0x2aaa7eaf,0xdc9d3733,0xbc51da27,0x933e0af5,0x4105a7f5⟩,
  ⟨0xcb48998d,0x4ac01746,0x65f7a258,0x8f63e57a,0xc8529ead,0xf3431a8a,0x44b1e2a0,0x85eacbac⟩,
  ⟨0x16211e2e,0x149e82bd,0x3920b14c,0xf60f35b1,0x14e388ae,0x388a8de3,0x11d90feb,0x923737eb⟩,
  ⟨0xf3d88e83,0x625b5c9f,0xd1ff7af7,0xa8e5fd56,0x719bc0c,0x374f73,0x565e1f6a,0xf9025287⟩,
  ⟨0x6bf98912,0x59f1168c,0x70b71d20,0x635b974d,0x264c751f,0x453cd4b,0xd22066d0,0x49765e2⟩,
  ⟨0x1b2a25e0,0xe0c59204,0x28cc29bb,0xcce3b840,0x93be14c,0xad8cd388,0xae316121,0xb5c6a9a5⟩,
  ⟨0xeca04400,0x91fca709,0x14f04696,0x79a302d0,0xabef5ea5,0x66c09f65,0xb198c159,0x57a068c7⟩,
  ⟨0xc92d39f6,0x956171d3,0xacb4b970,0xedd31eec,0xb5bbb54d,0x1ab94f26,0x52912444,0x2a5a8975⟩,
  ⟨0x93fa7a18,0xcb520314,0x8d29f51,0x10e42be6,0xfc4a07de,0x4d0e6502,0x5156c97d,0x72e04acf⟩,
  ⟨0xf1982864,0x1abab69f,0x3b0ce9a0,0xff026a2c,0x86e4055f,0x9c80d6eb,0x8fb9f3a4,0xda8a3206⟩,
  ⟨0xcc24b0a4,0xaec2c9b9,0x87c50fc0,0x88aeafca,0x33e8e68,0xb277dc3b,0x369762e3,0x844fc38d⟩,
  ⟨0xb89baab5,0x1e0798e5,0x3615ec81,0xe482acb3,0x795d2577,0x40482ad6,0x90cd4c96,0x81a31f95⟩,
  ⟨0xba14844,0xf9a3a15f,0x3c6e1ad9,0xcc74b9fb,0x3a4bd43,0xc0e2b99d,0x721ec14f,0xdc6c6012⟩,
  ⟨0x73732759,0xab7ff4c,0xa048dc87,0x271859db,0x6103780c,0xcfa59dec,0xd6d51a3c,0xcbed291a⟩,
  ⟨0xb8eac867,0xf0791300,0xf2c6c91,0x1a10dcde,0x8f884d6b,0x7ed18f90,0xd0a0d1e2,0xde7e087e⟩,
  ⟨0xd442f2a1,0x62910412,0x6f3d78c4,0x2964c58d,0x22374d1d,0xdb529409,0xfdda6921,0xa4ca19b4⟩,
  ⟨0xa1e9b19b,0xa7d67264,0x2e681b1f,0x21534933,0x24dd96fe,0xd17d57c5,0x95c94847,0x8afc4d60⟩,
  ⟨0x306f4b16,0xcc334b6a,0xcbcc29a5,0x1444fab0,0xa30894f3,0xfe4356fd,0x832a85f6,0x3b6aae7c⟩,
  ⟨0xdedc8451,0xc9a464ef,0x2549a32f,0xcdbf2a12,0x80892737,0xfd4b8913,0x60adb38b,0x37a51f08⟩,
  ⟨0xeaf35df8,0x3889a989,0x1a536d32,0xcedbc0e3,0x853613b4,0xe7d506e4,0x73c40c99,0x44ed6bb6⟩,
  ⟨0x7ca6f300,0xe98700d1,0x24fa47ce,0xd93f3283,0xe0c472a6,0x79dc3f4c,0x687dadf8,0x89c644e4⟩,
  ⟨0x22a08f3,0xf9353255,0x43c5b7af,0xf5bee44d,0x180fd5d1,0x2fc5c0f7,0xde731c13,0x6c9966f8⟩,
  ⟨0x9106f72e,0x25ed8559,0x7fee723b,0x6ee244af,0xdef39593,0x70f5ceda,0x5f1c891e,0xc66c3f25⟩,
  ⟨0xec27953d,0x6cd842dd,0x70cdeae5,0x3f3a99f3,0xed0ed29,0x94f4b752,0x3735e0bd,0xfe6be948⟩,
  ⟨0xa8be47ba,0x626eadda,0x6a3c0989,0xd0de47e5,0xd8dece83,0x4d65ec69,0x69804a62,0xda5bea98⟩,
  ⟨0x952cc9d6,0x8e1cbbd0,0xfc20e5e7,0xfb9854e6,0xd1cea4fd,0x411b77a0,0x179782c4,0x5608c381⟩,
  ⟨0xe66767b5,0xf38239a7,0x143a1460,0x54842f6b,0x2483cd3e,0x87a3b2bc,0xf03d8f3e,0xdf58ae33⟩,
  ⟨0xb156d2d1,0x7787736c,0x813d149a,0x8fa4e0c7,0xfbd32202,0x7d0f398,0x793e874a,0xd6796c79⟩,
  ⟨0xe58cbf89,0x32d4c4,0xef501c42,0x3f7fa74e,0x48eae841,0x7d790194,0xeac4e2a,0x42ea49b0⟩,
  ⟨0x6422b812,0x53a5f39a,0x816950e9,0xffbda26b,0x18a02f5,0xb1c7af3e,0x2c14437f,0x851d9763⟩,
  ⟨0xb2761e0c,0x2abdc00a,0xa452ee1b,0x355208f7,0x7c3b0138,0x8add4ab5,0x6ff72849,0x9bafa2b1⟩,
  ⟨0x88719aa0,0xea118b43,0xcf5cef6c,0xd1759b98,0x217abe6a,0xe168e475,0x67ac4d35,0x37cad0e3⟩,
  ⟨0xb934826e,0x2fcb4755,0x207fd5f2,0xe52128af,0xc1bf93ae,0x5b034ceb,0xa6e6ec7a,0xb6cb4095⟩,
  ⟨0x32c8a7ec,0x1a834eaf,0x40f96136,0x6e621492,0x99dfaf71,0xf5baac10,0x43db526b,0x6cff44e0⟩,
  ⟨0xcb9e2961,0x887558b0,0xf8665c79,0x20c40bf5,0x94e2212a,0x1f0c5b22,0xf2bbcfe6,0x93a32289⟩,
  ⟨0x7298ed03,0x59f51cb3,0xa44852fc,0xb1893f55,0xfa980003,0xc5ef618,0x6a8a177a,0xb7c1cd66⟩,
  ⟨0x263c7c1f,0xbdaadf43,0x824d20b0,0x4954edfb,0x140c752b,0x12291a71,0x9919cf3f,0x4abeca4b⟩,
  ⟨0xbb390738,0x379caf0f,0x1d0f5900,0x9c43b219,0xecc66fe7,0xcd0d1c2d,0xf0a3ba3b,0x3bb3cb4f⟩,
  ⟨0x9406e32a,0x3aca9d00,0xaba8f38f,0xf2e2ff13,0x21fc08ef,0xacc44887,0x38f405f9,0x218ef1db⟩,
  ⟨0xba16c235,0x6a2bf27d,0xf5bee6b7,0xd91bf598,0xa23d0346,0x5835afa9,0x9235f52,0x377b7d16⟩,
  ⟨0xfed9368a,0x19ea1df9,0x3598f575,0xe5e279c1,0xcda2b07f,0x7eb74ea4,0xf2cb8a07,0xa57e77dd⟩,
  ⟨0x1edd2c39,0xa75168d9,0x9f49e7bd,0x2d71a89d,0xa7bcc3d3,0x5d2419b9,0x1307ffb9,0x291f06e6⟩,
  ⟨0x4d4cb5d0,0x8a11064b,0x9b1c6aaf,0x2d34642e,0x42e10ffb,0xcec90770,0x20585583,0x369c402c⟩,
  ⟨0x70e90bb9,0x18bcd4e,0x9a9e2fae,0x7212a084,0xc7d81de5,0x59269a3f,0xda2ebec2,0x57bef97e⟩,
  ⟨0x39715420,0xaf7058a,0x11e9ccd6,0x1017dc2a,0xe107de7e,0xaca586cd,0x69a2cc79,0x34872fae⟩,
  ⟨0x6ca43923,0x831a0dcd,0x88b5e0b8,0x639cf8b9,0xbf4ef436,0xfaf95f5,0x2eb88e38,0xb987ff5c⟩,
  ⟨0xb7eb0d99,0x150c03cf,0xe827e3c0,0x73ef0673,0x61079265,0xc126005a,0x415738ab,0xe63fbd98⟩,
  ⟨0xcc790c74,0xbbe164fc,0xd778434c,0xf8a3f195,0x5b4caa94,0xb2fa7211,0x409eecbd,0xf5c8ec2d⟩,
  ⟨0x1018b490,0xd3c81255,0xff85f72f,0xa273bed2,0x49a0c6e7,0x35433ee9,0x8ef7ce1,0xb491a392⟩,
  ⟨0x5b57979c,0xba0c39e8,0xd66e2a6b,0xfbe9c358,0x9dfa5633,0xc694142a,0x19f2da8,0x8552e891⟩,
  ⟨0xa7771414,0xcee12dcf,0x152078f1,0xd20a951d,0xec212492,0x3187fac6,0x1eea3598,0xcb1e6438⟩,
  ⟨0x907adc2b,0xe229db0f,0x6e691a46,0x40791d8,0x4a7c17a0,0xfa56d0,0x3ab7c655,0x282a87db⟩,
  ⟨0x4e248b87,0x57d9a6aa,0x2e0c5ff2,0x8d32e293,0x79c59837,0xe46be995,0x50bf0eaf,0xb2e844e0⟩,
  ⟨0x1d5a158a,0x49962d83,0x2c07ab40,0xde8b86da,0xa797b157,0x776c8e10,0x89622293,0x3ac3ef5a⟩,
  ⟨0x4560117b,0x6549a6cb,0xf6d8247c,0x863b9244,0x937af5d4,0xaefdd12c,0x2bffd5c0,0x81cb81ac⟩,
  ⟨0xe37674c3,0xa4cd7f44,0x232f8348,0xadf58c57,0x459d3e88,0x541c3fc1,0x5e724752,0xaf978e3e⟩,
  ⟨0x94a6fc34,0x8a0a950d,0x74bbf21,0x1cc02c3d,0x4ec7cba9,0xd2dc7000,0x209369,0xc35ceef4⟩]

private theorem states_chain : chain ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩ states = true := by decide +kernel

private theorem size_zeros (n : Nat) : (zeros n).size = n := by simp [zeros,ByteArray.size]

/-- What `pad` puts after a page. -/
private def tail : ByteArray := ⟨(0x80 :: (List.replicate 61 0 ++ [0x80,0])).toArray⟩

private theorem padded (n : Nat) : pad (zeros n) = zeros n ++ ⟨(0x80 :: (List.replicate ((119-n%64)%64) 0 ++
    (List.range 8).map fun i => (8*n/256^(7-i)).toUInt8)).toArray⟩ := by
  unfold pad
  simp only [size_zeros]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [zeros]

private theorem page : pad (zeros 4096) = zeros 4096 ++ tail := by
  rw [padded]
  have same : ((0x80 :: (List.replicate ((119-4096%64)%64) 0 ++
      (List.range 8).map fun i => (8*4096/256^(7-i)).toUInt8)) : List UInt8) = 0x80 :: (List.replicate 61 0 ++ [0x80,0]) := by
    decide +kernel
  rw [same]; rfl

private theorem get_append (a b : ByteArray) (j : Nat) :
    (a ++ b).get! j = if j < a.size then a.get! j else b.get! (j - a.size) := by
  change (a ++ b).data[j]! = if _ then a.data[j]! else b.data[j - a.size]!
  rw [getElem!_def,getElem!_def,getElem!_def,ByteArray.data_append,Array.getElem?_append]
  by_cases h : j < a.data.size
  · rw [ite_eq_left h,ite_eq_left (show j < a.size from h)]
  · rw [ite_eq_right h,ite_eq_right (show ¬ j < a.size from h)]; rfl

private def digest (h : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for x in h do
    out := (((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push x.toUInt8
  return out

private theorem hashed (m : ByteArray) : sha256 m =
    digest ((List.range' 0 ((pad m).size/64)).foldl (fun h i => block h (pad m) (64*i)) initial) := by
  unfold sha256
  have size (n : Nat) : [:n].size = n := by simp [Std.Legacy.Range.size]
  simp only [Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,size]
  rfl

theorem zero_page : (sha256 ⟨(List.replicate 4096 0).toArray⟩).data.toList = [
    0xad,0x7f,0xac,0xb2,0x58,0x6f,0xc6,0xe9,0x66,0xc0,0x04,0xd7,0xd1,0xd1,0x6b,0x02,0x4f,0x58,0x05,0xff,0x7c,0xb4,0x7c,0x7a,0x85,0xda,0xbd,0x8b,0x48,0x89,0x2c,0xa7] := by
  change (sha256 (zeros 4096)).data.toList = _
  have size : (pad (zeros 4096)).size/64 = states.length+1 := by rw [page,ByteArray.size_append,size_zeros]; decide +kernel
  have blank : ∀ j < 4096, (zeros 4096 ++ tail).get! j = 0 := by
    intro j hj
    rw [get_append,size_zeros,ite_eq_left hj,get_zeros]
  have over : schedule (zeros 4096 ++ tail) (64*states.length) = schedule tail 0 := schedule_local fun j _ => by
    rw [get_append,size_zeros,ite_eq_right (by change ¬ 64*64+j < 4096; omega)]
    exact congrArg tail.get! (show 64*64+j-4096 = 0+j by omega)
  have start : initial = State.words ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩ := by decide +kernel
  have last : rounds (states.getLastD ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩).words (schedule tail 0) =
      #[0xad7facb2,0x586fc6e9,0x66c004d7,0xd1d16b02,0x4f5805ff,0x7cb47c7a,0x85dabd8b,0x48892ca7] := by decide +kernel
  rw [hashed,size,page,List.range'_concat,List.foldl_append,start,
    blocks_zeros states _ 0 states_chain (fun j hj => blank j hj)]
  simp only [List.foldl_cons,List.foldl_nil,Nat.zero_add,Nat.one_mul]
  rw [parts,over,last]
  decide +kernel

#print axioms zero_page
end MachoZeroPage
