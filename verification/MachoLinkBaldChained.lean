import MachoLinkImageChain
import MachoLinkTablesChainProofs
import MachoLinkLoads

/-! What dyld finds in a table of chained fixups that says what `Tables.Chain` says. -/
namespace MachoLink.Bald.Chained
open CoreLink
open MachoLink.Image (Format)
open MachoLink.Tables (Holds pack fits)
open MachoLink.Tables.Chain (Slot encode)

/-- Whether the format has signed pointers. -/
def signs : Format → Bool
  | .plain _ => false
  | .signed .. => true

/-- Whether targets count from the header. Those of signed pointers always do. -/
def counts : Format → Bool
  | .plain o => o
  | .signed o _ => o

/-- The bits for the number of an import. -/
def digits : Format → Nat
  | .plain _ => 24
  | .signed _ n => n

/-- What a slot tells dyld. -/
def told (f : Format) (base : Nat) (imports : Array Image.Import) (address : Nat) (s : Slot) : Option Pointer :=
  if s.bind then (imports[s.value]?).map fun i => { address, word := .bind i.origin i.name (i.addend+s.addend) i.optional, auth := s.auth }
  else some { address, word := .rebase (if counts f || s.auth.isSome then base+s.value else s.value), auth := s.auth, high := s.high }

private theorem bits_is (w low n : Nat) : Image.bits w low n = w/2^low%2^n := by unfold Image.bits; rw [Nat.shiftRight_eq_div_pow]

private theorem one (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem back (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl

section
variable {base : Nat} {imports : Array Image.Import} {address w v next high : Nat} {offs : Bool}

/-! One form of a word after the other, by its bits. -/

private theorem plain_slide (h63 : Image.bits w 63 1 = 0) (h44 : Image.bits w 44 7 = 0) (h0 : Image.bits w 0 36 = v) (h36 : Image.bits w 36 8 = high) :
    (Format.plain offs).decode base imports address w = .ok { address, word := .rebase (if offs then base+v else v), high := high } := by
  simp [Format.decode,Image.bit,h63,h44,h0,h36,require]

private theorem plain_bind {i : Image.Import} {n : Nat} (h63 : Image.bits w 63 1 = 1) (h32 : Image.bits w 32 19 = 0) (h0 : Image.bits w 0 24 = v) (h24 : Image.bits w 24 8 = n)
    (there : imports[v]? = some i) :
    (Format.plain offs).decode base imports address w = .ok { address, word := .bind i.origin i.name (i.addend+(n : Int)) i.optional } := by
  simp [Format.decode,Image.bit,h63,h32,h0,h24,there,require]

private theorem signed_slide {d : Nat} (h63 : Image.bits w 63 1 = 0) (h62 : Image.bits w 62 1 = 0) (h0 : Image.bits w 0 43 = v) (h43 : Image.bits w 43 8 = high) :
    (Format.signed offs d).decode base imports address w = .ok { address, word := .rebase (if offs then base+v else v), high := high } := by
  simp [Format.decode,Image.bit,h63,h62,h0,h43]

private theorem signed_own {d key diversity : Nat} {by_ : Bool} (h63 : Image.bits w 63 1 = 1) (h62 : Image.bits w 62 1 = 0) (h0 : Image.bits w 0 32 = v)
    (h32 : Image.bits w 32 16 = diversity) (h48 : Image.bits w 48 1 = by_.toNat) (h49 : Image.bits w 49 2 = key) :
    (Format.signed offs d).decode base imports address w = .ok { address, word := .rebase (base+v), auth := some ⟨key,diversity,by_⟩ } := by
  simp [Format.decode,Image.bit,h63,h62,h0,h32,h48,h49,back]

private theorem signed_bind {d t : Nat} {i : Image.Import} (h63 : Image.bits w 63 1 = 0) (h62 : Image.bits w 62 1 = 1) (hd : Image.bits w d (32-d) = 0)
    (h0 : Image.bits w 0 d = v) (h32 : Image.bits w 32 19 = t) (there : imports[v]? = some i) :
    (Format.signed offs d).decode base imports address w = .ok { address, word := .bind i.origin i.name (i.addend+(if t < 2^18 then (t : Int) else (t : Int)-2^19)) i.optional } := by
  simp [Format.decode,Image.bit,h63,h62,hd,h0,h32,there,require]

private theorem signed_both {d key diversity : Nat} {by_ : Bool} {i : Image.Import} (h63 : Image.bits w 63 1 = 1) (h62 : Image.bits w 62 1 = 1) (hd : Image.bits w d (32-d) = 0)
    (h0 : Image.bits w 0 d = v) (h32 : Image.bits w 32 16 = diversity) (h48 : Image.bits w 48 1 = by_.toNat) (h49 : Image.bits w 49 2 = key)
    (there : imports[v]? = some i) :
    (Format.signed offs d).decode base imports address w = .ok { address, word := .bind i.origin i.name i.addend i.optional, auth := some ⟨key,diversity,by_⟩ } := by
  simp [Format.decode,Image.bit,h63,h62,hd,h0,h32,h48,h49,back,there,require]
end

/-! The bits of a word made of fields. -/

private theorem outer {f : Format} {p next b a w : Nat} (h : w = pack (if signs f then [(51,p),(11,next),(1,b),(1,a)] else [(51,p),(12,next),(1,b)]))
    (ok : fits (if signs f then [(51,p),(11,next),(1,b),(1,a)] else [(51,p),(12,next),(1,b)]) = true) :
    f.next w = next*f.stride ∧ w%2^51 = p ∧ (signs f = false → Image.bits w 63 1 = b) ∧ (signs f = true → Image.bits w 62 1 = b ∧ Image.bits w 63 1 = a) := by
  cases f <;> simp only [signs,Bool.false_eq_true,ite_false,ite_true,Tables.fits_cons,Tables.fits_nil,and_true,pack] at h ok
  · refine ⟨?_,by omega,fun _ => ?_,nofun⟩
    · simp only [Format.next,Format.stride,bits_is]; omega
    · rw [bits_is]; omega
  · refine ⟨?_,by omega,nofun,fun _ => ⟨?_,?_⟩⟩
    · simp only [Format.next,Format.stride,bits_is]; omega
    · rw [bits_is]; omega
    · rw [bits_is]; omega

/-- Fields below bit 51. -/
private theorem inner {w low n v rest : Nat} (h : w%2^51 = v) (room : low+n ≤ 51) (is : v/2^low%2^n = rest) : Image.bits w low n = rest := by
  rw [bits_is,← is,← h]
  have : 2^51 = 2^low*2^(51-low) := by rw [← Nat.pow_add]; congr 1; omega
  rw [this,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- **One word.** It has the distance to the next one and what the slot says. -/
theorem word_read {f : Format} {s : Slot} {next w : Nat} (h : encode (signs f) s next = .ok w) (known : digits f = 16 ∨ digits f = 24)
    (few : s.bind = true → s.value < 2^digits f) :
    f.next w = next*f.stride ∧ ∀ {base imports address p}, told f base imports address s = some p → f.decode base imports address w = .ok p := by
  obtain ⟨bind,value,high,addend,auth⟩ := s
  simp only [encode,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true] at h
  obtain ⟨p,payload_,_,⟨fp,fw⟩,is⟩ := h
  obtain ⟨step,low,plain_,signed_⟩ := outer is.symm fw
  refine ⟨step,fun {base imports address q} says => ?_⟩
  cases f with
  | plain offs =>
    have top := plain_ rfl
    simp only [signs] at payload_
    cases bind <;> cases auth <;> simp only [Tables.Chain.payload,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq,reduceCtorEq] at payload_
    · obtain ⟨_,rfl,rfl⟩ := payload_
      simp only [Tables.fits_cons,Tables.fits_nil,and_true] at fp
      simp only [pack] at low
      simp only [told,counts,Bool.false_eq_true,ite_false,Option.isSome_none,Bool.or_false,Option.some.injEq] at says
      subst says
      exact plain_slide top (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) (inner low (by omega) (by omega))
    · obtain ⟨_,⟨rfl,small⟩,rfl⟩ := payload_
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le small
      simp only [Tables.fits_cons,Tables.fits_nil,and_true,Int.toNat_natCast] at fp
      simp only [pack,Int.toNat_natCast] at low
      simp only [told,ite_true,Option.map_eq_some_iff] at says
      obtain ⟨i,there,rfl⟩ := says
      exact plain_bind top (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) there
  | signed offs d =>
    obtain ⟨top,top'⟩ := signed_ rfl
    simp only [signs] at payload_
    simp only [digits] at known few
    cases bind <;> cases auth <;> simp only [Tables.Chain.payload,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at payload_
    · obtain ⟨_,rfl,rfl⟩ := payload_
      simp only [Tables.fits_cons,Tables.fits_nil,and_true] at fp
      simp only [pack] at low
      simp only [told,counts,Bool.false_eq_true,ite_false,Option.isSome_none,Bool.or_false,Option.some.injEq] at says
      subst says
      exact signed_slide top' top (inner low (by omega) (by omega)) (inner low (by omega) (by omega))
    · rename_i a
      obtain ⟨_,⟨rfl,rfl⟩,rfl⟩ := payload_
      obtain ⟨key,diversity,by_⟩ := a
      have := one by_
      simp only [Tables.fits_cons,Tables.fits_nil,and_true] at fp
      simp only [pack] at low
      simp only [told,counts,Bool.false_eq_true,ite_false,Option.isSome_some,Bool.or_true,ite_true,Option.some.injEq] at says
      subst says
      exact signed_own top' top (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) (inner low (by omega) (by omega))
    · obtain ⟨_,⟨rfl,small⟩,rfl⟩ := payload_
      obtain ⟨back,less⟩ := Tables.untwos_twos 18 small
      generalize Tables.twos 19 addend = t at *
      simp only [Tables.fits_cons,Tables.fits_nil,and_true] at fp
      simp only [pack] at low
      simp only [told,ite_true,Option.map_eq_some_iff] at says
      obtain ⟨i,there,rfl⟩ := says
      have few := few rfl
      have := signed_bind (offs := offs) (d := d) (base := base) (address := address) top' top (inner low (by omega) (by rcases known with rfl | rfl <;> omega))
        (inner low (by omega) (by rcases known with rfl | rfl <;> omega)) (inner low (by omega) (by omega)) there (t := t)
      rw [this,show (if t < 2^18 then (t : Int) else (t : Int)-2^19) = addend from back]
    · rename_i a
      obtain ⟨_,⟨rfl,rfl⟩,rfl⟩ := payload_
      obtain ⟨key,diversity,by_⟩ := a
      have := one by_
      simp only [Tables.fits_cons,Tables.fits_nil,and_true] at fp
      simp only [pack] at low
      simp only [told,ite_true,Option.map_eq_some_iff] at says
      obtain ⟨i,there,rfl⟩ := says
      have few := few rfl
      rw [signed_both (key := key) (diversity := diversity) (by_ := by_) top' top (inner low (by omega) (by rcases known with rfl | rfl <;> omega)) (inner low (by omega) (by rcases known with rfl | rfl <;> omega))
        (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) (inner low (by omega) (by omega)) there]
      simp
#print axioms word_read

/-! ## One page -/

section
variable {b : ByteArray} {f : Format} {cf : Tables.Chain.Format} {r : Region} {base : Nat} {imports : Array Image.Import}

/-- The address of a position in the file. -/
def addressOf (r : Region) (p : Nat) : Nat := r.address+(p-r.offset)

/-- The slot is stored in the segment, and its number fits. -/
structure Stored (f : Format) (r : Region) (x : Nat × Slot) : Prop where
  from_ : r.offset ≤ x.1
  end_ : x.1+8 ≤ r.offset+min r.size r.stored
  few : x.2.bind = true → x.2.value < 2^digits f

theorem Stored.at_ {x : Nat × Slot} (h : Stored f r x) : r.position (addressOf r x.1) 8 = some x.1 := by
  have := h.from_; have := h.end_
  unfold Region.position addressOf
  rw [ite_eq_left ⟨by omega,by omega⟩]
  congr 1; omega

/-- Slots and what they tell dyld. -/
def Tells (f : Format) (base : Nat) (imports : Array Image.Import) (r : Region) (g : List (Nat × Slot)) (ps : List Pointer) : Prop :=
  g.map (fun x => told f base imports (addressOf r x.1) x.2) = ps.map some

private theorem Tells.cons {x : Nat × Slot} {g : List (Nat × Slot)} {ps : List Pointer} (h : Tells f base imports r (x :: g) ps) :
    ∃ p qs, ps = p :: qs ∧ told f base imports (addressOf r x.1) x.2 = some p ∧ Tells f base imports r g qs := by
  unfold Tells at h
  cases ps with
  | nil => simp at h
  | cons p qs => simp only [List.map_cons,List.cons.injEq] at h; exact ⟨p,qs,rfl,h.1,h.2⟩

private theorem Tells.nil {ps : List Pointer} (h : Tells f base imports r [] ps) : ps = [] := by
  unfold Tells at h; simpa using h.symm

theorem page_read (signed : cf.arm64e = signs f) (by_ : cf.stride = f.stride) (known : digits f = 16 ∨ digits f = 24) {limit : Nat} :
    ∀ {g : List (Nat × Slot)} {words fuel}, Tables.Chain.chain cf limit g = .ok words → (∀ w ∈ words, Holds b w.position w.bytes) → (∀ x ∈ g, Stored f r x) →
    ∀ x ∈ g.head?, limit ≤ x.1+4*fuel → ∃ ws, Image.follow b f r (addressOf r limit) fuel (addressOf r x.1) = .ok ws ∧
      ∀ ps, Tells f base imports r g ps → ws.mapM (fun w => f.decode base imports w.1 w.2) = .ok ps
  | (p,s) :: rest, words, fuel, h, at_, stored, x, hx, enough => by
    simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx
    subst hx
    simp only [Tables.Chain.chain,bind_ok,require_ok,Tables.pure_ok,decide_eq_true_eq] at h
    obtain ⟨_,inside,next,hn,w,hw,later,hl,rfl⟩ := h
    have ⟨size,_⟩ := Tables.Chain.decode_encode hw
    have here := Tables.field_le (at_ _ (List.mem_cons_self ..)) size
    have mine := stored _ (List.mem_cons_self ..)
    have place := mine.at_
    have start := mine.from_
    rw [signed] at hw
    obtain ⟨step,decode⟩ := word_read hw known mine.few
    simp only at here enough place start
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    have before : addressOf r p < addressOf r limit := by unfold addressOf; omega
    cases rest with
    | nil =>
      simp only [Tables.Chain.link,Except.ok.injEq] at hn
      subst hn
      refine ⟨[(addressOf r p,w)],by simp [Image.follow,before,place,here,step,require],fun ps tells => ?_⟩
      obtain ⟨p,qs,rfl,one,rest⟩ := tells.cons
      rw [rest.nil]; simp [decode one]
    | cons y rest =>
      obtain ⟨q,t⟩ := y
      simp only [Tables.Chain.link,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hn
      obtain ⟨_,⟨less,even⟩,rfl⟩ := hn
      have whole : (q-p)/cf.stride*cf.stride = q-p := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero even)
      rw [by_] at whole step
      rw [whole] at step
      have wide : 4 ≤ f.stride ∧ 4 ∣ f.stride := by cases f <;> simp [Format.stride]
      have far : 4 ≤ q-p := by
        have := Nat.dvd_trans wide.2 (Nat.dvd_of_mod_eq_zero (by_ ▸ even))
        exact Nat.le_of_dvd (by omega) this
      obtain ⟨ws,run,all⟩ := page_read signed by_ known (fuel := fuel) hl (fun w hw => at_ w (by simp [hw])) (fun x m => stored x (List.mem_cons_of_mem _ m)) (q,t) (by simp)
        (by simp only; omega)
      refine ⟨(addressOf r p,w) :: ws,?_,fun ps tells => ?_⟩
      · have : addressOf r p+(q-p) = addressOf r q := by unfold addressOf; omega
        simp [Image.follow,before,place,here,step,require,show q-p ≠ 0 by omega,this,run]
      · obtain ⟨p,qs,rfl,one,rest⟩ := tells.cons
        simp [decode one,all _ rest]
#print axioms page_read

/-! ## All pages of a segment -/

/-- The chain of page `i`, as `segmentPointers` reads it. -/
def pageOf (b : ByteArray) (f : Format) (r : Region) (base page p : Nat) (imports : Array Image.Import) (i : Nat) : Result (List Pointer) := do
  let start ← field b (p+22+2*i) 2
  if start = 0xffff then return []
  require (start < page) s!"a chain of {r.name} starts at {start}"
  let first := r.address+page*i
  let words ← Image.follow b f r (first+page) (page/4+1) (first+start)
  words.mapM fun w => f.decode base imports w.1 w.2

theorem pages_read (signed : cf.arm64e = signs f) (by_ : cf.stride = f.stride) (known : digits f = 16 ∨ digits f = 24) {page p : Nat} (small : page ≤ 0xffff) :
    ∀ {groups : List (List (Nat × Slot))} {i : Nat} {starts words} {pss : List (List Pointer)},
    Tables.Chain.pageStarts cf page (r.offset+page*i) groups = .ok (starts,words) → (∀ w ∈ words, Holds b w.position w.bytes) →
    (∀ k v, starts[k]? = some v → field b (p+22+2*(i+k)) 2 = .ok v) → (∀ g ∈ groups, ∀ x ∈ g, Stored f r x) →
    groups.map (fun g => g.map (fun x => told f base imports (addressOf r x.1) x.2)) = pss.map (·.map some) →
    (List.range' i groups.length).mapM (pageOf b f r base page p imports) = .ok pss
  | [], i, _, _, pss, h, _, _, _, tells => by
    have : pss = [] := by simpa using tells.symm
    subst this; rfl
  | g :: groups, i, starts, words, pss, h, at_, table, stored, tells => by
    simp only [Tables.Chain.pageStarts,bind_ok,Tables.pure_ok,Prod.mk.injEq] at h
    obtain ⟨first,hf,here,hw,⟨later,rest⟩,hr,rfl,rfl⟩ := h
    cases pss with
    | nil => simp at tells
    | cons ps pss =>
      simp only [List.map_cons,List.cons.injEq] at tells
      have next : r.offset+page*i+page = r.offset+page*(i+1) := by rw [Nat.mul_succ]; omega
      rw [next] at hr
      have tail := pages_read signed by_ known small (p := p) (i := i+1) hr (fun w hw => at_ w (by simp [hw])) (fun k v hk => by
          have := table (k+1) v (by simpa using hk)
          rwa [show i+(k+1) = i+1+k by omega] at this) (fun g m => stored g (List.mem_cons_of_mem _ m)) tells.2
      have head := table 0 first (by simp)
      simp only [Nat.add_zero] at head
      have one : pageOf b f r base page p imports i = .ok ps := by
        unfold pageOf
        cases g with
        | nil =>
          simp only [Tables.Chain.firstStart,Except.ok.injEq,Tables.Chain.noStart] at hf
          have : ps = [] := by simpa using tells.1.symm
          subst hf; subst this
          simp [head]
        | cons x g =>
          obtain ⟨q,s⟩ := x
          simp only [Tables.Chain.firstStart,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hf
          obtain ⟨_,⟨low,high⟩,rfl⟩ := hf
          have inside : q+8 ≤ r.offset+page*i+page := by
            have hw := hw
            simp only [Tables.Chain.chain,bind_ok,require_ok,decide_eq_true_eq] at hw
            exact hw.choose_spec.1
          obtain ⟨ws,run,all⟩ := page_read (base := base) (imports := imports) signed by_ known (fuel := page/4+1) hw (fun w hw => at_ w (by simp [hw]))
            (stored _ (List.mem_cons_self ..)) (q,s) (by simp) (by simp only; omega)
          have e1 : r.address+page*i+page = addressOf r (r.offset+page*i+page) := by unfold addressOf; omega
          have e2 : r.address+page*i+(q-(r.offset+page*i)) = addressOf r q := by unfold addressOf; omega
          simp only [head,e1]
          have n1 : q-(r.offset+page*i) ≠ 65535 := by omega
          have n2 : q-(r.offset+page*i) < page := by omega
          simp [n1,n2,require]
          exact ⟨ws,by rw [e2]; exact run,all ps tells.1⟩
      simp [List.range'_succ,one,tail]
#print axioms pages_read
end

/-! ## Imports -/

theorem ordinal_read {n o : Nat} {x : Origin} (known : n = 8 ∨ n = 16) (h : Tables.Chain.ordinal n x = .ok o) :
    o < 2^n ∧ Image.origin (if o > 2^n-16 then (o : Int)-2^n else (o : Int)) = .ok x := by
  rcases known with rfl | rfl <;> cases x <;> simp only [Tables.Chain.ordinal,bind_ok,require_ok,Tables.pure_ok,decide_eq_true_eq,Except.ok.injEq] at h
  case inl.library i | inr.library i =>
    obtain ⟨_,less,rfl⟩ := h
    refine ⟨by omega,?_⟩
    rw [ite_eq_right (by omega)]
    rfl
  all_goals subst h; exact ⟨by decide,rfl⟩

private theorem signed_back {n m : Nat} {x : Int} (known : 8*n = m+1) (h : Tables.signedFits (m+1) x = true) : signed n (Tables.twos (m+1) x) = x := by
  have := (Tables.untwos_twos m h).1
  unfold signed; rw [known]; exact this

private theorem split_le : ∀ (n m v : Nat), Tables.le (n+m) v = Tables.le n (v%256^n) ++ Tables.le m (v/256^n)
  | 0, m, v => by simp [Tables.le]
  | n+1, m, v => by
    rw [show n+1+m = (n+m)+1 by omega,Tables.le,split_le n m,Tables.le,List.cons_append]
    congr 1
    · congr 1
      rw [Nat.mod_mod_of_dvd]
      exact ⟨256^n,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    · congr 2
      · rw [Nat.pow_succ,Nat.mul_comm (256^n),Nat.mod_mul_right_div_self]
      · rw [Nat.pow_succ,Nat.mul_comm (256^n),Nat.div_div_eq_div_mul]

/-- **One import**, with its name. -/
theorem import_read {b : ByteArray} {kind place names stop p : Nat} {i : Tables.Chain.Import} {fs l n} (known : kind = 1 ∨ kind = 2 ∨ kind = 3)
    (hf : Tables.Chain.importFields kind place i = .ok fs) (hr : Tables.record fs = .ok l) (at_ : Holds b p l)
    (hn : Tables.nameBytes i.name = .ok n) (text : Holds b (names+place) (n ++ [0])) (fit : names+place+n.length < stop) :
    Image.readImport b kind names stop p = .ok ⟨i.origin,i.name,i.addend,i.optional⟩ := by
  obtain ⟨same_name,clean⟩ := Tables.nameBytes_ok hn
  have called := Loads.name_read text clean fit
  rw [show Image.letters n = i.name from same_name] at called
  have opt := one i.optional
  rcases known with rfl | rfl | rfl
  · simp only [Tables.Chain.importFields,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨o,ho,_,⟨small,none_⟩,rfl⟩ := hf
    obtain ⟨less,read⟩ := ordinal_read (.inl rfl) ho
    obtain ⟨f,_⟩ := Tables.record_read hr at_
    simp only [Tables.fits_cons,Tables.fits_nil,and_true] at small
    simp only [pack] at f
    generalize e : o+2^8*(i.optional.toNat+2^1*(place+2^23*0)) = w at f
    have e1 : Image.bits w 0 8 = o := by rw [bits_is]; omega
    have e2 : Image.bits w 8 1 = i.optional.toNat := by rw [bits_is]; omega
    have e3 : Image.bits w 9 23 = place := by rw [bits_is]; omega
    simp [Image.readImport,f,e1,e2,e3,Image.bit,back,called,none_]
    simpa using read
  · simp only [Tables.Chain.importFields,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true] at hf
    obtain ⟨o,ho,_,⟨small,add⟩,rfl⟩ := hf
    obtain ⟨less,read⟩ := ordinal_read (.inl rfl) ho
    obtain ⟨f,_,hr,at_⟩ := Tables.record_read hr at_
    obtain ⟨g,_⟩ := Tables.record_read hr at_
    simp only [Tables.fits_cons,Tables.fits_nil,and_true] at small
    simp only [pack] at f
    generalize e : o+2^8*(i.optional.toNat+2^1*(place+2^23*0)) = w at f
    have e1 : Image.bits w 0 8 = o := by rw [bits_is]; omega
    have e2 : Image.bits w 8 1 = i.optional.toNat := by rw [bits_is]; omega
    have e3 : Image.bits w 9 23 = place := by rw [bits_is]; omega
    simp [Image.readImport,f,g,e1,e2,e3,Image.bit,back,called,signed_back (n := 4) (m := 31) rfl add]
    simpa using read
  · simp only [Tables.Chain.importFields,bind_ok,require_ok,Tables.pure_ok,Bool.and_eq_true] at hf
    obtain ⟨o,ho,_,⟨small,add⟩,rfl⟩ := hf
    obtain ⟨less,read⟩ := ordinal_read (.inr rfl) ho
    obtain ⟨_,m,rfl⟩ : _ ∧ ∃ m, l = Tables.le 8 _ ++ m := by
      obtain ⟨a,m,_,e⟩ := Tables.record_cons hr; exact ⟨a,m,e⟩
    obtain ⟨_,_,hr,rest⟩ := Tables.record_read hr at_
    obtain ⟨g,_⟩ := Tables.record_read hr rest
    have whole := (Tables.holds_append.mp at_).1
    rw [show 8 = 4+4 from rfl,split_le 4 4] at whole
    obtain ⟨low,high⟩ := Tables.holds_append.mp whole
    simp only [Tables.fits_cons,Tables.fits_nil,and_true] at small
    simp only [pack] at low high
    rw [Tables.le_length] at high
    have f := Tables.field_le low (Nat.mod_lt _ (by decide))
    generalize e : (o+2^16*(i.optional.toNat+2^1*(0+2^15*(place+2^32*0)))) = w at f high
    have h := Tables.field_le high (by omega)
    have e4 : w/256^4 = place := by omega
    rw [e4] at h
    generalize e' : w%256^4 = u at f
    have e1 : Image.bits u 0 16 = o := by rw [bits_is]; omega
    have e2 : Image.bits u 16 1 = i.optional.toNat := by rw [bits_is]; omega
    have e3 : Image.bits u 17 15 = 0 := by rw [bits_is]; omega
    simp [Image.readImport,f,g,h,e1,e2,e3,Image.bit,back,called,signed_back (n := 8) (m := 63) rfl add,require]
    simpa using read
#print axioms import_read

end MachoLink.Bald.Chained
