import MachoLinkMeaning
import MachoLinkTables
import MachoLinkRelocProofs

/-! Relocating a section in place, one field after another. The claim computes every field from the contents of the
object file. A linker that writes a field before it reads the next gets the same, since fixups share no bytes. -/
namespace MachoLink.InPlace
open CoreLink MachoLink.Reloc MachoLink.Meaning

/-! ## The bytes of one fixup -/

/-- The byte is one that the fixup reads or writes: in its field, or in the opcode of a load that x86-64 may replace. -/
def Touches (arch : Arch) (f : Fixup) (j : Nat) : Prop :=
  f.offset ≤ j+(if arch = .x64 ∧ (f.kind.code = 3 ∨ f.kind.code = 9) then 3 else 0) ∧ j < f.offset+f.kind.width

theorem field_same {a b : ByteArray} {p n : Nat} (size : b.size = a.size) (same : ∀ j, p ≤ j → j < p+n → b.data[j]? = a.data[j]?) :
    field b p n = field a p n := by
  have byte : ∀ j, b.data[j]? = a.data[j]? → Relr.Elf.bytes b j = Relr.Elf.bytes a j := by
    have get : ∀ (d : ByteArray) j, Relr.Elf.bytes d j = (d.data[j]?.map UInt8.toNat).getD 0 := by
      intro d j
      unfold Relr.Elf.bytes
      split
      · rename_i lt; rw [Array.getElem?_eq_getElem (show j < d.data.size from lt)]; rfl
      · rename_i ge; rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge)]; rfl
    intro j h; rw [get,get,h]
  unfold field
  rw [size]
  split
  · congr 1
    unfold Relr.Elf.number
    congr 1
    unfold Relr.Store.read
    exact List.map_congr_left fun i mem => by
      have := List.mem_range.mp mem
      exact byte _ (same (p+i) (by omega) (by omega))
  · rfl

/-- Only a load of a cell can become a computation of the address. -/
theorem aim_direct {c : Context} {s : Site} {f : Fixup} {stored : Nat} {r : Rule} {t : Int}
    (h : aim c s f stored = .ok (r,.address t true)) : rule c.arch f.kind = some r ∧ r.load = true := by
  unfold aim at h
  split at h
  · rename_i r' found
    have cells {d : Reloc.Resolved} {o : Option Int} {n : Int} (h : (cell d o r'.load n >>= fun a => Except.ok (r',a)) = .ok (r,.address t true)) :
        r' = r ∧ r.load = true := by
      obtain ⟨a,got,h⟩ := bind_ok.mp h
      cases h
      refine ⟨rfl,?_⟩
      unfold cell at got
      split at got
      · cases got
      · exact (require_then got).1
      · cases got
    have never {m : Result Int} {P : Prop} (h : (m >>= fun a => Except.ok (r',Aim.address a false)) = .ok (r,.address t true)) : P := by
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
    suffices r' = r ∧ r.load = true by obtain ⟨rfl,l⟩ := this; exact ⟨found,l⟩
    split at h
    · obtain ⟨_,h⟩ := require_then h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
    · split at h
      · dsimp only at h
        split at h
        · obtain ⟨_,h⟩ := require_then h
          exact never h
        · obtain ⟨_,h⟩ := require_then h
          exact never h
        · cases h
      · split at h
        · obtain ⟨_,h⟩ := require_then h
          split at h
          · exact cells h
          · exact cells h
          · split at h
            · split at h
              · cases h
              · exact never h
            · exact never h
          · split at h
            · cases h
            · cases h
            · split at h <;> cases h
            · exact never h
        · cases h
  · cases h

theorem load_code {f : Fixup} {r : Rule} (found : rule .x64 f.kind = some r) (load : r.load = true) :
    f.kind.code = 3 ∨ f.kind.code = 9 := by
  unfold rule at found
  split at found <;> first | (cases found; first | exact Bool.noConfusion load | omega | exact absurd rfl (by assumption)) | cases found

variable {c : Context} {s : Site} {f : Fixup}

/-- Whether a fixup may replace an opcode decides if it looks at one. -/
private theorem opcode {stored : Nat} {r : Rule} {t : Int} (aimed : aim c s f stored = .ok (r,.address t true)) (x64 : c.arch = .x64) :
    f.kind.code = 3 ∨ f.kind.code = 9 := by
  obtain ⟨found,load⟩ := aim_direct aimed
  rw [x64] at found
  exact load_code found load

/-- So does the instruction before the field, if it is one that the linker may replace. -/
theorem lea_same {a b : ByteArray} (size : b.size = a.size) (x64 : c.arch = .x64) (code : f.kind.code = 3 ∨ f.kind.code = 9)
    (wide : 0 < f.kind.width) (same : ∀ j, Touches c.arch f j → b.data[j]? = a.data[j]?) : loadToLea b f.offset = loadToLea a f.offset := by
  unfold loadToLea
  by_cases room : 3 ≤ f.offset
  · rw [field_same size fun j lo hi => same j ?_]
    unfold Touches
    rw [ite_eq_left ⟨x64,code⟩]
    omega
  · simp only [room,decide_false]; rfl

/-- `apply` for a linker that may refer to another place instead, such as a thunk. -/
def through (turn : Rule → Aim → Aim) (c : Context) (s : Site) (f : Fixup) (data : ByteArray) : Result Reloc.Output := do
  require (legal c.arch f) s!"malformed relocation of type {f.kind.code}"
  let stored ← field data f.offset f.kind.width
  let (r,a) ← aim c s f stored
  require (r.form.width == f.kind.width) "relocation has the wrong width"
  emit c s f data stored r.form (turn r a)

theorem through_id : through (fun _ a => a) = apply := rfl

/-- It does not make a load compute an address if the fixup does not say so. -/
def Mild (turn : Rule → Aim → Aim) : Prop := ∀ r a t, turn r a = .address t true → ∃ t', a = .address t' true

variable {turn : Rule → Aim → Aim}

/-- A fixup only depends on its own bytes. -/
theorem through_same {a b : ByteArray} (mild : Mild turn) (size : b.size = a.size)
    (same : ∀ j, Touches c.arch f j → b.data[j]? = a.data[j]?) : through turn c s f b = through turn c s f a := by
  unfold through
  rw [field_same size fun j lo hi => same j ⟨by omega,hi⟩]
  congr 1; funext _
  cases field a f.offset f.kind.width with
  | error _ => rfl
  | ok stored =>
    change (aim c s f stored >>= _) = (aim c s f stored >>= _)
    cases aimed : aim c s f stored with
    | error _ => rfl
    | ok p =>
      obtain ⟨r,a'⟩ := p
      change (require _ _ >>= _) = (require _ _ >>= _)
      by_cases wide : (r.form.width == f.kind.width) = true
      · rw [wide]
        have plain (old : Nat) (v : Int) : store c s f b r.form old v false = store c s f a r.form old v false := rfl
        change emit c s f b stored r.form (turn r a') = emit c s f a stored r.form (turn r a')
        cases turned : turn r a' with
        | bound => rfl
        | constant v => rfl
        | address v direct =>
          cases direct with
          | false => rfl
          | true =>
            obtain ⟨_,rfl⟩ := mild _ _ _ turned
            have done : store c s f b r.form stored v true = store c s f a r.form stored v true := by
              unfold store
              by_cases x64 : c.arch = .x64
              · have positive : 0 < f.kind.width := by
                  rw [← beq_iff_eq.mp wide]
                  obtain ⟨found,load⟩ := aim_direct aimed
                  rw [x64] at found
                  unfold rule at found
                  split at found <;> first | (cases found; first | exact Bool.noConfusion load | exact absurd rfl (by assumption) | decide) | cases found
                rw [lea_same size x64 (opcode aimed x64) positive same]
              · have : (c.arch == .x64) = false := by simpa using x64
                simp only [this,Bool.and_false]; rfl
            unfold emit
            cases form : r.form with
            | number _ => rfl
            | _ => rw [form] at done; exact done
      · have : (r.form.width == f.kind.width) = false := by simpa using wide
        rw [this]; rfl

/-- What the output of a fixup may write. -/
structure Within (touches : Nat → Prop) (out : Reloc.Output) : Prop where
  patches : ∀ ps, out = .store ps → ∀ p ∈ ps, ∀ j, p.offset ≤ j → j < p.offset+p.width → touches j
  pointer : ∀ p, out = .pointer p → ∀ j, p.offset ≤ j → j < p.offset+8 → touches j

private theorem emit_patches {data : ByteArray} {old : Nat} {form : Form} {a : Aim} {ps : List Patch}
    (h : emit c s f data old form a = .ok (.store ps)) :
    ∀ p ∈ ps, (p.offset = f.offset ∧ p.width = form.width) ∨
      ((∃ t, a = .address t true) ∧ c.arch = .x64 ∧ 3 ≤ f.offset ∧ p = ⟨f.offset-2,1,0x8d⟩) := by
  have stored {v : Int} {d : Bool} (h : store c s f data form old v d = .ok (.store ps)) :
      ∀ p ∈ ps, (p.offset = f.offset ∧ p.width = form.width) ∨ (d = true ∧ c.arch = .x64 ∧ 3 ≤ f.offset ∧ p = ⟨f.offset-2,1,0x8d⟩) := by
    intro p mem
    obtain ⟨_,eq,st⟩ := store_stored h
    cases eq
    refine (st.only p mem).imp_right fun ⟨x64,room,is⟩ => ⟨?_,x64,room,is⟩
    cases d with
    | true => rfl
    | false =>
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
      cases List.mem_singleton.mp mem
      have := congrArg Patch.offset is
      simp only at this
      omega
  have fixed {v : Int} (h : store c s f data form old v false = .ok (.store ps)) :
      ∀ p ∈ ps, (p.offset = f.offset ∧ p.width = form.width) ∨
        ((∃ t, a = .address t true) ∧ c.arch = .x64 ∧ 3 ≤ f.offset ∧ p = ⟨f.offset-2,1,0x8d⟩) :=
    fun p mem => (stored h p mem).imp_right fun h => nomatch h.1
  unfold emit at h
  dsimp only at h
  split at h
  · obtain ⟨_,h⟩ := require_then h
    cases h
  · obtain ⟨_,h⟩ := require_then h
    obtain ⟨_,h⟩ := require_then h
    exact fixed h
  · split at h
    · split at h
      · obtain ⟨_,h⟩ := require_then h
        exact fixed h
      · split at h
        · obtain ⟨_,h⟩ := require_then h
          cases h
        · exact fixed h
    · intro p mem
      refine (stored h p mem).imp_right fun ⟨d,rest⟩ => ⟨⟨_,by rw [d]⟩,rest⟩

/-- A fixup only changes its own bytes. -/
theorem through_within {data : ByteArray} {out : Reloc.Output} (mild : Mild turn) (h : through turn c s f data = .ok out) :
    Within (Touches c.arch f) out := by
  obtain ⟨_,h⟩ := require_then h
  obtain ⟨stored,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨r,a⟩,aimed,h⟩ := bind_ok.mp h
  obtain ⟨width,h⟩ := require_then h
  have width : r.form.width = f.kind.width := by simpa using width
  constructor
  · rintro ps rfl p mem j lo hi
    rcases emit_patches h p mem with ⟨po,pw⟩ | ⟨⟨t,turned⟩,x64,room,rfl⟩
    · exact ⟨by omega,by omega⟩
    · obtain ⟨_,rfl⟩ := mild _ _ _ turned
      have code := opcode aimed x64
      refine ⟨?_,?_⟩
      · rw [ite_eq_left ⟨x64,code⟩]; simp only at lo; omega
      · simp only at hi; omega
  · rintro p rfl j lo hi
    obtain ⟨po,form,_⟩ := emit_means h
    rw [form] at width
    change 8 = f.kind.width at width
    exact ⟨by omega,by omega⟩

/-! ## Fixups one after another -/

/-- A field to fill in: what it has to hold, given the section's bytes, and which of them that depends on or changes. -/
structure Want where
  out : ByteArray → Result Reloc.Output
  touches : Nat → Prop
  same : ∀ a b : ByteArray, b.size = a.size → (∀ j, touches j → b.data[j]? = a.data[j]?) → out b = out a
  within : ∀ a o, out a = .ok o → Within touches o

/-- What the claim wants of a fixup, or a linker instead. -/
def want (turn : Rule → Aim → Aim) (mild : Mild turn) (c : Context) (s : Site) (f : Fixup) : Want where
  out := through turn c s f
  touches := Touches c.arch f
  same := fun _ _ => through_same mild
  within := fun _ _ => through_within mild

/-- What a linker does for one field. If dyld fills it in, it may hold anything for a symbol that dyld looks up. For an address
of this image it holds that. -/
def Writes (now next : ByteArray) : Reloc.Output → Prop
  | .store ps => ps.foldlM (fun b p => Patch.put b p.offset (le p.width p.value)) now = .ok next
  | .pointer p => ∃ v, Patch.put now p.offset (le 8 v) = .ok next ∧ ∀ a, p.to = .here a → v = (BitVec.ofInt 64 a).toNat

/-- `now` is `data` with these numbers in place, and with pointers where dyld changes them. -/
structure After (data : ByteArray) (outs : List Reloc.Output) (now : ByteArray) : Prop where
  rest : ∃ d, patched data outs = .ok d ∧ now.size = d.size ∧
    ∀ j, (∀ o ∈ filled outs, j < o ∨ o+8 ≤ j) → now.data[j]? = d.data[j]?
  pointers : ∀ p, .pointer p ∈ outs → p.offset+8 ≤ now.size ∧
    ∀ a, p.to = .here a → field now p.offset 8 = .ok (BitVec.ofInt 64 a).toNat

private theorem push_single (out : ByteArray) (b : UInt8) : out.push b = out++single b := by
  apply ByteArray.ext
  rw [ByteArray.data_append,ByteArray.data_push]
  exact Array.push_eq_append

private theorem pushes (l : List Nat) : ∀ (out : ByteArray) (v : Nat),
    (l.foldl (fun (s : ByteArray × Nat) _ => (s.1.push (UInt8.ofNat s.2),s.2/256)) (out,v)).1 = out++putFixed l.length v := by
  induction l with
  | nil => intro out v; exact ByteArray.append_empty.symm
  | cons _ l ih =>
    intro out v
    rw [List.foldl_cons,ih,List.length_cons,putFixed,← ByteArray.append_assoc]
    congr 1
    have : UInt8.ofNat v = UInt8.ofNat (v%256) := by apply UInt8.toNat_inj.mp; simp
    rw [this]
    exact push_single _ _

theorem le_fixed (n v : Nat) : le n v = putFixed n v := by
  have := pushes (List.range' 0 n) (ByteArray.emptyWithCapacity n) v
  rw [List.length_range'] at this
  unfold le
  simp [Std.Legacy.Range.forIn_eq_forIn_range'] at this ⊢
  exact this.trans ByteArray.empty_append

theorem le_size (n v : Nat) : (le n v).size = n := by
  rw [le_fixed]
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [putFixed,ByteArray.size_append,ih]; exact Nat.add_comm 1 n

/-- The byte at `j` of what `put` made. -/
private theorem put_get {b c x : ByteArray} {p : Nat} (ok : Patch.put b p x = .ok c) (j : Nat) :
    c.data[j]? = if p ≤ j ∧ j < p+x.size then x.data[j-p]? else b.data[j]? := by
  obtain ⟨size,room,here,out⟩ := Patch.put_exact ok
  split
  · rename_i h
    have get := congrArg (fun d : ByteArray => d.data[j-p]?) here
    simp only [ByteArray.data_extract,Array.getElem?_extract] at get
    have sc : c.data.size = b.size := size
    rw [ite_eq_left (by omega),show p+(j-p) = j by omega] at get
    exact get
  · exact out j (by omega)

/-- The same write to other contents. -/
private theorem put_alike {a a' b x : ByteArray} {p : Nat} (size : a.size = b.size) (ok : Patch.put a p x = .ok a') :
    ∃ b' : ByteArray, Patch.put b p x = .ok b' ∧ a'.size = b'.size ∧ ∀ j : Nat, a.data[j]? = b.data[j]? → a'.data[j]? = b'.data[j]? := by
  obtain ⟨sa,room,_⟩ := Patch.put_exact ok
  have made : ∃ b' : ByteArray, Patch.put b p x = .ok b' := ⟨_,by unfold Patch.put; rw [ite_eq_left (by omega)]⟩
  obtain ⟨b',made⟩ := made
  refine ⟨b',made,by rw [sa,(Patch.put_exact made).1,size],fun j h => ?_⟩
  rw [put_get ok,put_get made,h]

private theorem puts_alike {ps : List Patch} : ∀ {a a' b : ByteArray}, a.size = b.size →
    ps.foldlM (fun b p => Patch.put b p.offset (le p.width p.value)) a = .ok a' →
    ∃ b' : ByteArray, ps.foldlM (fun b p => Patch.put b p.offset (le p.width p.value)) b = .ok b' ∧ a'.size = b'.size ∧ a'.size = a.size ∧
      (∀ j : Nat, a.data[j]? = b.data[j]? → a'.data[j]? = b'.data[j]?) ∧
      ∀ j : Nat, (∀ p ∈ ps, j < p.offset ∨ p.offset+p.width ≤ j) → a'.data[j]? = a.data[j]? := by
  induction ps with
  | nil => intro a a' b size ok; cases ok; exact ⟨b,rfl,size,rfl,fun _ h => h,fun _ _ => rfl⟩
  | cons p ps ih =>
    intro a a' b size ok
    rw [List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok.mp ok
    obtain ⟨n,one',size',same⟩ := put_alike size one
    obtain ⟨b',more',size'',kept,same',out⟩ := ih size' more
    refine ⟨b',by rw [List.foldlM_cons,one']; exact more',size'',kept.trans (Patch.put_exact one).1,fun j h => same' j (same j h),fun j h => ?_⟩
    rw [out j fun q mem => h q (.tail _ mem),put_get one,le_size,ite_eq_right]
    have := h p (.head _)
    omega

theorem field_put {b c : ByteArray} {p v : Nat} (small : v < 2^64) (ok : Patch.put b p (le 8 v) = .ok c) : field c p 8 = .ok v := by
  obtain ⟨size,room,_⟩ := Patch.put_exact ok
  rw [le_size] at room
  have byte (i : Nat) (h : i < 8) : Relr.Elf.bytes c (p+i) = ((putFixed 8 v).data[i]?.map UInt8.toNat).getD 0 := by
    have got := put_get ok (p+i)
    rw [le_size,ite_eq_left (by omega),show p+i-p = i by omega,le_fixed] at got
    rw [← got,Array.getElem?_eq_getElem (show p+i < c.data.size by have : c.data.size = b.size := size; omega)]
    unfold Relr.Elf.bytes
    rw [dite_eq_left (show p+i < c.size by omega)]; rfl
  have digits : ∀ n v i, i < n → ((putFixed n v).data[i]?.map UInt8.toNat).getD 0 = v/256^i%256 := by
    intro n
    induction n with
    | zero => intro _ _ h; cases h
    | succ n ih =>
      intro v i h
      rw [putFixed,ByteArray.data_append,Array.getElem?_append]
      cases i with
      | zero => simp [single]
      | succ i =>
        rw [ite_eq_right (show ¬i+1 < (single (.ofNat (v%256))).data.size by change ¬i+1 < 1; omega)]
        change ((putFixed n (v/256)).data[i+1-1]?.map UInt8.toNat).getD 0 = _
        rw [Nat.add_sub_cancel,ih _ _ (by omega),Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
  have all : ∀ n q w, (∀ i, i < n → Relr.Elf.bytes c (q+i) = w/256^i%256) → Relr.Elf.number c q n = w%256^n := by
    intro n
    induction n with
    | zero => intro q w _; rw [Nat.pow_zero,Nat.mod_one]; rfl
    | succ n ih =>
      intro q w h
      rw [Tables.number_succ,ih (q+1) (w/256) fun i lt => ?_]
      · have := h 0 (by omega)
        rw [Nat.pow_zero,Nat.div_one,Nat.add_zero] at this
        rw [this,Nat.pow_succ,Nat.mul_comm (256^n),Nat.mod_mul]
      · have := h (i+1) (by omega)
        rw [show q+1+i = q+(i+1) by omega,this,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
  unfold field
  rw [ite_eq_left (by omega),all 8 p v fun i h => by rw [byte i h,digits 8 v i h]]
  exact congrArg _ (Nat.mod_eq_of_lt small)

theorem After.none (data : ByteArray) : After data [] data := ⟨⟨data,rfl,rfl,fun _ _ => rfl⟩,fun _ h => nomatch h⟩

/-- One more field. -/
theorem After.one {data now next : ByteArray} {outs : List Reloc.Output} {o : Reloc.Output} {touches : Nat → Prop}
    (h : After data outs now) (writes : Writes now next o) (within : Within touches o)
    (apart : ∀ o' ∈ outs, ∀ p, o' = .pointer p → ∀ j, p.offset ≤ j → j < p.offset+8 → ¬touches j) :
    After data (outs++[o]) next ∧ next.size = now.size ∧ ∀ j, ¬touches j → next.data[j]? = now.data[j]? := by
  obtain ⟨⟨d,made,size,rest⟩,pointers⟩ := h
  have split : patched data (outs++[o]) = patched d [o] := by
    unfold patched patches at made ⊢
    rw [List.flatMap_append,List.foldlM_append,made]; rfl
  have grown : filled (outs++[o]) = filled outs++filled [o] := List.filterMap_append
  suffices all : next.size = now.size ∧ (∀ j, ¬touches j → next.data[j]? = now.data[j]?) ∧
      (∃ d', patched d [o] = .ok d' ∧ next.size = d'.size ∧
        ∀ j, (∀ p ∈ filled [o], j < p ∨ p+8 ≤ j) → now.data[j]? = d.data[j]? → next.data[j]? = d'.data[j]?) ∧
      ∀ p, o = .pointer p → p.offset+8 ≤ next.size ∧ ∀ a, p.to = .here a → field next p.offset 8 = .ok (BitVec.ofInt 64 a).toNat by
    obtain ⟨size',out,⟨d',made',sizes,same⟩,new⟩ := all
    refine ⟨⟨⟨d',split.trans made',sizes,fun j h => ?_⟩,fun p mem => ?_⟩,size',out⟩
    · rw [grown] at h
      exact same j (fun p mem => h p (List.mem_append_right _ mem)) (rest j fun p mem => h p (List.mem_append_left _ mem))
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨room,holds⟩ := pointers p mem
        refine ⟨size' ▸ room,fun a is => ?_⟩
        rw [field_same size' fun j lo hi => out j (apart _ mem p rfl j lo hi)]
        exact holds a is
      · exact new p (List.mem_singleton.mp mem).symm
  cases o with
  | store ps =>
    have whole : patched d [.store ps] = ps.foldlM (fun b p => Patch.put b p.offset (le p.width p.value)) d := by
      unfold patched patches
      rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    obtain ⟨d',made',sizes,kept,same,out⟩ := puts_alike size writes
    refine ⟨kept,fun j no => out j fun p mem => ?_,⟨d',whole.trans made',sizes,fun j _ h => same j h⟩,nofun⟩
    by_cases here : p.offset ≤ j ∧ j < p.offset+p.width
    · exact absurd (within.patches ps rfl p mem j here.1 here.2) no
    · omega
  | pointer p =>
    obtain ⟨v,put,holds⟩ := writes
    obtain ⟨kept,room,_⟩ := Patch.put_exact put
    rw [le_size] at room
    refine ⟨kept,fun j no => ?_,⟨d,rfl,kept.trans size,fun j h same => ?_⟩,?_⟩
    · rw [put_get put,le_size,ite_eq_right fun h => no (within.pointer p rfl j h.1 h.2)]
    · have := h p.offset (.head _)
      rw [put_get put,le_size,ite_eq_right (by omega)]; exact same
    · rintro _ ⟨⟩
      refine ⟨kept ▸ room,fun a is => ?_⟩
      have := holds a is
      subst this
      exact field_put (BitVec.isLt _) put

/-- Two fields share no byte. -/
def Apart (v w : Want) : Prop := ∀ j, ¬(v.touches j ∧ w.touches j)

/-- A section with some of its fields filled in. What they had to hold comes from `data`, the section in the object file. -/
structure Done (data : ByteArray) (wants : List Want) (now : ByteArray) : Prop where
  outs : ∃ outs, wants.mapM (·.out data) = .ok outs ∧ After data outs now ∧
    ∀ o ∈ outs, ∃ w ∈ wants, Within w.touches o
  size : now.size = data.size
  others : ∀ j, (∀ w ∈ wants, ¬w.touches j) → now.data[j]? = data.data[j]?

theorem Done.none (data : ByteArray) : Done data [] data := ⟨⟨[],rfl,.none data,fun _ h => nomatch h⟩,rfl,fun _ _ => rfl⟩

/-- The next field is still as in the object file. -/
theorem Done.fresh {data now : ByteArray} {wants : List Want} {w : Want} (h : Done data wants now) (apart : ∀ v ∈ wants, Apart v w) :
    ∀ j, w.touches j → now.data[j]? = data.data[j]? :=
  fun j here => h.others j fun v mem there => apart v mem j ⟨there,here⟩

theorem Done.one {data now next : ByteArray} {wants : List Want} {w : Want} {o : Reloc.Output} (h : Done data wants now)
    (apart : ∀ v ∈ wants, Apart v w) (given : w.out now = .ok o) (writes : Writes now next o) : Done data (wants++[w]) next := by
  have fresh := h.fresh apart
  obtain ⟨⟨outs,made,after,from_⟩,size,others⟩ := h
  rw [w.same data now size fresh] at given
  have within := w.within data o given
  obtain ⟨after',size',out⟩ := after.one writes within fun o' mem p is j lo hi here => by
    obtain ⟨v,mv,wv⟩ := from_ o' mem
    exact apart v mv j ⟨wv.pointer p is j lo hi,here⟩
  refine ⟨⟨outs++[o],?_,after',fun o' mem => ?_⟩,size'.trans size,fun j no => ?_⟩
  · rw [List.mapM_append,made]
    change (([w].mapM (·.out data)) >>= _) = _
    rw [List.mapM_cons,given]; rfl
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨v,mv,wv⟩ := from_ o' mem
      exact ⟨v,List.mem_append_left _ mv,wv⟩
    · rw [List.mem_singleton.mp mem]
      exact ⟨w,List.mem_append_right _ (.head _),within⟩
  · rw [out j (no w (List.mem_append_right _ (.head _)))]
    exact others j fun v mem => no v (List.mem_append_left _ mem)

end MachoLink.InPlace
