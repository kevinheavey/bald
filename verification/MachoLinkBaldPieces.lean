import MachoLinkBaldSlots
import MachoLinkLive

/-! How Bald cuts the sections of an object into pieces, in the words of the Lean linker. See clanker-docs/macho-link-claim.md.

Bald cuts less than the Lean linker, and not in each link the same: `split_atoms` for `-dead_strip`, and only around functions that can be merged
without it. Each piece becomes a section of its own, whose relocations count from its start. A relocation that names a section names a piece then. -/
namespace MachoLink.Bald
open CoreLink Read

/-- Two lists of the same length whose entries belong together. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a b as bs} (here : R a b) (more : Pairs R as bs) : Pairs R (a :: as) (b :: bs)

/-- A piece of a section: where it starts and ends, and its number among all pieces. -/
abbrev Piece := Nat × Nat × Nat

/-- The pieces of a section follow each other from `p` to its end. -/
def Follow (size : Nat) : Nat → List Piece → Prop
  | p, [] => p = size
  | p, (a,b,_) :: ps => a = p ∧ a ≤ b ∧ Follow size b ps

/-- Piece `n` has the byte at `off`. The end of the section belongs to the last piece. -/
def Around (ps : List Piece) (off n : Nat) : Prop := ∃ a b, (a,b,n) ∈ ps ∧ a ≤ off ∧ (off < b ∨ ps.getLast? = some (a,b,n))

/-- **What Bald has after cutting an object.** -/
structure Parts where
  /-- The pieces in place of the sections. -/
  held : Held
  /-- Those of each section. -/
  pieces : List (List Piece)
  /-- For each row of the symbol table, the piece that has its symbol. -/
  home : List Nat

/-- Whether a record names a section. ADDEND keeps a number there. -/
def names (arch : Arch) (r : Reloc.Record) : Bool := !r.external && !(arch != .x64 && r.code == Reloc.ADDEND)

/-- The address in the object that the field of a record tells: a pointer, or an x86-64 distance. -/
inductive Tells (arch : Arch) (s : Section) (r : Reloc.Record) : Int → Prop
  | pointer {u} (code : r.code = 0) (length : r.length = 3) (field : field s.data r.offset 8 = .ok u) : Tells arch s r u
  | distance {u past : Nat} (x64 : arch = .x64) (pcrel : r.pcrel = true) (length : r.length = 2) (code : (r.code,past) ∈ [(1,4),(2,4),(6,5),(7,6),(8,8)])
      (field : field s.data r.offset 4 = .ok u) : Tells arch s r (s.address+r.offset+past+(BitVec.ofNat 32 u).toInt)

/-- What record `r` of a section `s` becomes, but for its place: if it names a section, then a piece of that. -/
structure Renamed (h : Held) (pieces : List (List Piece)) (s : Section) (r r' : Reloc.Record) : Prop where
  rest : r' = { r with number := r'.number }
  same : names h.arch r = false → r'.number = r.number
  named : names h.arch r = true → r.number ≠ 0 → ∀ (ps : List Piece) (t : Section), pieces[r.number-1]? = some ps → h.sections[r.number-1]? = some t →
    r'.number ≠ 0 ∧ (∃ a b, (a,b,r'.number-1) ∈ ps) ∧ ((∃ a b, ps = [(a,b,r'.number-1)]) ∨ ∀ v : Int, Tells h.arch s r v → t.address ≤ v → v ≤ t.address+t.size →
      Around ps (v-t.address).toNat (r'.number-1))

/-- Record `r` tells an address, also after the one before it. -/
def Clear (arch : Arch) (before : Option Reloc.Record) (r : Reloc.Record) : Prop :=
  (r.code = 0 ∧ r.length = 3 ∧ ∀ q ∈ before, ¬(q.code = Reloc.subtractor arch ∧ q.external = false) ∧ ¬(arch ≠ .x64 ∧ q.code = Reloc.ADDEND)) ∨
  ∃ past, arch = .x64 ∧ r.pcrel = true ∧ r.length = 2 ∧ (r.code,past) ∈ [(1,4),(2,4),(6,5),(7,6),(8,8)]

/-- Piece from `a` to `b` of a section. -/
structure PieceOf (s p : Section) (a b : Nat) : Prop where
  segment : p.segment = s.segment
  name : p.name = s.name
  flags : p.flags = s.flags
  address : p.address = s.address+a
  size : p.size = b-a
  data : p.data = if zeroFilled s.flags then .empty else s.data.extract a b
  /-- The address keeps the alignment that the section gives it. -/
  align : p.align ∣ s.align ∧ (p.align ≠ s.align → s.flags % 256 = 2 ∧ p.align ∣ p.address)

/-- **How the pieces follow from the object.** `allowed k c` says that section `k` may be cut at `c`. -/
structure CutFrom (h : Held) (allowed : Nat → Nat → Prop) (x : Parts) : Prop where
  arch : x.held.arch = h.arch
  atoms : x.held.atoms = h.atoms
  rows : x.held.rows = h.rows
  count : x.pieces.length = h.sections.length
  numbers : x.pieces.flatten.map (·.2.2) = List.range x.held.sections.length
  records : x.held.records.length = x.held.sections.length
  follow : ∀ (k : Nat) (s : Section) (ps : List Piece), h.sections[k]? = some s → x.pieces[k]? = some ps → ps ≠ [] ∧ Follow s.size 0 ps
  cuts : ∀ (k : Nat) (ps : List Piece), x.pieces[k]? = some ps → ∀ q ∈ ps, q.1 ≠ 0 → allowed k q.1
  parts : ∀ (k : Nat) (s : Section) (ps : List Piece), h.sections[k]? = some s → x.pieces[k]? = some ps → ∀ q ∈ ps,
    ∃ p, x.held.sections[q.2.2]? = some p ∧ PieceOf s p q.1 q.2.1
  /-- The records of a piece are those in its range, in their order. A section that isn't cut keeps all. -/
  moved : ∀ (k : Nat) (s : Section) (rs : List Reloc.Record) (ps : List Piece), h.sections[k]? = some s → h.records[k]? = some rs → x.pieces[k]? = some ps →
    ∃ rs1, Pairs (Renamed h x.pieces s) rs rs1 ∧ ∀ q ∈ ps, x.held.records[q.2.2]? = some
      (if ps.length = 1 then rs1 else (rs1.filter fun r => q.1 ≤ r.offset && r.offset < q.2.1).map fun r => { r with offset := r.offset-q.1 })
  /-- Where a section is cut, all records that name it tell an address. -/
  clear : ∀ (k : Nat) (rs : List Reloc.Record), h.records[k]? = some rs → ∀ before r after, rs = before ++ r :: after →
    names h.arch r = true → r.number ≠ 0 → ∀ ps, x.pieces[r.number-1]? = some ps → ps.length ≠ 1 → Clear h.arch before.getLast? r
  home : x.home.length = h.rows.length ∧ ∀ (i : Nat) (r : Row) (n : Nat), h.rows[i]? = some r → r.stab = false → r.kind = 0xe → r.sect ≠ 0 → x.home[i]? = some n →
    ∀ (ps : List Piece) (s : Section), x.pieces[r.sect-1]? = some ps → h.sections[r.sect-1]? = some s → Around ps (r.value-s.address) n
  empty : ∀ (k : Nat) (s : Section) (ps : List Piece), h.sections[k]? = some s → x.pieces[k]? = some ps → s.size = 0 → ps.length = 1

/-! ## What that means for the Lean linker's fixups -/

/-- A target of Bald's pieces and one of the Lean linker are the same place, if a section's target is at `v` for any `v` that is `wanted`. -/
def Same (f : ObjectFile) (pieces : List (List Piece)) (wanted : Int → Prop) : Target → Target → Prop
  | .symbol i, .symbol j => i = j
  | .section_ n, .section_ j => ∃ ps, pieces[j]? = some ps ∧ ((∃ a b, ps = [(a,b,n)]) ∨
      ∀ (v : Int) (t : Section), wanted v → f.sections[j]? = some t → t.address ≤ v → v ≤ t.address+t.size → Around ps (v-t.address).toNat n)
  | _, _ => False

/-- Fixup `x` of a piece that starts at `a` does what `y` does for the whole section `s`. -/
structure SameFixup (f : ObjectFile) (s : Section) (pieces : List (List Piece)) (a : Nat) (x y : Fixup) : Prop where
  offset : y.offset = a+x.offset
  code : x.kind.code = y.kind.code
  width : x.kind.width = y.kind.width
  wide : 0 < y.kind.width
  pcrel : x.kind.pcrel = y.kind.pcrel
  addend : x.addend = y.addend
  target : Same f pieces (fun v => ∃ j, y.target = .section_ j ∧
    (y.target,v) ∈ ends f y (s.address+y.offset) ((CoreLink.field s.data y.offset y.kind.width).toOption.getD 0)) x.target y.target
  /-- The section of a subtrahend is never cut. -/
  minus : match x.kind.minus, y.kind.minus with
    | none, none => True
    | some t, some u => Same f pieces (fun _ => True) t u
    | _, _ => False

/-- What Bald has seen before a record, against what the Lean linker has. -/
inductive Behind (arch : Arch) (f : ObjectFile) (pieces : List (List Piece)) : Option Reloc.Record → Option Pending → Option Pending → Prop
  | nothing {q} : Behind arch f pieces q none none
  | addend {q r1 : Reloc.Record} {v} (code : some q.code = addendCode arch) (place : r1.offset = q.offset) : Behind arch f pieces (some q)
      (some { record := raw r1, addend := v }) (some { record := raw q, addend := v })
  | minus {q r1 : Reloc.Record} {t u} (code : q.code = subtractorCode arch) (place : r1.offset = q.offset) (length : r1.length = q.length)
      (same : Same f pieces (fun _ => True) t u) (kind : q.external = false ∨ ∃ i, u = .symbol i) : Behind arch f pieces (some q)
      (some { record := raw r1, minus := some t }) (some { record := raw q, minus := some u })

theorem codes (arch : Arch) : subtractorCode arch = Reloc.subtractor arch ∧ ∀ c, some c = addendCode arch ↔ arch ≠ .x64 ∧ c = Reloc.ADDEND := by
  cases arch <;> simp [subtractorCode,Reloc.subtractor,addendCode,Reloc.ADDEND]

/-- What a record names after the cut. -/
theorem renamed_target {h : Held} {allowed} {x : Parts} (cut : CutFrom h allowed x) {s : Section} {r r1 : Reloc.Record}
    (to : Renamed h x.pieces s r r1) (code : some r.code ≠ addendCode h.arch) {u} (lean : h.target (raw r) = .ok u) :
    ∃ t, x.held.target (raw r1) = .ok t ∧ (r.external = true → t = u ∧ ∃ i, u = .symbol i) ∧
      (r.external = false → names h.arch r = true ∧ ∃ ps, x.pieces[r.number-1]? = some ps ∧ (∃ a b, (a,b,r1.number-1) ∈ ps) ∧ r.number ≠ 0 ∧ u = .section_ (r.number-1) ∧ t = .section_ (r1.number-1) ∧
        ((∃ a b, ps = [(a,b,r1.number-1)]) ∨ ∀ (v : Int) (t : Section), h.sections[r.number-1]? = some t → Tells h.arch s r v → t.address ≤ v → v ≤ t.address+t.size →
          Around ps (v-t.address).toNat (r1.number-1))) := by
  have rest := to.rest
  unfold Held.target Raw.target at lean ⊢
  rw [cut.rows]
  have external : (raw r1).external = r.external := by rw [rest]; rfl
  have number : (raw r1).number = r1.number := rfl
  cases e : r.external with
  | true =>
    have names_ : names h.arch r = false := by simp [names,e]
    have same_ := to.same names_
    rw [external,e]
    rw [show (raw r).external = true from e] at lean
    simp only [ite_true,number,same_,show (raw r1).address = (raw r).address by rw [rest]; rfl] at lean ⊢
    refine ⟨u,lean,fun _ => ⟨rfl,?_⟩,fun no => by cases no⟩
    split at lean
    · split at lean
      · rename_i i _
        cases lean; exact ⟨i,rfl⟩
      · cases lean
    · cases lean
  | false =>
    have names_ : names h.arch r = true := by
      have := mt ((codes h.arch).2 r.code).mpr code
      simp only [names,e,Bool.not_false,Bool.true_and,Bool.not_eq_true',Bool.and_eq_false_iff,bne_eq_false_iff_eq,beq_eq_false_iff_ne]
      by_cases a : h.arch = .x64
      · exact .inl a
      · exact .inr fun c => this ⟨a,c⟩
    rw [external,e]
    rw [show (raw r).external = false from e] at lean
    simp only [Bool.false_eq_true,ite_false] at lean ⊢
    obtain ⟨_,test,lean⟩ := bind_ok.mp lean
    have test := require_ok.mp test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    cases lean
    have test : 0 < r.number ∧ r.number ≤ h.sections.length := test
    have lt : r.number-1 < h.sections.length := by omega
    have hs := List.getElem?_eq_getElem lt
    have hp := List.getElem?_eq_getElem (show r.number-1 < x.pieces.length by rw [cut.count]; exact lt)
    obtain ⟨some_,⟨a,b,m⟩,where_⟩ := to.named names_ (by omega) _ _ hp hs
    have known : r1.number-1 < x.held.sections.length := by
      rw [← List.mem_range,← cut.numbers]
      exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,List.getElem_mem _,m⟩,rfl⟩
    refine ⟨.section_ (r1.number-1),?_,fun no => (by cases no),fun _ => ⟨names_,_,hp,⟨a,b,m⟩,by omega,rfl,rfl,where_.imp_right fun go v t ht => ?_⟩⟩
    · rw [number,require,ite_eq_left (by simp; omega)]; rfl
    · rw [hs] at ht; cases ht; exact go v

private theorem value_small : ∀ {l : List Nat}, (∀ x ∈ l, x < 256) → Relr.value l < 256^l.length
  | [], _ => by simp [Relr.value]
  | x :: l, h => by
    have := value_small fun y m => h y (List.mem_cons_of_mem _ m)
    have := h x (by simp)
    simp only [Relr.value,List.length_cons,Nat.pow_succ]
    omega

private theorem field_small {b : ByteArray} {p n u : Nat} (h : CoreLink.field b p n = .ok u) : u < 256^n := by
  unfold CoreLink.field at h
  split at h
  · cases h
    unfold Relr.Elf.number Relr.Store.read
    refine Nat.lt_of_lt_of_eq (value_small fun x m => ?_) (by simp)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    unfold Relr.Elf.bytes
    first
    | exact UInt8.toNat_lt _
    | (split <;> first | exact UInt8.toNat_lt _ | decide)
  · cases h

/-- The address that a record tells is the one that the Lean linker takes from the fixup. -/
theorem told {f : ObjectFile} {arch : Arch} (same : f.arch = arch) {s : Section} {r : Reloc.Record} {y : Fixup} {j : Nat} {v : Int}
    (clear : (r.code = 0 ∧ r.length = 3) ∨ ∃ past, arch = .x64 ∧ r.pcrel = true ∧ r.length = 2 ∧ (r.code,past) ∈ [(1,4),(2,4),(6,5),(7,6),(8,8)])
    (offset : y.offset = r.offset) (code : y.kind.code = r.code) (width : y.kind.width = 2^r.length) (addend : y.addend = 0) (target : y.target = .section_ j)
    (minus : ∀ t, y.kind.minus = some t → r.code = 0 ∧ ∃ i, t = .symbol i)
    (v_ : (y.target,v) ∈ ends f y (s.address+y.offset) ((CoreLink.field s.data y.offset y.kind.width).toOption.getD 0)) (low : 0 ≤ v)
    (inside : r.offset + 2^r.length ≤ s.data.size) : Tells arch s r v := by
  have stored {n : Nat} (fits : r.offset+n ≤ s.data.size) : ∃ u, CoreLink.field s.data r.offset n = .ok u := by
    unfold CoreLink.field
    rw [ite_eq_left fits]
    exact ⟨_,rfl⟩
  rw [offset,width] at v_
  rcases clear with ⟨zero,length⟩ | ⟨past,x64,flat,length,listed⟩
  · rw [length] at v_ inside
    obtain ⟨u,hu⟩ := stored inside
    have form : ((Reloc.rule f.arch y.kind).map (·.form)).getD (.number y.kind.width) = .number 8 := by
      unfold Reloc.rule
      rw [code,zero,width,length]
      cases f.arch <;> rfl
    have sum : Reloc.implicit f.arch y.kind.code (.number 8) u + y.addend = (BitVec.ofNat 64 u).toInt := by
      unfold Reloc.implicit
      rw [addend,code,zero]
      simp
    have v_ : v = (BitVec.ofNat 64 u).toInt := by
      unfold ends at v_
      rw [show (2:Nat)^3 = 8 from rfl,hu,form] at v_
      simp only [Except.toOption,Option.getD_some,sum,target] at v_
      cases m : y.kind.minus with
      | none => rw [m] at v_; simpa using v_
      | some t =>
        obtain ⟨_,i,rfl⟩ := minus t m
        rw [m] at v_; simpa using v_
    have : v = u := by
      have small : u < 2^64 := field_small hu
      rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at v_
      split at v_ <;> omega
    rw [this]
    exact .pointer zero length hu
  · rw [length] at v_ inside
    obtain ⟨u,hu⟩ := stored inside
    have none_ : y.kind.minus = none := by
      cases m : y.kind.minus with
      | none => rfl
      | some t => rw [(minus t m).1] at listed; simp at listed
    have form : ((Reloc.rule f.arch y.kind).map (·.form)).getD (.number y.kind.width) = .relative past := by
      unfold Reloc.rule
      rw [code,same,x64]
      simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at listed
      rcases listed with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rw [a] <;> rfl
    unfold ends at v_
    rw [show (2:Nat)^2 = 4 from rfl,hu,form,none_,target] at v_
    simp only [Except.toOption,Option.getD_some,Reloc.implicit,same,x64,ite_true,addend,List.mem_singleton,Prod.mk.injEq,true_and] at v_
    rw [show v = s.address+r.offset+past+(BitVec.ofNat 32 u).toInt by omega]
    exact .distance x64 flat length listed hu

private theorem joined_half {arch : Arch} {resolve} {pending : Option Pending} {r : Raw} {rs : List Raw} {half : Pending} (step : joinRecord arch resolve pending r = .ok (.inl half)) :
    joined arch resolve pending (r :: rs) = joined arch resolve (some half) rs := by
  conv => lhs; unfold joined
  rw [step]; rfl

private theorem joined_next {arch : Arch} {resolve} {pending : Option Pending} {r : Raw} {rs : List Raw} {f : Fixup} {tail : List Fixup} (step : joinRecord arch resolve pending r = .ok (.inr f))
    (run : joined arch resolve none rs = .ok tail) : joined arch resolve pending (r :: rs) = .ok (f :: tail) := by
  unfold joined
  rw [step]
  show (joined arch resolve none rs >>= _) = _
  rw [run]; rfl

theorem renamed_joined {h : Held} {allowed} {x : Parts} (cut : CutFrom h allowed x) {f : ObjectFile} (means : h.Means f) {s : Section} : ∀ {rs rs1 : List Reloc.Record}
    {before : List Reloc.Record} {pending pending1 : Option Pending} {fs : List Fixup}, Pairs (Renamed h x.pieces s) rs rs1 →
    (∀ b r a, rs = b ++ r :: a → names h.arch r = true → r.number ≠ 0 → ∀ ps, x.pieces[r.number-1]? = some ps → ps.length ≠ 1 → Clear h.arch (before++b).getLast? r) →
    (∀ y ∈ fs, y.offset + y.kind.width ≤ s.data.size) →
    Behind h.arch f x.pieces before.getLast? pending1 pending → joined h.arch h.target pending (rs.map raw) = .ok fs →
    ∃ fs1, joined h.arch x.held.target pending1 (rs1.map raw) = .ok fs1 ∧ Pairs (SameFixup f s x.pieces 0) fs1 fs
  | [], _, before, pending, pending1, fs, .nil, _, _, behind, run => by
    unfold joined at run
    obtain ⟨_,last,run⟩ := bind_ok.mp run
    cases run
    have last : pending = none := by simpa using require_ok.mp last
    subst last
    generalize before.getLast? = l at behind
    cases behind
    exact ⟨[],rfl,.nil⟩
  | r :: rs, _, before, pending, pending1, fs, .cons (b := r1) (bs := rs1) here more, clear, inside, behind, run => by
    rw [List.map_cons] at run
    unfold joined at run
    obtain ⟨state,step,run⟩ := bind_ok.mp run
    have rest := here.rest
    have r_offset : r1.offset = r.offset := by rw [rest]
    have r_code : r1.code = r.code := by rw [rest]
    have r_length : r1.length = r.length := by rw [rest]
    have r_pcrel : r1.pcrel = r.pcrel := by rw [rest]
    have go {pending' pending1' fs'} (sub : ∀ y ∈ fs', y ∈ fs) (behind : Behind h.arch f x.pieces (some r) pending1' pending') (run : joined h.arch h.target pending' (rs.map raw) = .ok fs') :=
      renamed_joined cut means (before := before++[r]) more (fun b q a e => by
        have := clear (r :: b) q a (by rw [e]; rfl)
        rwa [List.append_assoc]) (fun y m => inside y (sub y m)) (by simpa using behind) run
    have now := clear [] r rs rfl
    rw [List.append_nil] at now
    -- The first test, on addresses.
    unfold joinRecord at step
    obtain ⟨_,near,step⟩ := bind_ok.mp step
    have near1 : (pending1.all (·.record.address == (raw r1).address)) = true := by
      have near := require_ok.mp near
      generalize before.getLast? = l at behind
      cases behind with
      | nothing => rfl
      | addend _ place => simpa [raw,place,r_offset] using near
      | minus _ place => simpa [raw,place,r_offset] using near
    have empty : pending.isNone = true → pending1 = none := by
      intro none_
      generalize before.getLast? = l at behind
      cases behind <;> first | rfl | cases none_
    rw [List.map_cons]
    have code1 : (raw r1).code = r.code := r_code
    have near2 : require (pending1.all (·.record.address == (raw r1).address)) s!"paired relocations end at {(raw r1).address}" = .ok () := by rw [require,ite_eq_left near1]
    by_cases add : some r.code = addendCode h.arch
    · rw [ite_eq_left (by simpa [raw] using add)] at step
      obtain ⟨_,none_,step⟩ := bind_ok.mp step
      cases step
      have none_ := empty (require_ok.mp none_)
      subst none_
      obtain ⟨fs1,run1,all⟩ := go (fun _ m => m) (.addend add r_offset) run
      have number : r1.number = r.number := here.same (by
        have := ((codes h.arch).2 r.code).mp add
        simp [names,this])
      refine ⟨fs1,(joined_half ?_).trans run1,all⟩
      unfold joinRecord
      rw [near2,code1]
      simp only [add,beq_self_eq_true,ite_true]
      rw [show (raw r1).number = (raw r).number from number]
      rfl
    · have add' : (some (raw r).code == addendCode h.arch) = false := by simpa [raw] using add
      rw [add'] at step
      simp only [Bool.false_eq_true,ite_false] at step
      by_cases sub : r.code = subtractorCode h.arch
      · have sub' : ((raw r).code == subtractorCode h.arch) = true := by simpa [raw] using sub
        rw [sub'] at step
        simp only [ite_true] at step
        obtain ⟨_,none_,step⟩ := bind_ok.mp step
        obtain ⟨_,flat,step⟩ := bind_ok.mp step
        obtain ⟨u,to,step⟩ := bind_ok.mp step
        cases step
        have none_ := empty (require_ok.mp none_)
        subst none_
        obtain ⟨t,to1,ext,own⟩ := renamed_target cut here add to
        have same_ : Same f x.pieces (fun _ => True) t u := by
          cases e : r.external with
          | true => obtain ⟨rfl,i,rfl⟩ := ext e; exact rfl
          | false =>
            obtain ⟨names_,ps,hp,⟨a,b,m⟩,some_,rfl,rfl,_⟩ := own e
            refine ⟨ps,hp,.inl ⟨a,b,?_⟩⟩
            have one : ps.length = 1 := by
              refine Classical.byContradiction fun no => ?_
              rcases now names_ some_ ps hp no with ⟨zero,_⟩ | ⟨past,x64,_,_,m⟩
              · rw [zero] at sub; revert sub; cases h.arch <;> decide
              · rw [x64] at sub
                rw [show r.code = 5 from sub] at m
                simp at m
            obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp one
            rw [List.mem_singleton.mp m]
        obtain ⟨fs1,run1,all⟩ := go (fun _ m => m) (.minus sub r_offset r_length same_ (by
          cases e : r.external with
          | true => exact .inr (ext e).2
          | false => exact .inl rfl)) run
        refine ⟨fs1,(joined_half ?_).trans run1,all⟩
        unfold joinRecord
        rw [near2,code1]
        have a : (some r.code == addendCode h.arch) = false := by simpa using add
        have b : (r.code == subtractorCode h.arch) = true := by simpa using sub
        have c : require (!(raw r1).pcrel) s!"PC-relative difference at {(raw r1).address}" = .ok () := by
          have flat := require_ok.mp flat
          rw [require,ite_eq_left (by simpa [raw,r_pcrel] using flat)]
        simp only [a,b,c,to1,Bool.false_eq_true,ite_false,ite_true]
        rfl
      · have sub' : ((raw r).code == subtractorCode h.arch) = false := by simpa [raw] using sub
        rw [sub'] at step
        simp only [Bool.false_eq_true,ite_false] at step
        obtain ⟨_,pair,step⟩ := bind_ok.mp step
        obtain ⟨u,to,step⟩ := bind_ok.mp step
        have pair := require_ok.mp pair
        cases step
        obtain ⟨tail,run2,done⟩ := bind_ok.mp run
        cases done
        obtain ⟨t,to1,ext,own⟩ := renamed_target cut here add to
        obtain ⟨fs1,run1,all⟩ := go (fun _ m => List.mem_cons_of_mem _ m) .nothing run2
        have a : (some r.code == addendCode h.arch) = false := by simpa using add
        have b : (r.code == subtractorCode h.arch) = false := by simpa using sub
        have pair1 : ((pending1.bind (·.minus)).isNone || r.code == 0 && !(raw r1).pcrel && pending1.any (·.record.width == (raw r1).width)) = true := by
          generalize before.getLast? = l at behind
          cases behind with
          | nothing => rfl
          | addend => rfl
          | minus _ _ length => simpa [raw,r_pcrel,r_length,length] using pair
        have step1 : joinRecord h.arch x.held.target pending1 (raw r1) =
            .ok (.inr ⟨r1.offset,⟨r.code,2^r1.length,r1.pcrel,pending1.bind (·.minus)⟩,t,(pending1.bind (·.addend)).getD 0⟩) := by
          unfold joinRecord
          rw [near2,code1]
          simp only [a,b,Bool.false_eq_true,ite_false]
          rw [show require _ _ = _ from by rw [require,ite_eq_left pair1],to1]
          rfl
        refine ⟨_,joined_next step1 run1,.cons ?_ all⟩
        have clear_ : r.external = false → ∀ ps, x.pieces[r.number-1]? = some ps → ps.length ≠ 1 → Clear h.arch before.getLast? r := fun e ps hp no =>
          have := own e
          now this.1 (this.2.elim fun _ x => x.2.2.1) ps hp no
        refine ⟨by simp [raw,r_offset],rfl,by simp [raw,r_length],Nat.two_pow_pos _,by simp [raw,r_pcrel],?_,?_,?_⟩
        · dsimp only
          generalize before.getLast? = l at behind
          cases behind <;> rfl
        · cases e : r.external with
          | true => obtain ⟨rfl,i,rfl⟩ := ext e; exact rfl
          | false =>
            obtain ⟨names_,ps,hp,⟨a,b,m⟩,some_,rfl,rfl,where_⟩ := own e
            refine ⟨ps,hp,?_⟩
            by_cases one : ps.length = 1
            · obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp one
              exact .inl ⟨a,b,by rw [List.mem_singleton.mp m]⟩
            refine where_.imp_right fun go v t ⟨j,ej,v_⟩ ht low high => ?_
            have lt : r.number-1 < h.sections.length := by rw [← cut.count]; exact (List.getElem?_eq_some_iff.mp hp).1
            have hs := List.getElem?_eq_getElem lt
            have same_ := means.sections _ _ _ hs ht
            have here_ := clear_ e ps hp one
            have := go v _ hs (told means.arch (y := ⟨r.offset,⟨r.code,2^r.length,r.pcrel,pending.bind (·.minus)⟩,.section_ (r.number-1),(pending.bind (·.addend)).getD 0⟩)
              (here_.imp_left fun x => ⟨x.1,x.2.1⟩) rfl rfl rfl ?_ rfl ?_ v_ (by omega) (inside _ (List.mem_cons_self ..))) (by rw [← same_.address]; exact low) (by rw [← same_.address,← same_.size]; exact high)
            · rwa [same_.address]
            · dsimp only
              generalize before.getLast? = l at behind here_
              cases behind with
              | nothing => rfl
              | minus => rfl
              | addend code =>
                have := ((codes h.arch).2 _).mp code
                rcases here_ with ⟨_,_,no⟩ | ⟨_,x64,_⟩
                · exact absurd this (no _ rfl).2
                · exact absurd x64 this.1
            · intro t ht
              dsimp only at ht
              generalize before.getLast? = l at behind here_
              cases behind with
              | nothing => cases ht
              | addend => cases ht
              | minus code _ _ _ kind =>
                cases ht
                rcases here_ with ⟨zero,_,no⟩ | ⟨past,x64,flat,_⟩
                · refine ⟨zero,?_⟩
                  rcases kind with no' | ok
                  · exact absurd ⟨code.trans (codes h.arch).1,no'⟩ (no _ rfl).1
                  · exact ok
                · simp [raw,flat] at pair
        · dsimp only
          generalize before.getLast? = l at behind
          cases behind with
          | nothing => trivial
          | addend => trivial
          | minus _ _ _ same_ => exact same_

/-! ## One piece -/

/-- The same records counted from another place. -/
theorem joined_moved {arch : Arch} {resolve : Raw → Result Target} (a : Nat) (free : ∀ (r : Raw) t, resolve r = .ok t → resolve { r with address := r.address-a } = .ok t) : ∀ {rs : List Reloc.Record}
    {pending : Option Pending} {fs : List Fixup}, (∀ r ∈ rs, a ≤ r.offset) → (∀ p ∈ pending, a ≤ p.record.address) → joined arch resolve pending (rs.map raw) = .ok fs →
    ∃ fs1, joined arch resolve (pending.map fun p => { p with record := { p.record with address := p.record.address-a } }) ((rs.map fun r => { r with offset := r.offset-a }).map raw) = .ok fs1 ∧
      Pairs (fun x y => y.offset = a+x.offset ∧ x.kind = y.kind ∧ x.target = y.target ∧ x.addend = y.addend) fs1 fs := by
  intro rs
  induction rs with
  | nil =>
    intro pending fs _ _ run
    unfold joined at run
    obtain ⟨_,last,run⟩ := bind_ok.mp run
    cases run
    have last : pending = none := by simpa using require_ok.mp last
    subst last
    exact ⟨[],rfl,.nil⟩
  | cons r rs ih =>
    intro pending fs low low1 run
    rw [List.map_cons] at run
    unfold joined at run
    obtain ⟨state,step,go⟩ := bind_ok.mp run
    have low2 := low r (by simp)
    have rest := fun q m => low q (List.mem_cons_of_mem _ m)
    unfold joinRecord at step
    obtain ⟨_,near,step⟩ := bind_ok.mp step
    have near := require_ok.mp near
    have near1 : ((pending.map fun p => { p with record := { p.record with address := p.record.address-a } }).all (·.record.address == r.offset-a)) = true := by
      cases pending with
      | none => rfl
      | some p =>
        have : p.record.address = r.offset := by simpa [raw] using near
        simp [this]
    rw [List.map_cons,List.map_cons]
    have near2 {m} : require ((pending.map fun p => { p with record := { p.record with address := p.record.address-a } }).all (·.record.address == r.offset-a)) m = .ok () := by
      rw [require,ite_eq_left near1]
    have empty : pending.isNone = true → pending = none := by simp
    by_cases add : (some r.code == addendCode arch) = true
    · rw [ite_eq_left (show (some (raw r).code == addendCode arch) = true from add)] at step
      obtain ⟨_,none_,step⟩ := bind_ok.mp step
      cases step
      have none_ := empty (require_ok.mp none_)
      subst none_
      obtain ⟨fs1,run1,all⟩ := ih rest (by simpa [raw] using low2) go
      refine ⟨fs1,(joined_half ?_).trans run1,all⟩
      unfold joinRecord
      rw [show (raw { r with offset := r.offset-a }).address = r.offset-a from rfl,near2,show (raw { r with offset := r.offset-a }).code = r.code from rfl,ite_eq_left add]
      rfl
    · rw [ite_eq_right (show ¬(some (raw r).code == addendCode arch) = true from add)] at step
      by_cases sub : (r.code == subtractorCode arch) = true
      · rw [ite_eq_left (show ((raw r).code == subtractorCode arch) = true from sub)] at step
        obtain ⟨_,none_,step⟩ := bind_ok.mp step
        obtain ⟨_,flat,step⟩ := bind_ok.mp step
        obtain ⟨u,to,step⟩ := bind_ok.mp step
        cases step
        have none_ := empty (require_ok.mp none_)
        subst none_
        obtain ⟨fs1,run1,all⟩ := ih rest (by simpa [raw] using low2) go
        refine ⟨fs1,(joined_half ?_).trans run1,all⟩
        unfold joinRecord
        have flat := require_ok.mp flat
        rw [show (raw { r with offset := r.offset-a }).address = r.offset-a from rfl,near2,show (raw { r with offset := r.offset-a }).code = r.code from rfl,ite_eq_right add,ite_eq_left sub,
          show resolve (raw { r with offset := r.offset-a }) = .ok u from free _ _ to]
        simp only [require,show (!(raw { r with offset := r.offset-a }).pcrel) = true from flat,ite_true]
        rfl
      · rw [ite_eq_right (show ¬((raw r).code == subtractorCode arch) = true from sub)] at step
        obtain ⟨_,pair,step⟩ := bind_ok.mp step
        obtain ⟨u,to,step⟩ := bind_ok.mp step
        have pair := require_ok.mp pair
        cases step
        obtain ⟨tail,run2,done⟩ := bind_ok.mp go
        cases done
        obtain ⟨fs1,run1,all⟩ := ih (pending := none) rest (by simp) run2
        have step1 : joinRecord arch resolve (pending.map fun p => { p with record := { p.record with address := p.record.address-a } }) (raw { r with offset := r.offset-a }) =
            .ok (.inr ⟨r.offset-a,⟨r.code,2^r.length,r.pcrel,pending.bind (·.minus)⟩,u,(pending.bind (·.addend)).getD 0⟩) := by
          unfold joinRecord
          rw [show (raw { r with offset := r.offset-a }).address = r.offset-a from rfl,near2,show (raw { r with offset := r.offset-a }).code = r.code from rfl,ite_eq_right add,ite_eq_right sub,
            show resolve (raw { r with offset := r.offset-a }) = .ok u from free _ _ to]
          cases pending with
          | none => rfl
          | some p =>
            simp only [Option.map_some,Option.bind_some,Option.any_some] at pair ⊢
            rw [show require _ _ = _ from by rw [require,ite_eq_left (by exact pair)]]
            rfl
        exact ⟨_,joined_next step1 run1,.cons ⟨by show r.offset = a+(r.offset-a); omega,rfl,rfl,rfl⟩ all⟩

theorem Pairs.kept {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} (same : ∀ a b, R a b → p a = q b) : ∀ {as bs}, Pairs R as bs → Pairs R (as.filter p) (bs.filter q)
  | _, _, .nil => .nil
  | _, _, .cons (a := a) (b := b) here more => by
    have more := more.kept same
    rw [List.filter_cons,List.filter_cons,same a b here]
    split
    · exact .cons here more
    · exact more

theorem Pairs.trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} (join : ∀ a b c, R a b → S b c → T a c) : ∀ {as bs cs}, Pairs R as bs → Pairs S bs cs → Pairs T as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h more, .cons h' more' => .cons (join _ _ _ h h') (more.trans join more')

theorem Pairs.right {α β : Type} {R : α → β → Prop} : ∀ {as bs}, Pairs R as bs → ∀ b ∈ bs, ∃ a, R a b
  | _, _, .cons h more, b, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,h⟩
    · exact more.right b m

theorem Pairs.map {α β : Type} {R S : α → β → Prop} (to : ∀ a b, R a b → S a b) : ∀ {as bs}, Pairs R as bs → Pairs S as bs
  | _, _, .nil => .nil
  | _, _, .cons h more => .cons (to _ _ h) (more.map to)

/-- **The fixups of a piece are the Lean linker's in its range.** -/
theorem piece_fixups {h : Held} {allowed} {x : Parts} (cut : CutFrom h allowed x) {f : ObjectFile} (means : h.Means f) (well : f.WellFormed) {k : Nat} {p : Section} {ps : List Piece}
    (hp : f.sections[k]? = some p) (used : ¬debug p) (hs : x.pieces[k]? = some ps) {q : Piece} (m : q ∈ ps) : ∃ rs fs, x.held.records[q.2.2]? = some rs ∧
      joined x.held.arch x.held.target none (rs.map raw) = .ok fs ∧ Pairs (SameFixup f p x.pieces q.1) fs (p.fixups.toList.filter fun y => q.1 ≤ y.offset && y.offset < q.2.1) := by
  obtain ⟨lk,_⟩ := Array.getElem?_eq_some_iff.mp hp
  have lt : k < h.sections.length := by rw [← means.count]; exact lk
  have hh := List.getElem?_eq_getElem lt
  generalize h.sections[k] = s at hh
  have same_ := means.sections k s p hh hp
  -- The records of the whole section.
  have ⟨rs0,hr⟩ : ∃ rs, h.records[k]? = some rs := ⟨_,List.getElem?_eq_getElem (by rw [means.records]; exact lt)⟩
  have whole := means.fixups k rs0 p hr hp used
  obtain ⟨rs1,renamed,places⟩ := cut.moved k s rs0 ps hh hr hs
  obtain ⟨_,cover⟩ := cut.follow k s ps hh hs
  have data : p.data = s.data := same_.data fun yes => used yes.1
  have wellp := well.sections p (Array.mem_of_getElem? hp)
  have inside : ∀ y ∈ p.fixups.toList, y.offset + y.kind.width ≤ s.data.size := by
    intro y m
    rw [← data]
    exact (wellp.2.2 y (by simpa using m)).1
  obtain ⟨fs1,run1,all1⟩ := renamed_joined cut means (before := []) (pending := none) (pending1 := none) renamed (fun b r a e n1 n2 ps' h1 h2 => cut.clear k rs0 hr b r a e n1 n2 ps' h1 h2)
    inside .nothing whole
  have there (a : Nat) (x' y : Fixup) (all : SameFixup f s x.pieces a x' y) : SameFixup f p x.pieces a x' y :=
    ⟨all.offset,all.code,all.width,all.wide,all.pcrel,all.addend,by rw [same_.address,data]; exact all.target,all.minus⟩
  rw [cut.arch]
  by_cases one : ps.length = 1
  · obtain ⟨q',rfl⟩ := List.length_eq_one_iff.mp one
    have m' := List.mem_singleton.mp m
    subst m'
    refine ⟨rs1,fs1,by simpa using places q m,run1,?_⟩
    obtain ⟨a,b,n⟩ := q
    obtain ⟨rfl,_,rfl⟩ := cover
    have all : p.fixups.toList.filter (fun y => decide (0 ≤ y.offset) && decide (y.offset < s.size)) = p.fixups.toList := by
      rw [List.filter_eq_self]
      intro y my
      have in1 := inside y my
      obtain ⟨_,r⟩ := all1.right y my
      have in2 := wellp.2.1
      rw [data,same_.size] at in2
      have in3 := r.wide
      have : y.offset < s.size := by split at in2 <;> omega
      simp [this]
    dsimp only
    rw [all]
    exact all1.map (there 0)
  · have run2 := joined_dropped (fun a => !(q.1 ≤ a && a < q.2.1)) run1
    simp only [Option.filter_none,Bool.not_not] at run2
    have e : (rs1.map raw).filter (fun r => decide (q.1 ≤ r.address) && decide (r.address < q.2.1)) =
        (rs1.filter fun r => decide (q.1 ≤ r.offset) && decide (r.offset < q.2.1)).map raw := by
      rw [List.filter_map]; rfl
    rw [e] at run2
    obtain ⟨fs2,run3,all2⟩ := joined_moved q.1 (fun r t to => by
      revert to
      unfold Held.target Raw.target
      dsimp only
      split
      · split
        · split <;> first | exact id | (intro no; cases no)
        · intro no; cases no
      · intro to
        obtain ⟨_,test,to⟩ := bind_ok.mp to
        rw [require,ite_eq_left (require_ok.mp test)]
        exact to) (fun r m => by
      have := (List.mem_filter.mp m).2
      simp at this
      exact this.1) (by simp) run2
    refine ⟨_,fs2,by rw [places q m,ite_eq_right one],run3,?_⟩
    refine (all2.trans ?_ (all1.kept (q := fun y => decide (q.1 ≤ y.offset) && decide (y.offset < q.2.1)) fun a b h => by rw [h.offset]; simp))
    rintro x' y z ⟨o,k',t',a'⟩ same1
    refine there q.1 x' z ⟨by rw [same1.offset]; omega,by rw [k']; exact same1.code,by rw [k']; exact same1.width,same1.wide,by rw [k']; exact same1.pcrel,by rw [a']; exact same1.addend,
      by rw [t']; exact same1.target,by rw [k']; exact same1.minus⟩

end MachoLink.Bald
