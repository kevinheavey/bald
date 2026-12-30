import MachoRelocServes
import MachoLinkBaldPieces
import MachoLinkGrown
import MachoLinkStrong

/-! What the relocation of fields takes for granted about an object, from what reading and cutting prove about it (`Held.Means` and `CutFrom`). -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Section Symbol ObjectFile)
open MachoLink.Read (Row readSymbol symbolLocation)
open MachoLink.Bald (Held Parts Piece CutFrom Around PieceOf)
open MachoLink.Reloc (require_then)
namespace MachoRelocRead
open MachoTargets (Object Sect Entry type shared weak)
open MachoRelocPairs (row)

/-! ### An object in plain types -/

/-- A row of the symbol table. -/
structure Same (y : Entry) (r : Row) : Prop where
  type : r.type = y.n_type.val
  sect : r.sect = y.n_sect.val
  desc : r.desc = y.n_desc.val
  value : r.value = y.n_value.val

/-- **`h` is Bald's object `x` in plain types.** Pieces are sections of their own here. -/
structure Reads (x : Object) (h : Held) : Prop where
  arch : h.arch = .x64 ↔ x.cputype.val = 16777223
  rows : ∀ (i : Nat) y, x.symbols.val[i]? = some y → ∃ r, h.rows[i]? = some r ∧ Same y r
  all : h.rows.length = x.symbols.val.length
  /-- MH_SUBSECTIONS_VIA_SYMBOLS. -/
  atoms : h.atoms = true ↔ ¬x.flags.val/2^13 % 2 = 0
  sections : ∀ (q : Nat) p, x.sections.val[q]? = some p → ∃ s, h.sections[q]? = some s ∧ s.flags = p.flags.val ∧ s.address = p.addr.val ∧ s.size = p.size.val
  count : h.sections.length = x.sections.val.length
  strings : ∀ (q : Nat) p s, x.sections.val[q]? = some p → h.sections[q]? = some s → p.flags.val % 256 = 2 →
    ∃ b, bald_macho_input.MachoObject.section_bytes x p = ok b ∧ LinkBytes.bytes b.val = s.data ∧ b.val.length = p.size.val
  records : ∀ (q : Nat) p, x.sections.val[q]? = some p → h.records[q]? = some (p.relocs.val.map row)

private theorem bits : ∀ b : BitVec 8, (b.toNat &&& 0xe = 2*(b.toNat/2 % 8)) ∧ ((b.toNat &&& 1 != 0) = decide (b.toNat % 2 = 1)) := by decide

theorem kind_is {y : Entry} {r : Row} (same : Same y r) : r.kind = 2*type y ∧ (r.external = true ↔ shared y) := by
  have := bits y.n_type.bv
  constructor
  · unfold Row.kind; rw [same.type]; exact this.1
  · unfold Row.external; rw [same.type]
    change (y.n_type.bv.toNat &&& 1 != 0) = true ↔ y.n_type.bv.toNat % 2 = 1
    rw [this.2]; simp

/-- **What a symbol of the Lean linker has from its row.** -/
theorem symbol_is {y : Entry} {r : Row} {sections : Array Section} {s : Symbol} (same : Same y r) (read : readSymbol r sections = .ok s) :
    (s.external = true ↔ shared y) ∧ s.value = y.n_value.val ∧ s.desc = y.n_desc.val ∧ match s.location with
      | .inside k => type y = 7 ∧ y.n_sect.val = k+1 ∧ ∃ t, sections[k]? = some t ∧ t.address ≤ y.n_value.val ∧ y.n_value.val ≤ t.address+t.size
      | .absolute => type y = 1
      | .undefined | .common .. => type y = 0 ∧ shared y
      | .alias _ => type y = 5 := by
  obtain ⟨kind,out⟩ := kind_is same
  unfold readSymbol at read
  obtain ⟨location,where_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨defined,read⟩ := require_then read
  obtain ⟨_,read⟩ := require_then read
  cases read
  refine ⟨out,same.value,same.desc,?_⟩
  dsimp only
  unfold symbolLocation at where_
  split at where_
  · rename_i zero
    have zero : type y = 0 := by omega
    split at where_ <;> cases where_ <;> exact ⟨zero,out.mp (by simpa using defined)⟩
  · rename_i two; cases where_; show type y = 1; omega
  · rename_i ten; cases where_; show type y = 5; omega
  · rename_i seven
    split at where_
    · rename_i t at_
      obtain ⟨some_,where_⟩ := require_then where_
      obtain ⟨range,where_⟩ := require_then where_
      cases where_
      simp only [Bool.and_eq_true,decide_eq_true_eq,same.value] at range
      have : r.sect ≠ 0 := by simpa using some_
      exact ⟨by omega,by rw [← same.sect]; omega,t,at_,range.1,range.2⟩
    · cases where_
  · cases where_

/-! ### Cutting -/

/-- Each number belongs to one piece of one section. -/
theorem piece_once {n : Nat} : ∀ {pieces : List (List Piece)} {i j : Nat} {ps qs : List Piece} {a b c d : Nat}, (pieces.flatten.map (·.2.2)).Nodup →
    pieces[i]? = some ps → pieces[j]? = some qs → (a,b,n) ∈ ps → (c,d,n) ∈ qs → i = j ∧ a = c ∧ b = d
  | [], _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | xs :: pieces, i, j, ps, qs, a, b, c, d, once, hi, hj, mi, mj => by
    rw [List.flatten_cons,List.map_append,List.nodup_append] at once
    obtain ⟨here,rest,apart⟩ := once
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst hj
        have := List.inj_on_of_nodup_map here mi mj rfl
        simp only [Prod.mk.injEq] at this
        exact ⟨rfl,this.1,this.2.1⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        exact absurd rfl (apart n (List.mem_map.mpr ⟨_,mi,rfl⟩) n (List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨qs,List.mem_of_getElem? hj,mj⟩,rfl⟩))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst hj
        exact absurd rfl (apart n (List.mem_map.mpr ⟨_,mj,rfl⟩) n (List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨ps,List.mem_of_getElem? hi,mi⟩,rfl⟩))
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        obtain ⟨rfl,x⟩ := piece_once rest hi hj mi mj
        exact ⟨rfl,x⟩

theorem follow_in {size : Nat} : ∀ {ps : List Piece} {from_ : Nat}, MachoLink.Bald.Follow size from_ ps → from_ ≤ size ∧
    (∀ a b n, (a,b,n) ∈ ps → a ≤ b ∧ b ≤ size) ∧ ∀ q, ps.getLast? = some q → q.2.1 = size
  | [], from_, h => ⟨Nat.le_of_eq h,by simp,by simp⟩
  | (a,b,n) :: ps, from_, h => by
    obtain ⟨rfl,le,more⟩ := h
    obtain ⟨top,all,last⟩ := follow_in more
    refine ⟨by omega,fun c d m mem => ?_,fun q hq => ?_⟩
    · rcases List.mem_cons.mp mem with same | mem
      · cases same; exact ⟨le,top⟩
      · exact all c d m mem
    · cases ps with
      | nil =>
        simp only [List.getLast?_singleton,Option.some.injEq] at hq
        subst hq; exact more
      | cons r ps => exact last q (by simpa using hq)

/-- **The object `x` that Bald relocates** has the pieces of the object `h` that it has read. -/
structure Cuts (x : Object) (h : Held) (parts : Parts) (allowed : Nat → Nat → Prop) : Prop where
  reads : Reads x parts.held
  from_ : CutFrom h allowed parts
  home : parts.home = x.sym_sect.val.map fun k => k.val
  /-- A piece knows its section. -/
  input : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → ∃ ps a b, parts.pieces[p.input_section.val]? = some ps ∧ (a,b,q) ∈ ps

variable {x : Object} {h : Held} {parts : Parts} {allowed : Nat → Nat → Prop} {file : ObjectFile}

/-- A piece of Bald's and the section that it is from. -/
theorem piece_is (cuts : Cuts x h parts allowed) (means : h.Reads file) {q : Nat} {p : Sect} (at_ : x.sections.val[q]? = some p) :
    ∃ sc t ps a b, file.sections[p.input_section.val]? = some sc ∧ h.sections[p.input_section.val]? = some t ∧ parts.pieces[p.input_section.val]? = some ps ∧
      (a,b,q) ∈ ps ∧ sc.address = t.address ∧ sc.size = t.size ∧ sc.flags = t.flags ∧ p.flags.val = sc.flags ∧ p.addr.val = sc.address+a ∧ p.size.val = b-a ∧
        a ≤ b ∧ b ≤ sc.size := by
  have from_ := cuts.from_
  obtain ⟨ps,a,b,hps,mem⟩ := cuts.input q p at_
  have lt : p.input_section.val < h.sections.length := by rw [← from_.count]; exact (List.getElem?_eq_some_iff.mp hps).1
  have ht := List.getElem?_eq_getElem lt
  have ⟨sc,hsc⟩ : ∃ sc, file.sections[p.input_section.val]? = some sc := ⟨_,Array.getElem?_eq_getElem (by rw [means.count]; exact lt)⟩
  generalize h.sections[p.input_section.val] = t at ht
  have same := means.sections _ t sc ht hsc
  obtain ⟨p1,held,piece⟩ := from_.parts _ t ps ht hps _ mem
  obtain ⟨p2,held',flags,address,size⟩ := cuts.reads.sections q p at_
  rw [held] at held'
  cases held'
  obtain ⟨_,all,_⟩ := follow_in (from_.follow _ t ps ht hps).2
  obtain ⟨le,top⟩ := all a b q mem
  exact ⟨sc,t,ps,a,b,hsc,ht,hps,mem,same.2.1,same.2.2.1,same.1,by rw [← flags,piece.flags,same.1],
    by rw [← address,piece.address,same.2.1],by rw [← size,piece.size],le,by rw [same.2.2.1]; exact top⟩

/-- **What Bald's row `i` says about symbol `j` of the Lean linker's file.** -/
theorem symbol_read (cuts : Cuts x h parts allowed) (means : h.Reads file) {i : Nat} {y : Entry} (at_ : x.symbols.val[i]? = some y) (plain : y.n_type.val &&& 0xe0 = 0) :
    ∃ j s, h.number i = some j ∧ file.symbols[j]? = some s ∧ (s.external = true ↔ shared y) ∧ s.value = y.n_value.val ∧ s.desc = y.n_desc.val ∧
      (match s.location with
        | .inside _ => type y = 7
        | .absolute => type y = 1
        | .undefined | .common .. => type y = 0 ∧ shared y
        | .alias _ => type y = 5) ∧
      ∀ (k : bald_macho_ids.InputSectionId) (p : Sect), x.sym_sect.val[i]? = some k → x.sections.val[k.val]? = some p → type y = 7 →
        s.location = .inside p.input_section.val ∧ p.addr.val ≤ y.n_value.val ∧ y.n_value.val ≤ p.addr.val+p.size.val := by
  have from_ := cuts.from_
  obtain ⟨r,hr,same⟩ := cuts.reads.rows i y at_
  rw [from_.rows] at hr
  have stab : r.stab = false := by unfold Row.stab; rw [same.type,plain]; rfl
  obtain ⟨j,s,number,sym,read⟩ := means.symbols hr stab
  obtain ⟨out,value,desc,location⟩ := symbol_is same read
  refine ⟨j,s,number,sym,out,value,desc,?_,fun k p home piece seven => ?_⟩
  · split at location <;> simp_all
  · obtain ⟨kind,_⟩ := kind_is same
    obtain ⟨sc,t,ps,a,b,hsc,ht,hps,mem,addr,size,_,_,pa,pz,ab,bz⟩ := piece_is cuts means piece
    -- The section that the row names is the one that the piece is from.
    cases place : s.location with
    | inside k1 =>
      rw [place] at location
      obtain ⟨_,number1,t1,ht1,low,high⟩ := location
      rw [List.getElem?_toArray] at ht1
      have ⟨ps1,hps1⟩ : ∃ ps1, parts.pieces[k1]? = some ps1 :=
        ⟨_,List.getElem?_eq_getElem (by rw [from_.count]; exact (List.getElem?_eq_some_iff.mp ht1).1)⟩
      have home1 : parts.home[i]? = some k.val := by rw [cuts.home,List.getElem?_map,home]; rfl
      have sect : r.sect - 1 = k1 := by rw [same.sect]; omega
      obtain ⟨a1,b1,mem1,from1,to1⟩ := from_.home.2 i r k.val hr stab (by rw [kind,seven]) (by rw [same.sect]; omega) home1 ps1 t1
        (by rw [sect]; exact hps1) (by rw [sect]; exact ht1)
      have once : (parts.pieces.flatten.map (·.2.2)).Nodup := by rw [from_.numbers]; exact List.nodup_range
      obtain ⟨rfl,rfl,rfl⟩ := piece_once once hps1 hps mem1 mem
      rw [ht1] at ht; cases ht
      rw [same.value] at from1 to1
      obtain ⟨_,_,last⟩ := follow_in (from_.follow _ _ _ ht1 hps1).2
      refine ⟨rfl,by omega,?_⟩
      rcases to1 with lt | end_
      · omega
      · have := last _ end_
        dsimp only at this; omega
    | absolute => rw [place] at location; omega
    | undefined => rw [place] at location; omega
    | common => rw [place] at location; omega
    | «alias» => rw [place] at location; omega

/-- A symbol in a section has a piece. -/
theorem home_is (cuts : Cuts x h parts allowed) (means : h.Reads file) {i : Nat} {y : Entry} (at_ : x.symbols.val[i]? = some y) (plain : y.n_type.val &&& 0xe0 = 0)
    (seven : type y = 7) : ∃ (k : bald_macho_ids.InputSectionId) (p : Sect), x.sym_sect.val[i]? = some k ∧ x.sections.val[k.val]? = some p := by
  have from_ := cuts.from_
  obtain ⟨r,hr,same⟩ := cuts.reads.rows i y at_
  rw [from_.rows] at hr
  have stab : r.stab = false := by unfold Row.stab; rw [same.type,plain]; rfl
  obtain ⟨kind,_⟩ := kind_is same
  obtain ⟨j,s,number,sym,read⟩ := means.symbols hr stab
  obtain ⟨_,_,_,location⟩ := symbol_is same read
  have lt : i < parts.home.length := by rw [from_.home.1]; exact (List.getElem?_eq_some_iff.mp hr).1
  have home := List.getElem?_eq_getElem lt
  generalize parts.home[i] = n at home
  have known : ∃ k, x.sym_sect.val[i]? = some k ∧ k.val = n := by
    rw [cuts.home,List.getElem?_map] at home
    exact Option.map_eq_some_iff.mp home
  obtain ⟨k,sect,rfl⟩ := known
  cases place : s.location with
  | inside k1 =>
    rw [place] at location
    obtain ⟨_,number1,t1,ht1,_⟩ := location
    rw [List.getElem?_toArray] at ht1
    have ⟨ps1,hps1⟩ : ∃ ps1, parts.pieces[k1]? = some ps1 := ⟨_,List.getElem?_eq_getElem (by rw [from_.count]; exact (List.getElem?_eq_some_iff.mp ht1).1)⟩
    have sect1 : r.sect - 1 = k1 := by rw [same.sect]; omega
    obtain ⟨a1,b1,mem1,_⟩ := from_.home.2 i r k.val hr stab (by rw [kind,seven]) (by rw [same.sect]; omega) home ps1 t1
      (by rw [sect1]; exact hps1) (by rw [sect1]; exact ht1)
    obtain ⟨p1,held,_⟩ := from_.parts k1 t1 ps1 ht1 hps1 _ mem1
    have inside : k.val < x.sections.val.length := by rw [← cuts.reads.count]; exact (List.getElem?_eq_some_iff.mp held).1
    exact ⟨k,_,sect,List.getElem?_eq_getElem inside⟩
  | absolute => rw [place] at location; omega
  | undefined => rw [place] at location; omega
  | common => rw [place] at location; omega
  | «alias» => rw [place] at location; omega

/-! ### The order of pieces -/

theorem flat_before {α : Type} {R : α → α → Prop} : ∀ {l : List (List α)} {i j : Nat} {xs ys : List α} {a b : α}, l.flatten.Pairwise R → i < j → l[i]? = some xs → l[j]? = some ys →
    a ∈ xs → b ∈ ys → R a b
  | [], _, _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | x :: l, i, j, xs, ys, a, b, all, lt, hi, hj, ma, mb => by
    rw [List.flatten_cons,List.pairwise_append] at all
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
        subst hi
        exact all.2.2 a ma b (List.mem_flatten.mpr ⟨ys,List.mem_of_getElem? hj,mb⟩)
      | succ i => exact flat_before all.2.1 (Nat.lt_of_succ_lt_succ lt) (by simpa using hi) hj ma mb

theorem follow_order {size : Nat} : ∀ {ps : List Piece} {from_ : Nat}, MachoLink.Bald.Follow size from_ ps → ps.Pairwise fun x y => x.2.1 ≤ y.1
  | [], _, _ => .nil
  | (a,b,n) :: ps, from_, h => by
    obtain ⟨rfl,le,more⟩ := h
    refine .cons (fun y mem => ?_) (follow_order more)
    have low : ∀ {ps : List Piece} {p : Nat}, MachoLink.Bald.Follow size p ps → ∀ y ∈ ps, p ≤ y.1 := by
      intro ps
      induction ps with
      | nil => intro _ _ y mem; simp at mem
      | cons q ps ih =>
        obtain ⟨c,d,m⟩ := q
        intro p h y mem
        obtain ⟨rfl,le,more⟩ := h
        rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.le_refl _
        · exact Nat.le_trans le (ih more y mem)
    exact low more y mem

/-- **Pieces come in the order of the file.** -/
theorem order_is (cuts : Cuts x h parts allowed) (means : h.Reads file) {q q' : Nat} {p p' : Sect} (lt : q < q') (at_ : x.sections.val[q]? = some p)
    (at' : x.sections.val[q']? = some p') :
    p.input_section.val < p'.input_section.val ∨ p.input_section = p'.input_section ∧ p.addr.val+p.size.val ≤ p'.addr.val := by
  have from_ := cuts.from_
  obtain ⟨sc,t,ps,a,b,hsc,ht,hps,mem,_,_,_,_,pa,pz,ab,_⟩ := piece_is cuts means at_
  obtain ⟨sc',t',ps',a',b',hsc',ht',hps',mem',_,_,_,_,pa',_,_,_⟩ := piece_is cuts means at'
  have sorted : parts.pieces.flatten.Pairwise fun x y => x.2.2 < y.2.2 := by
    have : (parts.pieces.flatten.map (·.2.2)).Pairwise (· < ·) := by rw [from_.numbers]; exact List.pairwise_lt_range
    exact List.pairwise_map.mp this
  rcases Nat.lt_trichotomy p.input_section.val p'.input_section.val with before | same | after
  · exact .inl before
  · have same : p.input_section = p'.input_section := UScalar.eq_of_val_eq same
    refine .inr ⟨same,?_⟩
    rw [← same] at hsc' ht' hps'
    rw [hsc] at hsc'; cases hsc'
    rw [hps] at hps'; cases hps'
    have own : ps.Pairwise fun x y => x.2.2 < y.2.2 := (List.pairwise_flatten.mp sorted).1 ps (List.mem_of_getElem? hps)
    have follow := follow_order (from_.follow _ t ps ht hps).2
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem'
    obtain ⟨li,gi⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨lj,gj⟩ := List.getElem?_eq_some_iff.mp hj
    have ij : i < j := by
      by_contra no
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp no : j ≤ i) with less | same
      · have := List.pairwise_iff_getElem.mp own j i lj li less
        rw [gi,gj] at this; dsimp only at this; omega
      · subst same; rw [gi] at gj; cases gj; omega
    have := List.pairwise_iff_getElem.mp follow i j li lj ij
    rw [gi,gj] at this
    dsimp only at this; omega
  · have := flat_before sorted after hps' hps mem' mem
    dsimp only at this; omega

theorem sorted_is (cuts : Cuts x h parts allowed) (means : h.Reads file) : MachoRelocStrings.Sorted x := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  rcases order_is cuts means lt (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) with h | ⟨one,two⟩
  · exact .inl h
  · exact .inr ⟨one,by omega⟩

/-! ### Strings -/

/-- A piece ends with its section, or where the next one starts. -/
theorem follow_ends {size : Nat} : ∀ {ps : List Piece} {from_ a b n : Nat}, MachoLink.Bald.Follow size from_ ps → (a,b,n) ∈ ps → b = size ∨ ∃ c m, (b,c,m) ∈ ps
  | (a1,b1,n1) :: ps, from_, a, b, n, h, mem => by
    obtain ⟨rfl,le,more⟩ := h
    rcases List.mem_cons.mp mem with same | mem
    · cases same
      cases ps with
      | nil => exact .inl more
      | cons r ps =>
        obtain ⟨c,d,m⟩ := r
        obtain ⟨rfl,_⟩ := more
        exact .inr ⟨d,m,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · rcases follow_ends more mem with done | ⟨c,m,next⟩
      · exact .inl done
      · exact .inr ⟨c,m,List.mem_cons_of_mem _ next⟩

theorem get_bytes {l : List Std.U8} {i : Nat} (lt : i < l.length) : l[i]? = some 0#u8 ↔ (LinkBytes.bytes l).get! i = 0 := by
  have size : i < (LinkBytes.bytes l).data.size := by have := LinkBytes.bytes_size l; change (LinkBytes.bytes l).data.size = _ at this; omega
  have same : (LinkBytes.bytes l).get! i = LinkBytes.raw l[i] := by
    change (LinkBytes.bytes l).data[i]! = _
    rw [getElem!_pos (LinkBytes.bytes l).data i size]
    simp [LinkBytes.bytes,List.data_toByteArray]
  rw [same,List.getElem?_eq_getElem lt]
  constructor
  · intro h; rw [Option.some.inj h]; rfl
  · intro h
    refine congrArg some (UScalar.eq_of_val_eq ?_)
    have := congrArg UInt8.toNat h
    simpa [LinkBytes.raw] using this

theorem extract_get {d : ByteArray} {a b i : Nat} (le : b ≤ d.size) (lt : i < b-a) : (d.extract a b).get! i = d.get! (a+i) := by
  have size : i < (d.extract a b).data.size := by
    rw [ByteArray.data_extract,Array.size_extract]; change b ≤ d.data.size at le; omega
  have size' : a+i < d.data.size := by change b ≤ d.data.size at le; omega
  change (d.extract a b).data[i]! = d.data[a+i]!
  rw [getElem!_pos (d.extract a b).data i size,getElem!_pos d.data (a+i) size']
  simp [ByteArray.data_extract]

open MachoLink.Read (divide) in
/-- **A piece of strings has whole strings**, if Bald cuts only where the Lean linker does. -/
theorem run_is (cuts : Cuts x h parts allowed) (means : h.Reads file) (well : file.WellFormed) {q : Nat} {p : Sect} (at_ : x.sections.val[q]? = some p)
    (kind : p.flags.val % 256 = 2) {sc : Section} {names : ObjectFile} {rows : Array Nat} {atoms : Array MachoLink.Atom} (sect : file.sections[p.input_section.val]? = some sc)
    (divided : divide names p.input_section.val sc rows = .ok atoms)
    (may : ∀ c, c ≠ 0 → allowed p.input_section.val c → c = sc.size ∨ ∃ a ∈ atoms, a.start = c) (plain : MachoLink.Read.isFrames sc = false) : MachoRelocRuns.Run x p sc := by
  have from_ := cuts.from_
  obtain ⟨sc1,t,ps,a,b,hsc,ht,hps,mem,address,size,flags,pf,pa,pz,ab,bz⟩ := piece_is cuts means at_
  rw [sect] at hsc; cases hsc
  have strings : sc.flags % 256 = 2 := by rw [← pf]; exact kind
  have some_ (lt : 0 < sc.size) : ∃ y ∈ atoms, y.start+y.size = sc.size := by
    obtain ⟨i,z,hz,lo,hi⟩ := MachoLink.Read.tiles_cover (t := sc.size-1) (MachoLink.Read.divide_tiles divided) (Nat.zero_le _) (by omega)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hz)
    have := (MachoLink.Read.tiles_in (MachoLink.Read.divide_tiles divided) (List.mem_of_getElem? hz)).2
    exact ⟨y,by simpa using hy,by dsimp only at *; omega⟩
  have string {y : MachoLink.Atom} (mem : y ∈ atoms) (lt : 0 < sc.size) : (y.start = 0 ∨ sc.data.get! (y.start-1) = 0) ∧ sc.data.get! (y.start+y.size-1) = 0 := by
    obtain ⟨k,hk⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨_,_,first,last,_⟩ := MachoLink.Read.string_is divided strings lt hk
    exact ⟨first,last⟩
  -- Before a cut there is a zero.
  have zero {c : Nat} (no : c ≠ 0) (yes : allowed p.input_section.val c) (lt : 0 < sc.size) : sc.data.get! (c-1) = 0 := by
    rcases may c no yes with rfl | ⟨y,hy,rfl⟩
    · obtain ⟨y,hy,is⟩ := some_ lt
      have := (string hy lt).2
      rwa [is] at this
    · exact (string hy lt).1.resolve_left no
  have filled : MachoLink.Read.zeroFilled sc.flags = false := by simp [MachoLink.Read.zeroFilled,strings]
  have whole : sc.data.size = sc.size := by
    have := (well.sections sc (Array.mem_of_getElem? sect)).2.1
    simpa [filled] using this
  have same := (means.sections _ t sc ht sect).2.2.2 plain
  have data : sc.data = t.data := same.data fun ⟨_,no⟩ => by simp [strings] at no
  constructor
  · exact strings
  · omega
  · omega
  · intro bs held i lt
    obtain ⟨p1,there,piece⟩ := from_.parts _ t ps ht hps _ mem
    obtain ⟨b1,held1,is,long⟩ := cuts.reads.strings q p p1 at_ there kind
    obtain rfl := MachoRelocSites.ok_inj (held.symm.trans held1)
    rw [get_bytes (by omega),is,piece.data,← flags,filled]
    simp only [Bool.false_eq_true,ite_false]
    rw [← data,extract_get (by omega) (by omega)]
    rw [show p.addr.val - sc.address + i = a+i by omega]
  · by_cases first : a = 0
    · left; omega
    · right
      rw [show p.addr.val - sc.address - 1 = a-1 by omega]
      by_cases lt : 0 < sc.size
      · exact zero first (from_.cuts _ ps hps _ mem first) lt
      · omega
  · intro nonempty
    rw [show p.addr.val+p.size.val-sc.address-1 = b-1 by rw [pa,pz]; clear * - ab; omega]
    have lt : 0 < sc.size := by omega
    rcases follow_ends (from_.follow _ t ps ht hps).2 mem with last | ⟨c,m,next⟩
    · obtain ⟨y,hy,is⟩ := some_ lt
      have := (string hy lt).2
      rw [is] at this
      rwa [last,← size]
    · exact zero (by omega) (from_.cuts _ ps hps _ next (by dsimp only; omega)) lt

/-! ### Which piece has a place -/

/-- The last piece that starts by `off`. -/
theorem follow_cover {size off : Nat} : ∀ {ps : List Piece} {from_ : Nat}, MachoLink.Bald.Follow size from_ ps → ps ≠ [] → from_ ≤ off → off ≤ size →
    ∃ before c after, ps = before ++ c :: after ∧ c.1 ≤ off ∧ off ≤ c.2.1 ∧ ∀ d ∈ after, off < d.1
  | (a,b,n) :: ps, from_, h, _, low, high => by
    obtain ⟨rfl,le,more⟩ := h
    by_cases here : off < b
    · refine ⟨[],(a,b,n),ps,rfl,low,by dsimp only; omega,fun d mem => ?_⟩
      have := (List.pairwise_cons.mp (follow_order (ps := (a,b,n) :: ps) ⟨rfl,le,more⟩)).1 d mem
      dsimp only at this; omega
    · cases ps with
      | nil => exact ⟨[],(a,b,n),[],rfl,low,by have : b = size := more; dsimp only; omega,by simp⟩
      | cons r ps =>
        obtain ⟨before,c,after,is,lo,hi,rest⟩ := follow_cover more (by simp) (by omega) high
        exact ⟨(a,b,n) :: before,c,after,by rw [is]; rfl,lo,hi,rest⟩

/-- Every number of a section's pieces is one of Bald's sections. -/
theorem piece_of (cuts : Cuts x h parts allowed) {k a b n : Nat} {ps : List Piece} (hps : parts.pieces[k]? = some ps) (mem : (a,b,n) ∈ ps) :
    ∃ p, x.sections.val[n]? = some p ∧ p.input_section.val = k := by
  have from_ := cuts.from_
  have once : (parts.pieces.flatten.map (·.2.2)).Nodup := by rw [from_.numbers]; exact List.nodup_range
  have lt : n < x.sections.val.length := by
    rw [← cuts.reads.count,← List.mem_range,← from_.numbers]
    exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨ps,List.mem_of_getElem? hps,mem⟩,rfl⟩
  have at_ := List.getElem?_eq_getElem lt
  obtain ⟨ps1,a1,b1,hps1,mem1⟩ := cuts.input n _ at_
  exact ⟨_,at_,(piece_once once hps1 hps mem1 mem).1⟩

/-- **A piece has each place of the section**, and no piece has others. -/
theorem holds_iff (cuts : Cuts x h parts allowed) (means : h.Reads file) {q : Nat} {p : Sect} (at_ : x.sections.val[q]? = some p) {sc : Section}
    (sect : file.sections[p.input_section.val]? = some sc) (t : Nat) :
    (∃ n, MachoRelocStrings.Holds x p t n) ↔ sc.address ≤ t ∧ t ≤ sc.address+sc.size := by
  have from_ := cuts.from_
  constructor
  · rintro ⟨n,p1,there,same,low,high,_⟩
    obtain ⟨sc1,_,_,a,b,hsc,_,_,_,_,_,_,_,pa,pz,ab,bz⟩ := piece_is cuts means there
    rw [same,sect] at hsc; cases hsc
    omega
  · rintro ⟨low,high⟩
    obtain ⟨sc1,t1,ps,a,b,hsc,ht,hps,_,address,size,_⟩ := piece_is cuts means at_
    rw [sect] at hsc; cases hsc
    obtain ⟨some_,follow⟩ := from_.follow _ t1 ps ht hps
    obtain ⟨before,⟨a1,b1,n⟩,after,is,lo,hi,rest⟩ := follow_cover (off := t-sc.address) follow some_ (Nat.zero_le _) (by omega)
    have mem : (a1,b1,n) ∈ ps := by rw [is]; simp
    obtain ⟨p1,there,own⟩ := piece_of cuts hps mem
    have own : p1.input_section = p.input_section := UScalar.eq_of_val_eq own
    have once : (parts.pieces.flatten.map (·.2.2)).Nodup := by rw [from_.numbers]; exact List.nodup_range
    have sorted : ps.Pairwise fun x y => x.2.2 < y.2.2 := by
      have : (parts.pieces.flatten.map (·.2.2)).Pairwise (· < ·) := by rw [from_.numbers]; exact List.pairwise_lt_range
      exact (List.pairwise_flatten.mp (List.pairwise_map.mp this)).1 ps (List.mem_of_getElem? hps)
    -- What a piece says about its place.
    have place {m : Nat} {p2 : Sect} (hp : x.sections.val[m]? = some p2) (same : p2.input_section = p.input_section) : ∃ c d, (c,d,m) ∈ ps ∧ p2.addr.val = sc.address+c ∧ p2.size.val = d-c ∧ c ≤ d := by
      obtain ⟨sc2,_,ps2,c,d,hsc2,_,hps2,mem2,_,_,_,_,pa2,pz2,cd,_⟩ := piece_is cuts means hp
      rw [same] at hsc2 hps2
      rw [sect] at hsc2; cases hsc2
      rw [hps] at hps2; cases hps2
      exact ⟨c,d,mem2,pa2,pz2,cd⟩
    obtain ⟨c,d,mem1,pa1,pz1,cd⟩ := place there own
    obtain ⟨_,rfl,rfl⟩ := piece_once once hps hps mem1 mem
    dsimp only at lo hi
    refine ⟨n,p1,there,own,by omega,by omega,fun j p2 lt hj same => ?_⟩
    obtain ⟨e,f,mem2,pa2,_⟩ := place hj same
    rw [is] at mem2 sorted
    rcases List.mem_append.mp mem2 with early | late
    · have := (List.pairwise_append.mp sorted).2.2 _ early _ List.mem_cons_self
      dsimp only at this; omega
    · rcases List.mem_cons.mp late with this | late
      · cases this; omega
      · have := rest _ late
        dsimp only at this; omega

/-- What the claim cuts a section into: no atom crosses a cut of Bald's, and none is empty. -/
structure Atoms (allowed : Nat → Nat → Prop) (k : Nat) (sc : Section) (atoms : Array MachoLink.Atom) : Prop where
  tiles : MachoLink.Read.Tiles sc.size 0 (atoms.toList.map fun a => (a.start,a.size))
  some_ : ∀ a ∈ atoms, 0 < a.size
  may : ∀ c, c ≠ 0 → allowed k c → c = sc.size ∨ ∃ a ∈ atoms, a.start = c

/-- **An atom is in the piece that has one of its places.** -/
theorem atom_in (cuts : Cuts x h parts allowed) (means : h.Reads file) {q t i : Nat} {p : Sect} (at_ : x.sections.val[q]? = some p) (some_ : 0 < p.size.val)
    {sc : Section} {atoms : Array MachoLink.Atom} (sect : file.sections[p.input_section.val]? = some sc) (cut : Atoms allowed p.input_section.val sc atoms)
    (holds : MachoRelocStrings.Holds x p t q) {y : MachoLink.Atom} (found : MachoLink.Read.atomAt atoms (t-sc.address) = some i) (hy : atoms[i]? = some y) :
    p.addr.val ≤ sc.address+y.start ∧ sc.address+y.start < p.addr.val+p.size.val := by
  have from_ := cuts.from_
  obtain ⟨sc1,t1,ps,a,b,hsc,ht,hps,mem,address,size,_,_,pa,pz,ab,bz⟩ := piece_is cuts means at_
  rw [sect] at hsc; cases hsc
  obtain ⟨p1,there_,_,low,high,later⟩ := holds
  obtain rfl : p = p1 := Option.some.inj (at_.symm.trans there_)
  obtain ⟨y',hy',ylow,yhigh⟩ := MachoLink.Read.atomAt_contains found
  cases Option.some.inj (hy.symm.trans hy')
  have tiles := cut.tiles
  have range := MachoLink.Read.tiles_in tiles (x := (y.start,y.size)) (List.mem_of_getElem? (i := i) (by simp [hy]))
  have after : a ≤ y.start := by
    by_contra before
    rcases cut.may a (by omega) (from_.cuts _ ps hps _ mem (by dsimp only; omega)) with last | ⟨z,hz,start_⟩
    · omega
    · obtain ⟨k,hk⟩ := Array.mem_iff_getElem?.mp hz
      have big := cut.some_ z hz
      rcases Nat.lt_or_ge (t-sc.address) (z.start+z.size) with inside | beyond
      · have other := MachoLink.Read.atomAt_is tiles hk (by omega) inside
        rw [found] at other
        cases other
        rw [hy] at hk; cases hk; omega
      · -- Then `y` goes on past `z`.
        have one : (atoms.toList.map fun a => (a.start,a.size))[i]? = some (y.start,y.size) := by simp [hy]
        have two : (atoms.toList.map fun a => (a.start,a.size))[k]? = some (z.start,z.size) := by simp [hk]
        rcases Nat.lt_trichotomy i k with lt | same | gt
        · have := MachoLink.Read.tiles_order tiles lt one two; dsimp only at this; omega
        · subst same; rw [hy] at hk; cases hk; omega
        · have := MachoLink.Read.tiles_order tiles gt two one; dsimp only at this; omega
  have before : y.start < b := by
    by_contra past
    have : y.start = b := by omega
    rcases follow_ends (from_.follow _ t1 ps ht hps).2 mem with last | ⟨c,m,next⟩
    · have := cut.some_ y (Array.mem_of_getElem? hy)
      dsimp only at range; omega
    · obtain ⟨p2,there2,own2⟩ := piece_of cuts hps next
      have own2 : p2.input_section = p.input_section := UScalar.eq_of_val_eq own2
      obtain ⟨_,_,ps2,a2,b2,hsc2,_,hps2,mem2,_,_,_,_,pa2,_⟩ := piece_is cuts means there2
      rw [own2] at hsc2 hps2
      rw [sect] at hsc2; cases hsc2
      rw [hps] at hps2; cases hps2
      have once : (parts.pieces.flatten.map (·.2.2)).Nodup := by rw [from_.numbers]; exact List.nodup_range
      obtain ⟨_,rfl,_⟩ := piece_once once hps hps mem2 next
      rcases Nat.lt_trichotomy q m with lt | same | gt
      · have := later m p2 lt there2 own2; omega
      · rw [← same] at next
        obtain ⟨_,is,_⟩ := piece_once once hps hps mem next
        omega
      · rcases order_is cuts means gt there2 at_ with less | ⟨_,low2⟩
        · rw [own2] at less; omega
        · omega
  omega

/-- **What the layout owes about where a part of an object went**: `Assigned.part` is what Bald's placements say. -/
def Parted (C : RelocContext) (w : MachoRelocWorld.World) (o : bald_macho_ids.ObjectId) (x : Object) : Prop :=
  ∀ (q : bald_macho_ids.InputSectionId) (p : Sect) (address v start : Nat), x.sections.val[q.val]? = some p → p.addr.val ≤ address → address < p.addr.val+p.size.val →
    w.given.part o.val address = some v → MachoTargets.Went (MachoRelocLookups.targets C) o q start → v = start+(address-p.addr.val)

open MachoLink.Read (atomAt) in
/-- **The claim's image has each place where Bald's piece took it.** -/
theorem spots_is {C : RelocContext} {w : MachoRelocWorld.World} {o : bald_macho_ids.ObjectId} {f : Nat} (cuts : Cuts x h parts allowed) (means : h.Reads file)
    (selected : w.sel.object f = some o.val) (fits : w.given.Fits w.sel w.l w.im) (parted : Parted C w o x)
    /- How the claim numbers the atoms of a section, and that no atom crosses a cut of Bald's. -/
    (numbered : ∀ (q : Nat) (p : Sect), x.sections.val[q]? = some p → 0 < p.size.val → ∃ sc atoms first, file.sections[p.input_section.val]? = some sc ∧
      MachoLink.Bald.Numbered w.l.pieces w.l.job.resolved f p.input_section.val sc atoms first ∧
      (∀ (i : Nat) (a : MachoLink.Atom), atoms[i]? = some a → w.l.pieces.all[first+i]!.file = some f ∧ w.l.pieces.all[first+i]!.address = sc.address+a.start ∧ 0 < a.size) ∧
      ∀ c, c ≠ 0 → allowed p.input_section.val c → c = sc.size ∨ ∃ a ∈ atoms, a.start = c) : MachoRelocSpots.Spots C w o f x := by
  intro q p t at_ some_ holds v start has went
  obtain ⟨sc,atoms,first,sect,num,pieces,may⟩ := numbered q p at_ some_
  have from_ := cuts.from_
  obtain ⟨sc1,t1,ps,a,b,hsc,ht,hps,mem,address,size,_,_,pa,pz,ab,bz⟩ := piece_is cuts means at_
  rw [sect] at hsc; cases hsc
  obtain ⟨file1,rows,divided⟩ := num.divided
  have tiles := MachoLink.Read.divide_tiles divided
  have holds_ := holds
  obtain ⟨p1,there_,_,low,high,later⟩ := holds
  obtain rfl : p = p1 := Option.some.inj (at_.symm.trans there_)
  unfold MachoRelocRuns.there at has
  rw [MachoLink.Bald.locate_is num] at has
  rw [ite_eq_right (by omega)] at has
  cases found : atomAt atoms (t-sc.address) with
  | none => rw [found] at has; simp at has
  | some i =>
    rw [found] at has
    obtain ⟨y,hy,ylow,yhigh⟩ := MachoLink.Read.atomAt_contains found
    simp only [Option.bind_some,hy,Option.map_some] at has
    obtain ⟨b1,image,is⟩ := Option.map_eq_some_iff.mp has
    subst is
    obtain ⟨own,where_,full⟩ := pieces i y hy
    obtain ⟨after,before⟩ := atom_in cuts means at_ some_ sect ⟨tiles,fun z hz => by obtain ⟨k,hk⟩ := Array.mem_iff_getElem?.mp hz; exact (pieces k z hk).2.2,may⟩ holds_ found hy
    have part := fits.parts (first+i) f o.val b1 image (by rw [num.sizes i y hy]; omega) own selected
    rw [where_] at part
    have := parted q p _ b1 start at_ (by omega) (by omega) part went
    omega

/-- **How the reader leaves an object**, as the search for strings asks. -/
theorem cut_is (cuts : Cuts x h parts allowed) (means : h.Reads file) (many : x.sections.val.length ≤ U32.max) (small : ∀ s ∈ x.sections.val, s.size.val < 2^62) :
    MachoRelocApart.Cut x where
  sorted := sorted_is cuts means
  many := many
  small := small
  held s mem kind := by
    obtain ⟨q,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨t,there,_⟩ := cuts.reads.sections q s at_
    obtain ⟨b,held,_,long⟩ := cuts.reads.strings q s t at_ there kind
    exact ⟨b,held,long⟩

/-! ### Names -/

open MachoRelocWorld (World)
open MachoRelocLookups (targets)
open MachoTargets (lookup)

/-- **What the choice of definitions owes about row `i`**, which has name `id` and is symbol `s` of the Lean linker's. -/
structure Owes (C : RelocContext) (w : World) (f : Nat) (x : Object) (i : Nat) (y : Entry) (id : bald_macho_names.NameId) (s : Symbol) : Prop where
  text : w.text id = s.name
  /-- Compilers make no `N_INDR` rows. -/
  plain : type y ≠ 5
  /-- Addresses are below 2^62, and numbers below 2^63. -/
  low : type y = 7 → y.n_value.val < 2^62
  number : type y = 1 → y.n_value.val < 2^63
  /-- Bald and LLD ignore N_WEAK_DEF on a number: another definition is an error. Compilers never set it. -/
  firm : type y = 1 → y.n_desc.val/2^7 % 2 = 0
  /-- No symbol lies past the last string of a piece. -/
  strings : ∀ (k : bald_macho_ids.InputSectionId) (p : Sect), x.sym_sect.val[i]? = some k → x.sections.val[k.val]? = some p → type y = 7 →
    p.flags.val % 256 = 2 → y.n_value.val ≠ p.addr.val+p.size.val
  listed : weak y → lookup (targets C) id ≠ none
  used : ¬w.sel.dropped s.name

/-- **Each row that a relocation names stands for a symbol of the claim's file.** -/
theorem named_read {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f : Nat} {i : Std.U32} {y : Entry} {id : bald_macho_names.NameId}
    (cuts : Cuts x h parts allowed) (means : h.Reads file) (chosen : w.l.Chosen) (object : C.objects.val[o.val]? = some x) (selected : w.sel.object f = some o.val) (held : w.l.files[f]? = some file)
    (at_ : x.symbols.val[i.val]? = some y) (plain : y.n_type.val &&& 0xe0 = 0) (called : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id)
    (owes : ∀ j s, h.number i.val = some j → file.symbols[j]? = some s → Owes C w f x i.val y id s) :
    ∃ j s, h.number i.val = some j ∧ MachoRelocReady.Named C w o f x i j y id file s := by
  obtain ⟨j,s,number,sym,out,value,desc,location,piece⟩ := symbol_read cuts means at_ plain
  have owes := owes j s number sym
  have weak_ : s.desc &&& 0x80 ≠ 0 ↔ y.n_desc.val/2^7 % 2 = 1 := by
    rw [desc]
    change y.n_desc.bv.toNat &&& 0x80 ≠ 0 ↔ y.n_desc.bv.toNat/2^7 % 2 = 1
    rw [show 0x80 = 2^7 from rfl,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    by_cases b : y.n_desc.bv.toNat/2^7 % 2 = 1 <;> simp
  refine ⟨j,s,number,?_⟩
  constructor
  · refine ⟨object,at_,⟨id,called⟩,fun seven => ?_⟩
    obtain ⟨k,p,sect,there⟩ := home_is cuts means at_ plain seven
    exact ⟨k,p,sect,⟨x,object,there⟩,(piece k p sect there seven).2.1,owes.low seven⟩
  · exact called
  · refine ⟨selected,held,sym,out,value,owes.text,?_,fun open_ here strong =>
      MachoLink.Bald.strong_home chosen held sym (out.mpr open_) ?_ (by
        have : ¬y.n_desc.val/2^7 % 2 = 1 := by
          rcases here with seven | one
          · exact fun set => strong ⟨seven,set⟩
          · rw [owes.firm one]; decide
        simpa [MachoLink.Symbol.weak] using mt weak_.mp this),owes.listed,owes.used⟩
    rotate_left
    · cases place : s.location with
      | inside i => exact .inr ⟨i,rfl⟩
      | absolute => exact .inl rfl
      | undefined => rw [place] at location; omega
      | common => rw [place] at location; omega
      | «alias» => rw [place] at location; exact absurd location (by have := owes.plain; omega)
    cases place : s.location with
    | inside => rw [place] at location; exact location
    | absolute => rw [place] at location; exact ⟨location,owes.number location⟩
    | undefined => rw [place] at location; exact ⟨by omega,by omega,location.2⟩
    | common => rw [place] at location; exact ⟨by omega,by omega,location.2⟩
    | «alias» => rw [place] at location; exact owes.plain location
  · refine ⟨?_,?_,fun k p sect there seven => ?_⟩
    · rw [means.arch,← (show parts.held.arch = h.arch from cuts.from_.arch)]; exact cuts.reads.arch
    · exact weak_
    · obtain ⟨place,low,high⟩ := piece k p sect there seven
      exact ⟨place,low,fun kind => Nat.lt_of_le_of_ne high (owes.strings k p sect there seven kind)⟩

/-! ### Records -/

/-- How a relocation of Bald's names symbols and sections of the Lean linker's. -/
def numbers (h : Held) : MachoLink.Reloc.Numbering := ⟨h.number,h.sections.length⟩

/-- Two rows never have the same number. -/
theorem number_once {rows : List Row} : ∀ {next a b j : Nat}, (MachoLink.Read.numbering rows next)[a]? = some (some j) → (MachoLink.Read.numbering rows next)[b]? = some (some j) → a = b := by
  induction rows with
  | nil => intro next a b j h; simp [MachoLink.Read.numbering] at h
  | cons r rest ih =>
    intro next a b j ha hb
    unfold MachoLink.Read.numbering at ha hb
    cases stab : r.stab with
    | true =>
      simp only [stab,ite_true] at ha hb
      cases a <;> cases b <;> simp at ha hb ⊢
      exact ih ha hb
    | false =>
      simp only [stab,Bool.false_eq_true,ite_false] at ha hb
      cases a <;> cases b <;> simp at ha hb ⊢
      · have := (MachoLink.Read.numbering_kept hb).1; omega
      · have := (MachoLink.Read.numbering_kept ha).1; omega
      · exact ih ha hb

theorem row_once {h : Held} {i : Std.U32} {j : Nat} (number : h.number i.val = some j) : MachoRelocServes.Row (numbers h) i j := by
  constructor
  intro k same
  have known {k : Nat} (n : h.number k = some j) : (MachoLink.Read.numbering h.rows 0)[k]? = some (some j) := by
    unfold Held.number at n
    cases e : (MachoLink.Read.numbering h.rows 0)[k]? with
    | none => rw [e] at n; cases n
    | some x => rw [e] at n; exact congrArg some n
  exact number_once (known same) (known number)

/-- **The fixups of a piece**, as the relocation of fields speaks of them. -/
theorem fold_read (reads : Reads x h) {q : Nat} {p : Sect} (at_ : x.sections.val[q]? = some p) {fs : List MachoLink.Fixup} {size : Nat}
    (joined : ∃ rs, h.records[q]? = some rs ∧ MachoLink.Bald.joined h.arch h.target none (rs.map MachoLink.Bald.raw) = .ok fs)
    (shaped : ∀ r ∈ p.relocs.val, MachoLink.Bald.Shaped h.arch size (row r)) :
    MachoLink.Reloc.fold h.arch (numbers h) size .nothing (p.relocs.val.map row) = .ok fs := by
  obtain ⟨rs,has,run⟩ := joined
  rw [reads.records q p at_] at has
  cases has
  have := MachoLink.Bald.fold_records (size := size) .nothing (fun r mem => by obtain ⟨a,is,rfl⟩ := List.mem_map.mp mem; exact shaped a is) run
  have same : (⟨fun k => (MachoLink.Read.numbering h.rows 0).toArray[k]?.join,h.sections.length⟩ : MachoLink.Reloc.Numbering) = numbers h := by
    unfold numbers
    congr 1
    funext k
    rw [List.getElem?_toArray]; rfl
  rwa [same] at this

#print axioms run_is
#print axioms cut_is
#print axioms holds_iff
#print axioms atom_in
#print axioms spots_is
#print axioms order_is
#print axioms sorted_is
#print axioms row_once
#print axioms fold_read
#print axioms symbol_read
#print axioms named_read

end MachoRelocRead
