import MachoLinkTablesChain

/-! Pointers written into an image and its table read back unchanged. -/
namespace MachoLink.Tables
open CoreLink

namespace Chain

/-! Words -/

theorem decode_encode (h : encode e s next = .ok w) : w < 256^8 ∧ decode e w = .ok (s,next) := by
  simp only [encode,bind_ok,require_ok,pure_ok,Bool.and_eq_true] at h
  obtain ⟨p,hp,_,⟨fp,fw⟩,rfl⟩ := h
  obtain ⟨bind,value,high,addend,auth⟩ := s
  have inner := unpack_pack fp
  constructor
  · have := pack_lt fw
    cases e <;> simpa using this
  cases e with
  | false =>
    have outer := unpack_pack fw
    cases auth with
    | some a => simp [payload] at hp
    | none =>
      cases bind <;>
        simp only [payload,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hp <;>
        obtain ⟨_,c,rfl⟩ := hp <;>
        simp only [Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,Bool.toNat_false,Bool.toNat_true] at outer inner <;>
        simp [decode,decodePlain,outer,inner,c]
      exact Int.max_eq_left c.2
  | true =>
    have outer := unpack_pack fw
    cases auth with
    | some a =>
      obtain ⟨key,diversity,address⟩ := a
      cases bind <;>
        simp only [payload,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hp <;>
        obtain ⟨_,c,rfl⟩ := hp <;>
        cases address <;>
        simp only [ite_true,List.map_cons,List.map_nil,Bool.toNat_false,Bool.toNat_true,
          Option.isSome_some] at outer inner <;>
        simp [decode,decodeArm64e,outer,inner,c]
    | none =>
      cases bind <;>
        simp only [payload,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hp <;>
        obtain ⟨_,c,rfl⟩ := hp <;>
        simp only [ite_true,List.map_cons,List.map_nil,Bool.toNat_false,Bool.toNat_true,
          Option.isSome_none] at outer inner
      · simp [decode,decodeArm64e,outer,inner,c]
      · simp [decode,decodeArm64e,outer,inner,c,(untwos_twos 18 c.2).1]

/-! Imports -/

theorem ordinal8 (h : ordinal 8 o = .ok v) : readOrdinal 8 v = .ok o := by
  cases o <;> simp only [ordinal,bind_ok,require_ok,pure_ok,decide_eq_true_eq,Except.ok.injEq] at h
  case library i =>
    obtain ⟨_,h,rfl⟩ := h
    unfold readOrdinal
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    rfl
  all_goals subst h; rfl

theorem ordinal16 (h : ordinal 16 o = .ok v) : readOrdinal 16 v = .ok o := by
  cases o <;> simp only [ordinal,bind_ok,require_ok,pure_ok,decide_eq_true_eq,Except.ok.injEq] at h
  case library i =>
    obtain ⟨_,h,rfl⟩ := h
    unfold readOrdinal
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega)]
    rfl
  all_goals subst h; rfl

theorem readImport_holds {i : Import} (known : kind = 1 ∨ kind = 2 ∨ kind = 3)
    (hf : importFields kind name i = .ok f) (hr : record f = .ok l) (at_ : Holds b p l)
    (hn : nameBytes i.name = .ok n) (names : Holds b (pool+name) (n ++ [0])) :
    l.length = importSize kind ∧ readImport b kind pool p = .ok i := by
  have size := record_length hr
  have ⟨same_name,clean⟩ := nameBytes_ok hn
  have text := readName_holds (before := []) names clean
  obtain ⟨origin,iname,addend,optional⟩ := i
  simp only at same_name
  rcases known with rfl | rfl | rfl <;>
    simp only [importFields,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hf <;>
    obtain ⟨o,ho,_,⟨ok,a⟩,rfl⟩ := hf <;>
    have parts := unpack_pack ok <;>
    simp only [List.map_cons,List.map_nil] at parts
  · obtain ⟨w,_,_,_⟩ := record_read hr at_
    refine ⟨by simpa [importSize] using size,?_⟩
    simp [readImport,w,parts,text,ordinal8 ho,same_name,a]
  · obtain ⟨w,_,hr,at_⟩ := record_read hr at_
    obtain ⟨x,_,_,_⟩ := record_read hr at_
    refine ⟨by simpa [importSize] using size,?_⟩
    simp [readImport,w,x,parts,text,ordinal8 ho,same_name,(untwos_twos 31 a).1]
  · obtain ⟨w,_,hr,at_⟩ := record_read hr at_
    obtain ⟨x,_,_,_⟩ := record_read hr at_
    refine ⟨by simpa [importSize] using size,?_⟩
    simp [readImport,w,x,parts,text,ordinal16 ho,same_name,(untwos_twos 63 a).1]

theorem readImports_holds (known : kind = 1 ∨ kind = 2 ∨ kind = 3) :
    ∀ {r : List Import} {name p l names}, importTable kind name r = .ok (l,names) →
    Holds b p l → Holds b (pool+name) names → readImports b kind pool r.length p = .ok r
  | [], _, _, _, _, _, _, _ => rfl
  | i :: r, name, p, _, _, h, at_, pool_ => by
    simp only [importTable,bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨f,hf,here,hr,n,hn,⟨rest,names⟩,ht,rfl,rfl⟩ := h
    have ⟨a,at_⟩ := holds_append.mp at_
    have ⟨c,pool_⟩ := holds_append.mp pool_
    have ⟨size,first⟩ := readImport_holds known hf hr a hn c
    rw [size] at at_
    have pool_ : Holds b (pool+(name+n.length+1)) names := by
      simpa [Nat.add_assoc] using pool_
    simp [readImports,first,readImports_holds known ht at_ pool_]

theorem importsIn_ok (h : importsIn r = .ok (kind,t)) :
    (kind = 1 ∨ kind = 2 ∨ kind = 3) ∧ importTable kind 1 r = .ok t := by
  unfold importsIn at h
  split at h
  · next t' e => simp only [Except.ok.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨by simp,e⟩
  · split at h
    · next t' e => simp only [Except.ok.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨by simp,e⟩
    · simp only [bind_ok,pure_ok,Prod.mk.injEq] at h
      obtain ⟨_,e,rfl,rfl⟩ := h
      exact ⟨by simp,e⟩

/-! Pointers -/

theorem unplace_place (h : place f imports s p = .ok x) : unplace f imports.all s x = .ok p := by
  simp only [place,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨_,⟨_,_⟩,_,now,slot,hs,rfl⟩ := h
  obtain ⟨address,word,auth,high,delayed⟩ := p
  simp only at *
  subst now
  have back : s.address+(s.offset+(address-s.address)-s.offset) = address := by omega
  cases word with
  | rebase a =>
    simp only [slotOf,bind_ok,pure_ok] at hs
    obtain ⟨o,ho,rfl⟩ := hs
    simp [unplace,(offset_ok ho).1]
    omega
  | bind origin name addend optional =>
    simp only [slotOf,bind_ok,require_ok,pure_ok,decide_eq_true_eq] at hs
    obtain ⟨_,known,rfl⟩ := hs
    simp only [unplace,known,ite_true,bind_ok,pure_ok,Except.ok.injEq]
    refine ⟨_,rfl,?_⟩
    simp only [back,Pointer.mk.injEq,Word.bind.injEq,true_and,and_true]
    omega

/-! Chains -/

theorem follow_chain (small : 0 < f.stride) : ∀ {g : List (Nat × Slot)} {words fuel},
    chain f limit g = .ok words → (∀ w ∈ words, Holds b w.position w.bytes) →
    ∀ x ∈ g.head?, limit ≤ x.1+fuel → follow b f limit fuel x.1 = .ok g
  | (p,s) :: r, words, fuel, h, at_, x, hx, enough => by
    simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hx
    subst hx
    simp only [chain,bind_ok,require_ok,pure_ok,decide_eq_true_eq] at h
    obtain ⟨_,inside,next,hn,w,hw,later,hl,rfl⟩ := h
    have ⟨size,back⟩ := decode_encode hw
    have here := field_le (at_ _ (List.mem_cons_self ..)) size
    simp only at here enough
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    cases r with
    | nil =>
      simp only [link,Except.ok.injEq] at hn
      subst hn
      simp [follow,inside,here,back]
      exact ⟨_,_,⟨rfl,rfl⟩,by simp⟩
    | cons y r =>
      obtain ⟨q,t⟩ := y
      simp only [link,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hn
      obtain ⟨_,⟨less,even⟩,rfl⟩ := hn
      have whole : (q-p)/f.stride*f.stride = q-p := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero even)
      have some_ : (q-p)/f.stride ≠ 0 := by
        intro z; rw [z] at whole; omega
      have rest := follow_chain small (fuel := fuel) hl (fun w hw => at_ w (by simp [hw])) (q,t) (by simp)
        (by simp only; omega)
      simp only at rest
      simp [follow,inside,here,back]
      exact ⟨_,_,⟨rfl,rfl⟩,by simp [some_,whole,show p+(q-p) = q by omega,rest]⟩

theorem paged_flatten (size : Nat) : ∀ (n start : Nat) (r : List (Nat × Slot)),
    (paged size n start r).flatten = r
  | 0, _, [] => rfl
  | 0, _, _ :: _ => by simp [paged]
  | n+1, start, r => by
    simp only [paged,List.flatten_cons,paged_flatten size n]
    exact List.takeWhile_append_dropWhile

theorem readStarts_holds (small : 0 < f.stride) : ∀ {groups : List (List (Nat × Slot))} {start starts words},
    pageStarts f size start groups = .ok (starts,words) → (∀ w ∈ words, Holds b w.position w.bytes) →
    readStarts b f size start starts = .ok groups.flatten
  | [], _, _, _, h, _ => by
    simp only [pageStarts,Except.ok.injEq,Prod.mk.injEq] at h
    simp [← h.1,readStarts]
  | g :: r, start, _, _, h, at_ => by
    simp only [pageStarts,bind_ok,pure_ok,Prod.mk.injEq] at h
    obtain ⟨first,hf,words,hw,⟨_,_⟩,hr,rfl,rfl⟩ := h
    have rest := readStarts_holds small hr fun w hw => at_ w (by simp [hw])
    cases g with
    | nil =>
      simp only [firstStart,Except.ok.injEq] at hf
      simp [readStarts,← hf,rest]
    | cons x g =>
      obtain ⟨p,s⟩ := x
      simp only [firstStart,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hf
      obtain ⟨_,⟨_,_⟩,rfl⟩ := hf
      have here := follow_chain small (fuel := size) hw (fun w hw => at_ w (by simp [hw])) (p,s) (by simp)
        (by simp only; omega)
      have : p-start ≠ noStart := by unfold noStart; omega
      simp only at here
      simp [readStarts,this,show p-start < 0x8000 by assumption,show start+(p-start) = p by omega,here,rest]

/-! Segments -/

theorem format_known (image : Image) :
    knownFormat image (format image).code = .ok (format image) ∧ 0 < (format image).stride := by
  unfold format
  split <;> simp [knownFormat]

theorem readSegment_holds (hb : offset image.base s.address = .ok o)
    (hp : pageStarts (format image) (pageSize image) s.offset (paged (pageSize image) n s.offset slots) =
      .ok (starts,words))
    (hi : record (segmentFields image s starts) = .ok info) (at_ : Holds b p info)
    (stored : ∀ w ∈ words, Holds whole w.position w.bytes)
    (hm : here.mapM (place (format image) imports s) = .ok slots) :
    readSegment image imports.all b whole s p = .ok here := by
  have ⟨known,small⟩ := format_known image
  have base := (offset_ok hb)
  have distance : s.address-image.base = o := by omega
  unfold segmentFields at hi
  obtain ⟨_,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f1,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f2,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f3,_,hi,at_⟩ := record_read hi at_
  obtain ⟨_,_,hi,at_⟩ := record_read hi at_
  obtain ⟨f5,_,hi,at_⟩ := record_read hi at_
  have list := readMany_holds hi at_
  simp only [Nat.add_assoc,Nat.reduceAdd] at f2 f3 f5 list
  have chains := readStarts_holds small hp stored
  rw [paged_flatten] at chains
  simp [readSegment,f1,f2,f3,f5,known,list,chains,distance,base.1,mapM_back unplace_place hm]

theorem segments_length : ∀ {segs : List Region} {at_ pointers table infos words},
    segments image imports at_ segs pointers = .ok (table,infos,words) → table.length = segs.length
  | [], _, [], _, _, _, h => by simp [segments] at h; simp [← h.1]
  | [], _, _ :: _, _, _, _, h => by simp [segments] at h
  | s :: r, at_, pointers, _, _, _, h => by
    simp only [segments] at h
    split at h
    · simp only [bind_ok,pure_ok,Prod.mk.injEq] at h
      obtain ⟨⟨_,_,_⟩,h,rfl,_,_⟩ := h
      simp [segments_length h]
    · simp only [bind_ok,pure_ok,Prod.mk.injEq] at h
      obtain ⟨_,_,⟨_,_⟩,_,_,_,_,_,⟨_,_,_⟩,h,rfl,_,_⟩ := h
      simp [segments_length h]

theorem readSegments_holds : ∀ {segs : List Region} {at_ pointers table infos words p l}, 0 < at_ →
    segments image imports at_ segs pointers = .ok (table,infos,words) →
    record (table.map (4,·)) = .ok l → Holds b p l → Holds b (starts+at_) infos →
    (∀ w ∈ words, Holds whole w.position w.bytes) →
    readSegments image imports.all b whole starts p segs = .ok pointers
  | [], _, [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], _, _ :: _, _, _, _, _, _, _, h, _, _, _, _ => by simp [segments] at h
  | s :: r, at_, pointers, _, _, _, p, l, pos, h, ht, a, i, stored => by
    simp only [segments] at h
    have all := List.takeWhile_append_dropWhile (p := fun p : Pointer => decide (p.address < s.address+s.size))
      (l := pointers)
    generalize List.takeWhile _ pointers = here at h all
    generalize List.dropWhile _ pointers = later at h all
    split at h
    · next none_ =>
      simp only [bind_ok,pure_ok,Prod.mk.injEq] at h
      obtain ⟨⟨_,_,_⟩,h,rfl,rfl,rfl⟩ := h
      obtain ⟨f,_,ht,a⟩ := record_read ht a
      have rest := readSegments_holds pos h ht a i stored
      rw [none_] at all
      simp [readSegments,f,rest,← all]
    · next some_ =>
      simp only [bind_ok,pure_ok,Prod.mk.injEq] at h
      obtain ⟨slots,hm,⟨_,_⟩,hp,_,hb,info,hi,⟨_,_,_⟩,h,rfl,rfl,rfl⟩ := h
      obtain ⟨f,_,ht,a⟩ := record_read ht a
      have ⟨i1,i2⟩ := holds_append.mp i
      have ⟨i1,_⟩ := holds_append.mp i1
      rw [Nat.add_assoc] at i2
      have rest := readSegments_holds (by omega) h ht a i2 fun w hw => stored w (by simp [hw])
      have first := readSegment_holds hb hp hi i1 (fun w hw => stored w (by simp [hw])) hm
      simp [readSegments,f,show at_ ≠ 0 by omega,first,rest,← all]

end Chain
open Chain

/-- Any file that holds the written words gives back the pointers. -/
theorem readFixups_write (h : writeFixups image pointers = .ok (l,words))
    (stored : ∀ w ∈ words, Holds whole w.position w.bytes) :
    readFixups image (file l) whole = .ok pointers := by
  simp only [writeFixups,bind_ok,pure_ok,Prod.mk.injEq] at h
  generalize number _ = known at h
  obtain ⟨all,numbers⟩ := known
  obtain ⟨⟨kind,imports,names⟩,hi,⟨table,infos,_⟩,hs,starts,ht,head,hh,rfl,rfl⟩ := h
  have ⟨kinds,hi⟩ := importsIn_ok hi
  have count := segments_length hs
  have size : starts.length = 4+4*image.segments.length := by
    rw [record_length ht]
    simp only [List.map_cons,List.sum_cons,many_size,count]
  have ⟨h1,at_⟩ := holds_append.mp (holds_file (head ++ ((starts ++ List.replicate
    (8*((4+4*image.segments.length+7)/8)-starts.length) 0) ++ (infos ++ (imports ++ (0 :: names))))))
  have ⟨h2,at_⟩ := holds_append.mp at_
  have ⟨h3,at_⟩ := holds_append.mp at_
  have ⟨h4,h5⟩ := holds_append.mp at_
  have h5 := h5.2.2
  have ⟨h2,_⟩ := holds_append.mp h2
  rw [record_length hh] at h2 h3 h4 h5
  simp only [List.length_append,List.length_replicate] at hh h3 h4 h5
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.zero_add] at h2 h3 h4 h5
  generalize file _ = b at h1 h2 h3 h4 h5 ⊢
  have width : starts.length+(8*((4+4*image.segments.length+7)/8)-starts.length) =
    8*((4+4*image.segments.length+7)/8) := by omega
  rw [width] at hh h3 h4 h5
  have list := readImports_holds kinds hi h4 h5
  obtain ⟨c,_,ht,h2⟩ := record_read ht h2
  have read := readSegments_holds (by omega) hs ht h2 h3 stored
  obtain ⟨f0,_,k,h1⟩ := record_read hh h1
  obtain ⟨f1,_,k,h1⟩ := record_read k h1
  obtain ⟨f2,_,k,h1⟩ := record_read k h1
  obtain ⟨f3,_,k,h1⟩ := record_read k h1
  obtain ⟨f4,_,k,h1⟩ := record_read k h1
  obtain ⟨f5,_,k,h1⟩ := record_read k h1
  obtain ⟨f6,_,_,_⟩ := record_read k h1
  simp only [Nat.zero_add,Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 f6
  rw [Array.length_toList (xs := all)] at list
  simp [readFixups,f0,f1,f2,f3,f4,f5,f6,list,c,read]

/-- Store the words in a file. The pointers can then be read from it, and
no other byte has changed. -/
theorem readFixups_store (h : writeFixups image pointers = .ok (l,words)) (ok : apart whole.size words) :
    readFixups image (file l) (putAll whole words) = .ok pointers ∧
      (putAll whole words).size = whole.size ∧
      ∀ q, (∀ w ∈ words, q < w.position ∨ w.position+w.bytes.length ≤ q) →
        Relr.Elf.bytes (putAll whole words) q = Relr.Elf.bytes whole q :=
  ⟨readFixups_write h (putAll_holds ok),putAll_other ok⟩

end MachoLink.Tables
