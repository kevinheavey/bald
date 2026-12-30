import MachoChainedSpread
import MachoChainedReads

/-! What dyld finds in an image with chained fixups: the pointers that Bald was asked for, and no others. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_chained
open PartialLoop (bound)
open MachoLink (Origin Pointer View)
open MachoLink.Tables (Write Holds nameBytes file)
open MachoOctets (octets octet)
open MachoStore (whole)
open MachoChainedPlan MachoChainedSpread MachoChainedTable
namespace MachoChainedWhole
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

local notation "Fixup" => SharedTypes.bald_macho_chain_encoding.Fixup
local notation "Record" => SharedTypes.bald_macho_chain_encoding.ImportRecordId
local notation "Span" => SharedTypes.bald_macho_chain_encoding.SegmentSpan
local notation "Import" => SharedTypes.bald_macho_chain_encoding.Import
local notation "Row" => SharedTypes.bald_macho_chain_encoding.imports.ImportRow

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-! ## Names and imports -/

def textOf (v : List Std.U8) : String := MachoLink.Image.letters (octets v)

/-- Where dyld looks for a name. -/
def originOf (library : Std.I64) : Origin := match MachoLink.Image.origin library.val with
  | .ok o => o
  | .error _ => .self

/-- An import that the table can describe. -/
structure Good (i : Import) : Prop where
  clean : 0#u8 ∉ i.name.val
  known : ∃ o, MachoLink.Image.origin i.lib_ordinal.val = .ok o

theorem name_bytes {v : List Std.U8} (clean : 0#u8 ∉ v) : nameBytes (textOf v) = .ok (octets v) := by
  have codes : CoreLink.letters (textOf v) = v.map UScalar.val := by
    unfold textOf MachoLink.Image.letters
    rw [CoreLink.letters_exact]
    · simp [octets,octet,Function.comp_def]
    · intro c mem
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
      exact u.toBitVec.isLt
  unfold nameBytes
  rw [codes]
  have all : ((v.map UScalar.val).all fun c => 0 < c && c < 256) = true := by
    simp only [List.all_eq_true,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
    rintro c ⟨u,m,rfl⟩
    refine ⟨Nat.pos_of_ne_zero fun z => clean ?_,u.bv.isLt⟩
    rwa [show u = 0#u8 from UScalar.eq_of_val_eq z] at m
  have bytes : (CoreLink.plain (textOf v)).data.toList = octets v := by
    unfold CoreLink.plain
    rw [codes]
    simp only [octets,List.toList_toArray,Array.toList_map,List.map_map]
    refine List.map_congr_left fun u _ => UInt8.toNat_inj.mp ?_
    have : u.val < 256 := u.bv.isLt
    simp only [Function.comp_apply,octet,Nat.toUInt8,UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt this
  simp [all,CoreLink.require,bytes]

/-- One entry of the table of imports. -/
def entry (imports : List Import) (k : Key) : MachoLink.Tables.Chain.Import := match imports[k.1.val]? with
  | some i => ⟨originOf i.lib_ordinal,textOf i.name.val,k.2.val,i.weak⟩
  | none => default

theorem origin_back {n : Int} {o : Origin} (h : MachoLink.Image.origin n = .ok o) : n = MachoChainImports.dylib o := by
  unfold MachoLink.Image.origin at h
  split at h <;> cases h <;> simp [MachoChainImports.dylib]

/-- The rows say what the entries say, and fit the widest form. -/
theorem entries_say {imports : List Import} {offsets : List Std.U32} {keys : List Key} {rows : List Row} (good : ∀ i ∈ imports, Good i)
    (h : List.Forall₂ (Rowed imports offsets) keys rows) :
    List.Forall₂ (fun r i => MachoChainImports.Says r i ∧ MachoChainImports.Holds 3 r.name_offset.val i) (rows.map row) (keys.map (entry imports)) := by
  induction h with
  | nil => exact .nil
  | @cons k r _ _ one _ ih =>
    refine .cons ?_ ih
    obtain ⟨i,o,at_,_,rfl,low,high⟩ := one
    obtain ⟨_,g,known⟩ := good i (List.mem_of_getElem? at_)
    have origin : originOf i.lib_ordinal = g := by unfold originOf; rw [known]
    have back := origin_back known
    have e : entry imports k = ⟨g,textOf i.name.val,k.2.val,i.weak⟩ := by unfold entry; rw [at_]; simp only [origin]
    rw [e]
    refine ⟨⟨back,rfl,rfl⟩,?_⟩
    have small : o.val < 2^32 := o.bv.isLt
    have flag : i.weak.toNat < 2 := by cases i.weak <;> decide
    have fits : MachoLink.Tables.signedFits 64 k.2.val = true := by
      simp only [MachoLink.Tables.signedFits,Bool.and_eq_true,decide_eq_true_eq]
      have := k.2.hBounds; simp at this; omega
    obtain ⟨v,ordinal_,less⟩ : ∃ v, MachoLink.Tables.Chain.ordinal 16 g = .ok v ∧ v < 2^16 := by
      cases g with
      | library n =>
        simp only [MachoChainImports.dylib] at back
        exact ⟨n+1,by simp [MachoLink.Tables.Chain.ordinal,CoreLink.require,show n+1+15 < 65536 by omega],by omega⟩
      | _ => exact ⟨_,rfl,by decide⟩
    refine ⟨[(8,MachoLink.Tables.pack [(16,v),(1,i.weak.toNat),(15,0),(32,o.val)]),(8,MachoLink.Tables.twos 64 k.2.val)],?_⟩
    simp only [MachoLink.Tables.Chain.importFields,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true]
    exact ⟨v,ordinal_,(),⟨by simp only [row,MachoLink.Tables.fits_cons,MachoLink.Tables.fits_nil,and_true]; exact ⟨less,by omega,by decide,small⟩,fits⟩,rfl⟩

/-- The names are where the rows say. -/
theorem entries_named {imports : List Import} {bytes : List Std.U8} {offsets : List Std.U32} {keys : List Key} {rows : List Row} (good : ∀ i ∈ imports, Good i)
    (listed : Listed imports bytes offsets) (h : List.Forall₂ (Rowed imports offsets) keys rows) :
    MachoChainRead.Named (octets bytes) (MachoChainWhole.places (rows.map row) (keys.map (entry imports))) := by
  intro x m
  unfold MachoChainWhole.places at m
  rw [List.map_map] at m
  have : ∃ k r, Rowed imports offsets k r ∧ x = (r.name_offset.val,entry imports k) := by
    induction h with
    | nil => simp at m
    | @cons k r _ _ one _ ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at m
      rcases m with rfl | m
      · exact ⟨k,r,one,rfl⟩
      · exact ih m
  obtain ⟨k,r,⟨i,o,at_,at',rfl,_⟩,rfl⟩ := this
  have mine := good i (List.mem_of_getElem? at_)
  have e : (entry imports k).name = textOf i.name.val := by unfold entry; rw [at_]
  obtain ⟨before,after,is,long⟩ : ∃ before after, bytes = before++i.name.val++0#u8 :: after ∧ before.length = o.val := by
    unfold Listed at listed
    rw [List.forall₂_iff_get] at listed
    obtain ⟨l1,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨l2,rfl⟩ := List.getElem?_eq_some_iff.mp at'
    exact listed.2 _ l1 l2
  refine ⟨octets i.name.val,by simp only [e]; exact name_bytes mine.clean,?_⟩
  have all := MachoLink.Tables.holds_file (octets bytes)
  rw [is] at all ⊢
  have split_ : octets (before++i.name.val++0#u8 :: after) = octets before++((octets i.name.val++[0])++octets after) := by simp [octets]; rfl
  rw [split_] at all ⊢
  have := (MachoLink.Tables.holds_append.mp (MachoLink.Tables.holds_append.mp all).2).1
  simpa [octets,long] using this
#print axioms entries_named

/-! ## What a fixup tells dyld -/

open MachoLink.Tables.Chain (Slot chain pageStarts paged link encode)
open MachoLink.Bald.Chained (told digits counts signs addressOf Stored)

def signOf (a : Option SharedTypes.bald_macho_chain_encoding.Auth) : Option MachoLink.Auth := a.map fun a => MachoChainWords.auth (MachoChainedWords.auth a)

/-- The pointer that a fixup asks for, in an image at `base`. -/
def aimed (base : Nat) (imports : List Import) (f : Fixup) : Pointer := match f.kind with
  | .Rebase t => { address := base+f.offset.val, word := .rebase ((t.val+base)%2^64%2^56), high := (t.val+base)%2^64/2^56, auth := signOf f.auth }
  | .Bind i d => { address := base+f.offset.val, auth := signOf f.auth, word := match imports[i.val]? with
      | some i => .bind (originOf i.lib_ordinal) (textOf i.name.val) d.val i.weak
      | none => default }

/-- The form that fits the encoding. -/
def Suits (enc : SharedTypes.bald_macho_chain_encoding.Encoding) (f : MachoLink.Image.Format) : Prop := signs f = enc.arm64e ∧ counts f = !enc.absolute

/-- A target in a chain is small. -/
theorem target_small {arm : Bool} {s : Slot} {n w : Nat} (h : encode arm s n = .ok w) : s.bind = false → s.value < 2^43 := by
  intro kind
  obtain ⟨bind,value,high,addend,au⟩ := s
  simp only at kind; subst kind
  simp only [encode,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true] at h
  obtain ⟨p,payload_,_,⟨fits,_⟩,_⟩ := h
  cases arm <;> cases au <;> simp only [MachoLink.Tables.Chain.payload,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,reduceCtorEq] at payload_
  · obtain ⟨_,_,rfl⟩ := payload_
    simp only [MachoLink.Tables.fits_cons,MachoLink.Tables.fits_nil,and_true] at fits; simp only; omega
  · obtain ⟨_,_,rfl⟩ := payload_
    simp only [MachoLink.Tables.fits_cons,MachoLink.Tables.fits_nil,and_true] at fits; simp only; omega
  · obtain ⟨_,_,rfl⟩ := payload_
    simp only [MachoLink.Tables.fits_cons,MachoLink.Tables.fits_nil,and_true] at fits; simp only; omega

/-- The imports as dyld reads them. -/
def table (imports : List Import) (keys : List Key) : Array MachoLink.Image.Import :=
  (keys.map fun k => (⟨(entry imports k).origin,(entry imports k).name,(entry imports k).addend,(entry imports k).optional⟩ : MachoLink.Image.Import)).toArray

theorem told_is {enc : SharedTypes.bald_macho_chain_encoding.Encoding} {f : MachoLink.Image.Format} {base : Nat} {imports : List Import} {keys : List Key} {x : Fixup} {r : Option Record} {n w address : Nat}
    (suits : Suits enc f) (low : base < 2^55) (at_ : enc.absolute = true → enc.base.val = base) (alone : enc.arm64e = false → x.auth = none)
    (recorded : Recorded enc.arm64e imports.length keys x r) (made : encode enc.arm64e (MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) n = .ok w)
    (here : address = base+x.offset.val) :
    told f base (table imports keys) address (MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) = some (aimed base imports x) := by
  have small := target_small made
  obtain ⟨offset,kind,au⟩ := x
  subst here
  cases kind with
  | Rebase t =>
    have small := small rfl
    simp only [MachoChainedWords.slot] at small ⊢
    simp only [told,Bool.false_eq_true,ite_false,aimed,suits.2,signOf]
    have top := t.bv.isLt
    have top : t.val < 2^64 := top
    by_cases abs : enc.absolute = true
    · by_cases plain : enc.arm64e = false ∨ au = none
      · have none_ : au = none := plain.elim (fun h => alone h) id
        subst none_
        simp only [abs,plain,and_self,ite_true,at_ abs]
        simp
      · have some_ : (au.map fun a => MachoChainWords.auth (MachoChainedWords.auth a)).isSome = true := by
          cases au with
          | none => exact absurd (.inr rfl) plain
          | some _ => rfl
        simp only [abs,plain,and_false,ite_false,some_,Bool.or_true,ite_true] at small ⊢
        have e : (t.val+base)%2^64 = t.val+base := by omega
        rw [e]
        have a : (t.val+base)%2^56 = base+t.val%2^56 := by omega
        have b : (t.val+base)/2^56 = t.val/2^56 := by omega
        rw [a,b]
    · have abs : enc.absolute = false := by simpa using abs
      simp only [abs,Bool.false_eq_true,false_and,ite_false,Bool.not_false,Bool.true_or,ite_true] at small ⊢
      have e : (t.val+base)%2^64 = t.val+base := by omega
      rw [e]
      have a : (t.val+base)%2^56 = base+t.val%2^56 := by omega
      have b : (t.val+base)/2^56 = t.val/2^56 := by omega
      rw [a,b]
  | Bind i d =>
    obtain ⟨less,n,a,rfl,away,row_⟩ := recorded
    have away : a.val = if MachoLink.Tables.Chain.inline enc.arm64e (signOf au) d.val then 0 else d.val := by
      unfold beyond at away
      rw [MachoChainedWords.inlined,MachoChainWords.kept _ _ _ (fun h => by rw [alone h]; rfl)] at away
      simp only [bind_ok] at away
      have e : (au.map MachoChainedWords.auth).map MachoChainWords.auth = signOf au := by simp [signOf,Function.comp_def]
      rw [e] at away
      split at away <;> rename_i c <;> simp only [c,ite_true,Bool.false_eq_true,ite_false] <;> rw [← same away]
      rfl
    obtain ⟨m,there⟩ : ∃ m, imports[i.val]? = some m := ⟨_,List.getElem?_eq_getElem less⟩
    have e : (table imports keys)[n.val]? = some ⟨originOf m.lib_ordinal,textOf m.name.val,a.val,m.weak⟩ := by
      unfold table
      simp only [List.getElem?_toArray,List.getElem?_map,row_,Option.map_some]
      unfold entry; simp only [there]
    simp only [MachoChainedWords.slot,told,ite_true,Option.map_some,Option.getD_some,e,aimed,there,signOf] at *
    rw [away]
    simp only [Option.some.injEq,Pointer.mk.injEq,true_and,and_true,MachoLink.Word.bind.injEq]
    have sum (c : Bool) (d : Int) : ((if c = true then 0 else d)+if c = true then d else 0) = d := by cases c <;> simp
    exact sum _ _
#print axioms told_is

/-! ## The file that Bald writes begins before the part that it changes here -/

def later (d : Nat) (x : Nat × Slot) : Nat × Slot := (d+x.1,x.2)
def laterWord (d : Nat) (w : Write) : Write := ⟨d+w.position,w.bytes⟩

theorem chain_later {f : MachoLink.Tables.Chain.Format} {limit d : Nat} : ∀ {g : List (Nat × Slot)} {words}, chain f limit g = .ok words →
    chain f (d+limit) (g.map (later d)) = .ok (words.map (laterWord d))
  | [], _, h => by simp only [chain,Except.ok.injEq] at h; subst h; rfl
  | (p,s) :: r, _, h => by
    simp only [chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq] at h
    obtain ⟨_,inside,next,hn,w,hw,rest,hl,rfl⟩ := h
    have ih := chain_later (d := d) hl
    have hn' : link f (d+p) (r.map (later d)) = .ok next := by
      cases r with
      | nil => exact hn
      | cons y r =>
        obtain ⟨q,t⟩ := y
        simp only [link,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq,List.map_cons,later] at hn ⊢
        obtain ⟨_,⟨less,even⟩,rfl⟩ := hn
        have e : d+q-(d+p) = q-p := by omega
        exact ⟨(),⟨by omega,by rw [e]; exact even⟩,by rw [e]⟩
    simp only [List.map_cons,later,chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq]
    exact ⟨(),by omega,next,hn',w,hw,_,ih,rfl⟩

theorem starts_later {f : MachoLink.Tables.Chain.Format} {size d : Nat} : ∀ {gs : List (List (Nat × Slot))} {start starts words}, pageStarts f size start gs = .ok (starts,words) →
    pageStarts f size (d+start) (gs.map (·.map (later d))) = .ok (starts,words.map (laterWord d))
  | [], _, _, _, h => by simp only [pageStarts,Except.ok.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  | g :: r, start, _, _, h => by
    simp only [pageStarts,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at h
    obtain ⟨first,hf,words,hw,⟨_,_⟩,hr,rfl,rfl⟩ := h
    have a := chain_later (d := d) hw
    have b := starts_later (d := d) hr
    have hf' : MachoLink.Tables.Chain.firstStart (d+start) (g.map (later d)) = .ok first := by
      cases g with
      | nil => exact hf
      | cons x g =>
        obtain ⟨p,s⟩ := x
        simp only [MachoLink.Tables.Chain.firstStart,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq,List.map_cons,later] at hf ⊢
        obtain ⟨_,⟨low,high⟩,rfl⟩ := hf
        have e : d+p-(d+start) = p-start := by omega
        exact ⟨(),⟨by omega,by omega⟩,e⟩
    simp only [List.map_cons,pageStarts,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq]
    rw [Nat.add_assoc d]
    exact ⟨first,hf',_,a,_,b,rfl,by simp⟩

theorem starts_count {f : MachoLink.Tables.Chain.Format} {size : Nat} : ∀ {gs : List (List (Nat × Slot))} {start starts words}, pageStarts f size start gs = .ok (starts,words) →
    starts.length = gs.length
  | [], _, _, _, h => by simp only [pageStarts,Except.ok.injEq,Prod.mk.injEq] at h; simp [← h.1]
  | g :: r, start, _, _, h => by
    simp only [pageStarts,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,⟨_,_⟩,hr,rfl,_⟩ := h
    simp [starts_count hr]

/-- Each slot of a chain has a word. -/
theorem chain_encodes {f : MachoLink.Tables.Chain.Format} {limit : Nat} : ∀ {g : List (Nat × Slot)} {words}, chain f limit g = .ok words → ∀ x ∈ g, ∃ n w, encode f.arm64e x.2 n = .ok w
  | [], _, _ => by simp
  | (p,s) :: r, _, h => by
    simp only [chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok] at h
    obtain ⟨_,_,next,_,w,hw,rest,hl,_⟩ := h
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨next,w,hw⟩
    · exact chain_encodes hl x m

theorem starts_encode {f : MachoLink.Tables.Chain.Format} {size : Nat} : ∀ {gs : List (List (Nat × Slot))} {start starts words}, pageStarts f size start gs = .ok (starts,words) →
    ∀ x ∈ gs.flatten, ∃ n w, encode f.arm64e x.2 n = .ok w
  | [], _, _, _, _ => by simp
  | g :: r, start, _, _, h => by
    simp only [pageStarts,CoreLink.bind_ok,MachoLink.Tables.pure_ok,Prod.mk.injEq] at h
    obtain ⟨_,_,_,hw,⟨_,_⟩,hr,_,_⟩ := h
    intro x m
    rw [List.flatten_cons] at m
    rcases List.mem_append.mp m with m | m
    · exact chain_encodes hw x m
    · exact starts_encode hr x m
#print axioms starts_later

/-! ## The whole image -/

/-- The segments of the finished file are those that Bald chains, and its bytes for the pointers stay. `start` is where the part begins that Bald changes here. -/
structure Placed (v : View) (b : ByteArray) (image : Slice Std.U8) (segs : List Span) (fixups : List Fixup) (start : Nat) : Prop where
  count : v.segments.toList.length = segs.length
  each : ∀ (i : Nat) s g, segs[i]? = some s → v.segments.toList[i]? = some g → ∀ f ∈ fixups, Within s f →
    g.region.address = v.base+s.offset.val ∧ g.region.offset = start+s.file_offset.val ∧ s.size.val ≤ g.region.size ∧
      f.offset.val-s.offset.val+8 ≤ min g.region.size g.region.stored
  kept : ∀ s ∈ segs, ∀ f ∈ fixups, Within s f → ∀ l : List UInt8, l.length = 8 → Holds (whole image) (MachoChainedPages.place s f) l →
    Holds b (start+MachoChainedPages.place s f) l

private theorem pointers_all {enc : SharedTypes.bald_macho_chain_encoding.Encoding} {s : Span} {R : Fixup → Option Record → Prop} : ∀ {own : List Fixup} {records : List (Option Record)}, List.Forall₂ R own records →
    ∀ z ∈ MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records, ∃ x ∈ own, ∃ r ∈ records, R x r ∧
      z = (MachoChainedPages.place s x,MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r)
  | [], [], .nil, z, m => by simp [MachoChainedPages.pointers] at m
  | x :: own, r :: records, .cons one rest, z, m => by
    rw [MachoChainedPages.pointers] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x,List.mem_cons_self ..,r,List.mem_cons_self ..,one,rfl⟩
    · obtain ⟨y,a,t,b,c⟩ := pointers_all rest z m
      exact ⟨y,List.mem_cons_of_mem _ a,t,List.mem_cons_of_mem _ b,c⟩

private theorem pointers_map {β : Type} {enc : SharedTypes.bald_macho_chain_encoding.Encoding} {s : Span} {R : Fixup → Option Record → Prop} {h : Nat × Slot → β} {k : Fixup → β} :
    ∀ {own : List Fixup} {records : List (Option Record)}, List.Forall₂ R own records →
    (∀ x ∈ own, ∀ r, R x r → (MachoChainedPages.place s x,MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) ∈ MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records →
      h (MachoChainedPages.place s x,MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) = k x) →
    (MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records).map h = own.map k
  | [], [], .nil, _ => rfl
  | x :: own, r :: records, .cons one rest, all => by
    rw [MachoChainedPages.pointers,List.map_cons,List.map_cons]
    have e : (r :: records).head?.join = r := rfl
    have t : (r :: records).tail = records := rfl
    rw [e,t]
    congr 1
    · exact all x (List.mem_cons_self ..) r one (by rw [MachoChainedPages.pointers,e]; exact List.mem_cons_self ..)
    · exact pointers_map rest fun y m q hq w => all y (List.mem_cons_of_mem _ m) q hq (by rw [MachoChainedPages.pointers]; exact List.mem_cons_of_mem _ w)

private theorem lift_all {α β : Type} [Inhabited β] {T : α → Option β} : ∀ {gs : List (List α)}, (∀ g ∈ gs, ∀ y ∈ g, ∃ p, T y = some p) →
    gs.map (fun g => g.map fun y => T y) = (gs.map fun g => g.map fun y => (T y).getD default).map (·.map some) := by
  intro gs all
  rw [List.map_map]
  refine List.map_congr_left fun g m => ?_
  simp only [Function.comp_apply,List.map_map]
  refine List.map_congr_left fun y n => ?_
  obtain ⟨p,is⟩ := all g m y n
  simp [is]

/-- One segment, as the reader of the table needs it. -/
theorem part_is {v : View} {b : ByteArray} {image : Slice Std.U8} {segs : List Span} {fixups own : List Fixup} {records : List (Option Record)} {start : Nat}
    {enc : SharedTypes.bald_macho_chain_encoding.Encoding} {f : MachoLink.Image.Format} {fmt : MachoLink.Tables.Chain.Format} {imports : List Import} {keys : List Key} {i : Nat} {s : Span} {g : MachoLink.Segment} {starts : List Std.U16}
    (placed : Placed v b image segs fixups start) (suits : Suits enc f) (low : v.base < 2^55) (at_ : enc.absolute = true → enc.base.val = v.base)
    (page : enc.page_size.val = v.arch.page) (alone : enc.arm64e = false → ∀ x ∈ fixups, x.auth = none)
    (arm : fmt.arm64e = enc.arm64e) (by_ : fmt.stride = MachoChainedSteps.stride enc.arm64e)
    (few : ∀ r, some r ∈ records → r.val < 2^digits f)
    (hs : segs[i]? = some s) (hg : v.segments.toList[i]? = some g) (sub : ∀ x ∈ own, x ∈ fixups) (within : ∀ x ∈ own, Within s x)
    (recorded : List.Forall₂ (Recorded enc.arm64e imports.length keys) own records) (written : Written enc fmt (whole image) s own records starts) :
    MachoChainedReads.Part b f v.base v.arch.page (table imports keys) g.region (s.offset.val,starts.map UScalar.val) (own.map (aimed v.base imports)) := by
  obtain ⟨words,made,held,ends⟩ := written
  have size := starts_count made
  constructor
  · intro none_
    have none_ : starts = [] := by simpa using none_
    subst none_
    cases own with
    | nil => rfl
    | cons x own => simp [paged,MachoChainedPages.pointers] at size
  · intro some_
    have some_ : starts ≠ [] := by simpa using some_
    obtain ⟨many,x,mx,last⟩ := ends some_
    obtain ⟨address,offset,room,_⟩ := placed.each i s g hs hg x (sub x mx) (within x mx)
    have inside := (within x mx).2
    have low' := (within x mx).1
    rw [page] at last made size
    have flat := MachoLink.Tables.Chain.paged_flatten v.arch.page starts.length s.file_offset.val (MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records)
    -- Where a slot is, and what it says.
    have place_ (x : Fixup) (m : x ∈ own) : addressOf g.region (start+MachoChainedPages.place s x) = v.base+x.offset.val := by
      obtain ⟨a,o,_,_⟩ := placed.each i s g hs hg x (sub x m) (within x m)
      have := (within x m).1
      unfold addressOf MachoChainedPages.place; omega
    have speaks (x : Fixup) (m : x ∈ own) (r : Option Record) (rec_ : Recorded enc.arm64e imports.length keys x r)
        (there : (MachoChainedPages.place s x,MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) ∈ MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records) :
        told f v.base (table imports keys) (addressOf g.region (start+MachoChainedPages.place s x)) (MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) = some (aimed v.base imports x) := by
      obtain ⟨n,w,enc_⟩ := starts_encode made _ (by rw [flat]; exact there)
      rw [arm] at enc_
      exact told_is suits low at_ (fun h => alone h x (sub x m)) rec_ enc_ (place_ x m)
    have all_ : ∀ q ∈ ((paged v.arch.page starts.length s.file_offset.val (MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records)).map (·.map (later start))),
        ∀ y ∈ q, ∃ x ∈ own, ∃ r ∈ records, Recorded enc.arm64e imports.length keys x r ∧ y = (start+MachoChainedPages.place s x,MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) ∧
          (MachoChainedPages.place s x,MachoChainedWords.slot enc.absolute enc.arm64e enc.base x r) ∈ MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records := by
      intro q mq y my
      obtain ⟨q',mq',rfl⟩ := List.mem_map.mp mq
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
      have mz : z ∈ MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records := by rw [← flat]; exact List.mem_flatten.mpr ⟨q',mq',mz⟩
      obtain ⟨x,mx,r,mr,rec_,rfl⟩ := pointers_all recorded z mz
      exact ⟨x,mx,r,mr,rec_,rfl,mz⟩
    refine ⟨address.symm,s.offset.bv.isLt,by simp; omega,?_,fmt,
      (paged v.arch.page starts.length s.file_offset.val (MachoChainedPages.pointers enc.absolute enc.arm64e enc.base s own records)).map (·.map (later start)),
      words.map (laterWord start),_,arm.trans suits.1.symm,?_,?_,?_,?_,?_,lift_all ?_,?_⟩
    · have pos : 0 < starts.length := List.length_pos_iff.mpr some_
      have : starts.length*v.arch.page = (starts.length-1)*v.arch.page+v.arch.page := by
        rw [← Nat.succ_mul]; congr 1; omega
      simp only [List.length_map]; omega
    · rw [by_]
      have := suits.1
      cases f <;> simp only [signs] at this <;> simp [← this,MachoLink.Image.Format.stride,MachoChainedSteps.stride]
    · rw [List.length_map,List.length_map,← size,List.length_map]
    · rw [offset]; exact starts_later made
    · intro w' m'
      obtain ⟨w,m,rfl⟩ := List.mem_map.mp m'
      obtain ⟨z,mz,at',long⟩ := page_words made w m
      rw [flat] at mz
      obtain ⟨x,mx,_,_,_,rfl⟩ := pointers_all recorded z mz
      have := held w m
      simp only at at'
      rw [at'] at this
      simp only [laterWord,at']
      exact placed.kept s (List.mem_of_getElem? hs) x (sub x mx) (within x mx) _ long this
    · intro q mq y my
      obtain ⟨x,mx,r,mr,rec_,rfl,_⟩ := all_ q mq y my
      obtain ⟨a,o,_,fit⟩ := placed.each i s g hs hg x (sub x mx) (within x mx)
      refine ⟨by simp only [MachoChainedPages.place]; omega,by simp only [MachoChainedPages.place]; omega,?_⟩
      intro kind
      obtain ⟨offset,k,au⟩ := x
      cases k with
      | Rebase t => simp [MachoChainedWords.slot] at kind
      | Bind i d =>
        obtain ⟨_,n,_,rfl,_⟩ := rec_
        simpa [MachoChainedWords.slot] using few n mr
    · intro q mq y my
      obtain ⟨x,mx,r,mr,rec_,rfl,there⟩ := all_ q mq y my
      exact ⟨_,speaks x mx r rec_ there⟩
    · rw [← List.map_flatten,← List.map_flatten,flat,List.map_map]
      refine pointers_map recorded fun x mx r rec_ there => ?_
      simp only [Function.comp_apply,later,speaks x mx r rec_ there,Option.getD_some]
#print axioms part_is

theorem part_zip {α β : Type} {l : List α} {r : List β} (long : r.length = l.length) (c : Nat × Nat) : (part (l.zip r) c).map (·.1) = part l c := by
  unfold part
  rw [List.map_take,List.map_drop,List.map_fst_zip (by omega)]

theorem part_all {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) (c : Nat × Nat) : List.Forall₂ R (part l c) (part r c) := by
  unfold part
  exact List.forall₂_take _ (List.forall₂_drop _ h)

/-- The number of a chain's format. -/
theorem format_is (enc : SharedTypes.bald_macho_chain_encoding.Encoding) (arch : MachoLink.Arch) (arm : enc.arm64e = decide (arch = .arm64e)) :
    ∃ code f, bald_macho_chained.bald_macho_chain_encoding.Encoding.pointer_format enc = ok code ∧ MachoLink.Image.Format.ofNumber arch code.val = .ok f ∧ Suits enc f ∧
      (digits f = 24 ∨ digits f = 16 ∧ enc.arm64e = true ∧ enc.absolute = true) := by
  unfold bald_macho_chained.bald_macho_chain_encoding.Encoding.pointer_format
  cases h : enc.arm64e <;> cases a : enc.absolute <;> rw [h] at arm
  · have no_ : arch ≠ .arm64e := by simpa using arm.symm
    refine ⟨6#u16,.plain true,by simp [bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_64_OFFSET],?_,⟨h.symm,by simp [counts,a]⟩,.inl rfl⟩
    simp [MachoLink.Image.Format.ofNumber,MachoLink.Image.Format.ofNumber.plain,CoreLink.require,no_]
  · have no_ : arch ≠ .arm64e := by simpa using arm.symm
    refine ⟨2#u16,.plain false,by simp,?_,⟨h.symm,by simp [counts,a]⟩,.inl rfl⟩
    simp [MachoLink.Image.Format.ofNumber,MachoLink.Image.Format.ofNumber.plain,CoreLink.require,no_]
  · have yes_ : arch = .arm64e := by simpa using arm.symm
    refine ⟨12#u16,.signed true 24,by simp [bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_ARM64E_USERLAND],?_,⟨h.symm,by simp [counts,a]⟩,.inl rfl⟩
    simp [MachoLink.Image.Format.ofNumber,MachoLink.Image.Format.ofNumber.ok,CoreLink.require,yes_]
  · have yes_ : arch = .arm64e := by simpa using arm.symm
    refine ⟨1#u16,.signed false 16,by simp,?_,⟨h.symm,by simp [counts,a]⟩,.inr ⟨rfl,rfl,rfl⟩⟩
    simp [MachoLink.Image.Format.ofNumber,MachoLink.Image.Format.ofNumber.ok,CoreLink.require,yes_]

/-- What Bald's caller knows: the fixups are in order, only arm64e has signed pointers, and segments don't share places in the file. -/
structure Sound (segs : List Span) (fixups : List Fixup) (imports : List Import) (arm : Bool) : Prop where
  sorted_ : fixups.Pairwise fun f g => f.offset.val ≤ g.offset.val
  alone : arm = false → ∀ f ∈ fixups, f.auth = none
  apart_ : Separate segs fixups
  good : ∀ i ∈ imports, Good i
  few : segs.length ≤ 2^13

/-- **dyld finds each pointer that Bald was asked for, once, and no other.** `out` is the table that Bald puts into the file. -/
theorem describe_reads {image image' : Slice Std.U8} {segs : Slice Span} {fixups : Slice Fixup} {imports : Slice Import} {page : Std.U16} {arm absolute : Bool} {base : Std.U64}
    {out : alloc.vec.Vec Std.U8} (run : describe image segs fixups imports page arm absolute base = ok (.Ok (some out),image'))
    (sound : Sound segs.val fixups.val imports.val arm) {v : View} {b : ByteArray} {t : MachoLink.Table} {start : Nat}
    (arch : arm = decide (v.arch = .arm64e)) (page_ : page.val = v.arch.page) (low : v.base < 2^55) (at_ : absolute = true → base.val = v.base)
    (held : Holds b t.offset (octets out.val)) (size : out.val.length ≤ t.size) (inside : t.offset+t.size ≤ b.size)
    (placed : Placed v b image' segs.val fixups.val start) :
    ∃ ps, MachoLink.Image.chains b v t = .ok ps ∧ ps.toList.Perm (fixups.val.map (aimed v.base imports.val)) := by
  unfold describe at run
  obtain ⟨r,h1,run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok order =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
  obtain ⟨r,h2,run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok numbered =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
  obtain ⟨r,h3,run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok named =>
  obtain ⟨names,offsets⟩ := named
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
  obtain ⟨r,h4,run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok rows =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
  obtain ⟨old,ha,run⟩ := bound run
  obtain ⟨wide_,hp,run⟩ := bound run
  have hp : wide_.val = page.val := by
    rw [← same hp]; exact core.convert.num.FromU64U16.from_val_eq page
  obtain ⟨⟨r,image1⟩,h5,run⟩ := bound run
  simp only [uncurry_apply_pair] at run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok pages1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
  obtain ⟨code,h6,run⟩ := bound run
  obtain ⟨o,h7,run⟩ := bound run
  cases same run
  have whole {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  -- The older format of arm64e has room for fewer imports.
  have older : old = true → absolute = true ∧ (arm = true → rows.val.length ≤ 65536) := by
    intro yes_; subst yes_
    split at ha
    · rename_i a
      refine ⟨a,fun b => ?_⟩
      rw [ite_eq_left b] at ha
      have : (alloc.vec.Vec.len rows).val ≤ 65536 := by simpa using same ha
      simpa using this
    · cases same ha
  obtain ⟨every_,sums⟩ := segment_order_is h1
  obtain ⟨few,recorded,_⟩ := number_is h2
  rw [show (Slice.len imports).val = imports.val.length by simp] at recorded
  obtain ⟨listed,_⟩ := names_is h3
  have rowed := import_rows_is h4
  rw [whole,whole] at rowed
  have long : numbered.records.val.length = fixups.val.length := recorded.length_eq.symm
  have low_records : ∀ r, some r ∈ numbered.records.val → r.val < numbered.rows.val.length := by
    intro r m
    obtain ⟨n,at'⟩ := List.getElem?_of_mem m
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at'
    have := (List.forall₂_iff_get.mp recorded).2 n (by omega) lt
    simp only [List.get_eq_getElem,is] at this
    unfold Recorded at this
    split at this
    · cases this
    · obtain ⟨_,n,a,e,_,there⟩ := this
      cases e
      exact (List.getElem?_eq_some_iff.mp there).1
  obtain ⟨code',f,hc,known,suits,wide_enough⟩ := format_is ⟨old,wide_,arm,base⟩ v.arch arch
  cases same (h6.symm.trans hc)
  obtain ⟨_,count,cut,each,perm⟩ := chain_segments_is (fmt := ⟨0,arm,MachoChainedSteps.stride arm,0⟩) (by rw [whole]; exact every_) sums sound.sorted_ (by rw [whole]; exact long) sound.alone
    (fun r m => by rw [whole] at m; have := low_records r m; omega) sound.apart_ rfl rfl (by simp only [hp,page_]; cases v.arch <;> decide) (by simp only [hp,page_]; cases v.arch <;> decide) h5
  simp only [whole] at each perm
  have table_ := write_table_same h7
  obtain ⟨g,m,made,_,is⟩ := MachoChainWhole.write_table (named := numbered.rows.val.map (entry imports.val)) (by rw [every_val,List.length_map,whole]; exact count.symm) (by rw [every_val,List.length_map]; exact sound.few) (by
      intro p mp
      rw [whole] at mp
      obtain ⟨i,at'⟩ := List.getElem?_of_mem mp
      obtain ⟨s,hs⟩ : ∃ s, segs.val[i]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← count]; exact (List.getElem?_eq_some_iff.mp at').1)⟩
      obtain ⟨_,starts,there,_,_,_,ends⟩ := each i s hs
      rw [at'] at there; cases there
      by_cases none_ : p.val = []
      · simp [none_]
      · have := (ends none_).1; omega) (by rw [every_val,List.length_map,whole,← rowed.length_eq]; exact few) (by
      rw [every_val,whole]; exact entries_say sound.good rowed) table_
  simp only [every_val,whole] at made is
  rw [is] at held
  have pairs : (MachoChainWhole.places (rows.val.map row) (numbered.rows.val.map (entry imports.val))).map (fun x => (⟨x.2.origin,x.2.name,x.2.addend,x.2.optional⟩ : MachoLink.Image.Import)) =
      numbered.rows.val.map fun k => ⟨(entry imports.val k).origin,(entry imports.val k).name,(entry imports.val k).addend,(entry imports.val k).optional⟩ := by
    unfold MachoChainWhole.places
    rw [show (fun x : Nat × MachoLink.Tables.Chain.Import => (⟨x.2.origin,x.2.name,x.2.addend,x.2.optional⟩ : MachoLink.Image.Import)) =
      (fun i : MachoLink.Tables.Chain.Import => (⟨i.origin,i.name,i.addend,i.optional⟩ : MachoLink.Image.Import)) ∘ Prod.snd from rfl,← List.map_map,List.map_snd_zip (by simp [rowed.length_eq]),List.map_map]
    rfl
  have rows_ : (MachoChainWhole.places (rows.val.map row) (numbered.rows.val.map (entry imports.val))).length = rows.val.length := by simp [MachoChainWhole.places,rowed.length_eq]
  let ps : List (MachoLink.Segment × List Pointer) := v.segments.toList.zipIdx.map fun x => (x.1,(part fixups.val (cut x.2)).map (aimed v.base imports.val))
  have parts : List.Forall₂ (fun (q : MachoLink.Segment × List Pointer) x => MachoChainedReads.Part b f v.base v.arch.page (table imports.val numbered.rows.val) q.1.region x q.2) ps
      (((segs.val.map span).zip pages1.val).map MachoChainTable.seen) := by
    refine List.forall₂_iff_get.mpr ⟨by simp [ps,placed.count,count],fun i lt lt' => ?_⟩
    have l1 : i < v.segments.toList.length := by simpa [ps] using lt
    have l2 : i < segs.val.length := by rw [← placed.count]; exact l1
    have l3 : i < pages1.val.length := by omega
    obtain ⟨within,starts,there,written⟩ := each i _ (List.getElem?_eq_getElem l2)
    rw [List.getElem?_eq_getElem l3] at there; cases there
    have := part_is (f := f) (own := part fixups.val (cut i)) (records := part numbered.records.val (cut i)) (keys := numbered.rows.val) (g := v.segments.toList[i]) placed suits low (fun h => at_ (older h).1) (by simp only [hp,page_]) sound.alone rfl rfl (fun r m => by
        have m : some r ∈ numbered.records.val := List.mem_of_mem_drop (List.mem_of_mem_take m)
        have := low_records r m
        rcases wide_enough with d | ⟨d,a,o⟩
        · rw [d]; omega
        · rw [d]; have := (older o).2 a; have := rowed.length_eq; omega) (List.getElem?_eq_getElem l2) (List.getElem?_eq_getElem l1)
      (fun x m => List.mem_of_mem_drop (List.mem_of_mem_take m)) within (part_all recorded _) written
    simpa [ps,MachoChainTable.seen,span] using this
  have read := MachoChainedReads.chains_read (t := t) (code := code.val) (ps := ps) (l := ((segs.val.map span).zip pages1.val).map MachoChainTable.seen)
    (MachoChainWhole.known g) known (wide_enough.elim .inr fun h => .inl h.1) code.bv.isLt (by rw [rows_,← page_]; simpa using held) (by
      rw [rows_,← page_]
      have := congrArg List.length is
      simp only [octets,List.length_map] at this ⊢
      omega) inside (by simp only [ps,List.map_map]; exact List.zipIdx_map_fst ..) (by rw [List.length_map,List.length_zip,List.length_map]; have := sound.few; omega) (by rw [rows_,← rowed.length_eq]; exact few) (by rw [pairs]; exact parts) made
    (entries_named sound.good listed rowed)
  refine ⟨_,read,?_⟩
  have : (ps.map (·.2)).flatten = ((List.range segs.val.length).flatMap fun i => part fixups.val (cut i)).map (aimed v.base imports.val) := by
    rw [← placed.count,List.map_flatMap,List.flatMap_def]
    congr 1
    simp only [ps,List.map_map]
    rw [show ((fun x : MachoLink.Segment × List Pointer => x.2) ∘ fun x : MachoLink.Segment × Nat => (x.1,(part fixups.val (cut x.2)).map (aimed v.base imports.val))) =
      (fun i => (part fixups.val (cut i)).map (aimed v.base imports.val)) ∘ Prod.snd from rfl,← List.map_map,List.zipIdx_map_snd,List.range_eq_range']
  rw [List.toList_toArray,this]
  refine List.Perm.map _ ?_
  have := perm.map (·.1)
  rw [List.map_flatMap,List.map_fst_zip (by omega)] at this
  simpa only [part_zip long] using this
#print axioms format_is
#print axioms describe_reads

end MachoChainedWhole
