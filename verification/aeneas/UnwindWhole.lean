import UnwindBlob
import UnwindNames
import UnwindObject

/-! What `unwind_info` returns: a table in which each function that a compact record or one of `__eh_frame` is about has its own entry. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item Boundary key)
open UnwindFinish (step_eq)
open UnwindRecord UnwindEntry UnwindAdded UnwindComplete UnwindObject
open UnwindBytes (raw)
open UnwindBlob (Shows Single)
open UnwindTable (entry)
open MachoLink.Runtime (mode)
open MachoLink.Tables.Unwinding (Made table rowsOf hasLsda Stored)
namespace UnwindWhole

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

def isX64 : bald_macho_core.Arch64 → Bool | .X86_64 => true | .Arm64 => false

/-- Record `r` is one of object `o`. -/
def Lists (inputs : UnwindInfoInputs) (o : Std.Usize) (r : bald_macho_input.MachoSection × Nat) : Prop :=
  ∃ m, Slice.index_usize inputs.objects o = ok m ∧ r ∈ records m

/-- **All compact records**: each gives its entry and the one at its end, in `pairs`, unless Bald drops it. -/
structure Records (σ : Type) [Foreign σ] (inputs : UnwindInfoInputs) (pairs : List (Item × Item)) : Prop where
  from_ : ∀ p ∈ pairs, ∃ o r, Lists inputs o r ∧ Writes σ inputs o r p
  all : ∀ o r, Lists inputs o r → Drops inputs o r ∨ ∃ p ∈ pairs, Writes σ inputs o r p

/-- **The entry that counts for a function at `a`**: that of its compact record, or else one that leads to its record in `__eh_frame`. An entry that says
nothing only stands if there is neither. -/
def Counts (inputs : UnwindInfoInputs) (pairs : List (Item × Item)) (a : Nat) (e : Item) : Prop := e.func_off.val = a ∧
  ((Boundary e = false ∧ ∃ stop, (e,stop) ∈ pairs) ∨
    (∀ p ∈ pairs, p.1.func_off.val = a → Boundary p.1 = true) ∧
      ((∃ f ∈ inputs.fde_offsets.val, spotOf inputs f = some a ∧ ∃ stop, Leads inputs f a [e,stop]) ∨
        (∀ f ∈ inputs.fde_offsets.val, spotOf inputs f ≠ some a) ∧ ∃ stop, (e,stop) ∈ pairs))

/-- What the tables that Bald made before have to be like. `wide` is about the memory of this machine. -/
structure Sound (inputs : UnwindInfoInputs) : Prop where
  whole : Whole inputs.out_secs.val
  order : inputs.fde_offsets.val.Pairwise fun f g => f.address.val ≤ g.address.val
  single : ∀ f ∈ inputs.fde_offsets.val, ∀ g ∈ inputs.fde_offsets.val, f.offset = g.offset → f.address = g.address
  short : Short inputs inputs.fde_offsets.val
  wide : 2*(inputs.objects.val.map fun m => (records m).length).sum+2*inputs.fde_offsets.val.length ≤ Std.Usize.max

/-- **The table.** `names` has the cells of the personality functions. A lookup in the rows finds the entry that counts, if no other function starts or
ends inside. -/
structure Tabled (inputs : UnwindInfoInputs) (pairs : List (Item × Item)) (names : List Std.U32) (finish : Nat) (blob : List UInt8) (rows : List Stored) : Prop where
  table : if rows = [] then blob = [] else
    ∃ common groups, Made common (names.map (·.val)) finish groups ∧ blob = table common (names.map (·.val)) finish groups ∧ rowsOf groups = rows
  finds : ∀ a n, 0 < n → ((∃ p ∈ pairs, p.1.func_off.val = a) ∨ ∃ f ∈ inputs.fde_offsets.val, spotOf inputs f = some a ∧ f.length.val = n) →
    (∀ p ∈ pairs, p.1.func_off.val = a → a+n ≤ p.2.func_off.val) →
    (∀ p ∈ pairs, ∀ c ∈ [p.1.func_off.val,p.2.func_off.val], c ≤ a ∨ a+n ≤ c) →
    (∀ f ∈ inputs.fde_offsets.val, ∀ b ∈ spotOf inputs f, ∀ c ∈ [b,b+f.length.val], c ≤ a ∨ a+n ≤ c) →
    a+n ≤ finish ∧ ∃ e, Counts inputs pairs a e ∧ ∀ at_, a ≤ at_ → at_ < a+n → ∃ e', MachoLink.Unwound.governs rows at_ = some e' ∧
      MachoLink.Unwound.Serves (isX64 inputs.arch) (dwarf inputs.arch) (entry e) e'

/-- The entries of all objects are those of all records. -/
theorem gathered {inputs : UnwindInfoInputs} {es : List Item} {limit : Nat} (h : Everything σ inputs es limit) :
    ∃ pairs, Records σ inputs pairs ∧ (∀ p ∈ pairs, p.2.func_off.val ≤ limit) ∧ Gathers (flat pairs) es ∧
      pairs.length ≤ (inputs.objects.val.map fun m => (records m).length).sum := by
  obtain ⟨parts,len,gathers,below,each_⟩ := h.parts
  have number : ∀ {o : Std.Usize} {m}, Slice.index_usize inputs.objects o = ok m → inputs.objects.val[o.val]? = some m := by
    intro o m h
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at h
    split at h
    · simp at h
    · next e => simp only [ok.injEq] at h; rw [e,h]
  -- The pairs of the first `n` objects.
  suffices ∀ n ≤ parts.length, ∃ pairs, (∀ p ∈ pairs, ∃ o r, Lists inputs o r ∧ Writes σ inputs o r p) ∧
      (∀ o r, o.val < n → Lists inputs o r → Drops inputs o r ∨ ∃ p ∈ pairs, Writes σ inputs o r p) ∧ (∀ p ∈ pairs, p.2.func_off.val ≤ limit) ∧
      Gathers (flat pairs) ((parts.take n).flatMap (·.1)) ∧ pairs.length ≤ ((inputs.objects.val.take n).map fun m => (records m).length).sum by
    obtain ⟨pairs,from_,all,low,g,few⟩ := this parts.length (Nat.le_refl _)
    rw [List.take_length] at g
    rw [len,List.take_length] at few
    refine ⟨pairs,⟨from_,fun o r is => all o r ?_ is⟩,low,⟨fun e mem => g.from_ e (gathers.from_ e mem),fun e mem f => gathers.functions e (g.functions e mem f) f,
      fun e mem => ?_,Nat.le_trans gathers.few g.few⟩,few⟩
    · obtain ⟨m,at_,_⟩ := is
      rw [len]; exact (List.getElem?_eq_some_iff.mp (number at_)).1
    · obtain ⟨f,mem,is⟩ := g.there e mem
      obtain ⟨k,mem,isk⟩ := gathers.there f mem
      exact ⟨k,mem,isk.trans is⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨[],by simp,by simp,by simp,by simpa [flat] using Gathers.nil,by simp⟩
  | succ n ih =>
    intro le
    obtain ⟨pairs,from_,all,low,g,few⟩ := ih (by omega)
    obtain ⟨o,m,here,at_,more,walks,g',low'⟩ := each_ n (by omega)
    have lists : ∀ r ∈ records m, Lists inputs o r := fun r mem => ⟨m,at_,mem⟩
    have bound_ := below _ (List.getElem_mem (show n < parts.length by omega))
    refine ⟨pairs ++ more,fun p mem => ?_,fun q r lt is => ?_,fun p mem => ?_,?_,?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact from_ p mem
      · obtain ⟨r,mem,w⟩ := walks.from_ p mem; exact ⟨o,r,lists r mem,w⟩
    · rcases Nat.lt_or_ge q.val n with lt | ge
      · rcases all q r lt is with d | ⟨p,mem,w⟩
        · exact .inl d
        · exact .inr ⟨p,List.mem_append_left _ mem,w⟩
      · obtain rfl : q = o := UScalar.eq_of_val_eq (by omega)
        obtain ⟨m',at',mem⟩ := is
        obtain rfl : m = m' := by rw [at_] at at'; simpa using at'
        rcases walks.all r mem with d | ⟨p,mem,w⟩
        · exact .inl d
        · exact .inr ⟨p,List.mem_append_right _ mem,w⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact low p mem
      · exact Nat.le_trans (low' p mem) bound_
    · rw [List.take_succ_eq_append_getElem (by omega),List.flatMap_append]
      have : flat (pairs ++ more) = flat pairs ++ flat more := by simp [flat]
      rw [this]
      exact g.join (by simpa using g')
    · have at_ := number at_
      rw [here] at at_
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
      rw [List.take_succ_eq_append_getElem lt,is,List.map_append,List.sum_append,List.length_append]
      have := walks.few
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega

/-! ## The entries that lead to frames -/

theorem leads_is {inputs : UnwindInfoInputs} {f : bald_macho_unwind.Fde} {a : Nat} {es : List Item} (h : Leads inputs f a es) : ∃ e stop, es = [e,stop] ∧
    e.func_off.val = a ∧ e.lsda_off = none ∧ e.encoding.val/2^24 = dwarf inputs.arch ∧ e.encoding.val%2^24 = (if f.offset.val < 2^24 then f.offset.val else 0) ∧
    Boundary e = false ∧ stop.func_off.val = a+f.length.val ∧ Boundary stop = true := by
  obtain ⟨e,at_,none_,⟨m,isMode,defer⟩,stop,ends_,zero,none',rfl⟩ := h
  obtain ⟨m',isMode',ism⟩ := mode_run inputs.arch
  obtain rfl : m = m' := by rw [isMode] at isMode'; simpa using isMode'
  obtain ⟨r,defer',high,low,_⟩ := UnwindEncoding.deferred_finds m f.offset
  obtain rfl : e.encoding = r := by rw [defer] at defer'; simpa using defer'
  have modes : dwarf inputs.arch = 3 ∨ dwarf inputs.arch = 4 := by cases inputs.arch <;> simp [dwarf]
  have high : e.encoding.val/2^24 = dwarf inputs.arch := by rw [high,ism]; omega
  refine ⟨e,stop,rfl,at_,none_,high,low,?_,ends_,by simp [Boundary,zero,none']⟩
  have : e.encoding.val ≠ 0 := fun z => by rw [z] at high; omega
  simp only [Boundary,this,false_and,decide_false]

theorem adds_mem {inputs : UnwindInfoInputs} {covered : Nat → Bool} {fs : List bald_macho_unwind.Fde} {new : List Item} (h : Adds inputs covered fs new) :
    ∀ e ∈ new, ∃ f ∈ fs, ∃ a es, spotOf inputs f = some a ∧ covered a = false ∧ Leads inputs f a es ∧ e ∈ es := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact fun e mem => let ⟨f,inside,rest⟩ := ih e mem; ⟨f,List.mem_cons_of_mem _ inside,rest⟩
  | lead spot free leads _ ih =>
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨_,List.mem_cons_self,_,_,spot,free,leads,mem⟩
    · exact let ⟨f,inside,rest⟩ := ih e mem; ⟨f,List.mem_cons_of_mem _ inside,rest⟩

theorem adds_all {inputs : UnwindInfoInputs} {covered : Nat → Bool} {fs : List bald_macho_unwind.Fde} {new : List Item} (h : Adds inputs covered fs new) :
    ∀ f ∈ fs, ∀ a, spotOf inputs f = some a → covered a = false → ∃ es, Leads inputs f a es ∧ ∀ e ∈ es, e ∈ new := by
  induction h with
  | nil => simp
  | @skip f _ _ over _ ih =>
    intro g mem a spot free
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [over a spot] at free; cases free
    · exact ih g mem a spot free
  | lead spot _ leads _ ih =>
    intro g mem b spot' free
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [spot] at spot'; cases spot'; exact ⟨_,leads,fun e mem => List.mem_append_left _ mem⟩
    · obtain ⟨es,l,all⟩ := ih g mem b spot' free
      exact ⟨es,l,fun e mem => List.mem_append_right _ (all e mem)⟩

theorem ends_low : ∀ (es : List Item) (n : Nat), n ≤ ends es n ∧ ∀ e ∈ es, e.func_off.val ≤ ends es n
  | [], n => ⟨Nat.le_refl _,by simp⟩
  | e :: es, n => by
    have ⟨a,b⟩ := ends_low es (max n e.func_off.val)
    have eq : ends (e :: es) n = ends es (max n e.func_off.val) := rfl
    rw [eq]
    refine ⟨by omega,fun f mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · exact b f mem

theorem key_is (e : Item) : key e = 2*e.func_off.val+(Boundary e).toNat := by unfold key; omega

/-- If a function has rules at `a`, the entry that counts there has. -/
theorem lead_function {es : List Item} {a : Nat} (h : ∃ e ∈ es, e.func_off.val = a ∧ Boundary e = false) : ∃ e, lead es a = some e ∧ Boundary e = false := by
  obtain ⟨e,mem,at_,function⟩ := h
  have : (es.find? (key · = 2*a)).isSome = true := List.find?_isSome.mpr ⟨e,mem,by rw [key_is,at_,function]; simp⟩
  obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp this
  refine ⟨g,by rw [lead,found]; rfl,?_⟩
  have := List.find?_some found
  rw [key_is] at this
  cases b : Boundary g with
  | false => rfl
  | true => rw [b] at this; simp at this; omega

theorem blank_entry {e : Item} (h : Boundary e = true) : (entry e).code = 0 ∧ (entry e).lsda = none := by
  simp only [Boundary,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
  simp [entry,h.1,h.2]

theorem boundary_ge {self : CuResolver} {inputs : UnwindInfoInputs} {i : Std.Usize} {finish stop : Std.U32} (h : CuResolver.boundary self inputs i finish = ok stop) :
    finish.val ≤ stop.val := by
  unfold CuResolver.boundary at h
  have rest : ∀ {k : Result Std.U32}, k = (do
      let i1 ← lift (core.convert.num.FromU64U32.from finish)
      let o ← CuResolver.fills self i i1
      match o with
      | none => ok finish
      | some atom =>
        let o1 ← UnwindInfoInputs.room_end inputs atom
        match o1 with
        | none => ok finish
        | some room =>
          let o2 ← lift (U64.checked_sub room self.base)
          match o2 with
          | none => ok finish
          | some room1 =>
            let r ← core.convert.num.TryFromU32U64.try_from room1
            match r with
            | core.result.Result.Ok room2 => ok (core.cmp.impls.OrdU32.max finish room2)
            | core.result.Result.Err _ => ok finish) → k = ok stop → finish.val ≤ stop.val := by
    rintro k rfl h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨o,_,h⟩ := bound h
    cases o with
    | none => rw [ok_injective h]
    | some _ =>
      obtain ⟨o,_,h⟩ := bound h
      cases o with
      | none => rw [ok_injective h]
      | some _ =>
        obtain ⟨o,_,h⟩ := bound h
        cases o with
        | none => rw [ok_injective h]
        | some _ =>
          obtain ⟨r,_,h⟩ := bound h
          cases r with
          | Ok r => rw [← ok_injective h,max_val]; exact Nat.le_max_left _ _
          | Err _ => rw [ok_injective h]
  split at h
  · rw [ok_injective h]
  · exact rest rfl h
  · exact rest rfl h

/-! ## The whole -/

theorem mem_flat {pairs : List (Item × Item)} {e : Item} : e ∈ flat pairs ↔ ∃ p ∈ pairs, e = p.1 ∨ e = p.2 := by simp [flat]

theorem stop_blank {inputs : UnwindInfoInputs} {pairs : List (Item × Item)} (records : Records σ inputs pairs) : ∀ p ∈ pairs, Boundary p.2 = true := by
  intro p mem
  obtain ⟨_,_,_,_,_,_,_,wrote⟩ := records.from_ p mem
  obtain ⟨_,_,_,_,_,code,lsda⟩ := wrote
  simp [Boundary,code,lsda]

/-- What the table takes for granted of an entry. -/
structure Plain (inputs : UnwindInfoInputs) (e : Item) : Prop where
  lsda : e.lsda_off.isSome = hasLsda e.encoding.val
  frame : mode e.encoding.val = dwarf inputs.arch → ∃ f ∈ inputs.fde_offsets.val, f.address.val = e.func_off.val+inputs.base.val ∧
    e.encoding.val%2^24 = if f.offset.val < 2^24 then f.offset.val else 0

theorem lsda_bit (code : Nat) : hasLsda code = decide (code/2^30%2 = 1) := by
  rw [← MachoLink.Tables.Unwinding.hasLsda_eq]; rfl

theorem dwarf_modes (arch : bald_macho_core.Arch64) : dwarf arch = 3 ∨ dwarf arch = 4 := by cases arch <;> simp [dwarf]

theorem plain_blank {inputs : UnwindInfoInputs} {e : Item} (h : Boundary e = true) : Plain inputs e := by
  have ⟨code,lsda⟩ := blank_entry h
  have code : e.encoding.val = 0 := code
  have lsda : e.lsda_off = none := by simpa [entry] using lsda
  refine ⟨by rw [lsda_bit,code,lsda]; rfl,fun h => ?_⟩
  rw [code] at h
  have := dwarf_modes inputs.arch
  simp [mode] at h; omega

theorem plain_compact {inputs : UnwindInfoInputs} {pairs : List (Item × Item)} (records : Records σ inputs pairs) : ∀ p ∈ pairs, Plain inputs p.1 := by
  intro p mem
  obtain ⟨_,_,_,self,_,_,is,wrote⟩ := records.from_ p mem
  obtain ⟨_,_,_,⟨_,_,enc,person,_,_,_,_,_,coded⟩,_,_⟩ := wrote
  refine ⟨?_,fun h => ?_⟩
  · rw [lsda_bit]
    have := coded.lsda
    cases h : p.1.lsda_off.isSome <;> rw [h] at this <;> simp at this ⊢ <;> exact this
  · unfold mode at h
    rcases coded.rule with ⟨_,_,f,mem,at_,low⟩ | ⟨same,other,_⟩
    · exact ⟨f,mem,by rw [at_,IsFor.base (self := self) is],low⟩
    · omega

theorem plain_leads {inputs : UnwindInfoInputs} {f : bald_macho_unwind.Fde} {a : Nat} {es : List Item} (mem : f ∈ inputs.fde_offsets.val)
    (spot : spotOf inputs f = some a) (h : Leads inputs f a es) : ∀ e ∈ es, Plain inputs e := by
  obtain ⟨e,stop,rfl,at_,none_,high,low,_,_,blank⟩ := leads_is h
  have modes := dwarf_modes inputs.arch
  intro g inside
  rcases List.mem_cons.mp inside with rfl | inside
  · refine ⟨by rw [lsda_bit,none_]; simp; omega,fun _ => ⟨f,mem,?_,low⟩⟩
    unfold spotOf at spot
    split at spot
    · next h => simp only [Option.some.injEq] at spot; omega
    · cases spot
  · rw [List.mem_singleton.mp inside]; exact plain_blank blank

theorem trans_blank {x64 : Bool} {arch : bald_macho_core.Arch64} {e e' : Item} {r : Stored} (h : Boundary e = true) (h' : Boundary e' = true) (le : e'.func_off.val ≤ e.func_off.val)
    (serves : MachoLink.Unwound.Serves x64 (dwarf arch) (entry e') r) : MachoLink.Unwound.Serves x64 (dwarf arch) (entry e) r := by
  have ⟨code,lsda⟩ := blank_entry h
  have ⟨code',lsda'⟩ := blank_entry h'
  have := dwarf_modes arch
  refine ⟨by rw [serves.1,code,code'],by rw [serves.2.1,lsda,lsda'],Nat.le_trans serves.2.2.1 le,.inr ⟨lsda,?_,fun h => ?_⟩⟩
  · rw [code]; simp [mode]
  · rw [code] at h; simp [mode] at h; omega

/-- **From the entries to the table.** -/
theorem tabled {inputs : UnwindInfoInputs} (sound : Sound inputs) {pairs : List (Item × Item)} (records : Records σ inputs pairs) {raw_ new out : List Item}
    {limit finish : Nat} {names : List Std.U32} {blob : List UInt8} (low : ∀ p ∈ pairs, p.2.func_off.val ≤ limit) (gathers : Gathers (flat pairs) raw_)
    (adds : Adds inputs (fun a => (lead raw_ a).any (!Boundary ·)) inputs.fde_offsets.val new) (finish_ : finish = ends new limit)
    (complete : Complete (raw_ ++ new) finish out) (shows : Single (dwarf inputs.arch) out →
      (∀ e ∈ out, e.lsda_off.isSome = hasLsda e.encoding.val) → Shows (isX64 inputs.arch) (dwarf inputs.arch) names finish out blob) :
    ∃ rows, Tabled inputs pairs names finish blob rows := by
  have blank := stop_blank records
  have ⟨top,ends_⟩ := ends_low new limit
  have plain : ∀ e ∈ raw_ ++ new, Plain inputs e := by
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p,mem_,rfl | rfl⟩ := mem_flat.mp (gathers.from_ e mem)
      · exact plain_compact records p mem_
      · exact plain_blank (blank p mem_)
    · obtain ⟨f,inside,a,es,spot,_,leads,mem⟩ := adds_mem adds e mem
      exact plain_leads inside spot leads e mem
  have shows := shows (by
    intro e he g hg same framed some_
    obtain ⟨f,mem,at_,low⟩ := (plain e (complete.within e he).1).frame framed
    obtain ⟨f',mem',at',low'⟩ := (plain g (complete.within g hg).1).frame (by rw [← same]; exact framed)
    rw [← same] at low'
    have : f.offset = f'.offset := UScalar.eq_of_val_eq (by split at low <;> split at low' <;> omega)
    have := sound.single f mem f' mem' this
    rw [this] at at_
    exact UScalar.eq_of_val_eq (by omega)) (fun e mem => (plain e (complete.within e mem).1).lsda)
  -- What a lookup in the entries finds.
  have finds : ∀ a n, 0 < n → ((∃ p ∈ pairs, p.1.func_off.val = a) ∨ ∃ f ∈ inputs.fde_offsets.val, spotOf inputs f = some a ∧ f.length.val = n) →
      (∀ p ∈ pairs, p.1.func_off.val = a → a+n ≤ p.2.func_off.val) →
      (∀ p ∈ pairs, ∀ c ∈ [p.1.func_off.val,p.2.func_off.val], c ≤ a ∨ a+n ≤ c) →
      (∀ f ∈ inputs.fde_offsets.val, ∀ b ∈ spotOf inputs f, ∀ c ∈ [b,b+f.length.val], c ≤ a ∨ a+n ≤ c) →
      a+n ≤ finish ∧ ∃ e, Counts inputs pairs a e ∧ ∀ at_, a ≤ at_ → at_ < a+n → ∃ e', UnwindCompressed.governs out at_ = some e' ∧
        ∀ {r}, MachoLink.Unwound.Serves (isX64 inputs.arch) (dwarf inputs.arch) (entry e') r → MachoLink.Unwound.Serves (isX64 inputs.arch) (dwarf inputs.arch) (entry e) r := by
    intro a n pos some_ long apart apart'
    have within : a+n ≤ finish ∧ ∃ e ∈ raw_ ++ new, e.func_off.val = a := by
      have compact : ∀ p ∈ pairs, p.1.func_off.val = a → a+n ≤ finish ∧ ∃ e ∈ raw_ ++ new, e.func_off.val = a := fun p mem at_ => by
        have := long p mem at_
        have := low p mem
        obtain ⟨g,mem,is⟩ := gathers.there p.1 (mem_flat.mpr ⟨p,mem,.inl rfl⟩)
        exact ⟨by omega,g,List.mem_append_left _ mem,is.trans at_⟩
      rcases some_ with ⟨p,mem,at_⟩ | ⟨f,mem,spot,len⟩
      · exact compact p mem at_
      · cases over : (lead raw_ a).any (!Boundary ·) with
        | true =>
          obtain ⟨e,is,function⟩ := Option.any_eq_true _ _ |>.mp over
          obtain ⟨inside,at_⟩ := lead_at is
          obtain ⟨p,mem_,rfl | rfl⟩ := mem_flat.mp (gathers.from_ e inside)
          · exact compact p mem_ at_
          · rw [blank p mem_] at function; cases function
        | false =>
          obtain ⟨es,leads,all⟩ := adds_all adds f mem a spot over
          obtain ⟨e,stop,rfl,at_,_,_,_,_,stops,_⟩ := leads_is leads
          have := ends_ stop (all stop (by simp))
          exact ⟨by omega,e,List.mem_append_right _ (all e (by simp)),at_⟩
    obtain ⟨top_,here⟩ := within
    have far : ∀ e ∈ raw_ ++ new, e.func_off.val ≤ a ∨ a+n ≤ e.func_off.val := by
      intro e mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨p,mem_,rfl | rfl⟩ := mem_flat.mp (gathers.from_ e mem) <;> exact apart p mem_ _ (by simp)
      · obtain ⟨f,inside,b,es,spot,_,leads,mem⟩ := adds_mem adds e mem
        obtain ⟨g,stop,rfl,at_,_,_,_,_,stops,_⟩ := leads_is leads
        have := apart' f inside b spot
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [at_]; exact this b (by simp)
        · rw [List.mem_singleton.mp mem,stops]; exact this _ (by simp)
    refine ⟨top_,?_⟩
    obtain ⟨g,counts⟩ := Option.isSome_iff_exists.mp (lead_some here)
    obtain ⟨inside,at_⟩ := lead_at counts
    have serve := complete.serves a n top_ here far
    cases b : Boundary g with
    | false =>
      refine ⟨g,⟨at_,?_⟩,fun q low high => ?_⟩
      · rcases List.mem_append.mp inside with mem | mem
        · obtain ⟨p,mem_,rfl | rfl⟩ := mem_flat.mp (gathers.from_ g mem)
          · exact .inl ⟨b,p.2,mem_⟩
          · rw [blank p mem_] at b; cases b
        · obtain ⟨f,inside,a',es,spot,free,leads,mem⟩ := adds_mem adds g mem
          have whole := leads
          obtain ⟨e,stop,rfl,at',_,_,_,_,_,stops⟩ := leads_is leads
          rcases List.mem_cons.mp mem with rfl | mem
          · obtain rfl : a = a' := by omega
            refine .inr ⟨fun p mem at_ => ?_,.inl ⟨f,inside,spot,stop,whole⟩⟩
            cases function : Boundary p.1 with
            | true => rfl
            | false =>
              obtain ⟨e,is,function⟩ := lead_function ⟨p.1,gathers.functions _ (mem_flat.mpr ⟨p,mem,.inl rfl⟩) function,at_,function⟩
              simp [is,function] at free
          · rw [List.mem_singleton.mp mem,stops] at b; cases b
      · obtain ⟨e,gov,lead_ | ⟨_,_,all⟩⟩ := serve q low high
        · rw [counts] at lead_; cases lead_; exact ⟨_,gov,id⟩
        · rw [all g counts] at b; cases b
    | true =>
      have none_ : ∀ e ∈ raw_ ++ new, e.func_off.val = a → Boundary e = true := fun e mem at_ => by
        cases function : Boundary e with
        | true => rfl
        | false => obtain ⟨e,is,function⟩ := lead_function ⟨e,mem,at_,function⟩; rw [counts] at is; cases is; rw [b] at function; cases function
      have free : ∀ f ∈ inputs.fde_offsets.val, spotOf inputs f ≠ some a := fun f mem spot => by
        have over : (lead raw_ a).any (!Boundary ·) = false := by
          rw [Bool.eq_false_iff]
          intro over
          obtain ⟨e,is,function⟩ := Option.any_eq_true _ _ |>.mp over
          obtain ⟨inside,at_⟩ := lead_at is
          rw [none_ e (List.mem_append_left _ inside) at_] at function; cases function
        obtain ⟨es,leads,all⟩ := adds_all adds f mem a spot over
        obtain ⟨e,stop,rfl,at_,_,_,_,function,_⟩ := leads_is leads
        rw [none_ e (List.mem_append_right _ (all e (by simp))) at_] at function; cases function
      have blank_ : ∀ p ∈ pairs, p.1.func_off.val = a → Boundary p.1 = true := fun p mem at_ => by
        cases function : Boundary p.1 with
        | true => rfl
        | false => exact function ▸ none_ _ (List.mem_append_left _ (gathers.functions _ (mem_flat.mpr ⟨p,mem,.inl rfl⟩) function)) at_
      obtain ⟨p,mem,at_⟩ : ∃ p ∈ pairs, p.1.func_off.val = a := some_.resolve_right fun ⟨f,mem,spot,_⟩ => free f mem spot
      refine ⟨p.1,⟨at_,.inr ⟨blank_,.inr ⟨free,p.2,mem⟩⟩⟩,fun q low high => ?_⟩
      obtain ⟨e,gov,lead_ | ⟨blank',le,_⟩⟩ := serve q low high
      · have ⟨inside,at'⟩ := lead_at lead_
        exact ⟨e,gov,trans_blank (blank_ p mem at_) (none_ e inside at') (by omega)⟩
      · exact ⟨e,gov,trans_blank (blank_ p mem at_) blank' (by omega)⟩
  unfold Shows at shows
  split at shows
  · next empty =>
    refine ⟨[],by simpa using shows,fun a n pos some_ long apart apart' => ?_⟩
    obtain ⟨_,_,_,all⟩ := finds a n pos some_ long apart apart'
    obtain ⟨e,gov,_⟩ := all a (Nat.le_refl _) (by omega)
    rw [empty] at gov; simp [UnwindCompressed.governs] at gov
  · next some_ =>
    obtain ⟨common,groups,made,is,rel⟩ := shows
    refine ⟨rowsOf groups,?_,fun a n pos some_ long apart apart' => ?_⟩
    · split
      · next none_ =>
        exfalso
        obtain ⟨e,rest,rfl⟩ := List.exists_cons_of_ne_nil some_
        have := rel e.func_off.val
        rw [none_,UnwindBlob.governs_map] at this
        have ne : (UnwindCompressed.governs (e :: rest) e.func_off.val) ≠ none := by
          simp [UnwindCompressed.governs]
        cases h : UnwindCompressed.governs (e :: rest) e.func_off.val with
        | none => exact ne h
        | some _ => rw [h] at this; simp [MachoLink.Unwound.governs] at this
      · exact ⟨common,groups,made,is,rfl⟩
    · obtain ⟨le,e,counts,all⟩ := finds a n pos some_ long apart apart'
      refine ⟨le,e,counts,fun at_ low high => ?_⟩
      obtain ⟨e',gov,serves⟩ := all at_ low high
      have := rel at_
      rw [UnwindBlob.governs_map,gov] at this
      cases h : MachoLink.Unwound.governs (rowsOf groups) at_ with
      | none => rw [h] at this; simp at this
      | some r => rw [h] at this; simp only [Option.map_some,Option.rel_some_some] at this; exact ⟨r,rfl,serves this⟩

/-- **`unwind_info`.** -/
theorem whole_run {par : bald_par.Par} {inputs : UnwindInfoInputs} {blob : alloc.vec.Vec Std.U8} (sound : Sound inputs)
    (h : unwind_info (σ := σ) par inputs = ok (.Ok blob)) : ∃ names pairs finish rows, personalities inputs = ok (.Ok names) ∧ Records σ inputs pairs ∧
      Tabled inputs pairs names.val finish (raw blob.val) rows := by
  unfold unwind_info at h
  obtain ⟨r,named,h⟩ := bound h
  obtain ⟨_,goes,h⟩ := bound h
  rcases continues goes with ⟨names,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h
  obtain ⟨r,all_,h⟩ := bound h
  obtain ⟨_,goes,h⟩ := bound h
  rcases continues goes with ⟨⟨es,limit⟩,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h
  obtain ⟨pairs,records,low,gathers,few⟩ := gathered (all_run all_)
  have twice : (flat pairs).length = 2*pairs.length := by
    unfold flat; rw [List.length_flatMap]; simp; omega
  have after : ∀ p ∈ pairs, p.1.func_off.val ≤ p.2.func_off.val := fun p mem => by
    obtain ⟨_,_,_,_,_,_,_,wrote⟩ := records.from_ p mem
    obtain ⟨_,_,⟨_,_,_,finish,_,_,_,_,sum,run⟩,_⟩ := wrote
    have := boundary_ge run
    omega
  obtain ⟨out,limit',new,run,adds,isl,complete⟩ := complete_run par inputs es limit sound.whole sound.order sound.short
    (by have := gathers.few; have := sound.wide; omega) (fun e mem function => by
      obtain ⟨p,inside,rfl | rfl⟩ := mem_flat.mp (gathers.from_ e mem)
      · exact Nat.le_trans (after p inside) (low p inside)
      · exact low p inside)
  simp only [run,step_eq,bind_ok,uncurry] at h
  have done_ := tabled sound records (names := names.val) (blob := raw blob.val) low gathers adds isl complete
  have deref : ∀ {T : Type} (v : alloc.vec.Vec T), v.deref.val = v.val := fun v => by simp [alloc.vec.Vec.deref]
  suffices Single (dwarf inputs.arch) out.val → (∀ e ∈ out.val, e.lsda_off.isSome = hasLsda e.encoding.val) →
      Shows (isX64 inputs.arch) (dwarf inputs.arch) names.val limit'.val out.val (raw blob.val) by
    obtain ⟨rows,is⟩ := done_ this
    exact ⟨names,pairs,limit'.val,rows,named,records,is⟩
  intro single flags
  have finishing : ∀ {r : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error}, (do
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r3 ← check_reserve inputs (alloc.vec.Vec.len val2)
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok val2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Std.U8) (core.convert.FromSame anyhow.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Std.U8) (core.convert.FromSame anyhow.Error) residual) =
        ok (.Ok blob) → r = .Ok blob := by
    intro r h
    obtain ⟨_,goes,h⟩ := bound h
    rcases continues goes with ⟨v,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    case inr => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,goes,h⟩ := bound h
    rcases continues goes with ⟨v,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    case inr => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h
    exact ok_injective h
  have unwrapped : ∀ {F O : Type} {inst : core.ops.function.FnOnce F Std.Str O} {r : core.result.Result (alloc.vec.Vec Std.U8) Std.Str} {op : F} ,
      core.result.Result.map_err inst r op = ok (.Ok blob) → r = .Ok blob := by
    intro F O inst r op h
    cases r with
    | Ok v => simp only [core.result.Result.map_err,ok.injEq,core.result.Result.Ok.injEq] at h; rw [h]
    | Err e => simp only [core.result.Result.map_err] at h; obtain ⟨_,_,h⟩ := bound h; simp at h
  split at h
  · obtain ⟨b,isb,h⟩ := bound h
    obtain rfl : b = isX64 inputs.arch := by
      have eq : bald_macho_core.Arch64.Insts.CoreCmpPartialEqArch64.eq inputs.arch .X86_64 = ok (isX64 inputs.arch) := by
        cases inputs.arch <;> simp [bald_macho_core.Arch64.Insts.CoreCmpPartialEqArch64.eq,Discriminant.read_discriminant,bald_macho_core.Arch64.read_discriminant,isX64]
      exact ok_injective (isb.symm.trans eq)
    obtain ⟨r,made,h⟩ := bound h
    obtain rfl := finishing h
    unfold bald_macho_unwind_table.encode_compressed at made
    obtain ⟨r,made,h⟩ := bound made
    obtain rfl := unwrapped h
    have := UnwindBlob.compressed_shows made (by rw [deref]; exact flags) (dwarf := dwarf inputs.arch) (by rw [deref]; exact single)
    rwa [deref,deref] at this
  · obtain ⟨r,made,h⟩ := bound h
    obtain rfl := finishing h
    unfold bald_macho_unwind_table.encode at made
    obtain ⟨r,made,h⟩ := bound made
    obtain rfl := unwrapped h
    have := UnwindBlob.regular_shows (x64 := isX64 inputs.arch) (dwarf := dwarf inputs.arch) made (by rw [deref]; exact flags)
    rwa [deref,deref] at this

#print axioms gathered
#print axioms tabled
#print axioms whole_run
end UnwindWhole
