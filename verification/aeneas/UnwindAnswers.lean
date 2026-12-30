import UnwindWhole

/-! From the table to the stage `Unwinding` of the claim about Mach-O links: the unwinder finds the record of each function.

The claim speaks of files, pieces and names, and Bald's writer of relocations, atoms and tables. `Answers` says how the two have to fit: what each
record gives is what the claim reads there, and each function with a record in `__eh_frame` is found by its address. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open MachoLink (Function)
open MachoLink.Meaning (Link Seen Image)
open MachoLink.Runtime (Tables mode)
open MachoLink.Runtime.Compact (personalityIndex)
open MachoLink.Tables (Holds)
open MachoLink.Tables.Unwinding (foundIn rowsOf Made table)
open UnwindMerge (Item Boundary)
open UnwindFinish (step_eq)
open UnwindRecord UnwindEntry UnwindAdded UnwindObject UnwindWhole
open UnwindTable (entry)
open UnwindBytes (raw)
namespace UnwindAnswers

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- The personality function that an entry numbers `person` is the one of `f`, and its cell has the address that the claim asks for. -/
def Person (l : Link) (x : Seen) (im : Image) (inputs : UnwindInfoInputs) (f : Function) (person : Nat) : Prop := match f.personality with
  | none => person = 0
  | some r => ∃ key i s, (key,i) ∈ inputs.personality_indices.entries ∧ person = UScalar.val i+1 ∧ UnwindNames.Slot inputs.imports key s ∧ l.Cell x im r s.val

/-- **A compact record's entry `e` says of `f` what the claim reads**, where `enc` is the encoding in the object. -/
structure Agrees (l : Link) (x : Seen) (im : Image) (inputs : UnwindInfoInputs) (f : Function) (enc : Nat) (e : Item) : Prop where
  /-- The claim takes the record in `__eh_frame` if the compact one refers to it or has no rules. -/
  frame : f.frame.isSome = true → enc/2^24%16 = dwarf inputs.arch ∨ enc%2^28 = 0
  plain : f.frame = none → enc/2^24%16 ≠ dwarf inputs.arch ∧ enc%2^28 = f.encoding ∧ Person l x im inputs f (e.encoding.val/2^28%4) ∧
    e.lsda_off.map (inputs.base.val+·.val) = f.lsda.bind im.spot

/-- **How Bald's tables stand for the functions of the link.** -/
structure Answers (σ : Type) [Foreign σ] (l : Link) (x : Seen) (im : Image) (frames : List MachoLink.Runtime.Frames.Record) (inputs : UnwindInfoInputs) : Prop where
  arch : dwarf inputs.arch = MachoLink.dwarfMode l.job.arch ∧ isX64 inputs.arch = (l.job.arch == .x64)
  /-- Each personality function has a number of its own, below their count. -/
  numbers : inputs.personality_indices.entries.Pairwise fun a b => a.2 ≠ b.2
  below : ∀ e ∈ inputs.personality_indices.entries, UScalar.val e.2 < inputs.personality_indices.entries.length
  /-- A record that Bald does not drop is about a function of the link, up to its end or to the room behind it. -/
  known : ∀ o r p, Lists inputs o r → Writes σ inputs o r p → ∃ f ∈ l.pieces.functions, f.length ≠ 0 ∧
    im.spot (f.piece,f.offset) = some (inputs.base.val+p.1.func_off.val) ∧ p.1.func_off.val+f.length ≤ p.2.func_off.val ∧
    ∀ g ∈ l.pieces.functions, g.length ≠ 0 → ∀ start ∈ im.spot (g.piece,g.offset), start ≤ inputs.base.val+p.1.func_off.val ∨ inputs.base.val+p.2.func_off.val ≤ start
  /-- So is a record of `__eh_frame` with code in the image. -/
  framed : ∀ d ∈ inputs.fde_offsets.val, ∀ a ∈ spotOf inputs d, ∃ f ∈ l.pieces.functions, f.length = d.length.val ∧
    im.spot (f.piece,f.offset) = some d.address.val
  /-- Functions do not overlap. Those at the same place are of the same length: a linker merges only functions that are equal. -/
  apart : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ a ∈ im.spot (f.piece,f.offset), ∀ g ∈ l.pieces.functions, g.length ≠ 0 →
    ∀ b ∈ im.spot (g.piece,g.offset), a = b ∧ f.length = g.length ∨ a+f.length ≤ b ∨ b+g.length ≤ a
  /-- A function that does not need its record in `__eh_frame` has a compact one that is not dropped, perhaps that of an equal function. If that has no
  rules, there is none in `__eh_frame`. -/
  compact : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame = none →
    (∃ o r, Lists inputs o r ∧ ¬ Drops inputs o r ∧ ∀ p, Writes σ inputs o r p → inputs.base.val+p.1.func_off.val = start) ∧
      ∀ d ∈ inputs.fde_offsets.val, d.address.val = start → f.encoding ≠ 0
  /-- Every record at the start of a function agrees with it. -/
  agrees : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∀ o r self ps ps' e stop, Lists inputs o r →
    IsFor self inputs o r.1 → Wrote σ self inputs (32*r.2) ps ps' e stop → inputs.base.val+e.func_off.val = start →
    ∀ (i : Std.Usize) (enc : Std.U32), i.val = 32*r.2+12 → bald_binary_read.read_u32_le self.bytes i = ok (some enc) → Agrees l x im inputs f enc.val e
  /-- A function that needs its record in `__eh_frame` has one there, which the unwinder finds from what the entry says. -/
  frame : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∀ k program, f.frame = some (k,program) →
    (∃ d ∈ inputs.fde_offsets.val, spotOf inputs d = some (start-inputs.base.val) ∧ inputs.base.val ≤ start ∧ d.length.val = f.length) ∧
      ∀ d ∈ inputs.fde_offsets.val, d.address.val = start → ∃ g, MachoLink.Runtime.Frames.lookup frames (if d.offset.val < 2^24 then d.offset.val else 0) start = some g ∧
        g.start = start ∧ g.stop = start+f.length ∧ Link.Padded program g.program ∧ g.lsda = f.lsda.bind im.spot ∧
        match f.personality, g.personality with
        | none, none => True
        | some s, some a => l.Cell x im s a
        | _, _ => False

theorem found_in {K V : Type} {eq : core.cmp.Eq K} {q : K} {v : V} : ∀ l : List (K × V),
    std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq q l = ok (some v) → ∃ e ∈ l, e.2 = v
  | [], h => by simp [std.collections.hash.map.search] at h
  | (k,w) :: l, h => by
    unfold std.collections.hash.map.search at h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨found,_,h⟩ := bound h
    split at h
    · simp only [ok.injEq,Option.some.injEq] at h; exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨e,mem,is⟩ := found_in l h; exact ⟨e,List.mem_cons_of_mem _ mem,is⟩

/-- A record names a personality function by its number, counted from one. -/
theorem personality_known {self : CuResolver} {at_ : Std.Usize} {indices names} {ps ps' : bald_macho_input.PointerSymbols} {p : Std.U32}
    (h : CuResolver.personality (σ := σ) self at_ indices names ps = ok (.Ok p,ps')) : p.val = 0 ∨ ∃ e ∈ indices.entries, p.val = UScalar.val e.2+1 := by
  unfold CuResolver.personality at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨o,_,h⟩ := bound h
  cases o with
  | none =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
    rw [← h.1]; exact .inl rfl
  | some r =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨⟨o,_⟩,_,h⟩ := bound h
    cases o with
    | none => obtain ⟨_,_,h⟩ := bound h; simp at h
    | some _ =>
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨o,get,h⟩ := bound h
      cases o with
      | none =>
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        rw [← h.1]; exact .inl rfl
      | some i =>
        obtain ⟨n,number,h⟩ := bound h
        obtain ⟨top,shift,h⟩ := bound h
        have most : top.val = 3 := by
          rw [UnwindEncoding.personalityBits,UnwindEncoding.personalityShift] at shift
          have shift : ok top = ok 3#u32 := shift.symm.trans (by rfl)
          rw [ok_injective shift]; rfl
        obtain rfl : i = n := by simpa [bald_macho_ids.PersonalityId.get] using number
        split at h
        · obtain ⟨_,_,h⟩ := bound h
          obtain ⟨_,_,h⟩ := bound h
          simp at h
        · next few =>
          have few : UScalar.val i < 3 := by rw [← most]; exact Nat.lt_of_not_le few
          obtain ⟨q,add,wrap,isq⟩ := Straight.plus32 i 1#u32 (by change UScalar.val i+1 ≤ _; scalar_tac)
          simp only [add,wrap,lift,step_eq,bind_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
          obtain ⟨e,mem,is⟩ : ∃ e ∈ indices.entries, e.2 = i := by
            exact found_in _ get
          exact .inr ⟨e,mem,by rw [← h.1,is]; exact isq⟩

theorem spot_is {inputs : UnwindInfoInputs} {d : bald_macho_unwind.Fde} {a : Nat} (h : spotOf inputs d = some a) : d.address.val = inputs.base.val+a ∧ d.length.val ≠ 0 := by
  unfold spotOf at h
  split at h
  · next c => simp only [Option.some.injEq] at h; exact ⟨by omega,c.1⟩
  · cases h

/-- What a function's entry says is what the claim asks for. -/
theorem asked {l : Link} {x : Seen} {im : Image} {frames : List MachoLink.Runtime.Frames.Record} {inputs : UnwindInfoInputs} (sound : Sound inputs) {names : alloc.vec.Vec Std.U32}
    {pairs finish blob rows} (named : personalities inputs = ok (.Ok names)) (records : Records σ inputs pairs) (tabled : Tabled inputs pairs names.val finish blob rows)
    (answers : Answers σ l x im frames inputs) {base : Nat} (hb : base = inputs.base.val) : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∃ e,
      MachoLink.Unwound.Asked l x im frames base (names.val.map (·.val)) f start e ∧ e.start+f.length ≤ finish ∧
      ∀ at_, e.start ≤ at_ → at_ < e.start+f.length → ∃ e', MachoLink.Unwound.governs rows at_ = some e' ∧
        MachoLink.Unwound.Serves (l.job.arch == .x64) (MachoLink.dwarfMode l.job.arch) e e' := by
  intro f mem some_ start spot
  subst hb
  obtain ⟨len,cells⟩ := UnwindNames.names_run named answers.numbers
  have pair_known : ∀ p ∈ pairs, ∃ g ∈ l.pieces.functions, g.length ≠ 0 ∧ im.spot (g.piece,g.offset) = some (inputs.base.val+p.1.func_off.val) ∧
      p.1.func_off.val+g.length ≤ p.2.func_off.val ∧ (start ≤ inputs.base.val+p.1.func_off.val ∨ inputs.base.val+p.2.func_off.val ≤ start) := fun p inside => by
    obtain ⟨o,r,lists,writes⟩ := records.from_ p inside
    obtain ⟨g,mem',ne,at_,le,out⟩ := answers.known o r p lists writes
    exact ⟨g,mem',ne,at_,le,out f mem some_ start spot⟩
  -- Its place in the image.
  have placed : inputs.base.val ≤ start ∧ ((∃ p ∈ pairs, p.1.func_off.val = start-inputs.base.val) ∨
      ∃ d ∈ inputs.fde_offsets.val, spotOf inputs d = some (start-inputs.base.val) ∧ d.length.val = f.length) := by
    cases kind : f.frame with
    | none =>
      obtain ⟨⟨o,r,lists,stays,at_⟩,_⟩ := answers.compact f mem some_ start spot kind
      obtain ⟨q,inside,writes⟩ := (records.all o r lists).resolve_left stays
      have := at_ q writes
      exact ⟨by omega,.inl ⟨q,inside,by omega⟩⟩
    | some fr =>
      obtain ⟨⟨d,inside,at_,low,len⟩,_⟩ := answers.frame f mem some_ start spot fr.1 fr.2 kind
      exact ⟨low,.inr ⟨d,inside,at_,len⟩⟩
  obtain ⟨low,placed⟩ := placed
  obtain ⟨a,rfl⟩ : ∃ a, start = inputs.base.val+a := ⟨start-inputs.base.val,by omega⟩
  rw [Nat.add_sub_cancel_left] at placed
  obtain ⟨top,e,⟨at_,counts⟩,serve⟩ := tabled.finds a f.length (Nat.pos_of_ne_zero some_) placed (fun p inside same => by
      obtain ⟨g,mem',ne,at_,le,_⟩ := pair_known p inside
      rcases answers.apart f mem some_ _ spot g mem' ne _ at_ with ⟨_,eq⟩ | far | far <;> omega) (fun p inside c hc => by
      obtain ⟨g,mem',ne,at_,le,out⟩ := pair_known p inside
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases answers.apart f mem some_ _ spot g mem' ne _ at_ with ⟨_,eq⟩ | far | far <;> rcases hc with rfl | rfl <;> omega) (fun d inside b hb c hc => by
      obtain ⟨g,mem',eq,at_⟩ := answers.framed d inside b hb
      obtain ⟨is,ne⟩ := spot_is hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases answers.apart f mem some_ _ spot g mem' (by omega) _ at_ with ⟨_,_⟩ | far | far <;> rcases hc with rfl | rfl <;> omega)
  have modes := dwarf_modes inputs.arch
  -- What a compact record there says.
  have compact : ∀ g stop, (g,stop) ∈ pairs → g.func_off.val = a → ∃ enc : Nat, Agrees l x im inputs f enc g ∧ g.encoding.val/2^28%4 ≤ names.val.length ∧
      ((mode g.encoding.val = dwarf inputs.arch ∧ (enc/2^24%16 = dwarf inputs.arch ∨ enc%2^28 = 0) ∧ ∃ d ∈ inputs.fde_offsets.val, d.address.val = inputs.base.val+a ∧
          g.encoding.val%2^24 = if d.offset.val < 2^24 then d.offset.val else 0) ∨
        (g.encoding.val%2^28 = enc%2^28 ∧ enc/2^24%16 ≠ dwarf inputs.arch ∧ (enc%2^28 = 0 → Boundary g = false → ∀ d ∈ inputs.fde_offsets.val, d.address.val ≠ inputs.base.val+a))) := by
    intro g stop inside here
    obtain ⟨o,r,lists,self,ps,ps',is,wrote⟩ := records.from_ _ inside
    have whole := wrote
    obtain ⟨_,_,_,⟨i,j,enc,person,hi,hj,read,_,named_,coded⟩,_,_⟩ := wrote
    have agrees := answers.agrees f mem some_ _ spot o r self ps ps' g stop lists is whole (by omega) i enc hi read
    have hbase : self.base.val = inputs.base.val := by rw [IsFor.base (self := self) is]
    have here' : (g,stop).1.func_off.val = a := here
    refine ⟨enc.val,agrees,?_,?_⟩
    · rw [coded.person,len]
      rcases personality_known named_ with zero | ⟨e,mem,is⟩
      · omega
      · have := answers.below e mem; omega
    · rcases coded.rule with ⟨m,why,d,mem,at_,low⟩ | ⟨same,other,none_⟩
      · exact .inl ⟨m,why,d,mem,by omega,low⟩
      · refine .inr ⟨same,other,fun zero function d mem is => none_ zero (fun code => ?_) sound.order d mem (by omega)⟩
        have := coded.lsda
        rw [code] at this
        cases table_ : g.lsda_off with
        | some _ => rw [table_] at this; simp at this
        | none => simp [Boundary,code,table_] at function
  have frame_rule : ∀ k program, f.frame = some (k,program) → mode e.encoding.val = dwarf inputs.arch → e.encoding.val/2^28%4 ≤ names.val.length →
      (∃ d ∈ inputs.fde_offsets.val, d.address.val = inputs.base.val+a ∧ e.encoding.val%2^24 = if d.offset.val < 2^24 then d.offset.val else 0) →
      MachoLink.Unwound.Asked l x im frames inputs.base.val (names.val.map (·.val)) f (inputs.base.val+a) (entry e) := by
    intro k program kind m small ⟨d,inside,at',low⟩
    obtain ⟨g,found,rest⟩ := (answers.frame f mem some_ _ spot k program kind).2 d inside at'
    refine ⟨by simp only [entry]; omega,by rw [List.length_map]; exact small,?_⟩
    simp only [kind]
    exact ⟨by rw [← answers.arch.1]; exact m,g,by simp only [entry]; rw [low]; exact found,rest⟩
  have plain_rule : ∀ enc, f.frame = none → Agrees l x im inputs f enc e → e.encoding.val/2^28%4 ≤ names.val.length → e.encoding.val%2^28 = enc%2^28 →
      MachoLink.Unwound.Asked l x im frames inputs.base.val (names.val.map (·.val)) f (inputs.base.val+a) (entry e) := by
    intro enc kind agrees small same
    obtain ⟨other,code,person,lsda⟩ := agrees.plain kind
    refine ⟨by simp only [entry]; omega,by rw [List.length_map]; exact small,?_⟩
    simp only [kind]
    refine ⟨by simp only [entry]; omega,by rw [← answers.arch.1]; simp only [entry,mode]; omega,by simpa [entry,Option.map_map,Function.comp_def] using lsda,?_⟩
    unfold Person at person
    have index : personalityIndex (entry e).code = e.encoding.val/2^28%4 := rfl
    cases who : f.personality with
    | none =>
      rw [who] at person
      simp only [foundIn,index,person,ite_true]
    | some r =>
      rw [who] at person
      obtain ⟨key,i,s,inside,is,slot,cell⟩ := person
      obtain ⟨v,at',sum⟩ := cells key i s inside slot
      simp only [foundIn,index,is,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,List.getElem?_map,at',Option.map_some,sum]
      exact cell
  refine ⟨entry e,?_,by simp only [entry]; omega,fun q lo hi => ?_⟩
  · rcases counts with ⟨function,stop,inside⟩ | ⟨blank,⟨d,inside,spot',stop,leads⟩ | ⟨free,stop,inside⟩⟩
    · obtain ⟨enc,agrees,small,rule⟩ := compact e stop inside at_
      cases kind : f.frame with
      | some fr =>
        rcases rule with ⟨m,_,frame⟩ | ⟨same,other,none_⟩
        · exact frame_rule fr.1 fr.2 kind m small frame
        · have zero := (agrees.frame (by rw [kind]; rfl)).resolve_left other
          obtain ⟨⟨d,mem',spot',_⟩,_⟩ := answers.frame f mem some_ _ spot fr.1 fr.2 kind
          rw [Nat.add_sub_cancel_left] at spot'
          exact (none_ zero function d mem' (spot_is spot').1).elim
      | none =>
        obtain ⟨other,code,_⟩ := agrees.plain kind
        rcases rule with ⟨m,why,d,mem',at',_⟩ | ⟨same,_⟩
        · have := (answers.compact f mem some_ _ spot kind).2 d mem' at'
          have := why.resolve_left other
          omega
        · exact plain_rule enc kind agrees small same
    · obtain ⟨e',stop',eq,at',_,high,low,_⟩ := leads_is leads
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      obtain ⟨is,_⟩ := spot_is spot'
      cases kind : f.frame with
      | some fr => exact frame_rule fr.1 fr.2 kind (by unfold mode; omega) (by omega) ⟨d,inside,is,low⟩
      | none =>
        exfalso
        obtain ⟨⟨o,r,lists,stays,here⟩,bare⟩ := answers.compact f mem some_ _ spot kind
        have bare := bare d inside is
        obtain ⟨q,inside',writes⟩ := (records.all o r lists).resolve_left stays
        · have here := here q writes
          obtain ⟨enc,agrees,_,rule⟩ := compact q.1 q.2 inside' (by omega)
          have code : q.1.encoding.val = 0 := (blank_entry (blank q inside' (by omega))).1
          obtain ⟨_,is,_⟩ := agrees.plain kind
          rw [code] at rule
          rcases rule with ⟨m,_⟩ | ⟨same,_⟩
          · simp [mode] at m; omega
          · simp at same; omega
    · obtain ⟨enc,agrees,small,rule⟩ := compact e stop inside at_
      have code : e.encoding.val = 0 := (blank_entry (blank _ inside at_)).1
      cases kind : f.frame with
      | some fr =>
        obtain ⟨⟨d,mem',spot',_⟩,_⟩ := answers.frame f mem some_ _ spot fr.1 fr.2 kind
        rw [Nat.add_sub_cancel_left] at spot'
        exact (free d mem' spot').elim
      | none =>
        rcases rule with ⟨m,_⟩ | ⟨same,_⟩
        · rw [code] at m; simp [mode] at m; omega
        · exact plain_rule enc kind agrees small same
  · rw [← answers.arch.1,← answers.arch.2]
    simp only [entry] at lo hi
    exact serve q (by omega) (by omega)

/-- **The unwinder finds the record of each function in an image by Bald**, given what `Answers` says of the tables before. -/
theorem from_answers {par : bald_par.Par} {l : Link} {x : Seen} {im : Image} {b : ByteArray} {h : MachoLink.Runtime.Header} {t : Tables} {inputs : UnwindInfoInputs}
    {blob : alloc.vec.Vec Std.U8} (run : unwind_info (σ := σ) par inputs = ok (.Ok blob)) (sound : Sound inputs)
    (read : Tables.read b h = .ok t) (arch : h.arch = l.job.arch) (base : h.base = inputs.base.val) (reported : t.Reported x.rows.toList)
    (stored : raw blob.val ≠ [] → ∃ s place, h.section? "__TEXT" "__unwind_info" = .ok (some s) ∧ MachoLink.Runtime.Table.read b s = .ok place ∧
      Holds b place.offset (raw blob.val) ∧ (raw blob.val).length ≤ place.size)
    {kept : Nat → Prop} (keeps : l.Keeps kept) (all : ∀ i, (im.at i).isSome = true ↔ kept i) (answers : Answers σ l x im t.frames inputs) : l.Unwinding x im := by
  obtain ⟨names,pairs,finish,rows,named,records,tabled⟩ := whole_run sound run
  -- Each function has an entry that says what the claim asks for.
  have asks : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∃ e,
      MachoLink.Unwound.Asked l x im t.frames h.base (names.val.map (·.val)) f start e ∧ e.start+f.length ≤ finish ∧
      ∀ at_, e.start ≤ at_ → at_ < e.start+f.length → ∃ e', MachoLink.Unwound.governs rows at_ = some e' ∧
        MachoLink.Unwound.Serves (l.job.arch == .x64) (MachoLink.dwarfMode l.job.arch) e e' := by
    intro f mem some_ start spot
    exact asked sound named records tabled answers base f mem some_ start spot
  by_cases empty : rows = []
  · intro f mem some_ start spot
    obtain ⟨e,_,_,serve⟩ := asks f mem some_ start spot
    obtain ⟨_,gov,_⟩ := serve e.start (Nat.le_refl _) (by omega)
    rw [empty] at gov
    simp [MachoLink.Unwound.governs] at gov
  · have table_ := tabled.table
    rw [ite_eq_right empty] at table_
    obtain ⟨common,groups,made,is,rfl⟩ := table_
    have full : raw blob.val ≠ [] := by rw [is]; exact List.ne_nil_of_length_pos (by rw [UnwindTable.table_length]; omega)
    rw [is] at stored full
    exact MachoLink.Unwound.unwinding read arch reported (fun _ => stored full) made keeps all asks

end UnwindAnswers
