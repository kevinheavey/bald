import UnwindAnswers

/-! What `Answers` asks of Bald's tables, from what they say of each symbol, section and place. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open MachoLink (Function)
open MachoLink.Meaning (Link Seen Image)
open UnwindMerge (Item Boundary)
open UnwindFinish (step_eq)
open UnwindRecord UnwindPerson UnwindEntry UnwindAdded UnwindObject UnwindWhole UnwindAnswers
open UnwindFields (Went Elsewhere resolve_run lsda_run)
namespace UnwindFits

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

theorem one_resolver {inputs : UnwindInfoInputs} {o : Std.Usize} {sec} {self self' : CuResolver} (a : IsFor self inputs o sec) (b : IsFor self' inputs o sec) : self = self' := by
  obtain ⟨a1,a2,a3,a4,a5,⟨m,a6,a6'⟩,a7⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,⟨m',b6,b6'⟩,b7⟩ := b
  obtain rfl := ok_injective (a6.symm.trans b6)
  cases self; cases self'
  simp only at *
  rw [a1,a2,a3,a4,b1,b2,b3,b4,ok_injective (a5.symm.trans b5),ok_injective (a6'.symm.trans b6'),ok_injective (a7.symm.trans b7)]

theorem drops_not {inputs : UnwindInfoInputs} {o : Std.Usize} {r} {p : Item × Item} (d : Drops inputs o r) (w : Writes σ inputs o r p) : False := by
  obtain ⟨self,is,i,hi,why⟩ := d
  obtain ⟨self',_,_,is',⟨j,hj,loose⟩,⟨k,_,hk,placed,_⟩,⟨u,_,len,_,hu,_,read,ne,_⟩,_⟩ := w
  obtain rfl := one_resolver is is'
  obtain rfl : i = j := UScalar.eq_of_val_eq (by omega)
  obtain rfl : i = k := UScalar.eq_of_val_eq (by omega)
  rcases why with folded | gone | ⟨v,hv,zero⟩
  · rw [folded] at loose; simp at loose
  · rw [gone] at placed; simp at placed
  · obtain rfl : u = v := UScalar.eq_of_val_eq (by omega)
    rw [zero] at read
    simp only [ok.injEq,Option.some.injEq] at read
    exact ne (by rw [← read]; rfl)

/-- **The compact record at `i` says of `f` what the claim reads there.** The addresses are those of the output. -/
structure Reads (σ : Type) [Foreign σ] (l : Link) (x : Seen) (im : Image) (inputs : UnwindInfoInputs) (self : CuResolver) (i : Nat) (f : Function) : Prop where
  function : ∀ t, inputs.base.val ≤ t → UnwindFields.Leads self i t → im.spot (f.piece,f.offset) = some t
  length : ∀ (j : Std.Usize) (n : Std.U32), j.val = i+8 → bald_binary_read.read_u32_le self.bytes j = ok (some n) → f.length = n.val
  /-- The claim takes the record in `__eh_frame` if this one refers to it or has no rules. -/
  code : ∀ (j : Std.Usize) (n : Std.U32), j.val = i+12 → bald_binary_read.read_u32_le self.bytes j = ok (some n) →
    if f.frame.isSome = true then n.val/2^24%16 = dwarf inputs.arch ∨ n.val%2^28 = 0 else n.val/2^24%16 ≠ dwarf inputs.arch ∧ n.val%2^28 = f.encoding
  /-- The exception table is one of the same object. -/
  own : ¬ Elsewhere self (i+24)
  table : f.frame = none → ∀ t, inputs.base.val ≤ t ∧ UnwindFields.Leads self (i+24) t ↔ f.lsda.bind im.spot = some t
  /-- Bald has a number and a cell for the personality function. -/
  person : f.frame = none → match f.personality with
    | none => ∀ r (j : Std.Usize), j.val = i+16 → CuResolver.relocation self j ≠ ok (some r)
    | some r => (∀ j : Std.Usize, j.val = i+16 → CuResolver.relocation self j ≠ ok none) ∧ ∀ key, Keyed σ self inputs.object_names (i+16) key →
        ∃ n s, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_macho_names.SymbolKey) bald_macho_names.SymbolKey.Insts.CoreCmpEq
          inputs.personality_indices key = ok (some n) ∧ (key,n) ∈ inputs.personality_indices.entries ∧ UnwindNames.Slot inputs.imports key s ∧ l.Cell x im r s.val

/-- **Functions at one address are alike**, since a linker merges only those that unwind in the same way. -/
structure Alike (l : Link) (x : Seen) (im : Image) (f g : Function) : Prop where
  length : f.length = g.length
  frame : f.frame.isSome = g.frame.isSome
  plain : f.frame = none → f.encoding = g.encoding ∧ f.lsda.bind im.spot = g.lsda.bind im.spot ∧
    match f.personality, g.personality with
    | none, none => True
    | some r, some q => ∀ a, l.Cell x im q a → l.Cell x im r a
    | _, _ => False

/-- **What the steps before have to give.** Reading owes `records` and `has`, layout `apart`, `rooms` and the places. -/
structure Suits (σ : Type) [Foreign σ] (l : Link) (x : Seen) (im : Image) (inputs : UnwindInfoInputs) : Prop where
  arch : dwarf inputs.arch = MachoLink.dwarfMode l.job.arch ∧ isX64 inputs.arch = (l.job.arch == .x64)
  /-- Each personality function has a number of its own, below their count. -/
  numbers : inputs.personality_indices.entries.Pairwise fun a b => a.2 ≠ b.2
  below : ∀ e ∈ inputs.personality_indices.entries, UScalar.val e.2 < inputs.personality_indices.entries.length
  /-- A record that Bald does not drop is about a function of the link. -/
  records : ∀ o r self, Lists inputs o r → IsFor self inputs o r.1 → ¬ Drops inputs o r → ∃ f ∈ l.pieces.functions, Reads σ l x im inputs self (32*r.2) f
  /-- A function that does not need its record in `__eh_frame` has such a compact one, perhaps that of an equal function. -/
  has : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame = none → ∃ o r, Lists inputs o r ∧ ¬ Drops inputs o r ∧
    ∀ self, IsFor self inputs o r.1 → ∀ t, inputs.base.val ≤ t → UnwindFields.Leads self (32*r.2) t → t = start
  apart : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ a ∈ im.spot (f.piece,f.offset), ∀ g ∈ l.pieces.functions, g.length ≠ 0 →
    ∀ b ∈ im.spot (g.piece,g.offset), a = b ∧ Alike l x im f g ∨ a+f.length ≤ b ∨ b+g.length ≤ a
  /-- No function starts in the room behind an atom that Bald keeps for later links. -/
  rooms : ∀ (atom : bald_macho_ids.AtomId) (w : Nat) (m : bald_macho_input.MachoObject) (s : bald_macho_input.MachoSection) (u : Std.U64),
    inputs.objects.val[UScalar.val atom.object]? = some m → m.sections.val[UScalar.val atom.section]? = some s → Went inputs.out_secs inputs.placements atom.object atom.section w →
    UnwindInfoInputs.room_end inputs atom = ok (some u) → ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), start < w+s.size.val ∨ u.val ≤ start

/-- What the finished `__eh_frame` and Bald's list of its records have to be like besides. `UnwindImage` shows it of the section alone. -/
structure Fits (σ : Type) [Foreign σ] (l : Link) (x : Seen) (im : Image) (frames : List MachoLink.Runtime.Frames.Record) (inputs : UnwindInfoInputs) : Prop
    extends Suits σ l x im inputs where
  bare : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame = none → f.encoding = 0 →
    ∀ d ∈ inputs.fde_offsets.val, d.address.val ≠ start
  /-- A record of `__eh_frame` with code in the image is about a function of the link. -/
  framed : ∀ d ∈ inputs.fde_offsets.val, ∀ a ∈ spotOf inputs d, ∃ f ∈ l.pieces.functions, f.length = d.length.val ∧ im.spot (f.piece,f.offset) = some d.address.val
  /-- A function that needs its record in `__eh_frame` has one there, which the unwinder finds by its offset, or by reading all if that is too large. -/
  frame : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∀ k program, f.frame = some (k,program) →
    (∃ d ∈ inputs.fde_offsets.val, spotOf inputs d = some (start-inputs.base.val) ∧ inputs.base.val ≤ start ∧ d.length.val = f.length) ∧
      ∀ d ∈ inputs.fde_offsets.val, d.address.val = start → ∃ g, MachoLink.Runtime.Frames.lookup frames (if d.offset.val < 2^24 then d.offset.val else 0) start = some g ∧
        g.start = start ∧ g.stop = start+f.length ∧ Link.Padded program g.program ∧ g.lsda = f.lsda.bind im.spot ∧
        match f.personality, g.personality with
        | none, none => True
        | some s, some a => l.Cell x im s a
        | _, _ => False

/-- The entry after a function goes to its end, or to that of the room behind its atom. -/
theorem boundary_run {self : CuResolver} {inputs : UnwindInfoInputs} {i : Std.Usize} {finish stop : Std.U32} (h : CuResolver.boundary self inputs i finish = ok stop) :
    stop = finish ∨ ∃ atom u, CuResolver.fills self i (core.convert.num.FromU64U32.from finish) = ok (some atom) ∧ UnwindInfoInputs.room_end inputs atom = ok (some u) ∧
      self.base.val+stop.val ≤ max (self.base.val+finish.val) u.val := by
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
            | core.result.Result.Err _ => ok finish) → k = ok stop → stop = finish ∨ ∃ atom u,
      CuResolver.fills self i (core.convert.num.FromU64U32.from finish) = ok (some atom) ∧ UnwindInfoInputs.room_end inputs atom = ok (some u) ∧
      self.base.val+stop.val ≤ max (self.base.val+finish.val) u.val := by
    rintro k rfl h
    simp only [lift,step_eq,bind_ok] at h
    obtain ⟨o,fills,h⟩ := bound h
    cases o with
    | none => exact .inl (ok_injective h).symm
    | some atom =>
      obtain ⟨o,room,h⟩ := bound h
      cases o with
      | none => exact .inl (ok_injective h).symm
      | some u =>
        have sub := U64.checked_sub_bv_spec u self.base
        cases d : U64.checked_sub u self.base with
        | none => simp only [d,step_eq,bind_ok] at h; exact .inl (ok_injective h).symm
        | some v =>
          rw [d] at sub
          simp only [d,step_eq,bind_ok] at h
          obtain ⟨r,small,h⟩ := bound h
          cases r with
          | Err _ => exact .inl (ok_injective h).symm
          | Ok r =>
            refine .inr ⟨atom,u,fills,room,?_⟩
            have := UnwindFields.small_run small
            rw [← ok_injective h,max_val]
            simp only at sub
            omega
  split at h
  · exact .inl (ok_injective h).symm
  · exact rest rfl h
  · exact rest rfl h

theorem fills_run {self : CuResolver} {i : Std.Usize} {finish : Std.U64} {atom : bald_macho_ids.AtomId} (h : CuResolver.fills self i finish = ok (some atom)) :
    ∃ m s w, self.objects.val[UScalar.val atom.object]? = some m ∧ m.sections.val[UScalar.val atom.section]? = some s ∧
      Went self.out_secs self.placements atom.object atom.section w ∧ self.base.val+finish.val = w+s.size.val := by
  unfold CuResolver.fills at h
  obtain ⟨o,_,h⟩ := bound h
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
  | some k =>
    simp only [core.option.Try.branch,bald_macho_ids.ObjectId.index,bald_macho_ids.InputSectionId.index,step_eq,bind_ok] at h
    obtain ⟨m,obj,h⟩ := bound h
    have obj := UnwindFields.at_slice obj
    rw [UnwindFields.wide] at obj
    obtain ⟨s,sec,h⟩ := bound h
    have sec := UnwindFields.got sec
    rw [UnwindFields.deref,UnwindFields.wide] at sec
    cases s with
    | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
    | some s =>
      simp only [step_eq,bind_ok] at h
      obtain ⟨w,went,h⟩ := bound h
      cases w with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
      | some w =>
        simp only [lift,step_eq,bind_ok] at h
        have one := U64.checked_add_bv_spec w s.size
        cases a : U64.checked_add w s.size with
        | none => rw [a] at h; simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
        | some e =>
          rw [a] at h one
          simp only [step_eq,bind_ok] at h
          have two := U64.checked_sub_bv_spec e self.base
          cases d : U64.checked_sub e self.base with
          | none => rw [d] at h; simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
          | some v =>
            rw [d] at h two
            simp only [bald_macho_ids.AtomId.new,step_eq,bind_ok,core.bool.Bool.then_some] at h
            split at h
            · next same =>
              have same : v = finish := of_decide_eq_true same
              obtain rfl := Option.some.inj (ok_injective h)
              exact ⟨m,s,w.val,obj,sec,(UnwindFields.out_run went).1 w rfl,by simp only at one two; rw [← same]; omega⟩
            · simp at h

theorem writes_unique {inputs : UnwindInfoInputs} {o : Std.Usize} {r} {p : Item × Item} (w : Writes σ inputs o r p) : ∃ self ps ps', IsFor self inputs o r.1 ∧
    Wrote σ self inputs (32*r.2) ps ps' p.1 p.2 ∧ UnwindFields.Leads self (32*r.2) (inputs.base.val+p.1.func_off.val) := by
  obtain ⟨self,ps,ps',is,wrote⟩ := w
  have whole := wrote
  obtain ⟨_,⟨i,off,hi,resolved,at_⟩,_⟩ := wrote
  refine ⟨self,ps,ps',is,whole,?_⟩
  have := resolve_run resolved
  rw [hi,IsFor.base (self := self) is] at this
  rw [at_]; exact this

/-- **`Fits` gives what the stage needs.** -/
theorem answers {l : Link} {x : Seen} {im : Image} {frames : List MachoLink.Runtime.Frames.Record} {inputs : UnwindInfoInputs} (wide : ∀ o r, Lists inputs o r → 32*r.2+32 ≤ Std.Usize.max)
    (fits : Fits σ l x im frames inputs) : Answers σ l x im frames inputs where
  arch := fits.arch
  numbers := fits.numbers
  below := fits.below
  known o r p lists writes := by
    obtain ⟨self,ps,ps',is,wrote,leads⟩ := writes_unique writes
    have base : self.base.val = inputs.base.val := by rw [IsFor.base (self := self) is]
    obtain ⟨f,mem,⟨function,length,_,_,_,_⟩⟩ := fits.records o r self lists is fun d => drops_not d writes
    obtain ⟨_,_,⟨i,j,len,finish,hi,hj,read,ne,sum,bound_⟩,_⟩ := wrote
    have spot := function _ (by omega) leads
    have length := length i len hi read
    have after := boundary_ge bound_
    refine ⟨f,mem,by omega,spot,by omega,fun g mem' some_ start at_ => ?_⟩
    rcases fits.apart f mem (by omega) _ spot g mem' some_ start at_ with ⟨same,_⟩ | far | far
    · exact .inl (by omega)
    · refine .inr ?_
      rcases boundary_run bound_ with same | ⟨atom,u,fills,room,le⟩
      · rw [same]; omega
      · obtain ⟨m,s,w,obj,sec,went,is_⟩ := fills_run fills
        rw [IsFor.out_secs (self := self) is,IsFor.placements (self := self) is] at went
        rw [IsFor.objects (self := self) is] at obj
        have finish_ : (core.convert.num.FromU64U32.from finish).val = finish.val := by simp
        have := fits.rooms atom w m s u obj sec went room g mem' some_ start at_
        omega
    · exact .inl (by omega)
  framed := fits.framed
  apart f mem some_ a spot g mem' some' b spot' := (fits.apart f mem some_ a spot g mem' some' b spot').imp_left fun h => ⟨h.1,h.2.length⟩
  compact f mem some_ start spot plain := by
    obtain ⟨o,r,lists,stays,at_⟩ := fits.has f mem some_ start spot plain
    refine ⟨⟨o,r,lists,stays,fun p writes => ?_⟩,fun d inside here zero => fits.bare f mem some_ start spot plain zero d inside here⟩
    obtain ⟨self,_,_,is,_,leads⟩ := writes_unique writes
    exact at_ self is _ (by omega) leads
  agrees f mem some_ start spot o r self ps ps' e stop lists is wrote here i enc hi read := by
    have writes : Writes σ inputs o r (e,stop) := ⟨self,ps,ps',is,wrote⟩
    have base : self.base.val = inputs.base.val := by rw [IsFor.base (self := self) is]
    obtain ⟨self',_,_,is',_,leads⟩ := writes_unique writes
    obtain rfl := one_resolver is is'
    obtain ⟨g,mem',⟨function,length,code,own,table,named_⟩⟩ := fits.records o r self lists is fun d => drops_not d writes
    obtain ⟨_,_,⟨i8,_,len,_,hi8,_,read8,ne,_⟩,⟨i12,_,enc',person,hi12,hj,read12,valid,named,coded⟩,⟨i24,hi24,tabled⟩,_⟩ := wrote
    obtain rfl : i = i12 := UScalar.eq_of_val_eq (by omega)
    obtain rfl : enc = enc' := by rw [read] at read12; simpa using read12
    have spot' := function _ (by omega) leads
    have length := length i8 len hi8 read8
    have near := wide o r lists
    rcases fits.apart f mem some_ start spot g mem' (by omega) _ spot' with ⟨_,alike⟩ | far | far
    case inr.inl => simp only at far here; omega
    case inr.inr => simp only at far here; omega
    have code := code i enc hi read
    refine ⟨fun framed => ?_,fun plain => ?_⟩
    · rw [ite_eq_left (alike.frame ▸ framed)] at code; exact code
    · have plain' : g.frame = none := by have := alike.frame; rw [plain] at this; cases h : g.frame with | none => rfl | some _ => rw [h] at this; cases this
      rw [plain'] at code
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at code
      obtain ⟨sameCode,sameTable,samePerson⟩ := alike.plain plain
      refine ⟨code.1,by rw [sameCode]; exact code.2,?_,?_⟩
      · rw [coded.person]
        obtain ⟨_,found⟩ := personality_run (by omega) valid named
        have := named_ plain'
        unfold Person
        cases hg : g.personality with
        | none =>
          rw [hg] at this samePerson
          cases hf : f.personality with
          | some _ => rw [hf] at samePerson; exact samePerson.elim
          | none =>
            rcases found with ⟨_,zero⟩ | ⟨key,⟨_,r',_,_,_,⟨j,hj',rel⟩,_⟩,_⟩
            · exact zero
            · exact (this r' j (by omega) rel).elim
        | some q =>
          rw [hg] at this samePerson
          cases hf : f.personality with
          | none => rw [hf] at samePerson; exact samePerson.elim
          | some r' =>
            rw [hf] at samePerson
            rcases found with ⟨⟨j,hj',rel⟩,_⟩ | ⟨key,keyed,n,get,is_⟩
            · exact (this.1 j (by omega) rel).elim
            · obtain ⟨n',s,get',inside,slot,cell⟩ := this.2 key (by rw [← hj]; exact keyed)
              rw [get] at get'
              obtain rfl := ok_injective get'
              exact ⟨key,n',s,inside,is_,slot,samePerson _ cell⟩
      · rw [sameTable]
        have table := table plain'
        have found := lsda_run (by omega) tabled
        rw [hi24] at found
        cases ht : e.lsda_off with
        | some v =>
          rw [ht] at found
          have := found.resolve_right own
          rw [base] at this
          exact ((table _).mp ⟨by omega,this⟩).symm
        | none =>
          rw [ht] at found
          cases hs : g.lsda.bind im.spot with
          | none => rfl
          | some t =>
            obtain ⟨low,leads'⟩ := (table t).mpr hs
            exact (found t (by omega) leads').elim
  frame := fits.frame

/-- The stage `Unwinding` of the claim, given what the steps before it owe. `UnwindImage` replaces what this asks of Bald's list of frames. -/
theorem from_fits {par : bald_par.Par} {l : Link} {x : Seen} {im : Image} {b : ByteArray} {h : MachoLink.Runtime.Header} {t : MachoLink.Runtime.Tables} {inputs : UnwindInfoInputs}
    {blob : alloc.vec.Vec Std.U8} (run : unwind_info (σ := σ) par inputs = ok (.Ok blob)) (sound : Sound inputs) (wide : ∀ o r, Lists inputs o r → 32*r.2+32 ≤ Std.Usize.max)
    (read : MachoLink.Runtime.Tables.read b h = .ok t) (arch : h.arch = l.job.arch) (base : h.base = inputs.base.val) (reported : t.Reported x.rows.toList)
    (stored : UnwindBytes.raw blob.val ≠ [] → ∃ s place, h.section? "__TEXT" "__unwind_info" = .ok (some s) ∧ MachoLink.Runtime.Table.read b s = .ok place ∧
      MachoLink.Tables.Holds b place.offset (UnwindBytes.raw blob.val) ∧ (UnwindBytes.raw blob.val).length ≤ place.size)
    {kept : Nat → Prop} (keeps : l.Keeps kept) (all : ∀ i, (im.at i).isSome = true ↔ kept i) (fits : Fits σ l x im t.frames inputs) : l.Unwinding x im :=
  UnwindAnswers.from_answers run sound read arch base reported stored keeps all (answers wide fits)

end UnwindFits
