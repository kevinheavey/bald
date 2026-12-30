import UnwindListed

/-! What `Fits` asks of Bald's list of the records in `__eh_frame` follows from what the finished section says. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open bald_macho_unwind
open MachoLink (Function)
open MachoLink.Meaning (Link Seen Image)
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (Commons Frame Record Run lookup scan walk walk_run)
open UnwindObject UnwindAdded UnwindWhole UnwindFits UnwindListed
open UnwindFrames (Holds)
namespace UnwindImage

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- **What the finished `__eh_frame` says**: only functions of the link, and what the claim asks of each that needs its record there. -/
structure Framed (l : Link) (x : Seen) (im : Image) (all : List Record) : Prop where
  known : ∀ r ∈ all, ∀ g, r.frame = some g → ∃ f ∈ l.pieces.functions, f.length ≠ 0 ∧ g.stop = g.start+f.length ∧ im.spot (f.piece,f.offset) = some g.start
  /-- A function that has no rules anywhere has no record. -/
  bare : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame = none → f.encoding = 0 →
    ∀ r ∈ all, ∀ g, r.frame = some g → g.start ≠ start
  needed : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), f.frame.isSome = true → ∃ r ∈ all, ∃ g, r.frame = some g ∧ g.start = start
  same : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∀ k program, f.frame = some (k,program) →
    ∀ r ∈ all, ∀ g, r.frame = some g → g.start = start → Link.Padded program g.program ∧ g.lsda = f.lsda.bind im.spot ∧
      match f.personality, g.personality with
      | none, none => True
      | some s, some a => l.Cell x im s a
      | _, _ => False

/-- The offsets of a run's records rise. -/
theorem rises {b : ByteArray} {t : Table} {p q : Nat} {C D : Commons} {rs : List Record} (r : Run b t p C rs q D) (low : t.offset ≤ p) :
    (rs.map (·.offset)).Pairwise (· < ·) ∧ ∀ r ∈ rs, p-t.offset ≤ r.offset := by
  induction r with
  | none => simp
  | @some p C f D rs q E sound room one rest ih =>
    obtain ⟨order,after⟩ := ih (by omega)
    simp only [List.map_cons,List.pairwise_cons,List.mem_map,List.mem_cons]
    refine ⟨⟨?_,order⟩,?_⟩
    · rintro _ ⟨r,mem,rfl⟩
      have := after r mem; omega
    · rintro r (rfl | mem)
      · exact Nat.le_refl _
      · have := after r mem; omega

theorem read_rises {b : ByteArray} {t : Table} (room : t.offset+t.size ≤ b.size) {all : List Record} (read : MachoLink.Runtime.Frames.read b t = .ok all) :
    (all.map (·.offset)).Pairwise (· < ·) := by
  unfold MachoLink.Runtime.Frames.read at read
  cases array : walk b t (t.offset+t.size) t.offset [] #[] with
  | error e => rw [array] at read; cases read
  | ok all_ =>
    rw [array] at read; cases read
    obtain ⟨rs,q,D,run,is,-⟩ := walk_run room (by omega) array
    rw [is]; simpa using (rises run (Nat.le_refl _)).1

/-- A search by the offset of a record, or without one, finds a record of the same function. -/
theorem lookup_run {all : List Record} (order : (all.map (·.offset)).Pairwise (· < ·)) {start hint : Nat} {r : Record} {g : Frame} (mem : r ∈ all)
    (is : r.frame = some g) (covers : g.start ≤ start ∧ start < g.stop) (known : hint = 0 ∨ r.offset = hint) :
    ∃ r ∈ all, ∃ g, r.frame = some g ∧ g.covers start = true ∧ lookup all hint start = some g := by
  have hit : r.covers start = true := by simp [Record.covers,is,Frame.covers,covers]
  have found : ∀ rs : List Record, r ∈ rs → (∀ s ∈ rs, s ∈ all) → ∃ r ∈ all, ∃ g, r.frame = some g ∧ g.covers start = true ∧ scan rs start = some g := by
    intro rs mem sub
    cases h : rs.find? (·.covers start) with
    | none => exact absurd hit (by simpa using List.find?_eq_none.mp h r mem)
    | some s =>
      have inside := List.mem_of_find?_eq_some h
      have hit' := List.find?_some h
      unfold Record.covers at hit'
      cases k : s.frame with
      | none => rw [k] at hit'; simp at hit'
      | some g' => rw [k] at hit'; exact ⟨s,sub s inside,g',k,by simpa using hit',by simp [scan,h,k]⟩
  unfold MachoLink.Runtime.Frames.lookup
  by_cases zero : hint = 0
  · simp only [zero,ite_true]; exact found all mem fun _ h => h
  · have same := known.resolve_left zero
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [zero,ite_false,MachoLink.Runtime.Frames.dropWhile_at all i lt order same,same,ite_true]
    obtain ⟨s,ms,g',k,c,run⟩ := found (all[i] :: all.drop (i+1)) List.mem_cons_self (by
      rw [← List.drop_eq_getElem_cons lt]; exact fun _ h => List.mem_of_mem_drop h)
    exact ⟨s,ms,g',k,c,by rw [run]; rfl⟩

/-- **The frames.** `codes` is about where the text sections lie: in the first 4 GiB of the image. -/
theorem fits {l : Link} {x : Seen} {im : Image} {all : List Record} {inputs : UnwindInfoInputs} (suits : Suits σ l x im inputs) (framed : Framed l x im all)
    (knows : Knows all inputs.fde_offsets.val) (order : (all.map (·.offset)).Pairwise (· < ·))
    (codes : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset),
      IsCode inputs.out_secs.val start ∧ inputs.base.val ≤ start ∧ start-inputs.base.val < 2^32) : Fits σ l x im all inputs where
  toSuits := suits
  bare f mem some_ start spot none_ zero d inside same := by
    obtain ⟨r,mr,g,is,start_,-⟩ := knows.from_ d inside
    exact framed.bare f mem some_ start spot none_ zero r mr g is (start_.symm.trans same)
  framed d inside a _ := by
    obtain ⟨r,mr,g,is,start_,-,length⟩ := knows.from_ d inside
    obtain ⟨f,mf,-,stop,spot⟩ := framed.known r mr g is
    exact ⟨f,mf,by omega,by rw [start_]; exact spot⟩
  frame f mem some_ start spot k program is := by
    obtain ⟨code,low,near⟩ := codes f mem some_ start spot
    -- A record that starts where the function does is as long as it.
    have long : ∀ r ∈ all, ∀ g, r.frame = some g → g.start = start → g.stop = start+f.length := by
      intro r mr g is' same
      obtain ⟨f',mf,some',stop,spot'⟩ := framed.known r mr g is'
      rw [same] at spot'
      rcases suits.apart f mem some_ start spot f' mf some' start spot' with ⟨-,alike⟩ | far | far
      · rw [stop,same,alike.length]
      · omega
      · omega
    refine ⟨?_,fun d inside same => ?_⟩
    · obtain ⟨r,mr,g,is',same⟩ := framed.needed f mem some_ start spot (by rw [is]; rfl)
      obtain ⟨d,md,at_⟩ := knows.all r mr g is'
      obtain ⟨r',mr',g',is'',start_,-,length⟩ := knows.from_ d md
      have stop := long r' mr' g' is'' (by omega)
      have at_ : d.address.val = start := by omega
      have length : d.length.val = f.length := by omega
      refine ⟨d,md,?_,low,length⟩
      unfold spotOf
      rw [at_,ite_eq_left ⟨by omega,code,low,near⟩]
    · obtain ⟨r,mr,g,is',start_,offset,-⟩ := knows.from_ d inside
      have stop := long r mr g is' (by omega)
      obtain ⟨r',mr',g',is'',covers,found⟩ := lookup_run order (start := start) (hint := if d.offset.val < 2^24 then d.offset.val else 0) mr is'
        ⟨by omega,by omega⟩ (by split <;> [exact .inr offset.symm; exact .inl rfl])
      -- No other function covers this address.
      have same' : g'.start = start := by
        obtain ⟨f',mf,some',stop',spot'⟩ := framed.known r' mr' g' is''
        simp only [Frame.covers,Bool.and_eq_true,decide_eq_true_eq] at covers
        rcases suits.apart f mem some_ start spot f' mf some' _ spot' with ⟨e,-⟩ | far | far
        · exact e.symm
        · omega
        · omega
      exact ⟨g',found,same',long r' mr' g' is'' same',framed.same f mem some_ start spot k program is r' mr' g' is'' same'⟩

/-- Bald's list is in the order that the table needs, and an offset stands for one address. -/
theorem sound {all : List Record} {inputs : UnwindInfoInputs} (knows : Knows all inputs.fde_offsets.val) (order : (all.map (·.offset)).Pairwise (· < ·)) :
    (inputs.fde_offsets.val.Pairwise fun f g => f.address.val ≤ g.address.val) ∧
      ∀ f ∈ inputs.fde_offsets.val, ∀ g ∈ inputs.fde_offsets.val, f.offset = g.offset → f.address = g.address := by
  refine ⟨knows.order.imp Nat.le_of_lt,fun f mf g mg same => UScalar.eq_of_val_eq ?_⟩
  obtain ⟨r,mr,h,is,start,offset,-⟩ := knows.from_ f mf
  obtain ⟨r',mr',h',is',start',offset',-⟩ := knows.from_ g mg
  have : r = r' := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mr'
    rw [List.pairwise_map] at order
    have pairs := List.pairwise_iff_getElem.mp order
    have same : f.offset.val = g.offset.val := by rw [same]
    rcases Nat.lt_trichotomy i j with lt | rfl | lt
    · have := pairs i j hi hj lt; omega
    · rfl
    · have := pairs j i hj hi lt; omega
  subst this
  rw [is] at is'
  cases is'
  omega

/-- Bald's list comes from the image's `__eh_frame`, or there is none. -/
inductive Comes (b : ByteArray) (h : MachoLink.Runtime.Header) (v : List Fde) : Prop
  | none (gone : h.section? "__TEXT" "__eh_frame" = .ok none) (empty : v = [])
  | some {s} {t : Table} {par : bald_par.Par} {bytes : Slice Std.U8} {sec : bald_macho_core.OutSec} {w : alloc.vec.Vec Fde}
      (there : h.section? "__TEXT" "__eh_frame" = .ok (some s)) (place : Table.read b s = .ok t)
      (holds : Holds b t.offset bytes.val) (size : t.size = bytes.val.length) (loads : sec.addr.val = t.address) (few : t.size < 2^32)
      (below : t.address+t.size ≤ 2^64) (near : ∀ p ∈ sec.parts.val, p.2.val ≤ Std.Usize.max) (apart : Apart b t sec)
      (run : frames par bytes sec = ok w) (is : v = w.val)

theorem Comes.knows {b : ByteArray} {h : MachoLink.Runtime.Header} {t : MachoLink.Runtime.Tables} {v : List Fde} (comes : Comes b h v)
    (read : MachoLink.Runtime.Tables.read b h = .ok t) : Knows t.frames v ∧ (t.frames.map (·.offset)).Pairwise (· < ·) := by
  have read : ∃ eh frames_, h.section? "__TEXT" "__eh_frame" = .ok eh ∧ t.frames = frames_ ∧
      (match eh with | .some s => (do MachoLink.Runtime.Frames.read b (← Table.read b s)) | .none => pure []) = .ok frames_ := by
    unfold MachoLink.Runtime.Tables.read at read
    obtain ⟨w,-,read⟩ := CoreLink.bind_ok.mp read
    cases w <;> (
      obtain ⟨_,-,read⟩ := CoreLink.bind_ok.mp read
      obtain ⟨eh,found,read⟩ := CoreLink.bind_ok.mp read
      cases eh <;> (
        simp only [CoreLink.bind_ok] at read
        first
          | (obtain ⟨place,at_,frames_,got,e⟩ := read
             cases e
             exact ⟨_,frames_,found,rfl,CoreLink.bind_ok.mpr ⟨place,at_,got⟩⟩)
          | (obtain ⟨frames_,got,e⟩ := read
             cases e
             exact ⟨_,frames_,found,rfl,got⟩)))
  obtain ⟨eh,frames_,found,rfl,got⟩ := read
  cases comes with
  | none gone empty =>
    rw [gone] at found
    cases found
    have got : t.frames = [] := (Except.ok.inj got).symm
    rw [got]
    subst empty
    exact ⟨⟨fun _ h => by simp at h,.nil,fun _ h => by simp at h⟩,.nil⟩
  | some there place holds size loads few below near apart run is =>
    rw [there] at found
    cases found
    obtain ⟨_,place',got⟩ := CoreLink.bind_ok.mp got
    cases place.symm.trans place'
    subst is
    exact ⟨frames_run holds size loads few below near apart got run,read_rises (by have := holds.room; omega) got⟩

/-- **The unwinder finds the record of each function in an image by Bald**, given what its compact records and its `__eh_frame` say. -/
theorem unwinding {par : bald_par.Par} {l : Link} {x : Seen} {im : Image} {b : ByteArray} {h : MachoLink.Runtime.Header} {t : MachoLink.Runtime.Tables} {inputs : UnwindInfoInputs}
    {blob : alloc.vec.Vec Std.U8} (run : unwind_info (σ := σ) par inputs = ok (.Ok blob)) (whole : Whole inputs.out_secs.val) (short : Short inputs inputs.fde_offsets.val)
    (memory : 2*(inputs.objects.val.map fun m => (records m).length).sum+2*inputs.fde_offsets.val.length ≤ Std.Usize.max)
    (wide : ∀ o r, Lists inputs o r → 32*r.2+32 ≤ Std.Usize.max)
    (read : MachoLink.Runtime.Tables.read b h = .ok t) (arch : h.arch = l.job.arch) (base : h.base = inputs.base.val) (reported : t.Reported x.rows.toList)
    (stored : UnwindBytes.raw blob.val ≠ [] → ∃ s place, h.section? "__TEXT" "__unwind_info" = .ok (some s) ∧ MachoLink.Runtime.Table.read b s = .ok place ∧
      MachoLink.Tables.Holds b place.offset (UnwindBytes.raw blob.val) ∧ (UnwindBytes.raw blob.val).length ≤ place.size)
    {kept : Nat → Prop} (keeps : l.Keeps kept) (all : ∀ i, (im.at i).isSome = true ↔ kept i) (suits : Suits σ l x im inputs)
    (comes : Comes b h inputs.fde_offsets.val) (framed : Framed l x im t.frames)
    (codes : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset),
      IsCode inputs.out_secs.val start ∧ inputs.base.val ≤ start ∧ start-inputs.base.val < 2^32) : l.Unwinding x im := by
  obtain ⟨knows,order⟩ := comes.knows read
  obtain ⟨rises_,single⟩ := sound knows order
  exact from_fits run ⟨whole,rises_,single,short,memory⟩ wide read arch base reported stored keeps all (fits suits framed knows order codes)

#print axioms unwinding
end UnwindImage
