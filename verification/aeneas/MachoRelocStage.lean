import MachoRelocFilled
import MachoLinkBaldFields

/-! **From a section of Bald's to the stages `Fields` and `Bytes`** of the claim. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site Resolved Rule Numbering apply)
open MachoLink.InPlace (Want Touches through Done Apart Shares piece)
open MachoLink.Bald (Pairs starts from_ shares_piece)
namespace MachoRelocStage
open MachoRelocKinds MachoRelocWorld MachoRelocRuns MachoRelocReady MachoRelocSpots MachoRelocApply MachoRelocFilled
open MachoRelocPairs (Says)
open MachoRelocAsks (Quiet)
open MachoTargets (Object Sect)

variable {C : RelocContext} {o : bald_macho_ids.ObjectId} {q : bald_macho_ids.InputSectionId} {x : Object} {source : Sect} {arm routes : Bool} {place : section.Place}
  {data : Slice Std.U8} {n : Numbering}

/-- What fills in the claim's fixup `y`, in its context and at its site. -/
structure Suits (data : Slice Std.U8) (c : Context) (st : Site) (w : Want) (y : MachoLink.Fixup) : Prop where
  touches : w.touches = Touches c.arch y
  out : ∀ out, w.out (bytes data.val) = .ok out → apply c st y (bytes data.val) = .ok out

/-- Bald's tables serve its fixup `fx` as the claim asks for `y`. -/
def Serves (arm : Bool) (C : RelocContext) (o : bald_macho_ids.ObjectId) (q : bald_macho_ids.InputSectionId) (x : Object) (source : Sect) (routes : Bool) (place : section.Place)
    (data : Slice Std.U8) (n : Numbering) (c : Context) (st : Site) (fx y : MachoLink.Fixup) : Prop :=
  ∃ w, Suits data c st w y ∧ ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → Quiet arm x z.reloc ∧ Ready arm C o q routes place data z w

private theorem wanted {context : MachoLink.Fixup → Context} {site : MachoLink.Fixup → Site} : ∀ {fs ys : List MachoLink.Fixup},
    Pairs (fun fx y => Serves arm C o q x source routes place data n (context y) (site y) fx y) fs ys →
    ∃ ws, List.Forall₂ (fun fx w => ∀ z, Says n (alloc.vec.Vec.deref source.relocs) z fx → Quiet arm x z.reloc ∧ Ready arm C o q routes place data z w) fs ws ∧
      Pairs (fun w y => Suits data (context y) (site y) w y) ws ys
  | [], [], .nil => ⟨[],.nil,.nil⟩
  | _ :: _, _ :: _, .cons ⟨w,suits,ready⟩ more => by
    obtain ⟨ws,a,b⟩ := wanted more
    exact ⟨w :: ws,.cons ready a,.cons suits b⟩

private theorem pairs_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, Pairs R l m → ∀ a ∈ l, ∃ b ∈ m, R a b
  | _ :: _, _ :: _, .cons here more, a, mem => by
    cases mem with
    | head => exact ⟨_,.head _,here⟩
    | tail _ mem => obtain ⟨b,m,r⟩ := pairs_mem more a mem; exact ⟨b,.tail _ m,r⟩

private theorem pairs_apart {context : MachoLink.Fixup → Context} {site : MachoLink.Fixup → Site} {arch : MachoLink.Arch} (archs : ∀ y, (context y).arch = arch) :
    ∀ {ws : List Want} {ys : List MachoLink.Fixup}, Pairs (fun w y => Suits data (context y) (site y) w y) ws ys →
      ys.Pairwise (fun y y' => ∀ j, ¬(Touches arch y j ∧ Touches arch y' j)) → ws.Pairwise Apart
  | [], [], .nil, _ => .nil
  | w :: ws, y :: ys, .cons here more, all => by
    rw [List.pairwise_cons] at all ⊢
    refine ⟨fun v mem => ?_,pairs_apart archs more all.2⟩
    obtain ⟨y',mem',there⟩ := pairs_mem more v mem
    intro j
    rw [here.touches,there.touches,archs,archs]
    exact all.1 y' mem' j

/-- **Bald relocates a section** as the claim asks for each of its fixups `ys`, which count from the start of Bald's piece. -/
theorem section_done {arch : MachoLink.Arch} {size : Nat} {fs ys : List MachoLink.Fixup} {pl : bald_macho_core.Placement} {out : bald_macho_core.OutSec} {base : Std.U64}
    (object : C.objects.val[o.val]? = some x) (cpu : x.cputype = MachoRelocPairs.cputype arch) (sect : x.sections.val[q.val]? = some source)
    (goes : C.out_secs.val[pl.out_sec.val]? = some out) (sum : base.val = out.addr.val+pl.offset.val)
    (reads : MachoLink.Reloc.fold arch n size .nothing (source.relocs.val.map MachoRelocPairs.row) = .ok fs)
    {context : MachoLink.Fixup → Context} {site : MachoLink.Fixup → Site} (archs : ∀ y, (context y).arch = arch)
    (serves : Pairs (fun fx y => Serves arm C o q x source routes ⟨base,source.addr⟩ data n (context y) (site y) fx y) fs ys)
    (apart : ys.Pairwise fun y y' => ∀ j, ¬(Touches arch y j ∧ Touches arch y' j)) :
    MachoRelocSection.Unreached (C.overflows = true) (apply_relocs arm data routes C o q pl) ∨
    ∃ r after, apply_relocs arm data routes C o q pl = ok (r,after) ∧ (r = .Ok () → ¬C.overflows = true →
      ∃ ws, Done (bytes data.val) ws (bytes after.val) ∧ Pairs (fun w y => Suits data (context y) (site y) w y) ws ys) := by
  obtain ⟨ws,ready,suits⟩ := wanted serves
  rcases apply_is object cpu sect goes sum reads ready (pairs_apart archs suits apart) with no | ⟨r,after,run,done⟩
  · exact .inl no
  · exact .inr ⟨r,after,run,fun fine quiet => ⟨ws,done fine quiet,suits⟩⟩

/-- **The fields and bytes of a piece of the claim's**, which is from `k` to `k+n` in Bald's. `b` is what the file has there. -/
theorem piece_stage {l : MachoLink.Meaning.Link} {seen : MachoLink.Meaning.Seen} {im : MachoLink.Meaning.Image} {i a file : Nat}
    (file_ : l.pieces.all[i]!.file = some file) (plain : l.pieces.all[i]!.flags%256 ≠ 0x13)
    {now b : ByteArray} {k n : Nat} {ws : List Want} {ys : List MachoLink.Fixup} (done : Done (bytes data.val) ws now) (room : k+n ≤ (bytes data.val).size)
    (data_ : l.pieces.all[i]!.data = piece (bytes data.val) k n)
    {context : MachoLink.Fixup → Context} {site : MachoLink.Fixup → Site} (suits : Pairs (fun w y => Suits data (context y) (site y) w y) ws ys)
    (fixups : l.pieces.all[i]!.fixups.toList = (ys.filter (starts k (k+n))).map (from_ k)) (inside : ∀ y ∈ ys, starts k (k+n) y = true → y.offset+y.kind.width ≤ k+n)
    (wide : ∀ y ∈ ys, 0 < y.kind.width)
    /- The opcode before the field of a load is in the same piece. -/
    (code : ∀ y ∈ ys, l.job.arch = .x64 → y.kind.code = 3 ∨ y.kind.code = 9 → ∀ s, (s = k ∨ s = k+n) → s ≤ y.offset → s+3 ≤ y.offset)
    (outside : ∀ y ∈ ys, starts k (k+n) y = false → y.offset+y.kind.width ≤ k ∨ k+n ≤ y.offset) (archs : ∀ y, (context y).arch = l.job.arch)
    (contexts : ∀ (m : Nat) (y : MachoLink.Fixup), (ys.filter (starts k (k+n)))[m]? = some y →
      context y = l.context seen im file (im.choice i m) (l.pieces.all[i]!.behind l.files[file]! (from_ k y)) ∧
      site y = { address := a+(y.offset-k : Nat), source := l.pieces.all[i]!.address+(y.offset-k : Nat), template := none })
    {free : List (Nat × Nat)} (size : b.size = n) (same : ∀ j, (∀ s ∈ free, j < s.1 ∨ s.1+s.2 ≤ j) → b.data[j]? = (piece now k n).data[j]?) :
    ∃ outs, l.outputs seen im i a = .ok outs ∧ ((∀ o ∈ MachoLink.Meaning.filled outs, (o,8) ∈ free) →
      ∃ d, MachoLink.Meaning.patched l.pieces.all[i]!.data outs = .ok d ∧ d.size = n ∧ (CoreLink.Patch.wipe b free).data = (CoreLink.Patch.wipe d free).data) := by
  refine MachoLink.InPlace.piece_filled file_ plain done room data_ ?_ size same
  unfold MachoLink.InPlace.wants
  dsimp only
  rw [fixups]
  have behind_ {y : MachoLink.Fixup} (low : k ≤ y.offset) : MachoLink.InPlace.behind k (from_ k y) = y := by
    unfold MachoLink.InPlace.behind from_
    simp only [Nat.add_sub_cancel' low]
  refine shares_piece (V := fun (f,m) => MachoLink.InPlace.want (fun _ a => a) (fun _ _ t h => ⟨t,h⟩) (l.context seen im file (im.choice i m) (l.pieces.all[i]!.behind l.files[file]! f))
    { address := a+f.offset, source := l.pieces.all[i]!.address+f.offset, template := none } f) suits 0 (fun w y mem suit off j on => ?_) (fun m y at_ w suit => ?_)
  · have touches := suit.touches ▸ on
    rw [archs] at touches
    obtain ⟨lo,hi⟩ := touches
    have away := outside y mem off
    have := wide y mem
    split at lo
    · rename_i load
      have low := code y mem load.1 load.2 (k+n) (.inr rfl)
      omega
    · omega
  · have mem := List.mem_of_getElem? at_
    obtain ⟨mem,on⟩ := List.mem_filter.mp mem
    have ends := inside y mem on
    have low : k ≤ y.offset := by unfold starts at on; simp only [Bool.and_eq_true,decide_eq_true_eq] at on; exact on.1
    obtain ⟨context_,site_⟩ := contexts m y at_
    have out_ := suit.out
    rw [context_,site_] at out_
    have fits : (from_ k y).offset+(from_ k y).kind.width ≤ n := by change y.offset-k+y.kind.width ≤ n; omega
    rw [Nat.zero_add]
    refine ⟨fun out ok => ?_,fun out ok => ?_⟩
    · have := MachoLink.InPlace.through_fits fits (fun _ _ t h => ⟨t,h⟩) (wide y mem) ok
      cases out <;> exact this
    · refine MachoLink.InPlace.through_piece (fun _ _ t h => ⟨t,h⟩) room fits (fun x64 load => ?_) ?_
      · have := code y mem x64 load k (.inl rfl) low
        change 3 ≤ y.offset-k; omega
      · rw [behind_ low]; exact out_ out ok

#print axioms section_done
#print axioms piece_stage

end MachoRelocStage
