import PltWriter
import FileRows
import IpltJump

/-! What a call through the PLT of x86-64 does, for the claim about whole links: it runs the function that the entry was made for (`Case.calls`). `PltWriter` has the code and
the words, and `FileRows` how the claim reads the relocations. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
open PltWriter SystemLink SystemLink.Meaning
namespace PltCalls

variable {c : Case} {P : plt.Plt} {n : Nat} {l : List Nat}

theorem number_at {p v : Nat} (same : Same c l) (has : Has l (p,eight v)) (room : p+8 ≤ l.length) (small : v < 2^64) : Relr.Elf.number c.bytes p 8 = v := by
  refine Eq.trans ?_ (eight_value v small)
  unfold Relr.Elf.number Relr.Store.read
  refine congrArg _ (List.ext_getElem (by simp [eight]) fun j low _ => ?_)
  have lt : j < 8 := by simpa using low
  have := has_iff.mp has j (by simpa [eight] using lt)
  simp only at this
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by simpa [eight] using lt)] at this
  simp only [List.getElem_map,List.getElem_range]
  rw [same _ (by omega)]
  exact Option.some.inj this

theorem Has.back {b b' : List Nat} {p : Nat} (h : Has l (p,b ++ b')) : Has l (p+b.length,b') := by
  refine has_iff.mpr fun q lt => ?_
  have lt : q < b'.length := lt
  have := has_iff.mp h (b.length+q) (by simp only [List.length_append]; omega)
  simp only [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at this
  rw [Nat.add_assoc]
  exact this

/-- The relocation of an entry, as the claim reads it. -/
theorem row_at (same : Same c l) {symbol i : Nat} (fits : Fits false P n l.length) (lt : i < n) (small : symbol < 2^32)
    (has : ∀ x ∈ pieces false P symbol i, Has l x) : ∃ addend, FileRows.row c.bytes (P.relocations.offset.val+24*i) = some ⟨word P i,7,symbol,addend⟩ := by
  have room := fits.relocations
  have address := fits.got.1
  simp only [rowSize] at room
  obtain ⟨addend,wide,m⟩ : ∃ addend, addend < 2^64 ∧ ((P.relocations.offset.val+i*24,eight (word P i) ++ eight (symbol*2^32+7) ++ eight addend) : Piece) ∈ pieces false P symbol i := by
    have ahead := fits.code.1
    refine ⟨if P.mark then (match P.bound with | none => P.code.address.val+16+i*16 | some s => s.address.val+i*16+4) else 0,?_,?_⟩
    · cases P.mark
      · exact Nat.two_pow_pos 64
      · cases h : P.bound with
        | none => simp only [ite_true]; omega
        | some s => have := (fits.bound s h).1; simp only [ite_true]; omega
    · cases h : P.bound <;> simp [pieces,h,word,rowBytes,rowSize]
  have h := has _ m
  have one := number_at same h.front.front (by omega) (by unfold word; omega)
  have two := Has.back h.front
  have three := Has.back h
  simp only [eight_length,List.length_append] at two three
  have two := number_at same two (by omega) (by omega)
  have three := number_at same three (by omega) wide
  refine ⟨addend,?_⟩
  unfold FileRows.row
  rw [Nat.mul_comm 24 i,one,two,three]
  have low : (symbol*2^32+7)%2^32 = 7 := by omega
  have high : (symbol*2^32+7)/2^32 = symbol := by omega
  simp only [low,high]
  rfl

theorem place_once {ss : List Relr.Mapping.Segment} {size a n m x y : Nat} (one : Relr.Mapping.mapRange ss size a n = some x) (two : Relr.Mapping.mapRange ss size a m = some y) : x = y := by
  unfold Relr.Mapping.mapRange at one two
  cases h : ss.find? (Relr.Mapping.hit a) with
  | none => simp [h] at one
  | some s =>
    simp only [h,Option.bind_eq_bind,Option.bind_some,Option.ite_none_right_eq_some,Option.some.injEq] at one two
    exact one.2.symm.trans two.2

/-- **A call that goes to entry `i` of the PLT runs the function whose dynamic symbol the entry has**, at the first call too. The table for DT_JMPREL can go on behind the rows of the
entries, but not with a copy. -/
theorem calls {startup : Option (Nat × Nat)} (opened : File.open c.bytes startup = .ok c.file) (fits : Fits false P n l.length) (loaded : Loaded c P n l) {symbols : Nat → Nat}
    (has : ∀ i < n, ∀ x ∈ pieces false P (symbols i) i, Has l x) (small : ∀ i < n, symbols i < 2^32) {sizes : Nat} (size : c.view.tags.lookup 2 = some sizes) (whole : n*24 ≤ sizes)
    (list : c.view.tags.lookup 23 = some P.relocations.address.val) (copies : ∀ j, n ≤ j → 24*j+24 ≤ sizes → Relr.Elf.number c.bytes (P.relocations.offset.val+24*j+8) 8 % 2^32 ≠ 5)
    {i : Nat} (lt : i < n) {seen : Bool} (guarded : seen = true → features c.plan &&& 1 = 0 ∨ P.bound ≠ none) (late : c.view.eager = true ∨ c.lazily (word P i) = true)
    {k : Key} (direct : c.indirect k = false) (finds : c.finds k (symbols i) = true) : c.calls (called P i) k seen = true := by
  have entry := called_exact fits loaded lt (seen := seen) (has i lt) guarded fun _ => late
  obtain ⟨machine,_,_,jumps,t⟩ := FileRows.tables opened
  have rows_ := fits.relocations
  simp only [rowSize] at rows_
  have row (j : Nat) (lt : j < n) := row_at loaded.same fits lt (small j lt) (has j lt)
  obtain ⟨o,at_,rfl⟩ := t.calls _ _ list size (by omega)
  have there := loaded.relocations 0 (n*24) (by omega) (by omega)
  obtain rfl : o = P.relocations.offset.val := place_once at_ there
  obtain ⟨addend,mine⟩ := row i lt
  refine FileRows.calls_slot (e := ⟨word P i,7,symbols i,addend⟩) machine entry ?_ rfl direct finds
  refine FileRows.last c.file.read machine t.all ?_ (FileRows.row_in (by omega) mine)
  intro e mem
  obtain ⟨j,inside,is⟩ := FileRows.mem_rows mem
  by_cases near : j < n
  · obtain ⟨_,own⟩ := row j near
    cases own.symm.trans is
    exact (by decide : 7 ≠ 5)
  · have := copies j (by omega) inside
    unfold FileRows.row at is
    dsimp only at is
    split at is
    · cases is
    · cases is; exact this

/-- What `Loaded` asks for follows from the places of the whole sections. -/
theorem loaded_of (same : Same c l) (code : c.near P.code.address.val (16+n*16) = some P.code.offset.val) (still : c.constant P.code.address.val (16+n*16) 5 = true)
    (reach : Reaches P n P.code (16+n*16)) (bound : ∀ s, P.bound = some s → c.near s.address.val (n*16) = some s.offset.val ∧ c.constant s.address.val (n*16) 5 = true ∧ Reaches P n s (n*16))
    (got : c.near P.got.address.val (24+n*8) = some P.got.offset.val) (relocations : c.near P.relocations.address.val (n*24) = some P.relocations.offset.val)
    (few : 16+n*16 ≤ 2^31) : Loaded c P n l :=
  ⟨same,⟨fun _ _ => FileRows.near_part code,fun _ _ => FileRows.constant_part still,reach⟩,
    fun s h => ⟨fun _ _ => FileRows.near_part (bound s h).1,fun _ _ => FileRows.constant_part (bound s h).2.1,(bound s h).2.2⟩,
    fun _ _ => FileRows.near_part got,fun _ _ => FileRows.near_part relocations,few⟩

/-! ## From the writer to the claim -/

/-- The bytes of the file that the writer owns, for `n` entries. -/
def Own (P : plt.Plt) (n q : Nat) : Prop :=
  P.code.offset.val ≤ q ∧ q < P.code.offset.val+16+n*16 ∨ (∃ s, P.bound = some s ∧ s.offset.val ≤ q ∧ q < s.offset.val+n*16) ∨
    P.got.offset.val ≤ q ∧ q < P.got.offset.val+24+n*8 ∨ P.relocations.offset.val ≤ q ∧ q < P.relocations.offset.val+n*24

/-- What the dynamic section says about the PLT. Behind the relocations of the entries there can be others, but no copies. -/
structure Told (c : Case) (P : plt.Plt) (n : Nat) : Prop where
  list : c.view.tags.lookup 23 = some P.relocations.address.val
  size : ∃ sizes, c.view.tags.lookup 2 = some sizes ∧ n*24 ≤ sizes ∧
    ∀ j, n ≤ j → 24*j+24 ≤ sizes → Relr.Elf.number c.bytes (P.relocations.offset.val+24*j+8) 8 % 2^32 ≠ 5
  /-- If the loader binds functions at the first call, it finds its two words after the address of the dynamic section. -/
  late : c.view.eager = true ∨ c.view.tags.lookup 3 = some P.got.address.val ∧ c.has (P.got.address.val+8) (List.replicate 16 0) = true ∧
    ∃ s ∈ c.view.segments, s.kind = 2 ∧ s.vaddr = P.dynamic.val

/-- **After `write`, each call through the PLT reaches its function**, in every file that has these bytes in the places of the PLT. The function of entry `i` is any whose
dynamic symbol has the number that the writer got for `i`. -/
theorem delivers {I S : Type} {inst : plt.Image I} {view : I → List Nat} {call : core.ops.function.Fn S Std.Usize Std.U32} {symbols : S} {symbol : Nat → Nat}
    (stores : Stores inst view) (P : plt.Plt) (count : Std.Usize) (out : I)
    (fits : Fits false P count.val (view out).length) (apart : Apart false P count.val)
    (named : ∀ i : Std.Usize, i.val < count.val → ∃ v, call.call symbols i = ok v ∧ v.val = symbol i.val) :
    ∃ out', plt.write false inst call out P count symbols = ok out' ∧ ∀ (c : Case) (startup : Option (Nat × Nat)) (l : List Nat), File.open c.bytes startup = .ok c.file →
      l.length = (view out').length → (∀ q, Own P count.val q → l[q]? = (view out')[q]?) → Loaded c P count.val l → Told c P count.val →
      ∀ i < count.val, ∀ (k : Key) (seen : Bool), c.indirect k = false → c.finds k (symbol i) = true →
        (seen = true → features c.plan &&& 1 = 0 ∨ P.bound ≠ none) → c.calls (called P i) k seen = true := by
  obtain ⟨out',run,is⟩ := written (call := call) (symbols := symbols) (symbol := symbol) stores P count out fits named
  refine ⟨out',run,fun c startup l opened size same loaded told i lt k seen direct finds guarded => ?_⟩
  obtain ⟨long,front,rows⟩ := present fits apart symbol
  rw [← is] at long front rows
  have fits : Fits false P count.val l.length := by rw [size,long]; exact fits
  have small (i : Nat) (lt : i < count.val) : symbol i < 2^32 := by
    obtain ⟨v,_,e⟩ := named (Std.Usize.ofNatCore i (by scalar_tac)) (by simpa using lt)
    have : v.val < 2^32 := v.hBounds
    simpa [e] using this
  have keep {x : Piece} (own : ∀ q < x.2.length, Own P count.val (x.1+q)) (h : Has (view out') x) : Has l x :=
    has_iff.mpr fun q lt => (same _ (own q lt)).trans (has_iff.mp h q lt)
  have rows (i : Nat) (lt : i < count.val) : ∀ x ∈ pieces false P (symbol i) i, Has l x := by
    refine fun x m => keep (fun q lt' => ?_) (rows i lt x m)
    unfold Own
    rcases places m with ⟨a,b⟩ | ⟨s,h,a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · omega
    · exact .inr (.inl ⟨s,h,by omega,by omega⟩)
    · omega
    · simp only [rowSize] at a b; omega
  have front : ∀ x ∈ starts P, Has l x := by
    refine fun x m => keep (fun q lt' => ?_) (front x m)
    unfold Own
    simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · simp only [eight_length] at lt' ⊢; omega
    · simp only [head_length,List.length_cons,List.length_nil] at lt' ⊢; omega
  obtain ⟨sizes,all,whole,copies⟩ := told.size
  refine calls opened fits loaded rows small all whole told.list copies lt guarded ?_ direct finds
  exact told.late.imp_right fun ⟨got,empty,s,own,kind,at_⟩ => waits fits loaded lt (rows i lt) front empty own kind at_ got all whole told.list

/-! ## Indirect functions -/

/-- **A call to a stub of `.iplt` runs the indirect function of this file** whose resolver the relocation of the word names (`R_X86_64_IRELATIVE`). -/
theorem stub {endbr seen : Bool} {at_ slot : Std.U64} {b : Array Std.U8 16#usize} (run : x86_64_iplt_jump endbr at_ slot = ok b) (room : at_.val+10 < 2^64)
    (near : SystemLink.Stages.Reach (IpltJump.next endbr at_.val) slot.val) (there : SystemLink.Stages.Code c at_.val (b.val.map (·.val)))
    (guarded : seen = true → features c.plan &&& 1 = 0 ∨ endbr = true) (machine : c.view.machine = .x86) {row resolver : Nat}
    (listed : c.view.sites[slot.val]? = some ⟨slot.val,37,row,resolver⟩) {k : Key} {g i off : Nat} (indirect : c.indirect k = true) (at_k : c.place k = .inside g i off)
    (home : c.home (g,i) off = some resolver) (own : c.foreign slot.val = true) : c.calls at_.val k seen = true := by
  have entry := IpltJump.entered (seen := seen) run room near there guarded (by rw [listed,machine]; rfl)
  exact FileRows.calls_resolver machine entry listed rfl indirect at_k home own

#print axioms calls
#print axioms delivers
#print axioms stub
end PltCalls
