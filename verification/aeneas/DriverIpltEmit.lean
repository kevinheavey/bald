import IpltJump
import IpltSlots
import IpltRecords
import PltWriter
import StubReach

/-! The ordinary x86-64 arm of bald-output-synthetic::write_iplt, including IBT.
The projection below models the enumerated stub copies. The surrounding Rust loop,
its dispatch and the separation of other writers from the stub area remain external. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline bald_iplt_table bald_output_plt
open SystemLink.Stages SystemLink.Meaning PltWriter
namespace DriverIpltEmit

/-- The sections passed to the reach test, and the file position of .iplt. -/
structure Areas where
  code : bald_layout_merge_types.OutputSection
  words : bald_layout_merge_types.OutputSection
  ibt : Bool

def Areas.offset (a : Areas) : Std.Usize := UScalar.cast .Usize a.code.offset
def Areas.stubs (a : Areas) : plt.Section := ⟨a.code.addr,a.offset⟩
def Areas.slots (a : Areas) : Igot := ⟨a.words.addr,8#u64⟩

structure Fits (a : Areas) (n : Nat) : Prop where
  count : n ≤ 2^System.Platform.numBits
  offset : a.offset.val = a.code.offset.val
  code : n*16 ≤ a.code.size.val
  words : n*8 ≤ a.words.size.val
  codeTop : a.code.addr.val+a.code.size.val ≤ 2^64
  wordsTop : a.words.addr.val+a.words.size.val ≤ 2^64
  check : bald_output_plt.reach.disp32 a.code a.words = ok true

/-- Obtain the slot and encode the jump with the two translated Rust functions.
An empty result would make a failed encoding observable in the copy log. -/
def bytes (a : Areas) (i : Nat) : List Nat :=
  if hi : i < 2^System.Platform.numBits then
    if hp : a.code.addr.val+i*16 < 2^64 then
      let p := Std.U64.ofNatCore (a.code.addr.val+i*16) hp
      match (a.slots.slot (Std.Usize.ofNatCore i hi)).match with
      | .ok s =>
        match (x86_64_iplt_jump a.ibt p s).match with
        | .ok b => b.val.map (·.val)
        | _ => []
      | _ => []
    else []
  else []

def copyAt (a : Areas) (i : Nat) : Piece := (a.offset.val+i*16,bytes a i)

/-- Optional .igot initialization and static relocation copies follow each stub.
Only their footprint matters here. They may even overlap one another. -/
def emit (a : Areas) (other : Nat → List Piece) (out : List Nat) (n : Nat) : List Nat :=
  (List.range n).foldl (fun l i => (other i).foldl store (store l (copyAt a i))) out

def Separate (a : Areas) (n size : Nat) (other : Nat → List Piece) : Prop :=
  ∀ j < n, ∀ x ∈ other j, x.1+x.2.length ≤ size ∧
    (x.1+x.2.length ≤ a.offset.val ∨ a.offset.val+n*16 ≤ x.1)

variable {a : Areas} {n i : Nat}

/-- The section check implies signed reach at the actual end of each instruction. -/
theorem encoded (h : Fits a n) (lt : i < n) :
    ∃ (j : Std.Usize) (p s : Std.U64) (b : Std.Array Std.U8 16#usize),
      j.val = i ∧ p.val = a.code.addr.val+i*16 ∧ a.slots.slot j = ok s ∧
      s.val = a.words.addr.val+i*8 ∧ x86_64_iplt_jump a.ibt p s = ok b ∧
      bytes a i = b.val.map (·.val) ∧ p.val+10 < 2^64 ∧ Reach (IpltJump.next a.ibt p.val) s.val := by
  have hi := Nat.lt_of_lt_of_le lt h.count
  have hc := h.code
  have hw := h.words
  have tc := h.codeTop
  have tw := h.wordsTop
  have hp : a.code.addr.val+i*16 < 2^64 := by omega
  let j := Std.Usize.ofNatCore i hi
  let p := Std.U64.ofNatCore (a.code.addr.val+i*16) hp
  have jv : j.val = i := by simp [j]
  have pv : p.val = a.code.addr.val+i*16 := by simp [p]
  have room : p.val+10 < 2^64 := by omega
  have safe : a.slots.address.val+j.val*a.slots.word.val < 2^64 := by
    change a.words.addr.val+j.val*8 < 2^64
    omega
  obtain ⟨s,slot,sv⟩ := IpltRecords.slot_exact a.slots j safe
  change s.val = a.words.addr.val+j.val*8 at sv
  rw [jv] at sv
  obtain ⟨b,_,run,_,_⟩ := IpltJump.jump_exact a.ibt p s room
  refine ⟨j,p,s,b,jv,pv,slot,sv,run,?_,room,?_⟩
  · unfold bytes
    rw [dite_eq_left hi,dite_eq_left hp]
    simp only [j,p] at slot run
    rw [slot]
    simp [run]
  · have check := h.check
    rw [StubReach.disp32_exact] at check
    have bounds : a.code.addr.val+a.code.size.val ≤ a.words.addr.val+2^31 ∧
        a.words.addr.val+a.words.size.val < a.code.addr.val+2^31 := by simpa using check
    have front : (IpltJump.front a.ibt).length ≤ 4 := by cases a.ibt <;> decide
    unfold Reach IpltJump.next
    omega

theorem width (h : Fits a n) (lt : i < n) : (bytes a i).length = 16 := by
  obtain ⟨_,_,_,b,_,_,_,_,_,same,_⟩ := encoded h lt
  rw [same,List.length_map]
  simp

private theorem preserve {x : Piece} (ps : List Piece) (out : List Nat)
    (away : ∀ y ∈ ps, y.1+y.2.length ≤ out.length ∧ Away x y) (has : Has out x) :
    Has (ps.foldl store out) x := by
  induction ps generalizing out with
  | nil => exact has
  | cons y ys ih =>
    obtain ⟨room,apart⟩ := away y List.mem_cons_self
    refine ih (store out y) (fun z mem => ?_) (has_iff.mpr fun q lt => ?_)
    · rw [store_length room]
      exact away z (List.mem_cons_of_mem _ mem)
    · unfold Away at apart
      rw [store_get room,ite_eq_right (by omega)]
      exact has_iff.mp has q lt

theorem size_of_stores (ps : List Piece) (out : List Nat)
    (room : ∀ y ∈ ps, y.1+y.2.length ≤ out.length) :
    (ps.foldl store out).length = out.length := by
  induction ps generalizing out with
  | nil => rfl
  | cons y ys ih =>
    have size := store_length (room y List.mem_cons_self)
    exact (ih (store out y) (fun z mem => by rw [size]; exact room z (List.mem_cons_of_mem _ mem))).trans size

/-- Every copy survives the entire run, including all copies after its own. -/
theorem written (h : Fits a n) {out : List Nat} (room : a.offset.val+n*16 ≤ out.length)
    {other : Nat → List Piece} (sep : Separate a n out.length other) :
    (∀ i < n, Has (emit a other out n) (copyAt a i)) ∧
    (emit a other out n).length = out.length := by
  suffices ∀ m ≤ n, (∀ i < m, Has (emit a other out m) (copyAt a i)) ∧
      (emit a other out m).length = out.length from this n (Nat.le_refl _)
  intro m
  induction m with
  | zero => exact fun _ => ⟨by simp,rfl⟩
  | succ m ih =>
    intro le
    obtain ⟨prior,len⟩ := ih (by omega)
    have lt : m < n := le
    have fits : (copyAt a m).1+(copyAt a m).2.length ≤ (emit a other out m).length := by
      simp only [copyAt,width h lt,len]
      omega
    have size := (store_length fits).trans len
    have step : emit a other out (m+1) =
        (other m).foldl store (store (emit a other out m) (copyAt a m)) := by
      simp [emit,List.range_succ]
    rw [step]
    refine ⟨?_,(size_of_stores _ _ (fun y mem => by rw [size]; exact (sep m lt y mem).1)).trans size⟩
    intro j before
    have w := width h (show j < n by omega)
    refine preserve _ _ (fun y mem => ?_) ?_
    · obtain ⟨bound,apart⟩ := sep m lt y mem
      rw [size]
      refine ⟨bound,?_⟩
      simp only [Away,copyAt,w]
      omega
    · rcases Nat.eq_or_lt_of_le (show j ≤ m by omega) with rfl | prev
      · refine has_iff.mpr fun q low => ?_
        rw [store_get fits,ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left]
      · refine has_iff.mpr fun q low => ?_
        rw [store_get fits,ite_eq_right ?_]
        · exact has_iff.mp (prior j prev) q low
        simp only [copyAt,w] at low
        simp only [copyAt]
        omega

/-- Lookup in Bald's numbered table identifies the word decoded by the whole-link
claim from the final file. Resolver values do not affect the stub bytes. -/
theorem entry {t : IpltTable} {k : bald_got_key.GotTarget} {resolvers : List Std.U64}
    (numbered : IpltSlots.Numbered t) (found : IpltSlots.slot t k = some i)
    (count : resolvers.length = t.keys.val.length) (h : Fits a resolvers.length)
    {out : List Nat} (room : a.offset.val+resolvers.length*16 ≤ out.length)
    {other : Nat → List Piece} (sep : Separate a resolvers.length out.length other)
    {c : Case} (same : Same c (emit a other out resolvers.length))
    (mapped : Mapped c a.stubs (resolvers.length*16)) (fixed : Fixed c a.stubs (resolvers.length*16))
    {seen : Bool} (guarded : seen = true → SystemLink.features c.plan &&& 1 = 0 ∨ a.ibt = true)
    (filled : ((c.view.sites[a.words.addr.val+i*8]?).any fun e => c.view.machine.request e.code == some .jump) = false) :
    c.entry (a.code.addr.val+i*16) seen = some (a.words.addr.val+i*8) := by
  have lt : i < resolvers.length := by
    rw [count]
    exact (List.getElem?_eq_some_iff.mp ((numbered.place k i).mp found)).1
  obtain ⟨_,p,s,b,_,pv,_,sv,run,eq,top,near⟩ := encoded h lt
  obtain ⟨all,len⟩ := written h room sep
  have code := code_of (k := i*16) (b := bytes a i) same mapped fixed
    (by rw [width h lt]; omega) (by rw [len]; exact room) (all i lt)
  change Code c (a.code.addr.val+i*16) (bytes a i) at code
  rw [← pv,eq] at code
  rw [← sv] at filled
  rw [← pv,← sv]
  exact IpltJump.entered run top near code guarded filled

#print axioms encoded
#print axioms width
#print axioms written
#print axioms entry
end DriverIpltEmit
