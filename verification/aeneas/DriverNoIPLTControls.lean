import DriverNoIPLT
import DriverScanSeedsControls
import SharesWitness
import LayoutWitness

/-! Positive and rejection controls on translated calls. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverNoIPLT.Controls
open IfuncOrigins.Example IfuncSlots.Example
open LayoutWitness.Example (nothing)
open bald_layout_dyn.bald_layout_dyn_got
set_option maxHeartbeats 1000000

open DriverScanSeeds DriverScanSeeds.Controls in
/-- The two PC32 fields with an intervening NONE from the scanner
controls leave a demand record that can actually be finished. -/
theorem pc32 {φ : Type} [bald_reloc_scan_loop.Foreign φ] (c : Copies φ) :
    ∃ x s, start input = ok x ∧
      (do
        let (_,_,d) ← bald_reloc_scan_x86_64.bald_reloc_scan_loop.scan_sections
          (_root_.Scan.Static.target (σ := ScanHeardWitness.Toy)) x (context input)
          input.places ⟨1#usize,2#usize⟩ fresh
        bald_reloc_scan_loop.demands.Demands.finish (c.pack d)) = ok s ∧
      Ordinary (c.publish s) ∧
      ∃ t, Calls files led input.common.global_flags
        (.from [c.publish s] (by simp; scalar_tac)) nothing ⟨false,false⟩ false false false false
        t (none,nothing) ∧ t.keys.val = [] := by
  obtain ⟨x,init,_,scan⟩ := positive
  obtain ⟨s,done_,no⟩ := finished c fresh (by simp [ScanRepeats.Half,fresh]) (by simp [fresh]) rfl
  refine ⟨x,s,init,by simp only [scan,bind_ok,uncurry,done_],no,?_⟩
  apply configured
  simpa using no

def pair : Slice Scan := .from [silent,silent] (by simp; scalar_tac)

theorem two (flags : Slice Std.U8) :
    ∃ t, Calls files led flags pair nothing ⟨false,false⟩ false false false false t (none,nothing) ∧
      t.keys.val = [] := by
  apply configured
  simp [pair,Ordinary,silent]

theorem rejectFields : ¬ Ordinary caller ∧
    ¬ Ordinary {silent with canonical_ifuncs := taker.canonical_ifuncs} := by
  simp [Ordinary,caller,silent,taker]

def request : Slice Scan := .from [caller] (by simp; scalar_tac)

/-- An ordinary global call changed to one real IFUNC demand forces
a slot. Even after crossing crates it cannot take the early return. -/
theorem rejected (flags : Slice Std.U8) :
    ∃ best flags' t own, bald_layout_ifunc_aliases.stubs.gather request (files,led) gnu flags initial ⟨[]⟩ =
      ok (some best,flags',t,own) ∧ (table t).keys.val.length = 1 ∧
      ∀ out, configure_ifunc_sections nothing (table t) ⟨false,false⟩ .X86_64
        (false,false) false false false false ≠ ok (none,out) := by
  obtain ⟨best,flags',t,own,run,h⟩ := IfuncSlots.link_gathers led led_right files request gnu flags
    place (by simp [IfuncSlots.total,request,caller]) (by
      simp only [request,Slice.from_val,List.mem_singleton]
      rintro _ rfl k m
      obtain rfl : k = g := by simpa [caller] using m
      exact place_g.trans (by simp [place])) (by simp [request,IfuncSlots.direct,caller,silent])
  obtain ⟨_,shared⟩ := h.shares
  obtain ⟨i,atSlot⟩ := Option.ne_none_iff_exists'.mp
    (h.all caller (by simp [request]) g (by simp [caller]))
  obtain ⟨j,atKey,_⟩ := shared.stubs.right _ _ atSlot
  have nonempty : t.keys.val ≠ [] := by intro e; simp [e] at atKey
  have pos := List.length_pos_of_ne_nil nonempty
  have bound := h.size
  simp [IfuncSlots.total,request,caller] at bound
  have len : (table t).keys.val.length = 1 := by rw [transfer,List.length_map]; omega
  refine ⟨best,flags',t,own,run,len,?_⟩
  intro out no
  have nil := ((GotSizes.ifunc_sections LayoutWitness.Example.mode LayoutWitness.Example.names
    (by simp [nothing]) (table t) (by rw [len]; decide) _ _ _ _ _ _ _ _ no).1 rfl).2
  simp [nil] at len

/-- The same table that rejected None really produces Some. On this
route only the length of its key vector is used by the layout code. -/
theorem present (flags : Slice Std.U8) :
    ∃ best flags' t own s out, bald_layout_ifunc_aliases.stubs.gather request
      (files,led) gnu flags initial ⟨[]⟩ = ok (some best,flags',t,own) ∧
      configure_ifunc_sections nothing (table t) ⟨false,false⟩ .X86_64 (false,false)
        false false false false = ok (some s,out) ∧
      (Option.map sections (some s)).isSome = true := by
  obtain ⟨best,flags',t,own,gathered,len,_⟩ := rejected flags
  obtain ⟨s,out,call,_⟩ := LayoutWitness.ifunc_holds
  refine ⟨best,flags',t,own,s,out,gathered,?_,rfl⟩
  have size : (table t).keys.len = LayoutWitness.Example.iplt.keys.len := by
    apply UScalar.eq_of_val_eq
    simpa [LayoutWitness.Example.iplt] using len
  have test : (table t).keys.is_empty = LayoutWitness.Example.iplt.keys.is_empty := by
    simp [alloc.vec.Vec.is_empty,LayoutWitness.Example.iplt,len]
  unfold configure_ifunc_sections at call ⊢
  simp only [uncurry,Bool.false_eq_true,ite_false] at call ⊢
  rw [size,test]
  exact call

#print axioms DriverScanSeeds.Controls.positive
#print axioms pc32
#print axioms two
#print axioms rejectFields
#print axioms rejected
#print axioms present
end LinkReference.Equivalence.DriverNoIPLT.Controls
