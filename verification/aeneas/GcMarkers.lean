import GcRings
import MarkerUses

/-! Stage 82: the sections that refer to a marker such as `__start_x`, as `Referred` wants them. -/
namespace BaldStage
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
open bald_gc_closure (GcGraphView)
open GraphEdges ScanSection
variable {σ : Type} [bald_output_apply_types.Foreign σ] {τ : Type} [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ]

/-- The markers of one file. `call` gives a symbol the number of the marker that it stands for, as `markOf` does. -/
structure Called (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ) (names : List (List Nat)) (file : Nat) (f : FileInfo) (obj : GcFile τ)
    (call : Nat → Option Nat) : Prop where
  globals : ∀ sym y, f.symbols[sym]? = some y → (y.binding ≠ 0 ↔ obj.first_global.val ≤ sym)
  /-- The link defines `__start_x` if there is a section `x`. -/
  opens : ∀ sym y g x stop, f.symbols[sym]? = some y → y.binding ≠ 0 → Edited.base y.name = Edited.base (SectionBounds.spelling x stop) →
    b.of us file sym = some g → Open g.def → sectionIdentifier x = true → (∃ n old' f' s', Shows raw n old' f' s' x ∧ b.dropped n.1 n.2 ≠ true) →
      ∃ k : Nat, call sym = some k ∧ names[k]? = some x
  names : ∀ (sym : Nat) y k, f.symbols[sym]? = some y → call sym = some k →
    ∃ (x : List Nat) (stop : Bool), names[k]? = some x ∧ Edited.base y.name = Edited.base (SectionBounds.spelling x stop)

/-- The list of the referrers has those of each file, which [uses_exact](MarkerUses.lean) gives. -/
structure Referrers (τ : Type) [bald_gc_closure.Foreign τ] [bald_gc_closure.Calls τ] (raw : List ByteArray) (us : List (Parsed σ)) (b : Binding σ)
    (graph : GcGraphView) (names : List (List Nat)) (referrers : List (GcSection × Nat)) : Prop where
  files : ∀ file : GcFileId, file.val < graph.files.val.length → ∃ old f, Holds raw file.val old f ∧
    ∃ (obj : GcFile τ) (goes : Nat → Option GcSection) (rows : List (Set Nat)) (fin : Findings) (call : Nat → Option Nat),
      Tabled1 raw us b graph file old f obj goes rows fin ∧ Called raw us b names file.val f obj call ∧
      ∀ (a : GcSection) (k : Nat), a.file = file → ((a,k) ∈ referrers ↔ a.section.val < f.sections.size ∧
        ∃ w ∈ rowOf rows fin a.section.val, 2^31 ≤ w ∧ call (w - 2^31) = some k)
  inside : ∀ (a : GcSection) (k : Nat), (a,k) ∈ referrers → a.file.val < graph.files.val.length
  count : graph.files.val.length = raw.length
  few : raw.length < 2^32

variable {raw : List ByteArray} {us : List (Parsed σ)} {b : Binding σ} {graph : GcGraphView} {names : List (List Nat)}
  {referrers : List (GcSection × Nat)}

omit [bald_gc_closure.Calls τ] in
private theorem global_word {obj : GcFile τ} {sym : Nat} (inside : sym < obj.symbols.val.length) (global : obj.first_global.val ≤ sym) :
    SymbolEdge.target obj sym = some (2^31 + sym) := by
  unfold SymbolEdge.target
  rw [ite_eq_right (Nat.not_le_of_lt inside),ite_eq_left global]

theorem Referrers.referred (h : Referrers τ raw us b graph names referrers) (fixed : Fixed raw) {targets : List (List GcSection)}
    (picks : ∀ (k : Nat) (x : List Nat), names[k]? = some x → ∃ T : List GcSection, targets[k]? = some T ∧
      ∀ n old f s, Shows raw n old f s x → b.dropped n.1 n.2 ≠ true → ∃ t ∈ T, spot t = n)
    (picked : ∀ (k : Nat) (x : List Nat) (T : List GcSection), names[k]? = some x → targets[k]? = some T → ∀ t ∈ T,
      ∃ old f s, Shows raw (spot t) old f s x ∧ Edited.lasting s = true) : Referred raw us b names targets referrers := by
  refine ⟨?_,?_,picks,picked⟩
  · intro file old f q s sym y g x stop holds mq rel ms info on plain bare mem some_ row global spelled bound open_ word shown
    have here := (List.getElem?_eq_some_iff.mp holds.1).choose
    have few := h.few
    obtain ⟨fi,rfl⟩ : ∃ x : GcFileId, x.val = file := ⟨⟨BitVec.ofNat 32 file⟩,Nat.mod_eq_of_lt (by omega)⟩
    obtain ⟨old',f',holds',obj,goes,rows,fin,call,tab,called,all⟩ := h.files fi (by rw [h.count]; exact here)
    obtain ⟨rfl,rfl⟩ := holds.same holds'
    have low := numbered holds.2 ms
    obtain ⟨sec,is⟩ : ∃ sec : bald_gc_closure.bald_input_types.SectionId, sec.val = s.index :=
      ⟨(⟨BitVec.ofNat 32 s.index⟩ : Aeneas.Std.U32),Nat.mod_eq_of_lt (by omega)⟩
    have target := global_word (obj := obj) (sym := sym) (by rw [tab.agrees.symbols]; exact (Array.getElem?_eq_some_iff.mp row).choose)
      ((called.globals sym y row).mp global)
    obtain ⟨k,number,name_⟩ := called.opens sym y g x stop row global spelled bound open_ word shown
    have noted := tab.noted holds.2 mq rel ms info on plain bare mem some_ target
    refine ⟨⟨fi,sec⟩,k,by rw [spot,is],name_,(all ⟨fi,sec⟩ k rfl).mpr ⟨by rw [is]; exact low.1,_,by rw [is]; exact noted,by omega,?_⟩⟩
    rw [Nat.add_sub_cancel_left]; exact number
  · intro a k mem
    obtain ⟨old,f,holds,obj,goes,rows,fin,call,tab,called,all⟩ := h.files a.file (h.inside a k mem)
    obtain ⟨inside,w,mw,high,number⟩ := (all a k rfl).mp mem
    obtain ⟨known,s,q,sym,y,_,ms,index,mq,rel,info,on,plain,used,some_,row,target⟩ := tab.source holds.2 inside mw
    obtain ⟨global,again⟩ := known high
    -- The word names this symbol.
    have same : w = 2^31 + sym := by
      have := (Array.getElem?_eq_some_iff.mp row).choose
      by_cases g : obj.first_global.val ≤ sym
      · exact Option.some.inj (target.symm.trans (global_word (by rw [tab.agrees.symbols]; exact this) g))
      · unfold SymbolEdge.target at target
        rw [ite_eq_right (by rw [tab.agrees.symbols]; omega),ite_eq_right g] at target
        have := tab.agrees.sound.sections sym w target
        omega
    have sym_ : w - 2^31 = sym := by omega
    rw [sym_] at number global
    obtain ⟨x,stop,name_,spelled⟩ := called.names sym y k row number
    exact ⟨x,name_,a.file.val,old,f,q,s,sym,y,stop,holds,mq,rel,ms,fixed _ _ _ holds q mq rel s ms info on,info,Edited.followed_of_scanned on,plain,
      used,some_,row,(called.globals sym y row).mpr global,spelled,by rw [spot,index]⟩

#print axioms Referrers.referred
end BaldStage
