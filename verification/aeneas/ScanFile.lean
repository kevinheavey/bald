import ScanLoop
import ScanWalk

/-! The scan of a whole file in a static link at fixed addresses. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop bald_reloc_records
variable {σ τ : Type} [Foreign σ] [Calls σ] [bald_reloc_scan_walk.Foreign τ] [bald_reloc_scan_walk.Calls τ]

/-- The relocations before section `n`. -/
def total (rows : Nat → Relocations) (n : Nat) : Nat := ((List.range n).map fun i => count (rows i)).sum

theorem total_succ (rows : Nat → Relocations) (n : Nat) : total rows (n + 1) = total rows n + count (rows n) := by
  simp [total,List.range_succ]

theorem total_mono (rows : Nat → Relocations) {m n : Nat} (h : m ≤ n) : total rows m ≤ total rows n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_succ]; omega

/-- A scan that asks for no slot, and notes at most `n` sites. -/
def Within (n : Nat) (a b : demands.Demands) : Prop :=
  b.got = a.got ∧ b.absolute.val.length ≤ a.absolute.val.length + n ∧ noted b ≤ noted a + n

/-- What the walk calls for x86-64: the parser of `.eh_frame`, or the loop over
the relocations. Bald does not scan a section that is not loaded. -/
structure Visits (x : X86) (cx : FileCx) (rows : Nat → Relocations) (text : Nat → X86Section) (loop_ : Nat → Rows X86 Std.U8)
    (hooks : bald_reloc_scan_walk.Sections (X86 × demands.Demands)) : Prop where
  frames : ∀ (i : Std.Usize) a, ∃ b, hooks.frames (x,a) i = ok (.Ok (),(x,b)) ∧ Within (count (rows i.val)) a b
  unloaded : ∀ s i, hooks.section s i false = ok (.Ok (),s)
  loaded : ∀ (i : Std.Usize) a b head, cx.obj.sections.val[i.val]? = some head →
    scan_rows (loop_ i.val) x cx i (rows i.val) true a = ok (.Ok (),x,b) →
    head.sh_size ≠ 0#u64 ∨ b.absolute.val.length = a.absolute.val.length → hooks.section (x,a) i true = ok (.Ok (),(x,b))
  calls : ∀ i, Hooks (text i) (loop_ i)

/-- What the walk reads about a section. -/
structure Placed (cx : FileCx) (places : bald_reloc_scan_walk.bald_layout_placement.ScanTargets) (outputs : Slice Std.U64)
    (headers : Slice bald_reloc_scan_walk.bald_elf_abi.Shdr) (i : Std.Usize) (place : bald_reloc_scan_walk.bald_layout_placement.PlacementTarget) : Prop where
  get : bald_reloc_scan_walk.bald_layout_placement.ScanTargets.get places i = ok (some place)
  output : place ≠ 0#u32 → place ≠ 1#u32 → place ≠ 2#u32 → ∃ index flags,
    bald_reloc_scan_walk.bald_layout_placement.PlacementTarget.output_index place = ok index ∧ outputs.val[index.val]? = some flags
  header : ∃ h head, headers.val[i.val]? = some h ∧ cx.obj.sections.val[i.val]? = some head ∧ h.sh_flags = head.sh_flags

/-- In a static link at fixed addresses, Bald scans a file whose loaded
relocations the reference accepts without an error, and asks for no GOT slot. -/
theorem file_slots (self : X86) (fixed_ : Fixed self) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.Link.classes ⟨false,false,false,symbols,false,absolute⟩ = ok self.classes)
    (cx : FileCx) (closed : Closed cx) (pic : cx.common.pic = false) (rows : Nat → Relocations) (text : Nat → X86Section)
    (loop_ : Nat → Rows X86 Std.U8) (hooks : bald_reloc_scan_walk.Sections (X86 × demands.Demands))
    (visits : Visits self cx rows text loop_ hooks) (places : bald_reloc_scan_walk.bald_layout_placement.ScanTargets)
    (outputs : Slice Std.U64) (headers : Slice bald_reloc_scan_walk.bald_elf_abi.Shdr) (first last : Std.Usize)
    (all : core.ops.range.Range Std.Usize) (indices : bald_reloc_scan_walk.bald_layout_placement.ScanTargets.indices places = ok all)
    (range : first.val ≤ last.val ∧ last.val ≤ all.end.val)
    (placed : ∀ i : Std.Usize, first.val ≤ i.val → i.val < last.val → ∃ place, Placed cx places outputs headers i place)
    (small : last.val ≤ 2^32 ∧ ∀ i < last.val, count (rows i) < 2^32) (room : ∀ i < last.val, (text i).bytes.val.length + 32 ≤ Std.Usize.max)
    (filled : ∀ i < last.val, ∀ head, cx.obj.sections.val[i]? = some head → head.sh_size ≠ 0#u64 ∨ count (rows i) = 0)
    (accepted : ∀ i < last.val, ∀ head, cx.obj.sections.val[i]? = some head → head.sh_flags &&& 2#u64 ≠ 0#u64 →
      ∀ (k : Std.Usize) r, Relocations.get (rows i) k = ok (some r) → Row cx (text i) (rows i) k r)
    (out : demands.Demands) (space : out.absolute.val.length + total rows last.val ≤ Std.Usize.max)
    (space' : noted out + total rows last.val ≤ Std.Usize.max) :
    ∃ b, bald_reloc_scan_walk.walk hooks (self,out) places ⟨first,last⟩ outputs headers = ok (.Ok (),(self,b)) ∧ b.got = out.got := by
  suffices steps : ∀ t (i : Std.Usize), first.val ≤ i.val → i.val < last.val → (t.1 = self ∧ Within (total rows i.val) out t.2) →
      ∃ place t', bald_reloc_scan_walk.bald_layout_placement.ScanTargets.get places i = ok (some place) ∧
        Walk.Visit hooks outputs headers i place t t' ∧ t'.1 = self ∧ Within (total rows (i.val + 1)) out t'.2 by
    obtain ⟨⟨x,b⟩,run,same,got,_⟩ := Walk.walk_keeps hooks places outputs headers first last all indices range
      (fun i t => t.1 = self ∧ Within (total rows i) out t.2) steps (self,out) ⟨rfl,rfl,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    replace same : x = self := same
    subst same
    exact ⟨b,run,got⟩
  rintro ⟨x,a⟩ i low lt ⟨same,got,words,names⟩
  replace same : x = self := same
  subst same
  replace got : a.got = out.got := got
  replace words : a.absolute.val.length ≤ out.absolute.val.length + total rows i.val := words
  replace names : noted a ≤ noted out + total rows i.val := names
  have next := total_succ rows i.val
  have most := total_mono rows (show i.val + 1 ≤ last.val by omega)
  have widen {b} (h : Within (count (rows i.val)) a b) : Within (total rows (i.val + 1)) out b :=
    ⟨h.1.trans got,by have := h.2.1; omega,by have := h.2.2; omega⟩
  have stay : Within (count (rows i.val)) a a := ⟨rfl,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  obtain ⟨place,here,output,h,head,own,is,same⟩ := placed i low lt
  unfold Walk.Visit
  by_cases skipped : place = 0#u32 ∨ place = 2#u32
  · exact ⟨place,(x,a),here,by rw [ite_eq_left skipped],rfl,widen stay⟩
  by_cases frames : place = 1#u32
  · obtain ⟨b,run,within⟩ := visits.frames i a
    exact ⟨place,(x,b),here,by rw [ite_eq_right skipped,ite_eq_left frames]; exact run,rfl,widen within⟩
  obtain ⟨index,flags,ri,at_⟩ := output (fun e => skipped (.inl e)) frames (fun e => skipped (.inr e))
  suffices visited : ∃ b, hooks.section (x,a) i (decide (flags &&& h.sh_flags &&& 2#u64 ≠ 0#u64)) = ok (.Ok (),(x,b)) ∧
      Within (count (rows i.val)) a b by
    obtain ⟨b,run,within⟩ := visited
    exact ⟨place,(x,b),here,by rw [ite_eq_right skipped,ite_eq_right frames]; exact ⟨index,flags,h,ri,at_,own,run⟩,rfl,widen within⟩
  by_cases loaded : flags &&& h.sh_flags &&& 2#u64 = 0#u64
  · exact ⟨a,by rw [decide_eq_false (not_not_intro loaded)]; exact visits.unloaded _ _,stay⟩
  rw [decide_eq_true loaded]
  have alloc_ : head.sh_flags &&& 2#u64 ≠ 0#u64 := by
    intro zero
    apply loaded
    rw [same]
    have : flags &&& head.sh_flags &&& 2#u64 = flags &&& (head.sh_flags &&& 2#u64) := UScalar.eq_of_val_eq (by simp only [UScalar.val_and,Nat.and_assoc])
    rw [this,zero]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.and_zero _)
  by_cases none_ : count (rows i.val) = 0
  · obtain ⟨y,b,run,sy,sb⟩ := scan_rows_keeps (loop_ i.val) cx i (rows i.val) true head is (fun _ y b => y = x ∧ b = a)
      (fun _ _ k h => by omega) x a ⟨rfl,rfl⟩
    subst sy sb
    exact ⟨b,visits.loaded i b b head is run (.inr rfl),stay⟩
  obtain ⟨b,run,within⟩ := section_slots x fixed_ symbols absolute table (text i.val) (loop_ i.val) (visits.calls i.val) cx closed pic i (rows i.val)
    head is alloc_ ⟨by omega,small.2 i.val lt⟩ (room i.val lt) (accepted i.val lt head is alloc_) a (by omega) (by omega)
  exact ⟨b,visits.loaded i a b head is run (.inl ((filled i.val lt head is).resolve_right none_)),within⟩

#print axioms file_slots
end Scan.Static
