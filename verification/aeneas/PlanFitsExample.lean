import PlanFits

/-! **The assumptions of `section_fits` can hold together.** A section of four bytes at 2 in the input and at 4 in the output. A relocation writes its second byte, another
one its third to the value that it had, and an edit changed the last one. The planner calls the translated `compare_output`. That it plans a copy is not proved but run (`#guard`). -/
open Aeneas Aeneas.Std Result WindowGaps bald_input_cache_patch_plan bald_input_cache_patch
open PatchedLink (Piece)
namespace PlanFitsExample

/-- The planner's form of an answer. -/
def answer : bald_input_patch_compare.Comparison → bald_input_cache_patch_plan.bald_input_patch_compare.Comparison
  | .Unchanged => .Unchanged | .Changed => .Changed
  | .Gaps v => .Gaps (PlanFits.each (fun c => ⟨c.input_start,c.input_end,c.output_start⟩) v)

theorem answered (x) : PlanFits.C.ofAnswer (answer x) = x := by
  cases x with
  | Gaps v =>
    simp only [answer,PlanFits.C.ofAnswer,bald_input_patch_compare.Comparison.Gaps.injEq]
    apply alloc.vec.Vec.ext; simp [PlanFits.each,PlanFits.C.ofCopy,Function.comp_def]
  | _ => rfl

theorem room {T : Type} (l : List T) (h : l.length ≤ 12) : l.length ≤ Std.Usize.max := by scalar_tac
def vec {T : Type} (l : List T) (h : l.length ≤ 12 := by simp) : alloc.vec.Vec T := .from l (room _ h)

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
/-- The planner asks where the cache holds the hashes of the section, and for the comparison. It asks for nothing else here. -/
instance calls : Calls Unit where
  function0 _ _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ := fail .panic
  function4 _ _ := fail .panic
  function5 _ := fail .panic
  function6 _ _ := fail .panic
  function7 _ := fail .panic
  function8 _ _ _ := fail .panic
  function9 _ _ _ := fail .panic
  function10 _ _ _ := fail .panic
  function11 _ := fail .panic
  function12 _ := fail .panic
  function13 _ _ := fail .panic
  function14 _ := fail .panic
  function15 _ _ := ok (some ⟨none,none⟩)
  function16 _ _ := fail .panic
  function17 _ _ := fail .panic
  function18 _ := fail .panic
  function19 _ _ := fail .panic
  function20 _ _ _ := fail .panic
  function21 _ _ _ := fail .panic
  function22 _ := fail .panic
  function23 v sec data place dels output := do
    let x ← bald_input_patch_compare.compare_output (PlanFits.C.ofView v) (PlanFits.C.ofSec sec) data place dels output
    ok (answer x)
  function24 _ _ _ _ := fail .panic
  function25 _ _ := fail .panic
  function26 _ _ := fail .panic
  function27 _ := fail .panic
  function28 _ := fail .panic
  function29 _ := fail .panic
  function30 _ _ := fail .panic
  function31 _ := fail .panic
  function32 _ := fail .panic

theorem called : @PlanFits.Called Unit _ calls := by
  intro v sec data place dels output x run
  change (do
    let x ← bald_input_patch_compare.compare_output (PlanFits.C.ofView v) (PlanFits.C.ofSec sec) data place dels output
    ok (answer x)) = ok x at run
  obtain ⟨y,e,run⟩ := PlanSections.got run
  obtain rfl := ok_injective run
  rw [e,answered]

def list (l : List Std.U8) (h : l.length ≤ 12 := by simp) : Slice Std.U8 := .from l (room _ h)
def data : Slice Std.U8 := list [0#u8,0#u8,1#u8,0#u8,3#u8,5#u8]
/-- The old file: the relocation left 9. -/
def output : Slice Std.U8 := list [0#u8,0#u8,0#u8,0#u8,1#u8,9#u8,3#u8,4#u8,0#u8,0#u8]
def p : Piece Std.U8 := ⟨4,[1#u8,0#u8,3#u8,4#u8],8,fun k => if k = 1 then some 9#u8 else none⟩
def q : Piece Std.U8 := ⟨4,[1#u8,0#u8,3#u8,5#u8],8,fun k => if k = 1 then some 9#u8 else none⟩
def sec : bald_input_fingerprint.SecFp := 
  { sechash := 7#u64, winhash := 1#u64, eligible := true, pad := true, executable := false, body := ⟨2#usize,4#usize⟩, rela := none, alloc := true,
    relocated := false, check := .Output }
def pb : bald_input_cache_fingerprint.PatchBlobView (σ := Unit) :=
  { window_proofs := (), aggregate_hash := 0#u64, branch_hash := 5#u64, tls_shape := 0#u64, notes := 0#u64, arch := .X86_64, shdr_hash := 0#u64, strtab_hash := 0#u64,
    incremental := true, has_dynsym := false, symtab_idx := none, masked_symtab_hash := 0#u64, out_symtab_off := 0#u64, out_dynsym_off := 0#u64, dynsym_slots := ⟨[]⟩,
    eh_struct_hash := 0#u64, eh_shndx := none, fdes := vec [], sym_sizes := vec [], sym_size_off := 0#usize, sym_slots := ⟨[]⟩, flags := .from [3#u8] (room _ (by simp)),
    sizes := vec [4#u32], sizes_off := 0#usize, sechash_off := 0#usize, winhash_off := 0#usize, sechash := vec [6#u64], sechash_slot := vec [], winhash := vec [1#u64],
    window_slot := vec [], rela_snap := vec [], jobs := ⟨[((3#u32 : Std.U32),(4#u64,4#u64))]⟩, deletions := ⟨[]⟩, blob := list [] }
def old : Previous := { check := .Output, flags := 3#u8, size := 4#u32, sechash := 6#u64, winhash := 1#u64 }
def windows : bald_input_patch_spans.union.WindowUnion := .Explicit (vec [⟨1#usize,2#usize⟩,⟨2#usize,3#usize⟩])

def fresh : bald_input_fingerprint.Fingerprint :=
  { arch := .X86_64, size_relocations := false, branch_hash := 0#u64, shdr_hash := 0#u64, strtab_hash := 0#u64, masked_symtab_hash := 0#u64,
    symtab_idx := none, sym_sizes := vec [], eh := none, secs := vec [], patch_windows := none, window_proofs := vec [], rela_target := vec [none],
    aggregate_hash := 0#u64, tls_shape := 0#u64, notes := 0#u64 }

/-- The planner copies the section, but for the window: only one gap differs. -/
def run := (@planned_section Unit _ calls (pb,fresh,data,output) (0#usize,(3#u32 : Std.U32),sec,.Output) windows 100#usize true (vec [])).match
#guard match run with
  | .ok (some .Kept,parts) => parts.val.map (fun x => x.output.map fun o => (o.out_off.map (·.val),o.size.val,o.src_off.val,match o.mode with
      | .Gaps v _ => v.val.map fun c => (c.input_start.val,c.input_end.val,c.output_start.val) | _ => [])) == [some (some 4,4,2,[(3,4,3)])]
  | _ => false

theorem recalls : @PlanMeant.Recalls Unit _ pb data output 0#usize (3#u32 : Std.U32) sec windows old [(1,2),(2,3)] p q := by
  refine ⟨rfl,rfl,by decide,by simp [q,sec,data,list],by simp [sec,data,list],?_,?_,rfl,?_,?_,?_,?_,?_⟩
  · simp [PlanParts.deleted,pb,std.collections.hash.map.HashMap.get,std.collections.hash.map.search]
  · intro off size e
    have : PlanStep.job pb (3#u32 : Std.U32) = ok (some (4#u64,4#u64)) := by
      simp [PlanStep.job,pb,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,
        bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ok_injective (this.symm.trans e)))
    exact ⟨rfl,rfl⟩
  · intro k lt
    change k < 4 at lt
    interval_cases k <;> rfl
  · refine ⟨_,rfl,⟨_,rfl,rfl⟩,fun i => ?_⟩
    rcases i_ : i.val with _ | _ | n
    · exact ⟨some ⟨1#usize,2#usize⟩,by simp [bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied,i_,vec,alloc.vec.Vec.deref],rfl⟩
    · exact ⟨some ⟨2#usize,3#usize⟩,by simp [bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied,i_,vec,alloc.vec.Vec.deref],rfl⟩
    · exact ⟨none,by simp [bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied,i_,vec,alloc.vec.Vec.deref],by simp⟩
  · intro k some_
    have : k = 1 := by by_contra no; simp [q,no] at some_
    exact ⟨(1,2),by simp,by simp [this]⟩
  · intro _ _
    refine ⟨rfl,fun k ⟨w,m,lo,hi⟩ => ?_⟩
    simp at m
    have : k = 1 ∨ k = 2 := by rcases m with rfl | rfl <;> simp at lo hi <;> omega
    rcases this with rfl | rfl <;> rfl
  · intro _ same
    simp [sec,old] at same

/-- So a plan that copies the section fits the new link. -/
theorem fits {τ : Type} [bald_output_patch_validate.Foreign τ] [bald_output_patch_validate.Calls τ] (file : PlanFiles.File (σ := τ))
    (own : ∀ d, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok d → d = data)
    {fp i seen kind made} (asked : @PlanStep.Asked Unit _ calls pb fp data output i (3#u32 : Std.U32) sec windows seen kind)
    (good : @PlanStep.Planned.Good Unit _ calls pb fp data output i (3#u32 : Std.U32) sec windows 100#usize true old seen kind made .Kept) {map : Slice Std.U8} :
    ∃ part o, made = [part] ∧ part.output = some o ∧ PlanWhole.Covers (PlanFits.image output) map (file,PlanFits.V.ofPart o) [(p,q)] :=
  (@PlanFits.section_fits Unit _ calls τ _ _ pb fp data output map i _ sec windows 100#usize true old seen kind [(1,2),(2,3)] p q _ _ file own called
    (by obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩ := recalls; exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩) (by refine ⟨?_,?_,?_⟩ <;> simp [Ordered,sec]) asked good).2.1 rfl

#print axioms fits

end PlanFitsExample
