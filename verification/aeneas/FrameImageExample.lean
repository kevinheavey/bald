import Evaluate
import FrameFieldStore
import FrameTable

/-! The unwind section that Bald writes for one function: a header at 0x2000, the description at 0x2018 for the 16 bytes of code at 0x1000, and the search table at 0x2040. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference LinkReference.Frames
open bald_output_eh_reloc
namespace FrameImageExample
open FrameImage

/-- What the inputs say of the function. -/
def live : Live := ⟨⟨0x1000,16⟩,[0,0,0,0,0,0,0,0]⟩
def input : Slice Std.U8 := .from [20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)
/-- The header with `zR` that compilers write. -/
def records : List Std.U8 := Cfi.cie.map fun n => ⟨BitVec.ofNat 8 n⟩
def groups : List Group := [⟨Cfi.cie,[live]⟩]
def table : Slice (Std.U64 × Std.U64) := .from [(0x1000#u64,0x2018#u64)] (by simp; scalar_tac)

/-- The table that Bald writes is one that the unwinder reads. -/
theorem tabled_example (par : bald_par.Par) : ∃ r, bald_eh_frame_hdr.write false false par (.from (List.replicate 20 0#u8) (by simp; scalar_tac)) 0x2040#u64 0x2000#u64 table 1#u32 = ok (.Ok (),r) ∧
    r.val.length = 20 ∧ ∀ b p, FrameIndexed.Has b p r.val → SystemLink.Unwind.Tabled b p 0x2040 0x2000 [(0x1000,0x2018)] := by
  obtain ⟨r,go,size,all⟩ := FrameTable.tabled par (.from (List.replicate 20 0#u8) (by simp; scalar_tac)) 0x2040#u64 0x2000#u64 table 1#u32 (by simp [table]) rfl (by decide) (by unfold SystemLink.Unwind.Reaches; decide)
    (by simp only [FrameTable.rows,table,Slice.from_val,List.map_cons,List.map_nil,List.mem_singleton,forall_eq]; unfold SystemLink.Unwind.Reaches; decide)
  exact ⟨r,go,size,all⟩

/-- The relocation of the code address, at 32 in the input's section, whose description starts at 24. -/
run_def spot : position 32#u64 24#u64 4#usize 24#usize
run_def stores : EhReloc.Pc32.store 8#usize 0x1000#u64 0#i64 0x2020#u64 false
run_def back : cie_pointer 0x2018#u64 0x2000#u64

/-- The distance from 0x2020 to the code fits its field, which is at 8 in the description (`store_exact`). -/
theorem store_example : ∃ s, EhReloc.Pc32.store 8#usize 0x1000#u64 0#i64 0x2020#u64 false = ok (some s) ∧ ∃ v : List Std.U8, v.length = 4 ∧ Stub.unsigned v = 0xffffefe0 ∧
    ∀ out, FrameStores.put false (FrameFieldStore.same s) out = out.setSlice! 8 v := by
  obtain ⟨r,go,none_,some_⟩ := FrameFieldStore.store_exact .Pc32 .signed true rfl 8#usize 0x1000#u64 0#i64 0x2020#u64
  cases r with
  | none =>
    have := none_.mp rfl
    exact absurd (by decide) this
  | some s =>
    obtain ⟨_,v,size,is,put⟩ := some_ s rfl
    exact ⟨s,go,v,size,is.trans (by decide),put⟩

def answers (w : Unit) (i : Std.Usize) (_ : Slice Std.U8) : Result (core.result.Result _root_.bald_eh_frame_runs.stores.Store Empty × Unit) :=
  if i.val = 0 then do
    let s ← EhReloc.Pc32.store 8#usize 0x1000#u64 0#i64 0x2020#u64 false
    match s with
    | some s => ok (.Ok (FrameFieldStore.same s),w)
    | none => fail .panic
  else ok (.Ok .Nothing,w)

/-- **The writer copies the description and fills in both of its pointers** (`wrote`). -/
theorem code : FrameFieldStore.Code (⟨answers⟩ : _root_.bald_eh_frame_runs.stores.Relocate Unit Empty) (fun _ => True) 0 1 0 24#u64 24#usize 0x1000#u64 0x2018#u64 0#i64 (fun _ => False) := by
  intro i w out lt _ _
  obtain ⟨s,go,_⟩ := store_example
  have zero : i.val = 0 := Nat.lt_one_iff.mp lt
  refine ⟨.Ok (FrameFieldStore.same s),w,by simp only [answers,zero,ite_true,go,bind_ok],(fun _ h => by cases h),fun t is => ⟨trivial,?_⟩⟩
  cases is
  rw [ite_eq_left zero]
  exact ⟨32#u64,0x2020#u64,8#usize,s,rfl,spot_run,rfl,go,rfl⟩

theorem wrote_example : ∃ (b : Std.U32) (w' : Unit) (out' done_ : Slice Std.U8), cie_pointer 0x2018#u64 0x2000#u64 = ok (some b) ∧
    _root_.bald_eh_frame_runs.stores.relocate false ⟨answers⟩ () 0#usize 1#usize input none input = ok (.Ok (),w',out') ∧
    _root_.bald_eh_frame_runs.stores.link false out' b = ok done_ ∧ done_.val.length = 24 ∧ Wrote 0x2000 0 24 live done_.val := by
  obtain ⟨b,points⟩ : ∃ b, cie_pointer 0x2018#u64 0x2000#u64 = ok (some b) := ⟨_,back_run⟩
  obtain ⟨is,all⟩ := FrameFieldStore.wrote (frames := 0x2000) (origin := 0) (off := 24) (r := live) input ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩ rfl rfl (by decide) (by decide)
    (first := 0#usize) (last := 1#usize) (by decide) (by decide) (by decide) code points
  obtain ⟨q,w',out',go,size,bad,good⟩ := all input () rfl trivial
  cases q with
  | Err e => exact (bad e rfl).elim
  | Ok u =>
    obtain ⟨_,done_,linked,bytes,_⟩ := good rfl
    refine ⟨b,w',out',done_,points,go,linked,?_,by rw [bytes]; exact is⟩
    rw [bytes]
    simp [FrameFieldStore.made,input]

/-- A relocation without a meaning leaves the bytes of the input (`copied`). -/
theorem copied_example : ∃ w' out', _root_.bald_eh_frame_runs.stores.relocate false ⟨fun (w : Unit) _ _ => ok (.Ok .Nothing,w)⟩ () 0#usize 1#usize input none
    (.from (List.replicate 24 9#u8) (by simp; scalar_tac)) = ok ((.Ok () : core.result.Result Unit Empty),w',out') ∧ out'.val = input.val := by
  obtain ⟨q,w',out',go,_,bad,good⟩ := FrameFieldStore.copied (inst := (⟨fun (w : Unit) _ _ => ok (.Ok .Nothing,w)⟩ : _root_.bald_eh_frame_runs.stores.Relocate Unit Empty)) (Inv := fun _ => True) (first := 0#usize)
    (last := 1#usize) (record := 0#u64) (symbol := 0#u64) (fde := 0#u64) (addend := 0#i64) (Bad := fun _ => False) input (by decide)
    (fun i w _ lt _ _ => ⟨_,w,rfl,(fun _ h => by cases h),fun s h => ⟨trivial,by cases h; rw [ite_eq_right (Nat.ne_of_lt lt)]⟩⟩) (.from (List.replicate 24 9#u8) (by simp; scalar_tac)) ()
    (by simp [input]) trivial
  cases q with
  | Err e => exact (bad e rfl).elim
  | Ok u => exact ⟨w',out',go,(good rfl).2⟩

abbrev pieces : List Piece := [.cie Cfi.cie,.fde Cfi.cie 0 live]

/-- The body of the section: the header, and the description that `wrote_example` gives. -/
theorem body : ∃ d : List Std.U8, (records ++ d).length = 48 ∧ Placed 0x2000 0 pieces (records ++ d) ∧ Groups 0x2000 0 groups (records ++ d) := by
  obtain ⟨_,_,_,done_,_,_,_,size,is⟩ := wrote_example
  have head : records.map (·.val) = Cfi.cie := by decide +kernel
  have long_ : records.length = 24 := by decide +kernel
  refine ⟨done_.val,by rw [List.length_append,long_,size],⟨records,done_.val,rfl,⟨done_.val,[],by simp,rfl,is⟩,head⟩,?_⟩
  exact ⟨records,done_.val,[],by simp,head,⟨done_.val,[],by simp,by rw [long_]; exact is,rfl⟩,rfl⟩

/-- What the Lean linker writes for the same function, once at these addresses, and once at others. -/
def encoded (base file index : Nat) : Encoded := match encodeGroups base file groups (some index) with | .ok e => e | .error _ => {}
theorem encodes : encodeGroups 0x2000 0x100 groups (some 0x2040) = .ok (encoded 0x2000 0x100 0x2040) ∧ encodeGroups 0x3000 0x500 groups (some 0x3040) = .ok (encoded 0x3000 0x500 0x3040) := by
  have good : (match encodeGroups 0x2000 0x100 groups (some 0x2040) with | .ok _ => true | .error _ => false) = true ∧
    (match encodeGroups 0x3000 0x500 groups (some 0x3040) with | .ok _ => true | .error _ => false) = true := by decide +kernel
  unfold encoded
  constructor
  · cases h : encodeGroups 0x2000 0x100 groups (some 0x2040) with
    | ok => rfl
    | error => rw [h] at good; cases good.1
  · cases h : encodeGroups 0x3000 0x500 groups (some 0x3040) with
    | ok => rfl
    | error => rw [h] at good; cases good.2

theorem distances : (∃ v, relative 0x2000 0x2044 = .ok v) ∧ (∃ v, relative 0x1000 0x2040 = .ok v) ∧ (∃ v, relative 0x2018 0x2040 = .ok v) ∧ ∃ v, relative 0x1000 0x2020 = .ok v :=
  ⟨⟨0xffffffbc,by decide +kernel⟩,⟨0xffffefc0,by decide +kernel⟩,⟨0xffffffd8,by decide +kernel⟩,⟨0xffffefe0,by decide +kernel⟩⟩

/-- **Bald's section and table hold the Lean linker's bytes** (`image`), **also if that has them at other addresses or in another order** (`image_in_any_order`). -/
theorem image_example (par : bald_par.Par) : ∃ d r, bald_eh_frame_hdr.write false false par (.from (List.replicate 20 0#u8) (by simp; scalar_tac)) 0x2040#u64 0x2000#u64 table 1#u32 = ok (.Ok (),r) ∧
    Holds (records ++ d ++ [0#u8,0#u8,0#u8,0#u8] ++ r.val) 0x100 (encoded 0x2000 0x100 0x2040).cells ∧
    Holds (records ++ d ++ [0#u8,0#u8,0#u8,0#u8] ++ r.val) 0x100 (pieceCells 0x2000 0x100 (spots 0 pieces) ++ [⟨0x100+(records ++ d).length,4,0⟩] ++
      FrameCells.header 0x2000 0x2040 (0x100+((records ++ d).length+4)) (index (pieceRows 0x2000 (spots 0 pieces)))) := by
  obtain ⟨d,size,placed,grouped⟩ := body
  obtain ⟨n0,n1,n2,n3⟩ := distances
  have some_ : ∃ g ∈ groups, g.records ≠ [] := ⟨_,List.mem_singleton_self _,by simp⟩
  have full : ∀ g ∈ groups, ∀ r ∈ g.records, 0 < r.span.size := by simp [groups,live]
  obtain ⟨r,go,holds⟩ := image par 0x2000#u64 0x2040#u64 0x100 (records ++ d) groups _ encodes.1 some_ full grouped (by rw [size]; decide) (by rw [size]; decide) (by decide) table 1#u32
    ⟨.refl _,List.pairwise_singleton _ _⟩ rfl (.from (List.replicate 20 0#u8) (by simp; scalar_tac)) (by simp [table])
  obtain ⟨r',go',holds',_⟩ := image_in_any_order par 0x2000#u64 0x2040#u64 0x100 0x3000 0x500 0x3040 (records ++ d) groups _ encodes.2 some_ full pieces (.refl _)
    (fun off c origin r m => by
      simp only [spots,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m | m
      · cases m
      · cases m; exact ⟨List.mem_cons_self,Nat.zero_le _,n3⟩) placed (by rw [size]; decide) (by rw [size]; decide) n0
    (fun r m => by obtain rfl := List.mem_singleton.mp m; exact ⟨n1,n2⟩) (by decide) table 1#u32 ⟨.refl _,List.pairwise_singleton _ _⟩ rfl (.from (List.replicate 20 0#u8) (by simp; scalar_tac)) (by simp [table])
  have same := go.symm.trans go'
  simp only [ok.injEq,Prod.mk.injEq,true_and] at same
  subst same
  exact ⟨d,r,go,holds,holds'⟩

/-- The same records as the collector places them. -/
def plan : bald_eh_frame_collect.Placed := ⟨.from [⟨⟨0#u32,2#u32⟩,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨⟨0#u32,2#u32⟩,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] (by simp; scalar_tac),48#u64,1#usize,.new _⟩
theorem plan_example : Joined 0x2000 (spots 0 pieces) := by
  have are : plan.frags.val = [⟨⟨0#u32,2#u32⟩,0#u32,24#u32,0#u64,.Cie 0#u32⟩,⟨⟨0#u32,2#u32⟩,24#u32,24#u32,24#u64,.Fde 0#u32 0x1b#u8⟩] := alloc.vec.Vec.from_val ..
  have kept : FrameCollect.Kept plan := by
    refine ⟨by rw [are]; exact ⟨rfl,rfl,rfl⟩,fun i f cie enc h kind => ?_,by simp [plan]⟩
    rw [are] at h ⊢
    match i with
    | 0 => cases Option.some.inj h; cases kind
    | 1 => cases Option.some.inj h; cases kind; exact ⟨by decide,_,rfl,_,rfl⟩
    | n+2 => simp at h
  have := (collected plan kept (fun _ => Cfi.cie) (fun _ => live) (by rw [are]; simp [live,Cfi.cie]) 0x2000 (by
    rw [are]
    intro f m c e kind
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · cases kind
    · exact distances.2.2.2)).2
  rw [are] at this
  exact this

#print axioms tabled_example
#print axioms store_example
#print axioms wrote_example
#print axioms copied_example
#print axioms image_example
#print axioms plan_example
end FrameImageExample
