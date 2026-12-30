import LoadBuild
import LoadCounts
import SectionPlaces

/-! The LOADs of a small program: constants, code, thread-local zeros, data and `.bss`, and a section that isn't loaded. In the table of sections, the data comes before the code. -/
open Aeneas Aeneas.Std Result
open bald_layout_segments SectionLoads LoadGroups LoadCounts
namespace LoadExample

def section_ (flags : Std.U64) (type : Std.U32) (size addr : Std.U64) : Section :=
  ⟨Slice.new _,flags,type,none,8#u64,size,0#u64,addr,addr,addr,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩

def rodata := section_ 2#u64 1#u32 16#u64 0x1000#u64
def text := section_ 6#u64 1#u32 32#u64 0x2000#u64
def tbss := section_ 0x403#u64 8#u32 8#u64 0x3000#u64
def data := section_ 3#u64 1#u32 16#u64 0x3000#u64
def bss := section_ 3#u64 8#u32 64#u64 0x3010#u64
def comment := section_ 0x30#u64 1#u32 16#u64 0x3050#u64

def outsecs : Slice Section := .from [data,rodata,text,tbss,bss,comment] (by simp; scalar_tac)
def order : Slice Id := .from [1#u32,2#u32,3#u32,0#u32,4#u32,5#u32] (by simp; scalar_tac)
def ss : List Section := [rodata,text,tbss,data,bss,comment]

theorem ordered : Ordered outsecs order ss := by
  unfold Ordered outsecs order
  rw [Slice.from_val,Slice.from_val]; rfl

/-- What holds for all pairs of a list, by position. -/
theorem pairs {α : Type} {l : List α} {R : α → α → Prop} (h : l.Pairwise R) (i j : Nat) (s t : α) (lt : i < j) (f : l[i]? = some s) (g : l[j]? = some t) : R s t := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp f
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp g
  exact List.pairwise_iff_getElem.mp h i j hi hj lt

theorem front : ss.Pairwise fun s t => allocated t = true → allocated s = true := by decide +kernel

theorem plain : LoadBuild.Plain ss where
  front := pairs front
  split := by decide +kernel
  zeros := by decide +kernel

/-! ## The LOADs -/

/-- Separate code, without a script. -/
def rules : Grouping := ⟨false,true,true,false,false⟩

theorem made : ∃ v, default_segments outsecs order rules = ok v ∧ Loads rules ss ss.length v.val ∧
    build_load_segments () outsecs order (.Normal,.X86_64,false) true 0x1000#u64 (Slice.new _) (false,false,false) (false,none,true,0#u64) = ok (v,false) :=
  LoadBuild.built plain ordered () .X86_64 false false true 0x1000#u64 0#u64 (Slice.new _) rfl

/-- **Constants, code and data are in LOADs of their own**, and no others are there. `.tbss`, `.data` and `.bss` share one. -/
theorem three : ∃ v, default_segments outsecs order rules = ok v ∧ v.val.length ≤ 3 ∧ ∃ s ∈ v.val, s.first.val ≤ 2 ∧ 3 ≤ s.last.val := by
  obtain ⟨v,run,loads,-⟩ := made
  refine ⟨v,run,loads.few (min 2) 3 (pairs front) ?_ ?_ ?_,loads.run (p := 6#u32) (by decide) (by decide) ?_⟩
  · intro i _ _ _; exact Nat.lt_succ_of_le (Nat.min_le_left 2 i)
  · intro i j _ _ lt _ _ _ _; omega
  · intro i j s t lt f g a b same
    have both : (ss.drop 2).Pairwise fun s t => allocated t = true → perm s = perm t ∧ (zeroTail s = true → zeroTail t = true) := by decide +kernel
    obtain ⟨m,rfl⟩ : ∃ m, i = 2+m := ⟨i-2,by omega⟩
    obtain ⟨n,rfl⟩ : ∃ n, j = 2+n := ⟨j-2,by omega⟩
    exact pairs both m n s t (by omega) (by rw [List.getElem?_drop]; exact f) (by rw [List.getElem?_drop]; exact g) b
  · intro j lo hi
    obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
    · exact ⟨tbss,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨data,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

def load (first last : Std.Usize) (flags : Std.U32) (offset filesz : Std.U64) : bald_layout_placement.Segment :=
  { flags, first, last, vaddr := 0#u64, paddr := 0#u64, offset, filesz, memsz := 0#u64, align := 0#u64 }

/-- The three LOADs, and one between them with nothing but `.tbss`. -/
def loads : List bald_layout_placement.Segment := [load 0#usize 0#usize 4#u32 0#u64 0x1010#u64,load 1#usize 1#usize 5#u32 0x2000#u64 32#u64,
  load 2#usize 2#usize 6#u32 0x3000#u64 0#u64,load 3#usize 4#usize 6#u32 0x3000#u64 16#u64]
def listed : Slice bald_layout_placement.Segment := .from loads (by simp [loads]; scalar_tac)

theorem inside : ∀ s ∈ listed.val, s.last.val < ss.length := by
  rw [listed,Slice.from_val]; decide +kernel

theorem mapped : ∃ n, mapped_load_count listed outsecs order true = ok n ∧ n.val = 3 := by
  obtain ⟨n,run,is⟩ := counted listed outsecs order ss true ordered inside
  refine ⟨n,run,is.trans ?_⟩
  rw [listed,Slice.from_val]; decide +kernel

/-- **The LOAD with only `.tbss` goes**, and the file ends behind the data. -/
theorem omitted : ∃ v e, omit_empty_loads ⟨listed⟩ outsecs order 0x5000#u64 0x200#u64 = ok (v,e) ∧ v.val = [loads[0],loads[1],loads[3]] ∧ e.val = 0x3010 := by
  obtain ⟨v,e,run,v_,e_⟩ := pruned ⟨listed⟩ outsecs order ss 0x5000#u64 0x200#u64 ordered inside (by
    show ∀ s ∈ listed.val, _
    rw [listed,Slice.from_val]
    simp only [loads,load,List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,by simp⟩ <;> scalar_tac)
  have is : (⟨listed⟩ : alloc.vec.Vec bald_layout_placement.Segment).val = loads := Slice.from_val _ _
  rw [is] at v_ e_
  exact ⟨v,e,run,v_.trans rfl,e_.trans (by decide +kernel)⟩

/-! ## Numbers and overlaps -/

/-- **The numbers of the headers.** The data comes first in the table of sections and fourth in the file. -/
theorem headers : ∃ v, own_indices 6#usize order = ok v ∧ v.val[0]?.map (·.val) = some 4 := by
  obtain ⟨v,run,-,all,-⟩ := SectionPlaces.numbered 6#usize order (by rw [order,Slice.from_val]; decide +kernel) (by rw [order,Slice.from_val]; decide +kernel)
    (by rw [order,Slice.from_val]; simp; scalar_tac)
  obtain ⟨x,at_,is⟩ := all 3 0#u32 (by rw [order,Slice.from_val]; rfl)
  exact ⟨v,run,by rw [show SectionPlaces.number 0#u32 = 0 from rfl] at at_; rw [at_]; exact congrArg some is⟩

/-- The sections with memory of their own, in the order of their addresses. -/
def placed : Slice Id := .from [1#u32,2#u32,0#u32,4#u32] (by simp; scalar_tac)

theorem lined : Ordered outsecs placed [rodata,text,data,bss] := by
  unfold Ordered outsecs placed
  rw [Slice.from_val,Slice.from_val]; rfl

/-- **The scan for overlaps finds none**, and there is none. -/
theorem apart : next_overlap outsecs placed 1#usize = ok none ∧ [rodata,text,data,bss].Pairwise fun a b => SectionPlaces.stop a ≤ b.addr.val := by
  have sorted : [rodata,text,data,bss].Pairwise fun a b => a.addr.val ≤ b.addr.val := by decide +kernel
  obtain ⟨r,run,n,lo,-,ends⟩ := SectionPlaces.scanned outsecs placed _ 1#usize lined (by decide) sorted
  have none_ : r = none := by
    cases r with
    | none => rfl
    | some i =>
      obtain ⟨-,a,b,f,g,over⟩ := ends
      have good : [rodata,text,data,bss].Pairwise fun a b => SectionPlaces.stop a ≤ b.addr.val := by decide +kernel
      have lo : 1 ≤ n := lo
      have := pairs good (n-1) n a b (by omega) f g
      omega
  subst none_
  exact ⟨run,SectionPlaces.disjoint outsecs placed _ lined sorted run⟩

#print axioms apart
#print axioms three
#print axioms mapped
#print axioms omitted
#print axioms headers
end LoadExample
