import StepExample
import BaldStageTables

/-! A program whose five inputs are the sections of `SampleSections`, with a thread-local one, and the places of `PlacesExample`. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
set_option maxRecDepth 100000
namespace ProgramExample
open Sample PlacesExample StepExample LoadStage LayoutStage
open BaldStage
open LinkObjects (Part)
open LinkPlan LinkReference

/-- The thread-local data is a part of its own in a link that sets up its own thread. -/
def ordinary : List Part := parts.filter fun p => p.flags != 1027
def threads : List Part := [part 2 8 8 tdata]
def code : LinkObjects.Job := {job with parts := ordinary}
def program : Target := ⟨code,some ⟨code,code,threads,[]⟩,fun _ _ => True⟩

/-- Section `k` of the only file goes to the start of output section `k`. -/
def row (k : Nat) : bald_output_apply_types.bald_layout_placement.Placement := ⟨⟨BitVec.ofNat 32 (2^32 - 1 - k)⟩,0#u64⟩
def sections : BaldStage.Sections := ⟨outs.val.map staged,fun file sec => if file = 0 ∧ sec < 5 then some (row sec) else none,[],fun _ => [],[],[],none,[]⟩
def match_ : Match := ⟨[0],none,fun _ s => s,fun _ s => s⟩
inductive World : Type
instance : bald_output_apply_types.Foreign World := by constructor <;> first | exact Unit | (intros; exact default)
def names : Binding World := ⟨[],[],fun _ _ => false⟩

theorem each_part {P : Part → Prop} (a : P parts[0]) (b : P parts[1]) (c : P parts[2]) (d : P parts[3]) (e : P parts[4]) : ∀ p ∈ kept_.parts program, P p := by
  intro p m
  have m : p ∈ [parts[0],parts[1],parts[3],parts[4],parts[2]] := m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem member (k : Fin 5) : (parts[k.val]'k.isLt) ∈ kept_.parts program := by
  show _ ∈ [parts[0],parts[1],parts[3],parts[4],parts[2]]
  fin_cases k
  exacts [.head _,.tail _ (.head _),.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),.tail _ (.tail _ (.head _)),.tail _ (.tail _ (.tail _ (.head _)))]

private theorem each_code {P : Part → Prop} (a : P parts[0]) (b : P parts[1]) (d : P parts[3]) (e : P parts[4]) : ∀ p ∈ (kept_.cut program).parts, P p := by
  intro p m
  have m : p ∈ [parts[0],parts[1],parts[3],parts[4]] := m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> assumption

private theorem whole (id : Nat) : ¬kept_.divided id := fun ⟨_,no,_⟩ => nomatch no

private theorem unmerged {file sec p n} (h : sections.placements file sec = some p) : p.checked_merge_map ≠ .ok (some n) := by
  intro no
  obtain ⟨r,run,is⟩ := bald_output_apply_types.merge_exact p
  obtain rfl : r = some n := by rw [run] at no; simpa using no
  have two := ((is n).mp rfl).1
  simp only [sections] at h
  split at h <;> cases h
  rename_i low
  have all : ∀ k : Fin 5, (row k.val).out_sec.val ≠ 2 := by decide +kernel
  exact all ⟨sec,low.2⟩ two

private theorem spot (k : Fin 5) : Spot sections match_ names program.job.source.input [] (match_.section 0 k.val) (k.val,0) := by
  have small : ∀ k : Fin 5, 2 < (row k.val).out_sec.val ∧ k.val + (row k.val).out_sec.val = 2^32 - 1 := by decide +kernel
  have back : ∀ k : Fin 5, (⟨BitVec.ofNat 32 k.val⟩ : Std.U32).val = k.val := by decide +kernel
  obtain ⟨r,run,is⟩ := bald_output_apply_types.output_exact (row k.val).out_sec
  have o := (is ⟨BitVec.ofNat 32 k.val⟩).mpr ⟨(small k).1,by rw [show ((⟨BitVec.ofNat 32 k.val⟩ : Std.U32)).val = k.val from back k]; exact (small k).2⟩
  have := Spot.whole (s := sections) (m := match_) (b := names) (i := program.job.source.input) (es := []) (file := 0) (sec := k.val) (p := row k.val) (o := ⟨BitVec.ofNat 32 k.val⟩)
    (by decide) (ite_eq_left ⟨rfl,k.isLt⟩) (by rw [run,o])
  rwa [show ((⟨BitVec.ofNat 32 k.val⟩ : Std.U32)).val = k.val from back k,show (row k.val).offset.val = 0 from rfl] at this

private theorem fits (k : Fin 5) : Fits sections kept_ (kept_.cut program).parts (parts[k.val]'k.isLt) := by
  have inside : ∀ k : Fin 5, let p := parts[k.val]'k.isLt; let o := (outs.val.map staged)[k.val]'k.isLt
      (kept_.place p.block.id) = (k.val,0) ∧ p.size ≤ o.size.val ∧ max 1 p.alignment ∣ max 1 o.align.val ∧
        partPermissions (Named.joined (kept_.cut program).parts kept_.joined p) = access o.flags.val ∧ (p.zeroFill = true ↔ o.sh_type.val = 8) ∧
        o.flags.val.testBit 1 = true ∧ LinkObjects.isTls o.flags.val = LinkObjects.isTls p.flags := by decide +kernel
  obtain ⟨at_,a,b,c,d,e,f⟩ := inside k
  have here : sections.outputs[k.val]? = some ((outs.val.map staged)[k.val]'k.isLt) := List.getElem?_eq_getElem k.isLt
  refine ⟨⟨_,by rw [at_]; exact here,by rw [at_,Nat.zero_add]; exact a,by rw [at_]; exact Nat.zero_mod _,b,fun _ => ⟨c,d⟩⟩,fun o h => ?_⟩
  rw [at_,here] at h
  cases h
  exact ⟨e,f⟩

theorem arranged : Arranged demand [] sections match_ names program kept_ where
  spots := fun p mp _ => each_part (P := fun p => Spot sections match_ names program.job.source.input [] p.block.id (kept_.place p.block.id))
    (spot 0) (spot 1) (spot 2) (spot 3) (spot 4) p mp
  fits := fun p mp _ => each_part (P := Fits sections kept_ (kept_.cut program).parts) (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) p mp
  apart := fun _ _ _ _ ne _ _ same => absurd same ne
  pools := fun _ _ _ _ _ no => nomatch no
  generated := fun _ _ _ => ⟨fun no => (nomatch no),fun no => (nomatch no),fun no => (nomatch no)⟩
  notes := fun _ no => nomatch no
  rooms := .nil
  threads := by decide +kernel
  lanes := ⟨fun p mp _ o h => by
    obtain rfl : p = parts[2] := List.mem_singleton.mp mp
    cases h
    decide +kernel,List.pairwise_singleton _ _⟩
  arrays := fun _ => each_code (fun no => absurd no (by decide +kernel)) (fun no => absurd no (by decide +kernel)) (fun no => absurd no (by decide +kernel))
    (fun no => absurd no (by decide +kernel))
  routines := fun n mn => by
    have none_ : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, (((kept_.cut program).parts.filter fun p => LinkObjects.startup p.name p.flags && p.name == n).filter (0 < ·.size)).length = 0 := by decide +kernel
    exact ⟨[],by rw [List.eq_nil_of_length_eq_zero (none_ n mn)],.nil,fun x mx => nomatch mx⟩

theorem merged : Merged sections match_ names program kept_ where
  divides := .inl rfl
  tabled := fun _ _ _ _ _ at_ h => absurd h (unmerged at_)
  fresh := fun _ no => nomatch no
  follows := fun _ _ => .inl rfl
  spots := fun p _ h => absurd h (whole _)
  fits := fun p _ h => absurd h (whole _)
  pooled := fun p _ h => absurd h (whole _)
  apart := fun _ _ p _ q _ _ h => absurd h (whole _)
  hosts := fun p _ q _ _ h => absurd h (whole _)
  copies := fun block a no => by
    have none_ : sites (kept_.code program block).source (oracle (kept_.code program block).source.input) = [] := rfl
    rw [none_] at no; cases no
  distinct := by decide +kernel
  covered := fun block j mj => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
    rcases mj with rfl | rfl <;> rfl

theorem scanned : Scanned program where
  sound := (LinkResolve.valid_exact _).mp (by decide +kernel)
  covered := by decide +kernel
  contained := fun x some_ block => by
    cases some_
    intro a no
    have none_ : sites (Tls.Audit.withParts code threads block).source (oracle (Tls.Audit.withParts code threads block).source.input) = [] := rfl
    rw [none_] at no; cases no

/-- The places keep the sizes of the sections. -/
theorem kept_sizes : addresses.outputs.length = sections.outputs.length ∧ ∀ (k : Nat) o o', sections.outputs[k]? = some o → addresses.outputs[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ max 1 o.align.val ∣ max 1 o'.align.val :=
  ⟨rfl,five (by decide +kernel)⟩

/-- **The image is close to its base.** -/
theorem example_compact : Equivalence.Compact demand (kept_.whole program addresses.block) (kept_.layout addresses program) addresses.loads addresses.block :=
  WindowStage.compact (base := 4194304) (top := 4210720 + 0 + 32) arranged merged kept_sizes (by
      have w := example_window.2
      have among : ∀ p ∈ kept_.parts program, p ∈ parts := each_part (by simp [parts]) (by simp [parts]) (by simp [parts]) (by simp [parts]) (by simp [parts])
      exact ⟨fun p mp => w.sections p (among p mp),w.loads,w.block⟩)
    (by decide) (by decide +kernel)

/-- **The thread-local block that Bald computes serves the thread-local data.** -/
theorem example_template : ∃ x, program.runtime = some x ∧ ∀ f, Table addresses f → addresses.finish ≤ f.size → f.size ≤ Relr.Mapping.limit →
    Tls.Audit.Serves f (Frames.Audit.initial x kept_.stored) (kept_.layout addresses program) addresses.block := by
  let members : Slice Std.Usize := .from [] (by scalar_tac)
  have empty : members.val = [] := Slice.from_val _ _
  have outputs : addresses.outputs = (over grouped outs').val.map TlsStage.out := rfl
  obtain ⟨r,run,-⟩ := Relr.Dynamic.TlsLayout.Extracted.result (Relr.Dynamic.TlsLayout.Extracted.segment (over grouped outs') false members 4096#u64 fun x mx => by
    have those : Relr.Dynamic.TlsLayout.Extracted.selectedSections false members (over grouped outs').val = [grouped (settled tdata 4206584#u64 12280#u64)] := by
      rw [Relr.Dynamic.TlsLayout.Extracted.selectedSections,Relr.Dynamic.TlsLayout.Extracted.indices,empty]; rfl
    rw [those] at mx
    obtain rfl := List.mem_singleton.mp mx
    exact ⟨by show 4206584 + 8 ≤ U64.max; scalar_tac,.inr ⟨3,by decide +kernel⟩⟩)
  have plain : TlsStage.Plain false (addresses.outputs.map TlsStage.view) := fun no => nomatch no
  have power : ∀ s ∈ addresses.outputs.map TlsStage.view, Tls.Audit.Holds s → s.align = 2^s.align.log2 := by decide +kernel
  have low : ∀ s ∈ addresses.outputs.map TlsStage.view, Tls.Audit.Holds s → s.addr + s.size + s.align ≤ 2^47 := by decide +kernel
  have kept : TlsStage.Kept addresses r.1 := ((by decide +kernel : addresses.block = Relr.Dynamic.TlsLayout.Mir.layout false (addresses.outputs.map TlsStage.view))).trans
    (TlsStage.header outputs empty run plain power low).1.symm
  refine ⟨_,rfl,TlsStage.template scanned arranged merged kept_sizes laid.sound laid.order (by decide +kernel) outputs empty run kept plain ⟨power,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩ (by decide +kernel) _ rfl⟩
  intro i j s t ne f g
  have low := (List.getElem?_eq_some_iff.mp f)
  have low' := (List.getElem?_eq_some_iff.mp g)
  obtain ⟨hi,rfl⟩ := low
  obtain ⟨hj,rfl⟩ := low'
  have all : ∀ i j : Fin 5, i ≠ j → let s := (addresses.outputs.map TlsStage.view)[i.val]'i.isLt; let t := (addresses.outputs.map TlsStage.view)[j.val]'j.isLt
      Tls.Audit.Holds s → Tls.Audit.Holds t → s.addr + s.size ≤ t.addr ∨ t.addr + t.size ≤ s.addr := by decide +kernel
  exact all ⟨i,hi⟩ ⟨j,hj⟩ (fun no => ne (congrArg Fin.val no))

#print axioms example_compact
#print axioms example_template

end ProgramExample
