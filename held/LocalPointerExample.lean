import LocalPointers

/-! Two pointers in a section at 0x1000, which starts at byte 2 of the file. The first is for 0x2010 in an x64 image at 0x140000000, and the
second for the number 5. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_local_imports
open PeBytes (raw)
open PeLink.Tables (leBytes)
open RangeStores LocalPointers
namespace LocalPointerExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

instance : Foreign Unit := ⟨⟩
instance : Calls Unit := by constructor <;> intros <;> exact fail .panic

def file : Slice Std.U8 := .from (List.replicate 18 0xcc#u8) (by simp; scalar_tac)
def output : bald_pe_write_plan.OutSec := ⟨none,alloc.vec.Vec.new _,0#u32,8#u64,16#u64,0x1000#u64,2#u64,true,none⟩
def base : Std.U64 := 0x140000000#u64
def items : List (Std.U64 × Target) := [(0#u64,⟨0x2010#u64,.Image none⟩),(8#u64,⟨5#u64,.Absolute⟩)]

theorem put_runs {file : Slice Std.U8} {at_ : Std.U64} {t : Target} (room : at_.val+8 ≤ file.val.length) (small : base.val+t.rva.val < 2^64) :
    ∃ out, pointers.put file at_ t base false = ok (.Ok (inImage t),out) ∧ out.val.length = file.val.length := by
  have cap : file.val.length ≤ Std.Usize.max := file.property
  unfold pointers.put
  have kind : bald_pe_write_types.RelocTarget.absolute t = ok (!inImage t) := by
    unfold bald_pe_write_types.RelocTarget.absolute
    cases h : t.kind <;> simp [inImage,h]
  -- With and without overflow checks.
  obtain ⟨address,sum,wrap⟩ : ∃ address, (if ¬ (!inImage t) = true then base + t.rva else ok t.rva) = ok address ∧
      (if ¬ (!inImage t) = true then ok (Std.U64.wrapping_add base t.rva) else ok t.rva) = ok address := by
    cases inImage t with
    | true => obtain ⟨z,add,wrap,_⟩ := Straight.plus64 base t.rva (by scalar_tac); exact ⟨z,by simpa using add,by simpa using wrap⟩
    | false => exact ⟨t.rva,by simp,by simp⟩
  obtain ⟨r,narrow,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec at_)
  obtain ⟨k,rfl,isk⟩ := yes (by omega)
  obtain ⟨stored,out,wrote,_,when_,then_⟩ := FastFields.address_stored file k address false
  obtain rfl : stored = true := when_.mpr ⟨by simp only [Bool.false_eq_true,ite_false]; omega,nofun⟩
  refine ⟨out,?_,?_⟩
  · simp only [kind,bind_ok]
    first | rw [sum] | rw [wrap]
    simp only [bind_ok,narrow,same_address]
    simp [core.result.Result.Insts.CoreOpsTry.branch,wrote,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not]
  · have := congrArg List.length (then_ rfl)
    rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length]; simp; omega),PeBytes.raw_length] at this

theorem loop_runs (xs : List (Std.U64 × Target)) : ∀ (file : Slice Std.U8) (moves : alloc.vec.Vec (Std.U64 × Std.U16)),
    (∀ p ∈ xs, output.file_off.val+p.1.val+8 ≤ file.val.length ∧ LocalPointers.Small output base p) → moves.val.length+xs.length ≤ Std.Usize.max →
      ∃ new out, pointers.write_loop over (xs.map .Ok) file output base false moves = ok (.Ok new,out) := by
  induction xs with
  | nil =>
    intro file moves _ _
    exact ⟨moves,file,loop_done (by simp [pointers.write_loop.body,over])⟩
  | cons p xs ih =>
    intro file moves fits room
    obtain ⟨offset,t⟩ := p
    obtain ⟨space,low1,low2,low3⟩ := fits _ (.head _)
    dsimp only at space low1 low2 low3
    simp only [List.length_cons] at room
    obtain ⟨at_,sum1,wrap1,is1⟩ := Straight.plus64 output.file_off offset (by scalar_tac)
    obtain ⟨site,sum2,wrap2,is2⟩ := Straight.plus64 output.rva offset (by scalar_tac)
    obtain ⟨out,put,same⟩ := put_runs (file := file) (at_ := at_) (t := t) (by omega) low3
    obtain ⟨grown,push,len⟩ := push_runs moves (site,bald_pe_write_plan.IMAGE_REL_BASED_DIR64) (by omega)
    have step : pointers.write_loop.body over output base false (((offset,t)::xs).map .Ok) file moves =
        ok (.cont (xs.map .Ok,out,if inImage t then grown else moves)) := by
      unfold pointers.write_loop.body
      cases h : inImage t <;> simp [over,core.result.Result.Insts.CoreOpsTry.branch,sum1,sum2,wrap1,wrap2,lift,put,push,h]
    obtain ⟨new,last,rest⟩ := ih out (if inImage t then grown else moves) (fun q mem => by rw [same]; exact fits q (.tail _ mem))
      (by split <;> simp_all <;> omega)
    exact ⟨new,last,(loop_cont step).trans rest⟩

/-- **Both are written, and only the first is in the list** of base relocations. -/
theorem both_written : ∃ new out, pointers.write over file output base false (items.map .Ok) = ok (.Ok new,out) ∧
    sites new = [(0x1000,10)] ∧ PeStore.part (raw out.val) 2 8 = leBytes 8 0x140002010 ∧ PeStore.part (raw out.val) 10 8 = leBytes 8 5 := by
  have small : ∀ p ∈ items, LocalPointers.Small output base p := by
    intro p mem
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [LocalPointers.Small,output,base]
  obtain ⟨new,out,run⟩ := loop_runs items file (alloc.vec.Vec.new _) (fun p mem => ⟨by
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [output,file],small p mem⟩) (by simp [items]; scalar_tac)
  obtain ⟨ps,are,moved,wrote⟩ := pointers_written over Yields.listed (s := output) (base := base) (i386 := false) (xs := items.map .Ok) rfl
    (fun x mem p is => by subst is; exact small p (by simpa using mem)) run
  have same : ps = items := by
    rw [List.forall₂_map_left_iff] at are
    have := are.imp fun _ _ h => core.result.Result.Ok.inj h
    rw [List.forall₂_eq_eq_eq] at this
    exact this.symm
  subst same
  refine ⟨new,out,run,by rw [moved]; rfl,?_,?_⟩ <;> rw [wrote.bytes] <;> decide

#print axioms both_written
end LocalPointerExample
