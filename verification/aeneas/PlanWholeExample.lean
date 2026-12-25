import PlanWhole
import FieldRestore

/-! **The hypotheses of `patch_exact` can hold together.** One small file with every kind of section: one copied around a window, one of which a part is
copied, one that changes its size and has a moved field, the size of a symbol, metadata, a piece that needs nothing, and a build ID. That the check
accepts the plan is not proved but run (`#guard`). -/
open Aeneas Aeneas.Std Result WindowGaps
open PatchedLink (Piece Written Steady Keeps Apart)
namespace PlanWholeExample
open bald_output_patch_validate (validate_patch_plan)
abbrev Relocated := bald_output_patch_validate.bald_input_patch_relocs.RelocTransplant
abbrev Sect := bald_output_patch_validate.bald_input_cache_patch.OutputPatch

theorem room {T : Type} (l : List T) (h : l.length ≤ 40) : l.length ≤ Std.Usize.max := by scalar_tac

def vec {T : Type} (l : List T) (h : l.length ≤ 40 := by simp) : alloc.vec.Vec T := .from l (room _ h)

/-- The input: 0 to 9. -/
def input : Slice Std.U8 := .from [0#u8,1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8,9#u8] (room _ (by simp))

/-- Repairs as they are given. The plan has none. -/
def written (ws : Slice bald_output_patch_validate.bald_input_cache_patch.FieldWrite) : alloc.vec.Vec bald_output_patch_validate.ValidatedWrite :=
  .from (ws.val.map fun w => ⟨⟨UScalar.cast .Usize w.output_offset,⟨(UScalar.cast .Usize w.output_offset).bv + (UScalar.cast .Usize w.width).bv⟩⟩,
    core.num.U64.to_le_bytes w.value⟩) (by simp)

instance : bald_output_patch_validate.Foreign Unit := ⟨Unit,Unit,Slice Std.U8⟩
instance : bald_output_patch_validate.Calls Unit where
  function0 _ := ok .X64
  function1 bytes := ok bytes
  function2 _ := ok (.Ok (.X86_64,.from [(0#usize,40#usize)] (room _ (by simp))))
  -- The code from 8 to 24 has room.
  function3 _ := ok (.Ok (vec [⟨8#usize,24#usize⟩]))
  function4 _ _ := ok (.Ok ())
  function5 _ := ok (.Ok ())
  function6 _ ws := ok (.Ok (written ws))
  function7 _ ws places := ok (.Ok (written ws),places)
  -- The metadata section of the output is number 7.
  function8 _ m _ := ok (.Ok (m.section.val == 7))
  function9 _ := ok (vec [])
instance : bald_output_patch_windows.Foreign Unit := ⟨Unit⟩
instance : bald_output_patch_windows.ForeignCalls Unit where
  function0 _ _ room _ := ok (.from (List.replicate room.val.length 144#u8) (by simp))

/-- The old file. -/
def map : Slice Std.U8 := .from ([7#u8,9#u8,7#u8,7#u8,0#u8,0#u8,0#u8,0#u8,12#u8,13#u8] ++ List.replicate 14 144#u8 ++
  [7#u8,3#u8,4#u8,5#u8,5#u8,5#u8,8#u8,8#u8,6#u8,6#u8,0#u8,0#u8,1#u8,1#u8,1#u8,1#u8]) (room _ (by simp))

def moved : Relocated := ⟨0#u32,1#u32,.Abs .B2⟩
def around_ : Sect := ⟨some 0#u64,4#u64,2#usize,.Window (.Explicit (vec [⟨1#usize,2#usize⟩])) 0#u64⟩
def grown : Sect := ⟨some 8#u64,2#u64,2#usize,.Resize 4#u64 16#u64 (vec [moved]) 0#usize (vec [])⟩
def parts : Sect := ⟨some 24#u64,4#u64,2#usize,.Gaps (vec [⟨0#usize,1#usize,0#usize⟩]) 0#u64⟩
def size : Sect := ⟨none,0#u64,0#usize,.FieldWrites (vec [⟨28#u64,0x0201#u64,2#u8,.Section⟩])⟩
def away : Sect := ⟨none,4#u64,0#usize,.Window (.Explicit (vec [])) 0#u64⟩

def file (parts : List Sect) (h : parts.length ≤ 40 := by simp) : PlanFiles.File (σ := Unit) :=
  { protected_tails := vec [], route_changes := vec [], member_drifts := none, branches_changed := false, symbol_sizes_changed := false, path := "",
    data := input, input_size := 10#u64, secs := vec (parts.map fun s => ⟨some s,none,none⟩) (by simpa using h), drifted := vec [],
    symsize_commits := vec [], note := ⟨1#usize,by simp⟩, entry_mtime_off := 0#usize, new_chash := 0#u64, new_patch_check := 0#u32,
    additional_checks := vec [], key_renames := vec [], verified_time := none }

def plan : PlanWhole.Plan Unit :=
  { lld := false, metadata := some ⟨7#usize,30#u64,vec [1#u8,2#u8]⟩, originals := vec [], repairs := vec [], code_rewrites := vec [],
    files := vec [file [around_,away,grown],file [parts,size]], build_id := some ⟨36#u64,4#u32⟩ }

/-! ### Both links -/

def at_ (start : Nat) (bytes : List Std.U8) (stop : Nat) (field : List (Nat × Std.U8) := []) : Piece Std.U8 := ⟨start,bytes,stop,fun k => field.lookup k⟩

def groups : List (List PlanWhole.Pair) :=
  [[(at_ 0 [7#u8,3#u8,7#u8,7#u8] 4 [(1,9#u8)],at_ 0 [2#u8,3#u8,4#u8,5#u8] 4 [(1,9#u8)])],[],
   [(at_ 8 [7#u8,7#u8] 24 [(0,12#u8),(1,13#u8)],at_ 8 [2#u8,3#u8,4#u8,5#u8] 24 [(1,12#u8),(2,13#u8)])],
   [(at_ 24 [7#u8,3#u8,4#u8,5#u8] 28,at_ 24 [2#u8,3#u8,4#u8,5#u8] 28)],[(at_ 28 [5#u8,5#u8] 30,at_ 28 [1#u8,2#u8] 30)]]
def data : PlanWhole.Pair := (at_ 30 [8#u8,8#u8] 32,at_ 30 [1#u8,2#u8] 32)
def rest : List PlanWhole.Pair := [(at_ 32 [6#u8,6#u8] 34,at_ 32 [6#u8,6#u8] 34)]
def pairs := groups.flatten ++ (some data).toList ++ rest

def old : Written Std.U8 := ⟨pairs.map (·.1),fun j => if j < 40 then some 0#u8 else none,fun _ _ _ => 144#u8,0#u8,some ⟨36,40,fun _ _ => 1#u8⟩⟩
def new : Written Std.U8 := {old with pieces := pairs.map (·.2)}
def slack : bald_output_patch_windows.Slack := ⟨.X86_64,false,.from [(0#usize,40#usize)] (room _ (by simp))⟩

theorem keeps : Keeps old new pairs := ⟨rfl,rfl,by decide⟩
theorem apart : Apart old := ⟨by decide,by decide⟩

theorem full : WriteOperation.Holds map.val.length old.image map := by
  refine ⟨rfl,fun j => ?_⟩
  by_cases h : j < 40
  · interval_cases j <;> rfl
  · have : map.val.length = 40 := rfl
    rw [List.getElem?_eq_none (by omega)]
    symm
    simp only [Written.image,PatchedLink.stamped,old]
    rw [ite_eq_right (by omega)]
    unfold Written.plain
    have none_ : (pairs.map (·.1)).find? (·.Has j) = none := by
      rw [List.find?_eq_none]
      intro p mp
      have low : ∀ p ∈ pairs.map (·.1), p.stop ≤ 40 := by decide
      have := low p mp
      simpa using fun x : p.Has j => by unfold Piece.Has at x; omega
    simp only [none_]
    exact ite_eq_right h

theorem fills : WriteOperation.Fills (σ := Unit) slack new.fill := by
  intro room at_
  refine ⟨_,rfl,by simp,fun i lt => ?_⟩
  simp [lt,new,old]

theorem executable : PlanServes.Executable (σ := Unit) map slack.exec_ranges.val := by
  intro ranges run r mr
  obtain rfl : vec [⟨8#usize,24#usize⟩] = ranges := by simpa [bald_output_patch_validate.slotted_ranges,bald_output_patch_validate.Calls.function3] using run
  obtain rfl : r = ⟨8#usize,24#usize⟩ := by simpa [vec] using mr
  exact ⟨(0#usize,40#usize),by simp [slack],by simp,by simp⟩

theorem nothing : PlanWhole.Nothing map plan := by
  refine ⟨fun v run => ?_,fun v names run => ?_,rfl⟩
  · obtain rfl := core.result.Result.Ok.inj (ok_injective run)
    simp [written,plan,vec,alloc.vec.Vec.deref]
  · obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj (ok_injective run)).1
    simp [written,plan,vec,alloc.vec.Vec.deref]

/-! ### The plan is meant for the new link -/

private theorem listed {f : List (Nat × Std.U8)} {k v} (h : f.lookup k = some v) : (k,v) ∈ f := by
  induction f with
  | nil => simp at h
  | cons x f ih =>
    obtain ⟨a,b⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      obtain rfl := Option.some.inj h
      obtain rfl : k = a := by simpa using e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Fields that are given as a list lie in a window. -/
private theorem steady {start stop : Nat} {a b : List Std.U8} {f : List (Nat × Std.U8)} {window : Nat → Prop} (size : b.length = a.length)
    (covers : ∀ x ∈ f, window x.1) (same : ∀ k, window k → b[k]? = a[k]?) : Steady (at_ start a stop f) (at_ start b stop f) window := by
  refine ⟨rfl,size,rfl,fun k some_ => ?_,fun k w _ => same k w⟩
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp some_
  exact covers _ (listed h)

theorem in_input : ∀ data, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref (σ := Unit) input = ok data → data = input :=
  fun _ h => (ok_injective h).symm

theorem around_meant : PlanServes.Meant old.image map input PlanWhole.none_ around_
    (at_ 0 [7#u8,3#u8,7#u8,7#u8] 4 [(1,9#u8)]) (at_ 0 [2#u8,3#u8,4#u8,5#u8] 4 [(1,9#u8)]) := by
  refine .window (l := [(1,2)]) rfl ⟨by simp [around_,at_],by simp [around_,at_],by simp [around_,at_,input],by simp [around_],by simp [at_]⟩ rfl ?_ (steady rfl ?_ ?_)
  · refine ⟨⟨_,rfl,by simp [vec,alloc.vec.Vec.deref]⟩,fun i => ⟨([⟨1#usize,2#usize⟩] : List PlanServes.V.Win)[i.val]?,?_,?_⟩⟩
    · simp [bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied,vec,alloc.vec.Vec.deref]
    · rw [← List.getElem?_map]; rfl
  · simp [Inside]
  · intro k ⟨w,m,a,b⟩
    obtain rfl : w = (1,2) := by simpa using m
    obtain rfl : k = 1 := by dsimp only at a b; omega
    rfl

theorem parts_meant : PlanServes.Meant old.image map input PlanWhole.none_ parts
    (at_ 24 [7#u8,3#u8,4#u8,5#u8] 28) (at_ 24 [2#u8,3#u8,4#u8,5#u8] 28) := by
  refine .gaps (fun _ => False) rfl ⟨by simp [parts,at_],by simp [parts,at_],by simp [parts,at_,input],by simp [parts],by simp [at_]⟩
    (steady rfl (by simp) (by simp)) (by simp [vec]) (by simp) fun k lt _ no => ?_
  have pos : k ≠ 0 := by rintro rfl; exact no ⟨0#usize,1#usize,0#usize⟩ (by simp [vec]) (by simp)
  have lt : k < 4 := lt
  interval_cases k
  · exact absurd rfl pos
  all_goals rfl

theorem grown_meant : PlanServes.Meant old.image map input PlanWhole.none_ grown
    (at_ 8 [7#u8,7#u8] 24 [(0,12#u8),(1,13#u8)]) (at_ 8 [2#u8,3#u8,4#u8,5#u8] 24 [(1,12#u8),(2,13#u8)]) := by
  refine .resize rfl (by simp [grown,at_]) (by simp [at_]) (by simp [grown,at_,input]) (by simp [at_]) ?_ ?_
  · intro t mt o x w here run
    obtain rfl : t = moved := by simpa [vec] using mt
    obtain ⟨n,a,b,before,big,_,en,ea,eb,read,ws,we,holds,_⟩ := PlanSections.transplant_sound run
    have two : n.val = 2 := by obtain rfl := ok_injective en; rfl
    have eight : o.val = 8 := here
    have from_ : a.val = 8 := by rw [ea,eight]; rfl
    obtain ⟨answer,_,go,_,is⟩ := FieldRestore.field_exact map ⟨a,b⟩ PlanWhole.none_ (by simp [FieldRestore.Proper,PlanWhole.none_]) (by dsimp only; omega) (Array.repeat 8#usize 0#u8)
    have same := (Prod.mk.inj (ok_injective (go.symm.trans read))).1
    obtain ⟨len,bytes⟩ := is _ same
    dsimp only at len bytes
    have holds : w.bytes.val.take before.val.length = before.val := holds
    intro i lt
    have lt : i < 2 := by omega
    have one := bytes i (by omega)
    rw [← holds,List.getElem?_take_of_lt (by omega),from_] at one
    rw [one]
    interval_cases i <;> rfl
  · intro k some_
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp some_
    have := listed h
    refine ⟨moved,by simp [vec],_,rfl,?_⟩
    simp at this
    rcases this with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem fits : PlanWhole.Fits old.image map plan groups (some data) rest := by
  refine ⟨?_,⟨steady rfl (by simp) (by simp),rfl,rfl,by simp [data,at_]⟩,?_⟩
  · refine .cons (.one (by simp [around_]) fun d h => ?_) (.cons (.absent rfl (by simp [away])) (.cons (.one (by simp [grown]) fun d h => ?_)
      (.cons (.one (by simp [parts]) fun d h => ?_) (.cons (.sizes rfl (.cons ⟨steady rfl (by simp) (by simp),rfl,by decide +kernel,by simp [at_]⟩ .nil)) .nil))))
    · obtain rfl := in_input d h; exact around_meant
    · obtain rfl := in_input d h; exact grown_meant
    · obtain rfl := in_input d h; exact parts_meant
  · intro y my
    obtain rfl : y = _ := by simpa [rest] using my
    refine ⟨by simp [at_],fun _ => False,steady rfl (by simp) (by simp),fun k lt _ => ?_⟩
    have lt : k < 2 := lt
    interval_cases k <;> rfl

/-- **All hypotheses of `patch_exact` hold for this file**, but for the run of the check, which the line below makes. -/
theorem applies {out} (accepted : validate_patch_plan map plan = ok (.Ok out)) :
    ∃ file, PatchedFile.apply slack map (out.operations.val.map (PlanServes.carry id)) = ok file ∧
      PatchedLink.stamped new.zero new.stamp (file.val[·]?) = new.image :=
  PlanWhole.patch_exact keeps apart full fits nothing accepted fills executable id

/-- Lean runs the translated check: this many operations, or none if it refuses. -/
def runs (plan : PlanWhole.Plan Unit) : Option Nat :=
  match (validate_patch_plan map plan).match with
  | .ok (.Ok p) => some p.operations.val.length
  | _ => none

#guard runs plan = some 5
-- The same plan with a build ID in the metadata is refused.
#guard runs {plan with build_id := some ⟨31#u64,4#u32⟩} = none

#print axioms applies

end PlanWholeExample
