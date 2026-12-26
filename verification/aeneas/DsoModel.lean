import DsoComplete
import DsoListedKeys

/-! The assumptions of `claim` don't contradict each other: here is a world in which all of them hold. In it, functions outside of the translation do what
the assumptions say, and the arena and the cells are plain values.

Lean cannot decide whether two structures with fields of the same sizes are the same type. If `Shdr` were `Ehdr`, one cast would have to read bytes in
two ways. So this world needs that the record types are different (`Different`). It also needs a computer with 64 bits, as `Host` does. -/
open Aeneas Aeneas.Std Result
open Stub (unsigned field)
open ParseRun (same)
open bald_dynamic.bald_dso_tables bald_dynamic.bald_dso_definitions
namespace bald_dynamic
set_option maxRecDepth 8192

/-- What the assumptions say about reading a type from bytes: its size, and when bytes hold a value. -/
structure Record where
  type : Type
  size : Nat
  reads : List Std.U8 → type → Prop

/-- The types that the parser reads from the file. -/
def fileRecords : List Record := [
  ⟨bald_elf_abi.Ehdr,64,EhdrOf⟩,⟨bald_elf_abi.Shdr,64,ShdrOf⟩,⟨bald_elf_abi.Phdr,56,PhdrOf⟩,⟨bald_elf_abi.Sym,24,SymOf⟩,⟨bald_elf_abi.Dyn,16,DynOf⟩,
  ⟨bald_elf_abi.Verdef,20,VerdefOf⟩,⟨bald_elf_abi.Verdaux,8,VerdauxOf⟩,⟨bald_elf_abi.Verneed,16,VerneedOf⟩,⟨bald_elf_abi.Vernaux,16,VernauxOf⟩,
  ⟨Std.U8,1,fun l x => l = [x]⟩,⟨Std.U16,2,fun l x => x.val = unsigned l⟩,⟨Std.U32,4,fun l x => x.val = unsigned l⟩,⟨Std.U64,8,fun l x => x.val = unsigned l⟩]

/-- No two of the types are the same. -/
def Different : Prop := (fileRecords.map (·.type)).Nodup

/-! # Functions with a given result -/

open Classical in
/-- Some value with the property, or a failure if there is none. -/
noncomputable def pick {α : Type} (P : α → Prop) : Result α := if h : ∃ x, P x then ok h.choose else fail .undef

theorem pick_ok {α : Type} {P : α → Prop} {x : α} (h : pick P = ok x) : P x := by
  unfold pick at h
  split at h
  · rename_i e; rw [← same h]; exact e.choose_spec
  · simp at h

theorem pick_some {α : Type} {P : α → Prop} (h : ∃ x, P x) : ∃ x, pick P = ok x ∧ P x := by
  refine ⟨h.choose,?_,h.choose_spec⟩
  unfold pick
  rw [dite_eq_left h]

noncomputable def sizeOf_ (T : Type) : Result Std.Usize := pick fun m => ∀ e ∈ fileRecords, e.type = T → m.val = e.size

/-- Bytes hold these values, whichever record has the type. -/
def Holds {T : Type} (s : List Std.U8) (t : List T) : Prop := ∀ e ∈ fileRecords, ∀ h : e.type = T, Rows e.size (fun l x => e.reads l (cast h.symm x)) s t

open Classical in
/-- A cast from bytes gives the values that they hold, or an error if they hold none. The world doesn't have to know other casts. -/
noncomputable def castOf {A T : Type} (s : Slice A) : Result (core.result.Result (Slice T) bytemuck.PodCastError) :=
  if h : ∃ t : Slice T, ∀ h : A = Std.U8, Holds (s.val.map (cast h)) t.val then ok (.Ok h.choose) else ok (.Err .SizeMismatch)

theorem cast_ok_ {T : Type} {s : Slice Std.U8} {t : Slice T} (h : castOf s = ok (.Ok t)) : Holds s.val t.val := by
  unfold castOf at h
  split at h
  · rename_i e
    have := same h
    cases this
    have := e.choose_spec rfl
    rwa [show s.val.map (cast rfl) = s.val from List.map_id _] at this
  · have := same h; cases this

theorem cast_some {T : Type} {s : Slice Std.U8} (h : ∃ t : Slice T, Holds s.val t.val) : ∃ t : Slice T, castOf s = ok (.Ok t) := by
  have e : ∃ t : Slice T, ∀ h : Std.U8 = Std.U8, Holds (s.val.map (cast h)) t.val := by
    obtain ⟨t,holds⟩ := h
    exact ⟨t,fun h => by rwa [show s.val.map (cast h) = s.val from List.map_id _]⟩
  exact ⟨e.choose,by unfold castOf; rw [dite_eq_left e]⟩

theorem cast_returns {A T : Type} (s : Slice A) : ∃ r, castOf (T := T) s = ok r := by
  unfold castOf
  split <;> exact ⟨_,rfl⟩

/-- The bytes of an array of slices behind each other. -/
noncomputable def concatOf {T V : Type} (borrow : core.borrow.Borrow V (Slice T)) (s : Slice V) : Result (alloc.vec.Vec T) :=
  pick fun v => ∃ parts : List (Slice T), List.Forall₂ (fun x y => borrow.borrow x = ok y) s.val parts ∧ v.val = parts.flatMap (·.val)

/-- What `join_runs` makes of the runs. -/
def Joined {K T : Type} (f : core.ops.function.Fn T (Std.Usize × Std.Usize × Std.Usize) K)
    (runs : Slice (alloc.vec.Vec K × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))) (spell : T)
    (out : alloc.vec.Vec K × alloc.vec.Vec Std.U32) : Prop :=
  out.2.val = runs.val.flatMap (·.2.1.val) ++ runs.val.flatMap (·.2.2.val.map (·.2.2)) ∧
    ∃ spelled : List (List K), out.1.val = runs.val.flatMap (·.1.val) ++ spelled.flatten ∧ spelled.length = runs.val.length ∧
      ∀ (r : Std.Usize) (h : r.val < runs.val.length) (h' : r.val < spelled.length),
        List.Forall₂ (fun v k => f.call spell (r,v.1,v.2.1) = ok k) runs.val[r.val].2.2.val spelled[r.val]

noncomputable def lengthOf {I : Type} (i : I) : Result Std.Usize :=
  pick fun n => ∀ h : I = core.ops.range.Range Std.Usize, n.val = (cast h i).end.val - (cast h i).start.val

/-- The GNU hash of a name. -/
def hashOf (l : List Std.U8) : Std.U32 := ⟨BitVec.ofNat 32 (l.foldl (fun h c => h * 33 + c.val) 5381)⟩

noncomputable def replicateOf {T : Type} (n : Std.Usize) (x : T) : Slice T := .from (List.replicate n.val x) (by simp; scalar_tac)

/-! # The world -/

structure World

/-- A cell holds a map or none, and an iterator over a map has the entries that are left. Nothing depends on the other types. -/
instance : Foreign World := by
  constructor <;> first
    | exact Option (std.collections.hash.map.HashMap (Slice Std.U8) DsoSym)
    | exact fun _ => Unit
    | exact fun K V => List (K × V)

noncomputable instance : Calls World := by
  constructor <;> first
    | exact fun {K V} (m : std.collections.hash.map.HashMap K V) => ok m.entries
    | exact fun {K V} (l : List (K × V)) => ok (l.head?,l.tail)
    | exact fun {K V} (l : List (K × V)) => ok (l.head?.map (·.2),l.tail)
    | exact ok false
    | exact ok none
    | exact fun T => sizeOf_ T
    | exact fun m => ok (some m)
    | exact fun c => ok c
    | exact fun once c make => match c with | some m => ok m | none => once.call_once make ()
    | exact fun _ _ s => castOf s
    | exact fun _ borrow s => concatOf borrow s
    | exact fun _ f _ runs spell => pick (Joined f runs spell)
    | exact fun f _ c => do let r ← f.call_once c none; ok r.1
    | exact fun _ _ v => ok v
    | exact fun _ a s => ok (s,a)
    | exact fun _ a n x => ok (replicateOf n x,a)
    | exact fun _ x => ok x
    | exact fun _ once _ _ make => once.call_once make ()
    | exact fun (s : Slice Std.U8) => pick fun n : Std.Usize => n.val = s.val.findIdx (· == 0#u8)
    | exact fun {_ _} (_ : core.iter.traits.exact_size.ExactSizeIterator _ _) i => lengthOf i
    | exact fun _ => ok 0#usize
    | exact fun _ _ => ok 0#usize
    | exact fun (s : Slice Std.U8) => ok (hashOf s.val)
    | exact fun _ _ _ => ok 0#u32
    | exact fun _ _ _ => ok ⟨[]⟩
    | exact fun _ _ _ _ => ok ⟨[]⟩
    | exact fun _ _ (v : alloc.vec.Vec _) => ok (.from v.val v.property)
    | exact fun _ _ (_ : Std.Usize) => ok ((() : Unit) : records.Records (σ := World) _)
    | (intros; exact fail .undef)

/-! # Reading types from bytes -/

theorem record_unique (different : Different) {e e' : Record} (m : e ∈ fileRecords) (m' : e' ∈ fileRecords) (same : e'.type = e.type) : e' = e :=
  List.inj_on_of_nodup_map different m' m same

theorem size_law {e : Record} (m : e ∈ fileRecords) {n : Std.Usize} (h : core.mem.size_of (σ := World) e.type = ok n) : n.val = e.size :=
  pick_ok (P := fun m : Std.Usize => ∀ e' ∈ fileRecords, e'.type = e.type → m.val = e'.size) h e m rfl

theorem size_some (different : Different) {e : Record} (m : e ∈ fileRecords) (small : e.size ≤ 64) : ∃ n, core.mem.size_of (σ := World) e.type = ok n := by
  have : ∃ n : Std.Usize, ∀ e' ∈ fileRecords, e'.type = e.type → n.val = e'.size :=
    ⟨.ofNatCore e.size (by scalar_tac),fun e' m' same => by rw [record_unique different m m' same]; rfl⟩
  obtain ⟨n,run,_⟩ := pick_some this
  exact ⟨n,run⟩

theorem casts_law (e : Record) (m : e ∈ fileRecords) (pod : bytemuck.pod.Pod e.type) : Casts World pod e.size e.reads where
  size _ h := size_law m h
  tried _ _ h := cast_ok_ h e m rfl

/-- Whole records can be read, if each run of bytes of the right size is a record. -/
theorem casts_some (different : Different) (e : Record) (m : e ∈ fileRecords) (positive : 0 < e.size) (each : ∀ l : List Std.U8, l.length = e.size → ∃ x, e.reads l x)
    (pod : bytemuck.pod.Pod e.type) (s : Slice Std.U8) (whole : e.size ∣ s.val.length) :
    ∃ t, bytemuck.try_cast_slice (σ := World) (bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod)
      (bytemuck.anybitpattern.AnyBitPattern.Blanket pod) s = ok (.Ok t) := by
  obtain ⟨k,k_⟩ := whole
  have rows (i : Fin k) : ∃ x, e.reads (field s.val (i.val*e.size) e.size) x := by
    apply each
    have : (i.val+1)*e.size ≤ k*e.size := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul] at this
    rw [field,List.length_take,List.length_drop,k_,Nat.mul_comm e.size k]
    omega
  choose f read using rows
  have few : (List.ofFn f).length ≤ Std.Usize.max := by
    have := s.property
    rw [List.length_ofFn]
    have : k ≤ e.size*k := Nat.le_mul_of_pos_left _ positive
    omega
  refine cast_some ⟨.from (List.ofFn f) few,fun e' m' same => ?_⟩
  obtain rfl := record_unique different m m' same
  rw [Slice.from_val]
  refine ⟨by rw [List.length_ofFn,k_,Nat.mul_comm],fun i x at_ => ?_⟩
  rw [List.getElem?_ofFn] at at_
  split at at_
  · rename_i h; cases at_; exact read ⟨i,h⟩
  · cases at_

/-- A number of `n` bytes. -/
theorem word {ty : UScalarTy} (l : List Std.U8) (k n : Nat) (bits : ty.numBits = 8*n) : ∃ x : UScalar ty, x.val = unsigned (field l k n) := by
  have small : unsigned (field l k n) < 2^ty.numBits := by
    refine Nat.lt_of_lt_of_le (below _) ?_
    rw [bits,Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)
  exact ⟨.ofNatCore _ small,rfl⟩

/-! # Each assumption -/

/-- The cell of this world is the map that it holds. -/
def held_ (c : cell.MapCell (σ := World)) : Option Map := c

theorem cells : Cells World held_ where
  record _ _ _ _ := rfl
  get _ := rfl
  fill _ _ _ := rfl
  empty _ := rfl
  shared _ _ := rfl
  quiet := rfl

/-- A walk over a map meets each entry once. -/
theorem each_entry : EachEntry World := by
  intro m
  refine ⟨m.entries,m.entries,rfl,?_,.refl _⟩
  induction m.entries with
  | nil => exact .nil (j := []) rfl
  | cons x xs ih => exact .cons (j := xs) rfl ih

theorem allocates : Allocates World held_ where
  fresh c h := by rw [← same h]; rfl
  copied h := (same h).symm

theorem joins : Joins World where
  keep _ _ := rfl
  join {_ _ _ f _ runs spell _} h := pick_ok (P := Joined f runs spell) h

theorem concats : Concats World := by
  intro s v h
  obtain ⟨parts,are,all⟩ := pick_ok h
  have : parts = s.val := by
    clear all h
    generalize s.val = xs at are
    induction are with
    | nil => rfl
    | cons one _ ih => rw [ih,← same one]
  rw [all,this]

theorem arena : Arena World where
  within {_ _ f st c r} h := by
    refine ⟨none,?_⟩
    change (do let r ← f.call_once c none; ok r.1) = ok r at h
    peel h with x run
    exact ⟨x.2,by rw [run,← same h]⟩
  filled h := by have := same h; cases this; exact Slice.from_val _ _

theorem host (wide : System.Platform.numBits = 64) : Host World where
  wide := wide
  nul_len {s _} h := pick_ok (P := fun n : Std.Usize => n.val = s.val.findIdx (· == 0#u8)) h

theorem layouts : Layouts World where
  file := casts_law ⟨_,64,EhdrOf⟩ (by simp [fileRecords]) _
  section_ := casts_law ⟨_,64,ShdrOf⟩ (by simp [fileRecords]) _
  sym := casts_law ⟨_,24,SymOf⟩ (by simp [fileRecords]) _
  dyn := casts_law ⟨_,16,DynOf⟩ (by simp [fileRecords]) _
  program := casts_law ⟨_,56,PhdrOf⟩ (by simp [fileRecords]) _

theorem defined_layouts : DefinedLayouts World where
  verdef := casts_law ⟨_,20,VerdefOf⟩ (by simp [fileRecords]) _
  verdaux := casts_law ⟨_,8,VerdauxOf⟩ (by simp [fileRecords]) _

/-! # Records of any bytes -/

section shapes
variable (l : List Std.U8)

theorem file_shape (h : l.length = 64) : ∃ x, EhdrOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U16) l 16 2 rfl
  obtain ⟨b,b_⟩ := word (ty := .U16) l 18 2 rfl
  obtain ⟨c,c_⟩ := word (ty := .U64) l 32 8 rfl
  obtain ⟨d,d_⟩ := word (ty := .U64) l 40 8 rfl
  obtain ⟨e,e_⟩ := word (ty := .U16) l 54 2 rfl
  obtain ⟨f,f_⟩ := word (ty := .U16) l 56 2 rfl
  obtain ⟨g,g_⟩ := word (ty := .U16) l 58 2 rfl
  obtain ⟨i,i_⟩ := word (ty := .U16) l 60 2 rfl
  exact ⟨⟨Array.make 16#usize (l.take 16) (by simp [h]),a,b,0#u32,0#u64,c,d,0#u32,0#u16,e,f,g,i,0#u16⟩,⟨by simp,a_,b_,c_,d_,e_,f_,g_,i_⟩⟩

theorem section_shape : ∃ x, ShdrOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
  obtain ⟨b,b_⟩ := word (ty := .U32) l 4 4 rfl
  obtain ⟨c,c_⟩ := word (ty := .U64) l 8 8 rfl
  obtain ⟨d,d_⟩ := word (ty := .U64) l 24 8 rfl
  obtain ⟨e,e_⟩ := word (ty := .U64) l 32 8 rfl
  obtain ⟨f,f_⟩ := word (ty := .U32) l 40 4 rfl
  obtain ⟨g,g_⟩ := word (ty := .U32) l 44 4 rfl
  obtain ⟨h,h_⟩ := word (ty := .U64) l 48 8 rfl
  obtain ⟨i,i_⟩ := word (ty := .U64) l 56 8 rfl
  exact ⟨⟨a,b,c,0#u64,d,e,f,g,h,i⟩,⟨a_,b_,c_,d_,e_,f_,g_,h_,i_⟩⟩

theorem program_shape : ∃ x, PhdrOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
  obtain ⟨b,b_⟩ := word (ty := .U32) l 4 4 rfl
  obtain ⟨c,c_⟩ := word (ty := .U64) l 16 8 rfl
  obtain ⟨d,d_⟩ := word (ty := .U64) l 40 8 rfl
  exact ⟨{ p_type := a, p_flags := b, p_offset := 0#u64, p_vaddr := c, p_paddr := 0#u64, p_filesz := 0#u64, p_memsz := d, p_align := 0#u64 },⟨a_,b_,c_,d_⟩⟩

theorem symbol_shape : ∃ x, SymOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
  obtain ⟨b,b_⟩ := word (ty := .U8) l 4 1 rfl
  obtain ⟨c,c_⟩ := word (ty := .U8) l 5 1 rfl
  obtain ⟨d,d_⟩ := word (ty := .U16) l 6 2 rfl
  obtain ⟨e,e_⟩ := word (ty := .U64) l 8 8 rfl
  obtain ⟨f,f_⟩ := word (ty := .U64) l 16 8 rfl
  exact ⟨⟨a,b,c,d,e,f⟩,⟨a_,b_,c_,d_,e_,f_⟩⟩

theorem dynamic_shape : ∃ x, DynOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U64) l 8 8 rfl
  exact ⟨{ d_tag := ⟨BitVec.ofNat 64 (unsigned (field l 0 8))⟩, d_val := a },⟨rfl,a_⟩⟩

theorem verdef_shape : ∃ x, VerdefOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U16) l 0 2 rfl
  obtain ⟨b,b_⟩ := word (ty := .U16) l 4 2 rfl
  obtain ⟨c,c_⟩ := word (ty := .U16) l 6 2 rfl
  obtain ⟨d,d_⟩ := word (ty := .U32) l 12 4 rfl
  obtain ⟨e,e_⟩ := word (ty := .U32) l 16 4 rfl
  exact ⟨{ vd_version := a, vd_flags := 0#u16, vd_ndx := b, vd_cnt := c, vd_hash := 0#u32, vd_aux := d, vd_next := e },⟨a_,b_,c_,d_,e_⟩⟩

theorem verdaux_shape : ∃ x, VerdauxOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U32) l 0 4 rfl
  exact ⟨{ vda_name := a, vda_next := 0#u32 },⟨a_⟩⟩

theorem verneed_shape : ∃ x, VerneedOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U16) l 2 2 rfl
  obtain ⟨b,b_⟩ := word (ty := .U32) l 8 4 rfl
  obtain ⟨c,c_⟩ := word (ty := .U32) l 12 4 rfl
  exact ⟨{ vn_version := 0#u16, vn_cnt := a, vn_file := 0#u32, vn_aux := b, vn_next := c },⟨a_,b_,c_⟩⟩

theorem vernaux_shape : ∃ x, VernauxOf l x := by
  obtain ⟨a,a_⟩ := word (ty := .U16) l 6 2 rfl
  obtain ⟨b,b_⟩ := word (ty := .U32) l 8 4 rfl
  obtain ⟨c,c_⟩ := word (ty := .U32) l 12 4 rfl
  exact ⟨{ vna_hash := 0#u32, vna_flags := 0#u16, vna_other := a, vna_name := b, vna_next := c },⟨a_,b_,c_⟩⟩

theorem number_shape {ty : UScalarTy} (n : Nat) (bits : ty.numBits = 8*n) (h : l.length = n) : ∃ x : UScalar ty, x.val = unsigned l := by
  obtain ⟨x,is⟩ := word l 0 n bits
  exact ⟨x,by rw [is,field,List.drop_zero,← h,List.take_length]⟩
end shapes

/-- Bytes hold any of the records, if there are enough of them. -/
theorem shaped : ∀ e ∈ fileRecords, 0 < e.size ∧ e.size ≤ 64 ∧ ∀ l : List Std.U8, l.length = e.size → ∃ x, e.reads l x := by
  intro e m
  simp only [fileRecords,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,by decide,file_shape⟩
  · exact ⟨by decide,by decide,fun l _ => section_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => program_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => symbol_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => dynamic_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => verdef_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => verdaux_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => verneed_shape l⟩
  · exact ⟨by decide,by decide,fun l _ => vernaux_shape l⟩
  · exact ⟨by decide,by decide,fun l h => List.length_eq_one_iff.mp h⟩
  · exact ⟨by decide,by decide,fun l h => number_shape l 2 rfl h⟩
  · exact ⟨by decide,by decide,fun l h => number_shape l 4 rfl h⟩
  · exact ⟨by decide,by decide,fun l h => number_shape l 8 rfl h⟩

theorem casts_at (different : Different) (e : Record) (m : e ∈ fileRecords) (pod : bytemuck.pod.Pod e.type) (a : Nat) (d : List Std.U8) :
    CastsAt World pod e.size a d where
  size := size_some different m (shaped e m).2.1
  tried s _ _ _ whole := casts_some different e m (shaped e m).1 (shaped e m).2.2 pod s whole

theorem placed (different : Different) (e : Record) (m : e ∈ fileRecords) (pod : bytemuck.pod.Pod e.type) (d : List Std.U8) : Placed World pod e.size d := by
  intro s p _ fits is
  refine casts_some different e m (shaped e m).1 (shaped e m).2.2 pod s ⟨1,?_⟩
  rw [is,field,List.length_take,List.length_drop]
  omega

theorem assumed (wide : System.Platform.numBits = 64) (different : Different) (d : List Std.U8) : Assumed World d held_ where
  host := host wide
  defined_ := defined_layouts
  needed := {
    verneed := casts_law ⟨_,16,VerneedOf⟩ (by simp [fileRecords]) _
    vernaux := casts_law ⟨_,16,VernauxOf⟩ (by simp [fileRecords]) _
    need_at := placed different ⟨_,16,VerneedOf⟩ (by simp [fileRecords]) _ d
    aux_at := placed different ⟨_,16,VernauxOf⟩ (by simp [fileRecords]) _ d }
  half := casts_law ⟨_,2,_⟩ (by simp [fileRecords]) _
  words := casts_law ⟨_,4,_⟩ (by simp [fileRecords]) _
  wides := casts_law ⟨_,8,_⟩ (by simp [fileRecords]) _
  cells := cells

/-! # What returns -/

theorem runs_joined {K T : Type} (copy : core.marker.Copy K) (f : core.ops.function.Fn T (Std.Usize × Std.Usize × Std.Usize) K) (par)
    (runs : Slice (alloc.vec.Vec K × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))) (spell : T)
    (each : ∀ (r : Std.Usize) (h : r.val < runs.val.length), ∀ v ∈ runs.val[r.val].2.2.val, ∃ k, f.call spell (r,v.1,v.2.1) = ok k)
    (few : (runs.val.map (·.1.val.length)).sum + (runs.val.map (·.2.2.val.length)).sum ≤ Std.Usize.max)
    (few' : (runs.val.map (·.2.1.val.length)).sum + (runs.val.map (·.2.2.val.length)).sum ≤ Std.Usize.max) :
    ∃ out, join_runs (σ := World) copy f par runs spell = ok out := by
  classical
  have some_ (i : Fin runs.val.length) : ∃ ks : List K, List.Forall₂
      (fun v k => f.call spell (.ofNatCore i.val (by have := runs.property; scalar_tac),v.1,v.2.1) = ok k) runs.val[i.val].2.2.val ks := by
    have here_ := each (.ofNatCore i.val (by have := runs.property; scalar_tac)) i.isLt
    change ∀ v ∈ runs.val[i.val].2.2.val, _ at here_
    generalize runs.val[i.val].2.2.val = vs at here_
    induction vs with
    | nil => exact ⟨[],.nil⟩
    | cons v vs ih =>
      obtain ⟨ks,rest⟩ := ih fun v mem => here_ v (List.mem_cons_of_mem _ mem)
      obtain ⟨k,run⟩ := here_ v List.mem_cons_self
      exact ⟨k::ks,.cons run rest⟩
  choose spelled are using some_
  have total : (List.ofFn spelled).flatten.length = (runs.val.map (·.2.2.val.length)).sum := by
    rw [List.length_flatten]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp only [List.getElem_map,List.getElem_ofFn]
      exact (are ⟨i,by simpa using h⟩).length_eq.symm
  have : ∃ out, Joined f runs spell out := by
    refine ⟨(.from (runs.val.flatMap (·.1.val) ++ (List.ofFn spelled).flatten) ?_,
      .from (runs.val.flatMap (·.2.1.val) ++ runs.val.flatMap (·.2.2.val.map (·.2.2))) ?_),?_,List.ofFn spelled,?_,by simp,?_⟩
    · rw [List.length_append,total,List.length_flatMap]; exact few
    · rw [List.length_append,List.length_flatMap,List.length_flatMap]; simpa using few'
    · simp
    · simp
    · intro r h h'
      rw [List.getElem_ofFn]
      exact are ⟨r.val,h⟩
  obtain ⟨out,run,_⟩ := pick_some this
  exact ⟨out,run⟩

/-- What fits in 64 bits. -/
theorem most (wide : System.Platform.numBits = 64) : 2^63 ≤ Std.Usize.max := by
  have : Std.Usize.numBits = 64 := by rw [Std.Usize.numBits_def]; exact wide
  rw [Std.Usize.max,this]; decide

theorem symbol_calls (wide : System.Platform.numBits = 64) : SymbolCalls World where
  scans s := by
    have : ∃ n : Std.Usize, n.val = s.val.findIdx (· == 0#u8) :=
      ⟨.ofNatCore (s.val.findIdx (· == 0#u8)) (by have := s.property; have := List.findIdx_le_length (xs := s.val) (p := (· == 0#u8)); scalar_tac),rfl⟩
    obtain ⟨n,run,_⟩ := pick_some this
    exact ⟨n,run⟩
  owner s := ⟨s,rfl⟩
  concat s few := by
    have few : (s.val.flatMap (·.val)).length ≤ Std.Usize.max := Nat.le_trans (Nat.le_of_lt few) (Nat.le_trans (by decide) (most wide))
    have : ∃ v : alloc.vec.Vec Std.U8, ∃ parts : List (Slice Std.U8),
        List.Forall₂ (fun x y => (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)).borrow x = ok y) s.val parts ∧ v.val = parts.flatMap (·.val) := by
      refine ⟨.from _ few,s.val,?_,by simp⟩
      induction s.val with
      | nil => exact .nil
      | cons x xs ih => exact .cons rfl ih
    obtain ⟨v,run,_⟩ := pick_some this
    exact ⟨v,run⟩

theorem scan_calls (wide : System.Platform.numBits = 64) : ScanCalls World where
  toSymbolCalls := symbol_calls wide
  length r := by
    have : ∃ n : Std.Usize, ∀ h : core.ops.range.Range Std.Usize = core.ops.range.Range Std.Usize, n.val = (cast h r).end.val - (cast h r).start.val :=
      ⟨.ofNatCore (r.end.val - r.start.val) (by scalar_tac),fun _ => rfl⟩
    obtain ⟨n,run,is⟩ := pick_some this
    exact ⟨n,run,is rfl⟩
  workers := ⟨_,rfl⟩
  joins f par runs spell each paired few := runs_joined _ f par runs spell each (Nat.le_trans few (Nat.le_trans (by decide) (most wide)))
    (by rw [show runs.val.map (·.2.1.val.length) = runs.val.map (·.1.val.length) from List.map_congr_left paired]; exact Nat.le_trans few (Nat.le_trans (by decide) (most wide)))
  room _ _ _ := ⟨_,rfl⟩
  base _ := ⟨_,rfl⟩
  copied _ _ := ⟨_,rfl⟩
  cell := ⟨_,rfl⟩
  values m := by
    refine ⟨m.entries,m.entries.map (·.2),rfl,?_⟩
    induction m.entries with
    | nil => exact .nil (t := []) rfl
    | cons x xs ih => exact .cons (t := xs) rfl ih

theorem file_calls (wide : System.Platform.numBits = 64) : FileCalls World where
  toScanCalls := scan_calls wide
  search _ _ := ⟨_,rfl⟩
  arena f st c each := by
    obtain ⟨r,run⟩ := each none
    refine ⟨r.1,?_⟩
    change (do let r ← f.call_once c none; ok r.1) = ok r.1
    rw [run]; simp
  copies _ _ := ⟨_,rfl⟩
  fills _ _ := ⟨_,rfl⟩
  retained _ _ := ⟨_,rfl⟩
  maps _ := ⟨_,rfl⟩
  full _ := ⟨_,rfl⟩
  sets _ := ⟨_,rfl⟩
  features _ _ _ := ⟨_,rfl⟩

/-- A cast of bytes to bytes keeps them. -/
theorem raw_bytes : Casts World U8.Insts.BytemuckPodPod 1 fun l x => l = [x] := casts_law ⟨_,1,fun l x => l = [x]⟩ (by simp [fileRecords]) _

theorem returning (wide : System.Platform.numBits = 64) (different : Different) (d : List Std.U8) : Returning World d where
  calls := file_calls wide
  tables := {
    forward _ := ⟨0#usize,rfl,Nat.zero_le _⟩
    back _ := ⟨0#usize,rfl,Nat.zero_le _⟩
    trusted := ⟨_,rfl⟩
    wide := fun s => cast_returns s
    narrow := fun s => cast_returns s }
  file := {
    sym := casts_at different ⟨_,24,SymOf⟩ (by simp [fileRecords]) _ _ d
    dyn := casts_at different ⟨_,16,DynOf⟩ (by simp [fileRecords]) _ _ d
    byte := casts_at different ⟨Std.U8,1,fun l x => l = [x]⟩ (by simp [fileRecords]) _ _ d
    file := casts_at different ⟨_,64,EhdrOf⟩ (by simp [fileRecords]) _ _ d
    section_ := casts_at different ⟨_,64,ShdrOf⟩ (by simp [fileRecords]) _ _ d
    program := casts_at different ⟨_,56,PhdrOf⟩ (by simp [fileRecords]) _ _ d
    half := casts_at different ⟨Std.U16,2,fun l x => x.val = unsigned l⟩ (by simp [fileRecords]) _ _ d }
  defined_ := {
    verdef := casts_at different ⟨_,20,VerdefOf⟩ (by simp [fileRecords]) _ _ d
    verdaux := casts_at different ⟨_,8,VerdauxOf⟩ (by simp [fileRecords]) _ _ d
    scans := (symbol_calls wide).scans }
  needed := {
    verneed := casts_at different ⟨_,16,VerneedOf⟩ (by simp [fileRecords]) _ _ d
    vernaux := casts_at different ⟨_,16,VernauxOf⟩ (by simp [fileRecords]) _ _ d
    scans := (symbol_calls wide).scans }
  raw := ⟨raw_bytes.size,fun s t h => ⟨(raw_bytes.tried s t h).1,fun _ _ _ => trivial⟩⟩

/-- **The assumptions of `claim` hold together** in this world, so they don't contradict each other, and the claim follows without them. -/
theorem claim_holds (wide : System.Platform.numBits = 64) (different : Different) (par storage) :
    SystemLink.Stages.LibraryClaim (libraryOf (σ := World) par storage) (Tables (σ := World) par storage) :=
  claim (content := held_) (fun d => assumed wide different d.val) (fun d => returning wide different d.val) joins concats arena layouts allocates
    (fun h => by rw [← same h]; exact Slice.from_val _ _) par storage

#print axioms claim_holds
end bald_dynamic
