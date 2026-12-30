import SeedNames
import EagerTells
import TableLookup
import EvaluateRules
import EvaluateSorts

/-! An object with one symbol, an undefined `a`, which the member of an archive behind it defines. The reference goes to the queue, and the
events of the named files have it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace SeedExample
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem ok_is {T : Type} {x y : T} (h : (ok x : Result T) = ok y) : y = x := by simpa using h.symm
abbrev Text := Slice Std.U8
def vec {T : Type} (l : List T) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec T := alloc.vec.Vec.from l (by scalar_tac)
def list {T : Type} (l : List T) (h : l.length ≤ 100 := by decide) : Slice T := .from l (by scalar_tac)
def a : Text := list [97#u8]
scoped instance : Foreign Unit := by constructor <;> intros <;> exact Unit
abbrev MemberIndex := bald_resolve_lazy_providers.MemberIndex
def mem (n : Std.U32) (h : n.val ≠ 0 := by decide) : MemberIndex := ⟨⟨n, by scalar_tac⟩⟩
@[instance_reducible] scoped instance : Calls Unit := by
  constructor <;> first
  | exact fun (_ : Text) (_ : Std.U32) => ok a
  | exact fun _ (_ : Text) (_ : Std.U32) => ok (a,0#u64,1#u64)
  | exact fun (_ : bald_input_types.ObjectFile (σ := Unit)) => ok (list [⟨1#u32,0#u32,0#u64,1#u64⟩] : Slice bald_input_facts.member.GsymMeta)
  | exact fun (c : bald_resolve_extract_chosen.Chosen (σ := Unit)) (_ : Std.Usize) => ok c
  | exact fun {_} _ (c : bald_resolve_extract_chosen.Chosen (σ := Unit)) _ _ _ => ok c
  | exact fun (_ : bald_resolve_lazy_table.EntryRef) (_ : bald_resolve_lazy_table.LazyTable) => ok (.None,mem 3#u32,some (mem 3#u32))
  | exact fun (_ : bald_resolve_lazy_table.EntryRef) (_ : bald_resolve_lazy_table.LazyTable) => (ok ⟨(0#u8,id),mem 3#u32⟩ : Result bald_resolve_lazy_table.LazyMatch)
  | exact fun (i : Std.Usize) => (ok (UScalar.cast .U32 i : Std.U32) : Result bald_input_types.FileId)
  | exact fun x => ok x
  | (intros; first | exact ok none | exact ok () | exact ok (.Ok ()) | exact ok false | exact ok 0#usize | exact fail .undef)
def asks : bald_elf_abi.Sym := ⟨1#u32,0x10#u8,0#u8,0#u16,0#u64,0#u64⟩
def object_ : bald_input_types.ObjectFile (σ := Unit) := by
  constructor
  case symbols => exact list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,asks]
  case strtab => exact list [0#u8,97#u8,0#u8]
  case first_global => exact 1#usize
  case «name» => exact toStr ""
  case comdat_offsets => exact Array.repeat _ 0#u32
  all_goals first | exact () | exact none | exact false | exact list [] | exact 0#u16 | exact 0#u32 | exact 0#u64 | exact 0#usize
/-- An object that needs `a` and defines it too. -/
def both : bald_input_types.ObjectFile (σ := Unit) := {object_ with symbols := list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,asks,{asks with st_shndx := 1#u16}]}
abbrev LazyTable := bald_resolve_lazy_table.LazyTable
def pair : bald_resolve_lazy_buffers.StatePair := ⟨(0#u8,id),(0#u8,id)⟩
def order : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder :=
  ⟨vec [4#u32, 4#u32, 4#u32, 4#u32, 4#u32, 4#u32], none, vec [], vec [0#u32, 1#u32, 1#u32, 3#u32, 4#u32, 5#u32], false, false, false, false⟩
/-- The number of the name in the table. -/
def first_ : bald_resolve_lazy_table.EntryRef := ⟨⟨⟨4#usize,by scalar_tac⟩⟩,()⟩
/-- The archives define the name in input 2. -/
def table : LazyTable where
  default_guards := ⟨[]⟩
  default_plain := ⟨[]⟩
  plain_versions := ⟨[]⟩
  queries := none
  slots := ⟨vec [pair], vec [some ⟨mem 3#u32, some (mem 3#u32)⟩]⟩
  shards := vec [[⟨1#u64,first_.ordinal,1#u32⟩]]
  key_ranges := none
  shard_mask := 0#usize
  bloom := vec [1#u64]
  providers := ⟨[]⟩
  later_definers := none
  order := order
theorem may_ : table.may_contain 0#u64 = ok true := by
  unfold bald_resolve_lazy_table.LazyTable.may_contain
  exact (Straight.pass TableLookup.first_slot _).trans ((Straight.pass (x := 1#u64) rfl _).trans ((Straight.pass (x := 1#u64) rfl _).trans rfl))
run_def metas : bald_input_types.ObjectFile.gsym_meta_all both
run_def seed0 : (bald_resolve_extract_seed_inputs.FileSeed.Insts.CoreDefaultDefault.default)
def names : core.ops.function.Fn Unit Text (Option Text) := ⟨⟨⟨fun _ _ => ok none⟩, fun f _ => ok (none, f)⟩, fun _ _ => ok none⟩
theorem key_ : first_.ordinal.key = ok 1#usize := by
  obtain ⟨k,run,is⟩ := ProviderPick.key_exact first_
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq is))
run_def seed1 : (bald_resolve_extract_seed_inputs.scan_symbols (σ := Unit) false () 5#usize both table ⟨0#usize,2#usize⟩ seed0) using may_, key_
theorem collected_at {file : Std.Usize} {seed} (run : bald_resolve_extract_seed_inputs.scan_symbols (σ := Unit) false () file both table ⟨0#usize,2#usize⟩ seed0 = ok seed) :
    bald_resolve_extract_seed_inputs.collect_object_seed (σ := Unit) false names .alone () file both table () false seed0 = ok seed := by
  obtain ⟨n,size,much⟩ := SeedCollect.chunk_exact
  unfold bald_resolve_extract_seed_inputs.collect_object_seed
  refine (Straight.pass (x := 1#usize) rfl _).trans ?_
  refine (Straight.pass rfl _).trans ?_
  refine (Straight.pass (x := 2#usize) (by first | (obtain ⟨z,run,is⟩ := Straight.result (Std.Usize.sub_spec (x := 3#usize) (y := 1#usize) (by decide)); exact run.trans (congrArg ok (UScalar.eq_of_val_eq (by have := is.1; simp at this ⊢; omega)))) | exact congrArg ok (Evaluate.sub_ both.symbols.len 1#usize 3 1 2 rfl rfl rfl (by rcases System.Platform.numBits_eq with h | h <;> (show 2 < 2^System.Platform.numBits; rw [h]; decide)))) _).trans ?_
  refine (Straight.pass size _).trans ?_
  refine (ite_eq_left (by change (2 : Nat) ≤ n.val; omega)).trans ?_
  exact run
theorem collected : bald_resolve_extract_seed_inputs.collect_object_seed (σ := Unit) false names .alone () 5#usize both table () false seed0 = ok seed1 := collected_at seed1_run
run_def hashed : bald_input_types.ObjectFile.sym_name_hashed2_at both () 1#usize
theorem known : SeedRows.Object_ (σ := Unit) () both where
  plain := by simp [both,list,asks]
  room := by change 3 + 2^15 ≤ _; scalar_tac
  hashed metadata run fg first := by
    obtain rfl : metas = metadata := by simpa using metas_run.symm.trans run
    intro i j m at_ is s here
    match h : i.val with
    | 0 =>
      rw [h] at at_; cases at_
      obtain rfl : j = 1#usize := UScalar.eq_of_val_eq (by rw [is,h,first]; rfl)
      exact ⟨_,_,hashed_run⟩
    | n+1 => rw [h] at at_; cases at_
/-- **The reference is in the queue**, and leads to input 2. **The definition is noted**, because the object is input 5, behind the archive. -/
theorem queued : ∃ qss, seed1.queue.val = (SeedRows.Added.all qss).queue ∧ seed1.shadows.val = (SeedRows.Added.all qss).names ∧
    List.Forall₂ (SeedRows.Global table () both 5#usize 1) [0,1] qss ∧ seed1.queue.val.map (fun q => q.fallback.inner.val.val) = [3] ∧ seed1.shadows.val = [first_] := by
  obtain ⟨es,ds,qss,gets,plain,each⟩ := SeedCollect.seeds_exact known collected
  obtain ⟨rfl,rfl⟩ := plain rfl
  exact ⟨qss,gets.queue,gets.names,each,by decide,rfl⟩

/-! The events of the named files: the object, and a member of an archive behind it. -/
open LinkResolve (Object Place)
def user : Object := ⟨[],[],[],some 0,[],[],[],[⟨1,false⟩],{}⟩
def giver : Object := ⟨[],[⟨1,0,0,1,0,0,none⟩],[],some 1,[],[],[],[],{}⟩
def two : bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder :=
  ⟨vec [4#u32,4#u32],none,vec [],vec [0#u32,1#u32],false,false,false,false⟩
def archives : DrainRun.Archives where
  base := {table with order := two}
  file i := if i = 0 then some user else if i = 1 then some giver else none
  member i := if i = 1 then some giver else none
  entry k := if k = 1 then some first_ else none
def spot (i : Nat) : Place := if i = 0 then ⟨0,0,0⟩ else ⟨0,1,0⟩
def place (o : Object) : Place := if o = user then ⟨0,0,0⟩ else ⟨0,1,0⟩
/-- `true` stands for the object. -/
def input : bald_resolve_extract_types.ExtractionInput Bool where
  group_input_kept _ := ok false
  group_event_pass _ := ok 0#u32
  is_plugin_input _ := ok false
  grouped _ := ok false
  extraction_view f := ok (if f then .Object object_ else .Summary (toStr "") (list []) (.Ready (list [.StrongDef a])) (list []) true)
  unfiltered_view _ := fail .undef
  extraction_queries_complete _ := ok true
  archive_name_len _ := ok 0#u32
  rank _ := ok 0#u32
  read_until _ := ok 0#u32
def files : Slice Bool := list [true,false]
run_def events : bald_resolve_group_growing.eager.collect input names .alone files two none ()

theorem kinds : EagerList.Static input files.val where
  kinds f _ w view := by
    cases f
    · obtain rfl := ok_is view
      exact .inr (.inl ⟨_,_,_,_,rfl⟩)
    · obtain rfl := ok_is view
      exact .inl ⟨_,rfl⟩
  first _ _ p run := ok_is run
theorem speaks : EagerTells.Speaks names () (fun _ => 1) object_ user where
  asks d m := by
    have : DrainRun.hard user = [⟨user,⟨1,false⟩,false⟩] := by decide +kernel
    rw [this] at m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨asks,by simp [EagerTells.globals,object_,list],rfl,fun _ _ _ _ => rfl⟩
  strong _ _ _ _ _ _ _ := ⟨⟨user,⟨1,false⟩,false⟩,by decide +kernel,rfl⟩
  gives s m no := by
    have : s = asks := by simpa [EagerTells.globals,object_,list] using m
    subst this; cases no
theorem named : EagerTells.Named_ input names () (fun _ => 1) archives [] [user] files.val where
  size := rfl
  object i f obj at_ view := by
    match i with
    | 0 =>
      cases at_
      obtain rfl : object_ = obj := by simpa [input] using view
      exact ⟨user,rfl,by simp,by simp,speaks⟩
    | 1 => cases at_; simp [input] at view
    | _+2 => simp [files,list] at at_
  archived i f _ _ _ _ _ at_ view p file := by
    match i with
    | 0 => cases at_; simp [input] at view
    | 1 => obtain rfl : giver = p := by simpa [archives] using file
           decide
    | _+2 => simp [files,list] at at_
  library i f _ _ at_ view := by cases f <;> simp [input] at view
  within i p file := by
    change i < 2
    by_contra no
    simp [archives,show i ≠ 0 by omega,show i ≠ 1 by omega] at file
  all p m _ := ⟨0,by obtain rfl := List.mem_singleton.mp m; rfl⟩
  one i j p hi hj := by
    have at_ {k} (h : archives.file k = some p) : k = 0 ∧ p = user ∨ k = 1 ∧ p = giver := by
      by_cases h0 : k = 0
      · subst h0; exact .inl ⟨rfl,(Option.some.inj h).symm⟩
      · by_cases h1 : k = 1
        · subst h1; exact .inr ⟨rfl,(Option.some.inj h).symm⟩
        · simp [archives,h0,h1] at h
    have apart : user ≠ giver := by decide
    rcases at_ hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases at_ hj with ⟨rfl,e⟩ | ⟨rfl,e⟩ <;> first | rfl | exact absurd e apart | exact absurd e.symm apart
theorem placed : ScanVisits.Placed two (fun _ => 2) spot := by
  have each (i : Nat) (h : i < two.rank.val.length) : i = 0 ∨ i = 1 := by change i < 2 at h; omega
  constructor
  · rfl
  · intro i h; rcases each i h with rfl | rfl <;> decide
  all_goals
    intro i j hi hj
    rcases each i hi with rfl | rfl <;> rcases each j hj with rfl | rfl <;> decide
theorem located (i : Nat) (p : Object) (file : archives.file i = some p) : spot i = place p := by
  by_cases h0 : i = 0
  · subst h0; cases file; rfl
  · by_cases h1 : i = 1
    · subst h1; cases file; rfl
    · simp [archives,h0,h1] at file
/-- **The list has the event of the object**, and none of the member. -/
theorem listed : ∃ files' tale, GroupTells.Listed (fun _ => 1) archives [] [user] place events files' (EagerList.visitOf two) tale :=
  EagerTells.eager_listed kinds named (size := fun _ => 2) (pl := spot) placed located events_run

/-! The names that the object notes. -/
run_def defined : bald_input_types.ObjectFile.sym_name_hashed2_at both () 2#usize
run_def looked : table.entry 0#u64 1#u64 a.len using may_
run_def matched : first_.as_match table using key_
run_def index_ : matched.member.index

theorem reads_a {j : Std.Usize} {n h c} (read : bald_input_types.ObjectFile.sym_name_hashed2_at both () j = ok (n,h,c)) : n = a ∧ h = 0#u64 ∧ c = 1#u64 := by
  unfold bald_input_types.ObjectFile.sym_name_hashed2_at at read
  split at read
  · obtain ⟨i,_,read⟩ := PartialLoop.bound read
    obtain ⟨o,got,read⟩ := PartialLoop.bound read
    have none_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_input_facts.member.GsymMeta) both.gsym_meta i = ok none := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,both,object_,list]
    cases ok_is (none_.symm.trans got)
    obtain ⟨_,_,read⟩ := PartialLoop.bound read
    have e := ok_is (show ok (a,0#u64,1#u64) = ok (n,h,c) from read)
    exact ⟨congrArg (·.1) e,congrArg (·.2.1) e,congrArg (·.2.2) e⟩
  · obtain ⟨_,_,read⟩ := PartialLoop.bound read
    have e := ok_is (show ok (a,0#u64,1#u64) = ok (n,h,c) from read)
    exact ⟨congrArg (·.1) e,congrArg (·.2.1) e,congrArg (·.2.2) e⟩

theorem finds : SeedNames.Finds {archives with base := table} table () (fun _ => 1) both := by
  intro j n h c read
  obtain ⟨rfl,rfl,rfl⟩ := reads_a read
  refine ⟨fun no => by rw [may_] at no; simp at no,fun o found => ?_⟩
  exact ok_is (looked_run.symm.trans found)

/-- **The object is input 5 and defines `a`, whose first member is input 2.** So it notes the name. -/
theorem noted : ∃ f ∈ seed1.shadows.val, ProviderPick.label f = ProviderPick.label first_ := by
  refine (SeedNames.notes_exact known rfl finds (fun k l e f hk hl _ => ?_) (by decide) collected (k := 1) (e := first_) rfl  matched_run index__run).mpr
    ⟨⟨_,⟨2#usize,_,_,_,_,by decide,rfl,by decide,defined_run,rfl⟩,rfl⟩,by decide⟩
  have : ∀ {k e}, archives.entry k = some e → k = 1 := fun {k e} h => by
    by_contra no
    simp [archives,no] at h
  exact (this hk).trans (this hl).symm

/-! The same object as input 0, before the archives. -/
run_def seed2 : (bald_resolve_extract_seed_inputs.scan_symbols (σ := Unit) false () 0#usize both table ⟨0#usize,2#usize⟩ seed0) using may_, key_
/-- **Its definition goes into the table**, as a strong one. -/
theorem raised : ∃ d ∈ seed2.definitions.val, d.state = .Real := by
  obtain ⟨rows,is,made,which⟩ := SeedNames.raises_exact known rfl finds (fun k l e hk hl => by
    have both : ∀ {k e}, archives.entry k = some e → k = 1 := fun {k e} h => by
      by_contra no
      simp [archives,no] at h
    exact (both hk).trans (both hl).symm) (by decide) (collected_at seed2_run)
  obtain ⟨r,mr,_,strong⟩ := (which (k := 1) (e := first_) rfl  matched_run index__run .Real).mpr
    ⟨⟨_,⟨2#usize,_,_,_,_,by decide,rfl,by decide,defined_run,rfl,rfl⟩,rfl⟩,by decide⟩
  obtain ⟨found,_,new⟩ := made r mr
  refine ⟨r.2.2,by rw [is]; exact List.mem_map_of_mem mr,?_⟩
  rw [← strong,ok_is new]

#print axioms noted
#print axioms raised
#print axioms queued
#print axioms listed
end SeedExample
