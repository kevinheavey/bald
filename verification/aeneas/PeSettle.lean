import PeImageSettings
import Straight
import PeLinkHeadings

/-! What the driver makes of the options, a definition file and the objects' directives: the settings that the headers are written from. -/
open Aeneas Aeneas.Std Result bald_pe_image_settings
open PeLink.Meaning (Headings)
namespace PeSettle
set_option linter.unusedSimpArgs false

abbrev Pe := bald_args_pe.PeArgs
abbrev Size := bald_pe_definition_types.DefinitionSize

def pair (p : Std.U16 × Std.U16) : Nat × Nat := (p.1.val,p.2.val)
def sizes_ (a b : Std.U64) : Nat × Nat := (a.val,b.val)

/-- What the parser holds, in plain numbers. -/
def told (pe : Pe) (base : Option Std.U64) : Headings :=
  { machine := pe.machine.map (·.val), subsystem := pe.subsystem.map (·.val), version := pair pe.header.subsystem_version,
    image := pair pe.header.image_version, base := base.map (·.val), stack := sizes_ pe.header.stack_reserve pe.header.stack_commit,
    heap := sizes_ pe.header.heap_reserve pe.header.heap_commit, sectionAlign := pe.header.section_alignment.val,
    fileAlign := pe.header.file_alignment.val, fixed := pe.fixed, large := pe.large_address_aware, moves := pe.dynamic_base,
    entropy := pe.header.high_entropy_va, noExecute := pe.header.nx_compat, aware := pe.terminal_server_aware, bind := pe.header.allow_bind,
    isolation := pe.header.allow_isolation, unhandled := pe.no_seh }

/-- The size that a definition file asks for: the reserve, and the commit if it gives one. -/
def size : Size → Option (Nat × Option Nat)
  | .Absent => none
  | .Reserve r => some (r.val,none)
  | .WithCommit r c | .InheritedCommit r c => some (r.val,some c.val)

def asked (d : Definition) : PeLink.Meaning.Headings.Filed :=
  { base := d.base.map (·.val), stack := size d.stack, heap := size d.heap, version := d.version.map pair }

/-- What the options, the objects and the file come to. -/
def all (pe : Pe) (r : Request) : Headings :=
  let h := (told pe r.base).directed (r.directives.subsystem_version.map pair) (r.directives.stack_reserve.map (·.val)) (r.directives.stack_commit.map (·.val))
  match r.definition with
  | none => h
  | some d => h.filed (asked d)

/-- The image has 64-bit addresses. -/
def wide (machine : Std.U16) : Bool := machine ≠ 0x14c#u16

/-- An i386 image takes the low 32 bits of an address or a size. -/
def cut (r : Request) (n : Nat) : Nat := if r.machine = 0x14c#u16 then n % 2^32 else n

/-- Where the image wants to be if nothing asks for a place. An x64 program that only uses the lower 2 GiB starts there. -/
def start (r : Request) (large : Bool) : Nat :=
  if r.command_dll then (if r.machine = 0x14c#u16 then 0x10000000 else 0x180000000)
  else if r.machine = 0x14c#u16 ∨ r.machine = 0x8664#u16 ∧ large = false then 0x400000 else 0x140000000

/-- The headers are written from what `h` asks for. -/
structure Written (h : Headings) (r : Request) (i : bald_pe_write_plan.ImageOptions) : Prop where
  machine : i.machine = r.machine
  library : i.dll = r.dll
  subsystem : i.subsystem = r.subsystem
  entry : i.entry = r.entry
  base : i.base.val = (h.base.map (cut r)).getD (start r (h.large.getD (wide r.machine)))
  stack : (i.stack_reserve.val,i.stack_commit.val) = (cut r h.stack.1,cut r h.stack.2)
  heap : (i.heap_reserve.val,i.heap_commit.val) = (cut r h.heap.1,cut r h.heap.2)
  version : pair i.subsystem_version = h.version
  image : pair i.version = h.image
  sections : i.section_alignment.val = h.sectionAlign
  files : i.file_alignment.val = h.fileAlign
  fixed : i.fixed = h.fixed
  large : i.large_address_aware = h.large.getD (wide r.machine)
  moves : i.dynamic_base = h.moves.getD !h.fixed
  entropy : i.high_entropy_va = (h.entropy && wide r.machine)
  noExecute : i.nx_compat = h.noExecute
  others : i.file_characteristics = r.file_characteristics ∧ i.dll_characteristics = r.dll_characteristics

private theorem low_val (n : Std.U64) : ∃ m, low n = ok m ∧ m.val = n.val % 2^32 := by
  refine ⟨_,rfl,?_⟩
  simp only [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod n.val 32

private theorem file_size (d : Size) : bald_pe_definition_types.DefinitionSize.image d =
    ok (match d with | .Absent => none | .Reserve a => some (a,none) | .WithCommit a b | .InheritedCommit a b => some (a,some b)) := by
  cases d <;> rfl

/-- LLD's way with the sizes of a definition file. -/
private theorem override (d : Size) (a b : Std.U64) : ∃ x y, (do
      let o ← bald_pe_definition_types.DefinitionSize.image d
      bald_pe_definition_types.override_sizes o a b false) = ok (x,y) ∧ (x.val,y.val) = Headings.resize (a.val,b.val) (size d) := by
  have pick (n old : Std.U64) : (if n != 0#u64 then n else old).val = Headings.nonzero old.val n.val := by
    unfold Headings.nonzero
    by_cases z : n = 0#u64
    · subst z; simp
    · have : n.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      simp [z,this]
  rw [file_size]
  have cond (c : Prop) [Decidable c] (x y : Std.U64) : (if c then ok x else ok y : Result Std.U64) = ok (if c then x else y) := by split <;> rfl
  cases d with
  | Absent => exact ⟨a,b,by simp [bald_pe_definition_types.override_sizes],rfl⟩
  | Reserve r =>
    refine ⟨if r != 0#u64 then r else a,b,?_,?_⟩
    · simp [bald_pe_definition_types.override_sizes,core.option.Option.filter,cond]
    · simp only [Headings.resize,size,Option.getD_none,pick]; simp [Headings.nonzero]
  | WithCommit r c | InheritedCommit r c =>
    refine ⟨if r != 0#u64 then r else a,if c != 0#u64 then c else b,?_,?_⟩
    · by_cases z : c = 0#u64
      · simp [bald_pe_definition_types.override_sizes,core.option.Option.filter,cond,z,
          bald_pe_definition_types.override_sizes.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once]
      · have : c.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
        simp [bald_pe_definition_types.override_sizes,core.option.Option.filter,cond,z,this,
          bald_pe_definition_types.override_sizes.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once]
    · simp only [Headings.resize,size,Option.getD_some,pick]

private theorem versions_kept (pe : Pe) (i386 : Bool) :
    versions pe false i386 = ok ⟨pe.header.os_version,pe.header.image_version,pe.header.subsystem_version⟩ := by
  rcases a : pe.header.os_version with ⟨_,_⟩
  rcases b : pe.header.image_version with ⟨_,_⟩
  rcases c : pe.header.subsystem_version with ⟨_,_⟩
  cases i386 <;> simp [versions,versions.closure.Insts.CoreOpsFunctionFnTupleU8U16U16U16.call,a,b,c]

private theorem is_gnu {p : Personality} (coff : p = .Coff) :
    Personality.Insts.CoreCmpPartialEqPersonality.eq p .Gnu = ok false ∧ Personality.Insts.CoreCmpPartialEqPersonality.eq p .Mingw = ok false := by
  subst coff; constructor <;> simp [Personality.Insts.CoreCmpPartialEqPersonality.eq,Personality.read_discriminant,Discriminant.read_discriminant]

/-- The sizes, with those of the objects before those of the definition file. -/
private theorem sizes_exact (pe : Pe) (r : Request) (coff : r.personality = .Coff) : ∃ w, sizes pe r false = ok w ∧
    w.base.map (·.val) = (all pe r).base ∧ (w.stack_reserve.val,w.stack_commit.val) = (all pe r).stack ∧
      (w.heap_reserve.val,w.heap_commit.val) = (all pe r).heap := by
  unfold sizes
  simp only [(is_gnu coff).1,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,lift]
  have first : ((core.option.Option.unwrap_or r.directives.stack_reserve pe.header.stack_reserve).val,
      (core.option.Option.unwrap_or r.directives.stack_commit pe.header.stack_commit).val) =
      ((r.directives.stack_reserve.map (·.val)).getD pe.header.stack_reserve.val,(r.directives.stack_commit.map (·.val)).getD pe.header.stack_commit.val) := by
    cases r.directives.stack_reserve <;> cases r.directives.stack_commit <;> rfl
  generalize core.option.Option.unwrap_or r.directives.stack_reserve pe.header.stack_reserve = sr at first ⊢
  generalize core.option.Option.unwrap_or r.directives.stack_commit pe.header.stack_commit = sc at first ⊢
  cases d : r.definition with
  | none =>
    refine ⟨⟨r.base,sr,sc,pe.header.heap_reserve,pe.header.heap_commit⟩,by simp,?_⟩
    simp only [all,d,Headings.directed,told,sizes_]
    exact ⟨trivial,first,trivial⟩
  | some d' =>
    obtain ⟨x,y,run1,is1⟩ := override d'.stack sr sc
    obtain ⟨u,v,run2,is2⟩ := override d'.heap pe.header.heap_reserve pe.header.heap_commit
    simp only [all,d,Headings.directed,Headings.filed,told,sizes_,asked]
    cases b : d'.base with
    | none =>
      refine ⟨⟨r.base,x,y,u,v⟩,?_,rfl,by rw [is1,first],is2⟩
      dsimp only
      simp only [bind_ok,bind_tc_ok]; erw [run1]; simp only [bind_ok,bind_tc_ok]; erw [run2]; simp
    | some n =>
      by_cases z : n = 0#u64
      · subst z
        refine ⟨⟨r.base,x,y,u,v⟩,?_,by simp,by rw [is1,first],is2⟩
        dsimp only
        simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
        erw [run1]; simp only [bind_ok,bind_tc_ok]; erw [run2]; simp
      · have : n.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
        refine ⟨⟨some n,x,y,u,v⟩,?_,by simp [this],by rw [is1,first],is2⟩
        dsimp only
        simp only [show (n != 0#u64) = true by simp [z],ite_true,bind_ok,bind_tc_ok]
        erw [run1]; simp only [bind_ok,bind_tc_ok]; erw [run2]; simp

private theorem narrow_exact (w : Wide) : ∃ k, w.narrow = ok k ∧ k.base.map (·.val) = w.base.map (·.val % 2^32) ∧
    (k.stack_reserve.val,k.stack_commit.val,k.heap_reserve.val,k.heap_commit.val) =
      (w.stack_reserve.val % 2^32,w.stack_commit.val % 2^32,w.heap_reserve.val % 2^32,w.heap_commit.val % 2^32) := by
  obtain ⟨a,ha,va⟩ := low_val w.stack_reserve
  obtain ⟨b,hb,vb⟩ := low_val w.stack_commit
  obtain ⟨c,hc,vc⟩ := low_val w.heap_reserve
  obtain ⟨d,hd,vd⟩ := low_val w.heap_commit
  unfold Wide.narrow
  cases e : w.base with
  | none => exact ⟨⟨none,a,b,c,d⟩,by simp [ha,hb,hc,hd],rfl,by simp [va,vb,vc,vd]⟩
  | some n =>
    obtain ⟨m,hm,vm⟩ := low_val n
    exact ⟨⟨some m,a,b,c,d⟩,by simp [ha,hb,hc,hd,hm,P.Insts.CoreOpsFunctionFnOnceTupleU64U64,P.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once],by simp [vm],by simp [va,vb,vc,vd]⟩

private theorem base_exact (asked : Option Std.U64) (pe : Pe) (r : Request) (large : Bool) (lld : pe.lld_link = true) :
    ∃ b, base asked pe r large = ok b ∧ b.val = (asked.map (·.val)).getD (start r large) := by
  unfold base start
  cases asked with
  | some b => exact ⟨b,by simp,rfl⟩
  | none =>
    simp only [Option.map_none,Option.getD_none,bald_coff_types.IMAGE_FILE_MACHINE_I386,bald_coff_types.IMAGE_FILE_MACHINE_AMD64,
      bald_pe_write_plan.DEFAULT_EXE_BASE]
    by_cases c : r.command_dll = true <;> by_cases i : r.machine = 0x14c#u16 <;> by_cases x : r.machine = 0x8664#u16 <;> cases large <;>
      cases a : r.auto_base <;> simp [c,i,x,a,lld]

set_option hygiene false in
/-- Run `settle` once its versions are known. -/
local macro "settle_rest" : tactic => `(tactic| (
  simp only [uncurry_apply_pair,ta,tb,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,bind_ok,bind_tc_ok]
  erw [runs]
  simp only [bind_ok,bind_tc_ok]
  erw [runk]
  simp only [bind_ok,bind_tc_ok,lift_,large]
  erw [runb]
  simp only [bind_ok,bind_tc_ok,moves,fixed_,wide_]
  cases pe.header.high_entropy_va <;> simp))

/-- **Settling, for lld-link and link.exe.** It never fails, and the headers get what the options, the objects and the definition file come to. -/
theorem settled (pe : Pe) (r : Request) (lld : pe.lld_link = true) (coff : r.personality = .Coff) :
    ∃ image wide, settle pe r = ok (image,wide) ∧ Written (all pe r) r image := by
  unfold settle
  obtain ⟨g,m⟩ := is_gnu coff
  obtain ⟨w,runs,bs,ss,hs⟩ := sizes_exact pe r coff
  have lift_ {α : Type} (x : α) : lift x = ok x := rfl
  have cond {α : Type} (c : Prop) [Decidable c] (x y : α) : (if c then ok x else ok y : Result α) = ok (if c then x else y) := by split <;> rfl
  obtain ⟨k,runk,bk,sk⟩ : ∃ k, (if r.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 then w.narrow else ok w) = ok k ∧
      k.base.map (·.val) = w.base.map (cut r ·.val) ∧ (k.stack_reserve.val,k.stack_commit.val,k.heap_reserve.val,k.heap_commit.val) =
        (cut r w.stack_reserve.val,cut r w.stack_commit.val,cut r w.heap_reserve.val,cut r w.heap_commit.val) := by
    unfold cut
    by_cases i : r.machine = 0x14c#u16
    · obtain ⟨k,a,b,c⟩ := narrow_exact w
      exact ⟨k,by simp [i,a,bald_coff_types.IMAGE_FILE_MACHINE_I386],by simp [i,b],by simp [i,c]⟩
    · exact ⟨w,by simp [i,bald_coff_types.IMAGE_FILE_MACHINE_I386],by simp [i],by simp [i]⟩
  obtain ⟨b,runb,vb⟩ := base_exact k.base pe r (pe.large_address_aware.getD (wide r.machine)) lld
  simp only [g,m,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,versions_kept]
  have done (n : Versions) (sub : pair n.subsystem = (r.directives.subsystem_version.map pair).getD (pair pe.header.subsystem_version)) (im : pair n.image = (all pe r).image) :
      Written (all pe r) r
        { machine := r.machine, base := b, subsystem := r.subsystem, entry := r.entry, dll := r.dll, dll_name := r.dll_name, fixed := pe.fixed,
          dynamic_base := pe.dynamic_base.getD !pe.fixed, nx_compat := pe.header.nx_compat,
          high_entropy_va := pe.header.high_entropy_va && wide r.machine,
          large_address_aware := pe.large_address_aware.getD (wide r.machine), file_characteristics := r.file_characteristics,
          dll_characteristics := r.dll_characteristics, file_alignment := pe.header.file_alignment, section_alignment := pe.header.section_alignment,
          stack_reserve := k.stack_reserve, stack_commit := k.stack_commit, heap_reserve := k.heap_reserve, heap_commit := k.heap_commit,
          os_version := n.os, version := n.image, subsystem_version := n.subsystem } := by
    simp only [Prod.mk.injEq] at sk
    have same {α : Type} (f : Headings → α) (a : ∀ (h : Headings) x y z, f (h.directed x y z) = f h) (c : ∀ (h : Headings) x, f (h.filed x) = f h) :
        f (all pe r) = f (told pe r.base) := by
      unfold all; cases r.definition <;> simp only [a,c]
    have ver : (all pe r).version = (r.directives.subsystem_version.map pair).getD (pair pe.header.subsystem_version) := by
      unfold all; cases r.definition <;> rfl
    exact {
      machine := rfl, library := rfl, subsystem := rfl, entry := rfl
      base := by
        rw [same (·.large) (fun _ _ _ _ => rfl) (fun _ _ => rfl),← bs]
        simp only [vb,bk,told,Option.map_map]; rfl
      stack := by rw [← ss]; simp [sk.1,sk.2.1]
      heap := by rw [← hs]; simp [sk.2.2.1,sk.2.2.2]
      version := by rw [ver]; exact sub
      image := im
      sections := (same (·.sectionAlign) (fun _ _ _ _ => rfl) (fun _ _ => rfl)).symm
      files := (same (·.fileAlign) (fun _ _ _ _ => rfl) (fun _ _ => rfl)).symm
      fixed := (same (·.fixed) (fun _ _ _ _ => rfl) (fun _ _ => rfl)).symm
      large := by rw [same (·.large) (fun _ _ _ _ => rfl) (fun _ _ => rfl)]; rfl
      moves := by rw [same (·.moves) (fun _ _ _ _ => rfl) (fun _ _ => rfl),same (·.fixed) (fun _ _ _ _ => rfl) (fun _ _ => rfl)]; rfl
      entropy := by rw [same (·.entropy) (fun _ _ _ _ => rfl) (fun _ _ => rfl)]; rfl
      noExecute := (same (·.noExecute) (fun _ _ _ _ => rfl) (fun _ _ => rfl)).symm
      others := ⟨rfl,rfl⟩ }
  have i386 : bald_coff_types.IMAGE_FILE_MACHINE_I386 = 0x14c#u16 := by simp [bald_coff_types.IMAGE_FILE_MACHINE_I386]
  have large : core.option.Option.unwrap_or pe.large_address_aware (decide ¬r.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386) =
      pe.large_address_aware.getD (wide r.machine) := by rw [i386]; cases pe.large_address_aware <;> rfl
  have wide_ : decide ¬r.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 = wide r.machine := by rw [i386]; rfl
  have moves : core.option.Option.unwrap_or pe.dynamic_base (decide ¬pe.fixed = true) = pe.dynamic_base.getD !pe.fixed := by
    cases pe.dynamic_base <;> cases pe.fixed <;> rfl
  have im : (all pe r).image = match r.definition.bind (·.version) with
      | none => pair pe.header.image_version
      | some n => (Headings.nonzero (pair pe.header.image_version).1 n.1.val,Headings.nonzero (pair pe.header.image_version).2 n.2.val) := by
    unfold all
    cases d : r.definition with
    | none => rfl
    | some d' => cases e : d'.version <;> simp [Headings.filed,Headings.directed,asked,told,e,pair]
  have ne {n : Std.U16} (z : n ≠ 0#u16) : n.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
  have fixed_ : (if pe.fixed = true then ok (decide ¬False) else ok false : Result Bool) = ok pe.fixed := by cases pe.fixed <;> simp
  rcases image : pe.header.image_version with ⟨p,q⟩
  rw [image] at im
  obtain ⟨personality,machine,entry,dll_name,subsystem,dll,command_dll,exports,base_,auto_base,definition,⟨sv,sr,sc,hr,hc⟩,fc,dc⟩ := r
  dsimp only at *
  have ta := True.intro
  have tb := True.intro
  rcases sv with _ | sv <;> rcases definition with _ | ⟨db,ds,dh,_ | ⟨a,b'⟩⟩
  · refine ⟨_,w,?_,done ⟨pe.header.os_version,(p,q),pe.header.subsystem_version⟩ rfl (by rw [im]; rfl)⟩
    settle_rest
  · refine ⟨_,w,?_,done ⟨pe.header.os_version,(p,q),pe.header.subsystem_version⟩ rfl (by rw [im]; rfl)⟩
    settle_rest
  · by_cases za : a = 0#u16 <;> by_cases zb : b' = 0#u16
    · have ta : (a != 0#u16) = false := by simp [za]
      have tb : (b' != 0#u16) = false := by simp [zb]
      refine ⟨_,w,?_,done ⟨pe.header.os_version,(p,q),pe.header.subsystem_version⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,za,zb])⟩
      settle_rest
    · have ta : (a != 0#u16) = false := by simp [za]
      have tb : (b' != 0#u16) = true := by simp [zb]
      refine ⟨_,w,?_,done ⟨pe.header.os_version,(p,b'),pe.header.subsystem_version⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,za,ne zb])⟩
      settle_rest
    · have ta : (a != 0#u16) = true := by simp [za]
      have tb : (b' != 0#u16) = false := by simp [zb]
      refine ⟨_,w,?_,done ⟨pe.header.os_version,(a,q),pe.header.subsystem_version⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,zb,ne za])⟩
      settle_rest
    · have ta : (a != 0#u16) = true := by simp [za]
      have tb : (b' != 0#u16) = true := by simp [zb]
      refine ⟨_,w,?_,done ⟨pe.header.os_version,(a,b'),pe.header.subsystem_version⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,ne za,ne zb])⟩
      settle_rest
  · refine ⟨_,w,?_,done ⟨sv,(p,q),sv⟩ rfl (by rw [im]; rfl)⟩
    settle_rest
  · refine ⟨_,w,?_,done ⟨sv,(p,q),sv⟩ rfl (by rw [im]; rfl)⟩
    settle_rest
  · by_cases za : a = 0#u16 <;> by_cases zb : b' = 0#u16
    · have ta : (a != 0#u16) = false := by simp [za]
      have tb : (b' != 0#u16) = false := by simp [zb]
      refine ⟨_,w,?_,done ⟨sv,(p,q),sv⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,za,zb])⟩
      settle_rest
    · have ta : (a != 0#u16) = false := by simp [za]
      have tb : (b' != 0#u16) = true := by simp [zb]
      refine ⟨_,w,?_,done ⟨sv,(p,b'),sv⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,za,ne zb])⟩
      settle_rest
    · have ta : (a != 0#u16) = true := by simp [za]
      have tb : (b' != 0#u16) = false := by simp [zb]
      refine ⟨_,w,?_,done ⟨sv,(a,q),sv⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,zb,ne za])⟩
      settle_rest
    · have ta : (a != 0#u16) = true := by simp [za]
      have tb : (b' != 0#u16) = true := by simp [zb]
      refine ⟨_,w,?_,done ⟨sv,(a,b'),sv⟩ rfl (by rw [im]; simp [Headings.nonzero,pair,ne za,ne zb])⟩
      settle_rest
/-! ### The claim -/

/-- The machine, the base and the sizes keep all of their bits. -/
private theorem uncut {r : Request} {l : PeLink.Meaning.Link} {n : Nat} (m : r.machine.val = l.options.machine.code) (small : n < 2^(8*l.options.machine.width)) :
    cut r n = n := by
  unfold cut
  split
  · rename_i i
    have : l.options.machine = .i386 := by
      rw [i] at m
      revert m
      cases l.options.machine <;> decide
    rw [this] at small
    exact Nat.mod_eq_of_lt small
  · rfl

/-- DllCharacteristics as `write_headers` puts them together. `alone` is its bit for no exception handlers. -/
def protection (i : bald_pe_write_plan.ImageOptions) (alone : Bool) : Nat :=
  let flag (on : Bool) (bit : Nat) := if on then bit else 0
  i.dll_characteristics.val ||| flag alone 0x400 ||| flag i.high_entropy_va 0x20 ||| flag i.dynamic_base 0x40 ||| flag i.nx_compat 0x100

private theorem together : ∀ a b c d e f g : Bool,
    let flag (on : Bool) (bit : Nat) := if on then bit else 0
    (flag d 0x8000 + flag (!e) 0x800 + flag (!f) 0x200) ||| flag g 0x400 ||| flag b 0x20 ||| flag a 0x40 ||| flag c 0x100 =
      flag a 0x40 + flag b 0x20 + flag c 0x100 + flag d 0x8000 + flag (!e) 0x800 + flag (!f) 0x200 + flag g 0x400 := by decide +kernel

/-- **The settings that Bald writes the headers from are what the claim asks for.** `ends` is what the Lean linker's reading of the same command, definition file and
objects comes to. The bits of `others` come from `PeCharacteristics`. -/
theorem asked_for {h : Headings} {r : Request} {i : bald_pe_write_plan.ImageOptions} {l : PeLink.Meaning.Link} (w : Written h r i)
    (ends : h.Ends l.options.machine l.options.library l.options.job) (based : l.options.based = h.base.isSome)
    (micro : l.options.job.style = .microsoft) (calm : h.fixed = true → h.moves ≠ some true) (m : r.machine.val = l.options.machine.code)
    (dll : r.dll = l.options.library ∧ r.command_dll = r.dll) (sub : h.subsystem = some r.subsystem.val)
    (others : r.dll_characteristics.val =
      (if !r.dll && h.aware.getD true then 0x8000 else 0) + (if !h.bind then 0x800 else 0) + (if !h.isolation then 0x200 else 0)) :
    i.machine.val = l.options.machine.code ∧ i.dll = l.options.library ∧ l.Base i.base.val ∧ l.Subsystem i.subsystem.val ∧
      l.Stack (i.stack_reserve.val,i.stack_commit.val) ∧ (i.heap_reserve.val,i.heap_commit.val) = l.options.job.heap ∧
      l.Version (i.subsystem_version.1.val,i.subsystem_version.2.val) ∧ i.fixed = l.options.job.fixed ∧
      i.large_address_aware = l.options.job.large.getD (l.options.machine.width == 8) ∧
      ∀ alone, (l.options.machine = .i386 → alone = h.unhandled) → l.protections (protection i alone) = l.protections l.options.job.protections := by
  obtain ⟨base,subsystem,stack,heap,version,fixed,large,bits⟩ := ends.asked based micro calm
  have wide_ : wide r.machine = (l.options.machine.width == 8) := by
    have e : r.machine = 0x14c#u16 ↔ l.options.machine.code = 0x14c := by rw [← m]; exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
    unfold wide
    by_cases c : r.machine = 0x14c#u16
    · have k := e.mp c
      rw [decide_eq_false (not_not_intro c)]
      revert k; cases l.options.machine <;> decide
    · have k := mt e.mpr c
      rw [decide_eq_true c]
      revert k; cases l.options.machine <;> decide
  have start_ : start r (h.large.getD (wide r.machine)) =
      (if l.options.library then Headings.usual l.options.machine true
        else if l.options.machine = .i386 ∨ l.options.machine = .x64 ∧ h.large = some false then 0x400000 else 0x140000000) := by
    have eq (n : Std.U16) : (r.machine = n) ↔ l.options.machine.code = n.val := by rw [← m]; exact ⟨fun e => by rw [e],fun e => UScalar.eq_of_val_eq e⟩
    unfold start
    rw [wide_,dll.2,dll.1]
    simp only [eq]
    cases l.options.machine <;> cases l.options.library <;> rcases h.large with _ | _ | _ <;> rfl
  obtain ⟨fb,fs,fh⟩ := ends.fits
  have less : 2^(8*l.options.machine.width-1) ≤ 2^(8*l.options.machine.width) := Nat.pow_le_pow_right (by decide) (by omega)
  have low {a b : Nat} (f : max a b < 2^(8*l.options.machine.width-1)) : cut r a = a ∧ cut r b = b :=
    ⟨uncut m (by omega),uncut m (by omega)⟩
  refine ⟨by rw [w.machine]; exact m,by rw [w.library]; exact dll.1,?_,by rw [w.subsystem]; exact subsystem _ sub,?_,?_,?_,by rw [w.fixed]; exact fixed,?_,?_⟩
  · have : i.base.val = h.place l.options.machine l.options.library := by
      rw [w.base,start_]
      unfold Headings.place
      cases e : h.base with
      | none => rfl
      | some b => rw [e] at fb; exact uncut m fb
    rw [this]; exact base
  · rw [w.stack,(low fs).1,(low fs).2]; exact stack
  · rw [w.heap,(low fh).1,(low fh).2]; exact heap
  · have := w.version
    unfold pair at this
    rw [this]; exact version
  · rw [w.large,wide_]; exact large
  · intro alone one
    rw [← bits alone one]
    congr 1
    unfold protection Headings.mask
    rw [w.others.2,others,w.entropy,w.moves,w.noExecute,wide_,dll.1]
    exact together _ _ _ _ _ _ _

/-- Ordinary settings: a program for x64 without options, whose main function makes it a console program. -/
example : ({subsystem := some 3} : Headings).Ends .x64 false {PeLink.Link.Style.microsoft.job with
    machine := some .x64, subsystem := some 3, base := 0x140000000} := by
  constructor <;> first | rfl | decide

/-- Settings to start from. -/
private instance : Inhabited Pe := ⟨by
  repeat' first
    | exact false | exact "" | exact none | exact alloc.vec.Vec.new _ | exact 0#u8 | exact 0#u16 | exact 0#u32 | exact 0#u64
    | constructor!⟩

/-- lld-link with `/subsystem:console`. -/
def example_options : Pe :=
  let pe : Pe := default
  {pe with
    lld_link := true, subsystem := some 3#u16
    header := {pe.header with allow_bind := true, allow_isolation := true, stack_reserve := 0x100000#u64, stack_commit := 0x1000#u64}}

/-- A program for x64 that knows about terminal servers. -/
def example_request : Request :=
  { personality := .Coff, machine := 0x8664#u16, entry := "", dll_name := [], subsystem := 3#u16, dll := false, command_dll := false,
    exports := false, base := none, auto_base := none, definition := none,
    directives := ⟨none,none,none,none,none⟩, file_characteristics := 0#u16, dll_characteristics := 0x8000#u16 }

/-- The headers of that program. -/
theorem settled_example : ∃ image wide, settle example_options example_request = ok (image,wide) ∧
    Written (all example_options example_request) example_request image :=
  settled _ _ rfl rfl

open PeLink.Meaning in
/-- The claim's link for the same command. -/
def example_link : PeLink.Meaning.Link :=
  let h := all example_options example_request
  let l : PeLink.Meaning.Link := default
  {l with options := {l.options with
    library := false, based := false
    job := {l.options.job with
      style := .microsoft, machine := some .x64, subsystem := some 3, version := h.version, base := 0x140000000, stack := h.stack, heap := h.heap
      sectionAlign := h.sectionAlign, fileAlign := h.fileAlign, fixed := h.fixed, large := h.large, protections := h.final .x64}}}

theorem asked_example : ∃ image wide, settle example_options example_request = ok (image,wide) ∧ example_link.Base image.base.val ∧
    example_link.Subsystem image.subsystem.val ∧ example_link.Stack (image.stack_reserve.val,image.stack_commit.val) := by
  obtain ⟨image,wide,run,written⟩ := settled_example
  have h := asked_for (l := example_link) written
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,by intro e; cases e⟩ rfl rfl (by intro e; cases e) rfl ⟨rfl,rfl⟩ rfl (by decide +kernel)
  exact ⟨image,wide,run,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

#print axioms settled
#print axioms asked_for
#print axioms settled_example
#print axioms asked_example
end PeSettle
