import ImportPlan

/-! What an x86-64 relocation of a shared library asks of the loader if another module can define its symbol. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_elf_types
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
namespace Imports
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A relocation of a shared library whose symbol the linker may not bind itself. -/
structure Exported (s : Full) : Prop where
  library : s.cx.shared = true
  moves : s.cx.common.pic = true
  fixed : s.flags &&& RELAXABLE = 0#u8
  kind : bald_elf_abi.Rela.rtype s.rela = ok s.rtype

variable {s : Full} {g : Id}

theorem Exported.shared (l : Exported s) : Full.shared s = ok true := by simp only [Full.shared,l.library]

theorem Exported.local (l : Exported s) : bald_reloc_scan.x86_errors.local_relative s.flags s.rtype = ok false := by
  simp only [bald_reloc_scan.x86_errors.local_relative,relaxable_flag,lift,bind_ok,bind_tc_ok,l.fixed]
  rfl

theorem Exported.settled (l : Exported s) (k : Std.U8) (sec : X86Section) : settles_weak k s sec = ok false := by
  unfold settles_weak
  simp only [l.shared,l.moves,bind_ok,bind_tc_ok,ite_true]

/-- The types of a distance from the code or the GOT, which the loader has to settle. -/
def distances : List Nat := [2,13,15,24,25]

theorem Exported.away (l : Exported s) (t : s.rtype.val ∈ distances) : moves_at_load s = ok true := by
  simp only [distances,List.mem_cons,List.not_mem_nil,or_false] at t
  simp only [moves_at_load,l.shared,bind_ok,bind_tc_ok,ite_true]
  rcases t with t | t | t | t | t
  · rw [show s.rtype = 2#u32 from UScalar.eq_of_val_eq t]; rfl
  · rw [show s.rtype = 13#u32 from UScalar.eq_of_val_eq t]; rfl
  · rw [show s.rtype = 15#u32 from UScalar.eq_of_val_eq t]; rfl
  · rw [show s.rtype = 24#u32 from UScalar.eq_of_val_eq t]; rfl
  · rw [show s.rtype = 25#u32 from UScalar.eq_of_val_eq t]; rfl

/-- GNU mode leaves such a field to the loader if the loader knows its type and may write it. -/
def waits (s : Full) (writes : Bool) : Bool := !s.cx.common.lld && writes && s.rtype.val == 2

/-- The loader's part of a distance: the field waits for it, or it is refused. -/
theorem loader_need (l : Exported s) (sec : X86Section) (a : Demands) (h : Honest a) (site : bald_input_types.SectionRelocationId)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    if waits s sec.writable then ∃ b, loader_distance s.cx s.rela g sec a site = ok (.Ok (),b) ∧ ∃ sites, sites.val = a.absolute.val ++ [site] ∧
        Adds g [.AbsRef] {a with absolute := sites} b
    else ∀ r, refuse_direct s.cx s.rela = ok r → match r with
      | .Err e => loader_distance s.cx s.rela g sec a site = ok (.Err e,a)
      | .Ok _ => ∃ b, loader_distance s.cx s.rela g sec a site = ok (.Ok (),b) ∧ Adds g [.AbsRef] a b := by
  have two : (s.rtype = 2#u32) ↔ s.rtype.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  split
  · rename_i w
    simp only [waits,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at w
    obtain ⟨⟨lld,wr⟩,t⟩ := w
    obtain ⟨sites,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute site (by scalar_tac))
    obtain ⟨b,run,adds⟩ := import_adds {a with absolute := sites} h (by simpa using (by omega : a.imports.val.length < Std.Usize.max)) g .AbsRef
    refine ⟨b,?_,sites,by simpa using is,adds⟩
    simp only [loader_distance,l.library,l.kind,lld,wr,R_X86_64_PC32,two.mpr t,loader_site,push,run,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
  · rename_i w
    intro r run
    have other : loader_distance s.cx s.rela g sec a site = (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => do
          let out1 ← Demands.import a g .AbsRef
          ok (.Ok (),out1)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
          ok (r1,a)) := by
      unfold loader_distance
      simp only [l.library,l.kind,run,bind_ok,bind_tc_ok,ite_true]
      split
      · rfl
      · rename_i lld
        split
        · rename_i wr
          split
          · rename_i t
            exact absurd (by simp only [waits,wr,two.mp (by simpa only [R_X86_64_PC32] using t)]; simp [lld]) w
          · rfl
        · rfl
    rw [other]
    cases r with
    | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    | Ok u =>
      obtain ⟨d,q,x⟩ := import_adds a h (by omega) g .AbsRef
      exact ⟨d,by simp only [q,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok],x⟩

/-- How the scan sorts the types without a GOT slot in a shared library (`build_rclass`). -/
def sharedSort (t : Nat) : Nat := if t = 1 then 2 else if t = 4 ∨ t = 31 then 3 else 1

/-- A word with a whole address is the loader's, and a call goes through a PLT entry. -/
theorem exported_need (options : bald_reloc_scan.X86ScanOptions) (l : Exported s) (c : Std.U8)
    (class_ : c.val / 16 % 8 = sharedSort s.rtype.val) (type_ : s.rtype.val ∈ [1,4,31])
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a)
    (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g [if s.rtype.val = 1 then .AbsRef else .PltCall] a b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  unfold import_need
  simp only [sh,sh',mask,l.settled,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at type_
  by_cases w : s.rtype.val = 1
  · have ks : k = 2#u8 := UScalar.eq_of_val_eq (by rw [vk]; simp only [sharedSort,w,ite_true]; rfl)
    subst ks
    obtain ⟨d,r,x⟩ := import_adds a h room g .AbsRef
    exact ⟨d,by simp only [r,bind_ok,bind_tc_ok]; rfl,by simpa only [w,ite_true] using x⟩
  · have call : s.rtype.val = 4 ∨ s.rtype.val = 31 := by omega
    have ks : k = 3#u8 := UScalar.eq_of_val_eq (by rw [vk]; simp only [sharedSort,w,call,ite_true,ite_false]; rfl)
    subst ks
    obtain ⟨d,r,x⟩ := import_adds a h room g .PltCall
    exact ⟨d,by simp only [relaxable_flag,l.fixed,r,bind_ok,bind_tc_ok,ite_true]; rfl,by simpa only [w,ite_false] using x⟩

/-- A distance to the symbol stays with the loader in GNU mode if it can be (`waits`). Otherwise it is refused, which
LLD's `--noinhibit-exec` turns into a warning. -/
theorem exported_distance (options : bald_reloc_scan.X86ScanOptions) (through : ifunc_through_plt options s g = ok false) (l : Exported s) (c : Std.U8)
    (class_ : c.val / 16 % 8 = sharedSort s.rtype.val) (type_ : s.rtype.val ∈ distances)
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    if waits s sec.writable then ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ ∃ sites, sites.val = a.absolute.val ++ [site] ∧
        Adds g [.AbsRef] {a with absolute := sites} b
    else ∀ r, refuse_direct s.cx s.rela = ok r → match r with
      | .Err e => import_need options c s g sec a site = ok (.Err e,a)
      | .Ok _ => ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g [.AbsRef] a b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  have ks : k = 1#u8 := UScalar.eq_of_val_eq (by
    rw [vk]
    have : ∀ n ∈ distances, sharedSort n = 1 := by decide
    rw [this _ type_]; rfl)
  subst ks
  have need := loader_need (g := g) l sec a h site room space
  have start : import_need options c s g sec a site = (do
      let (r,out1) ← direct_need options s g sec a site
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => ok (.Ok 0#usize,out1)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize (core.convert.FromSame anyhow.Error) residual
        ok (r1,out1)) := by
    unfold import_need
    simp only [sh,sh',mask,l.settled,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    rfl
  rw [start]
  simp only [direct_need,through,l.local,l.away type_,l.shared,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
  split at need
  · rename_i yes
    obtain ⟨d,r,x⟩ := need
    simp only [yes,ite_true]
    exact ⟨d,by simp only [r,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok],x⟩
  · rename_i no
    simp only [no,Bool.false_eq_true,ite_false]
    intro r run
    have need := need r run
    cases r with
    | Err e =>
      simp only at need
      simp only [need,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
    | Ok u =>
      obtain ⟨d,q,x⟩ := need
      exact ⟨d,by simp only [q,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok],x⟩

/-- A distance to an IFUNC of this library that goes through its PLT entry (`ifunc_through_plt`). -/
theorem exported_through (options : bald_reloc_scan.X86ScanOptions) (through : ifunc_through_plt options s g = ok true) (l : Exported s) (c : Std.U8)
    (class_ : c.val / 16 % 8 = sharedSort s.rtype.val) (type_ : s.rtype.val ∈ distances)
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a) (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g [.PltCall] a b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  have ks : k = 1#u8 := UScalar.eq_of_val_eq (by
    rw [vk]
    have : ∀ n ∈ distances, sharedSort n = 1 := by decide
    rw [this _ type_]; rfl)
  subst ks
  obtain ⟨d,r,x⟩ := import_adds a h room g .PltCall
  refine ⟨d,?_,x⟩
  have start : import_need options c s g sec a site = (do
      let (r,out1) ← direct_need options s g sec a site
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => ok (.Ok 0#usize,out1)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize (core.convert.FromSame anyhow.Error) residual
        ok (r1,out1)) := by
    unfold import_need
    simp only [sh,sh',mask,l.settled,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    rfl
  rw [start]
  simp only [direct_need,through,r,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,ite_true]

/-- What the types on the full path note, apart from the slot itself. -/
def exports (t : Nat) : List ImportKind := if t ∈ slots then [.Got] else if t ∈ threads then [.Tls] else if t = 1 then [.AbsRef] else [.PltCall]

theorem exported_full (l : Exported s) (type_ : s.rtype.val ∈ [1,4,31] ++ slots ++ threads)
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a)
    (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, full_need s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g (exports s.rtype.val) a b := by
  unfold full_need
  simp only [l.shared,relaxable_flag,l.fixed,lift,bind_ok,bind_tc_ok,ite_true]
  have pick (k : ImportKind) {n : Nat} (v : s.rtype.val = n) (w : exports n = [k]) :
      ∃ b, (do let o ← Demands.import a g k; ok (core.result.Result.Ok 0#usize,o) : Result (core.result.Result Std.Usize anyhow.Error × Demands)) = ok (.Ok 0#usize,b) ∧
        Adds g (exports s.rtype.val) a b := by
    obtain ⟨d,r,x⟩ := import_adds a h room g k
    exact ⟨d,by simp only [r,bind_ok,bind_tc_ok],by rw [v,w]; exact x⟩
  simp only [slots,threads,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
  rcases type_ with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · rw [show s.rtype = 1#u32 from UScalar.eq_of_val_eq t]
    obtain ⟨d,r,x⟩ := import_adds a h room g .AbsRef
    refine ⟨d,?_,x⟩
    change (do let o ← word_need true s g a; ok (core.result.Result.Ok 0#usize,o)) = _
    simp only [word_need,r,bind_ok,bind_tc_ok,ite_true]
  · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .PltCall rfl rfl
  · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .PltCall rfl rfl
  · rw [show s.rtype = 3#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 9#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 27#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 28#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 30#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 41#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 42#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 43#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 46#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 49#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 19#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 22#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 34#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 44#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 45#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 47#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 48#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 50#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 51#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl

open SystemLink SystemLink.Plan in
/-- The reference plans the same words and calls. It refuses a word in read-only data, which this part of
Bald's scan does not look at. -/
theorem same_shared (p : Plan) (atom : Nat) (a : Atom) (r : Reloc) (what : Unit → String) (k : Key) {rule : Rule} {ns : List Need} (fn : Bool)
    (machine : p.options.machine = .x86) (library : p.options.kind = .shared) (bound : p.dynamic k = true)
    (code : r.code ∈ [1,4,31]) (is : X86.rule r.code = some rule) (plan : p.direct atom a r rule what k = .ok ns) :
    Meant p k fn ⟨.field atom r.offset,.pointer,some k,.constant r.addend⟩ (exports r.code) ns ∧ (r.code = 1 → a.data.writes = true) := by
  have eight : p.machine.word = 8 := by simp only [Plan.machine,machine]; rfl
  have pic : p.options.kind.pic = true := by rw [library]; rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at code
  rcases code with c | c | c <;> rw [c] at is ⊢ <;>
    simp only [X86.rule,Rule.whole,Option.some.injEq] at is <;> subst is <;>
    simp [direct,bound,Rule.pointer,eight,pic,CoreLink.bind_ok,CoreLink.require_ok] at plan
  · split at plan
    · rename_i w
      cases plan
      exact ⟨.word,fun _ => w⟩
    · cases plan
  · cases plan; exact ⟨.call,fun h => absurd h (by decide)⟩
  · cases plan; exact ⟨.call,fun h => absurd h (by decide)⟩

open SystemLink SystemLink.Plan in
/-- It refuses every distance to such a symbol. -/
theorem no_distance (p : Plan) (atom : Nat) (a : Atom) (r : Reloc) (what : Unit → String) (k : Key) {rule : Rule} (library : p.options.kind = .shared)
    (bound : p.dynamic k = true) (code : r.code ∈ distances) (is : X86.rule r.code = some rule) (ns : List Need) :
    p.direct atom a r rule what k ≠ .ok ns := by
  intro plan
  have shared : p.shared = true := by simp only [Plan.shared,library]; rfl
  simp only [distances,List.mem_cons,List.not_mem_nil,or_false] at code
  rcases code with c | c | c | c | c <;> rw [c] at is <;>
    simp only [X86.rule,Rule.whole,Option.some.injEq] at is <;> subst is <;>
    simp [direct,bound,Plan.fix,shared,CoreLink.bind_ok,CoreLink.require_ok] at plan

#print axioms loader_need
#print axioms exported_need
#print axioms exported_distance
#print axioms exported_full
#print axioms same_shared
#print axioms no_distance
end Imports
