import DriverResolvedHome

/-! Keep the symbol index through the walk. A global LinkObjects.fromSymbol
alone cannot distinguish two rows at the same section and value. -/
namespace DriverResolvedStrong
open Aeneas Aeneas.Std Result bald_resolve_walk
open Relr.Elf.Objects (FileInfo Symbol)
open BaldStage (Parsed Match)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ α : Type} [Foreign ρ] [bald_output_apply_types.Foreign α]
  {inputs : Inputs (σ := ρ)} {on : Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {sh : Nat} {m : Match} {us : List (Parsed α)} {raw : List ByteArray}

/-- Strong steps displace any lower rank. A later strong step can only
retain the old strong source or install its own. No load order needed. -/
theorem strongSteps {os : List (Visit ρ)} {c : Choice} {many clash files}
    (steps : Steps files many os c clash) :
    ((∃ o ∈ os, o.strong = true) → c.rank = 3) ∧
    (c.rank = 3 → ∃ o ∈ os, o.strong = true ∧ c.def' = .Section o.source) := by
  induction steps with
  | nil => simp [start]
  | @snoc os o c next hit clash prev step ih =>
    have old (rank : c.rank = 3) : ∃ v ∈ os ++ [o], v.strong = true ∧ c.def' = .Section v.source := by
      obtain ⟨v,h,s,e⟩ := ih.2 rank
      exact ⟨v,List.mem_append_left _ h,s,e⟩
    have absent (no : o.strong ≠ true) (any : ∃ v ∈ os ++ [o], v.strong = true) : c.rank = 3 := by
      obtain ⟨v,h,s⟩ := any
      exact ih.1 ⟨v,(List.mem_append.mp h).resolve_right (by simp; rintro rfl; contradiction),s⟩
    cases step with
    | keep reason =>
      exact ⟨absent (by rcases reason with h | h <;> simp [Visit.strong,Visit.live,h]),old⟩
    | tentative common =>
      have a := absent (by simp [Visit.strong,common])
      cases steps_kind prev with
      | nothing => exact ⟨fun h => absurd (a h) (by decide),by intro h; change 2 = 3 at h; cases h⟩
      | common => exact ⟨fun h => absurd (a h) (by change 2 ≠ 3; decide),by intro h; change 2 = 3 at h; cases h⟩
      | placed _ _ rank =>
        rcases rank with rfl | rfl
        · exact ⟨fun h => absurd (a h) (by change 1 ≠ 3; decide),by intro h; change 2 = 3 at h; cases h⟩
        · exact ⟨fun _ => rfl,old⟩
    | @definition source earlier present plain live file sym _ =>
      have eq : source = o.source := by
        have e1 : source.file = o.source.file := UScalar.eq_of_val_eq file
        have e2 : source.sym = o.source.sym := UScalar.eq_of_val_eq sym
        cases source; cases hs : o.source; simp_all
      subst source
      cases weak : (o.sym.st_info.val / 16 == 2)
      · have s : o.strong = true := by simp [Visit.strong,Visit.live,present,plain,live,beq_eq_false_iff_ne.mp weak]
        have new : ∃ v ∈ os ++ [o], v.strong = true ∧ (.Section o.source : bald_resolve_types.Definition) = .Section v.source :=
          ⟨o,by simp,s,rfl⟩
        cases steps_kind prev with
        | nothing | common => exact ⟨fun _ => rfl,fun _ => new⟩
        | placed _ _ rank =>
          rcases rank with rfl | rfl
          · exact ⟨fun _ => rfl,fun _ => new⟩
          · cases many <;> cases earlier <;> first | exact ⟨fun _ => rfl,old⟩ | exact ⟨fun _ => rfl,fun _ => new⟩
      · have a := absent (by simp [Visit.strong,beq_iff_eq.mp weak])
        have same : (define c o.source true earlier many).1.rank = 3 ↔ c.rank = 3 := by
          cases steps_kind prev with
          | nothing | common => simp [define,start]
          | placed _ _ rank => rcases rank with rfl | rfl <;> cases earlier <;> simp [define]
        refine ⟨fun h => same.mpr (a h),fun h => ?_⟩
        have rank := same.mp h
        simpa [define,rank] using old rank

#print axioms strongSteps

/-- What we retain from the actual shard call, including the name operation. -/
structure Reached (inputs : Inputs (σ := ρ)) (on : Contents) (infos : Nat → FileInfo)
    (read : bald_global_name.ShortBytes (σ := ρ) → List Nat)
    (table : Nat → Option (BindFinish.Walk.Global (σ := ρ))) : Prop where
  called : Called on (fun p x => read x = spelling infos on p) table (places on inputs.files.val.length)
  steps : ∃ ids, ∀ n, Settles inputs on table (places on inputs.files.val.length) ids n

theorem reached {T R : Type} {inst : Table (σ := ρ) T} {hears : Report (σ := ρ) R}
    {shows : T → Nat → Option (BindFinish.Walk.Global (σ := ρ))}
    {read : bald_global_name.ShortBytes (σ := ρ) → List Nat}
    {Inv : T → Option Nat → List Place → Prop}
    {Does : Place → BindFinish.Walk.Global (σ := ρ) → BindFinish.Walk.Global (σ := ρ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    (few : inputs.files.val.length ≤ 2^32)
    (fresh : ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
      shows t (show Std.U32 from (on.at_ f.val a.val).id).val = none →
        read g.name = spelling infos on (f.val,a.val))
    {start : T} (inv : Inv start none []) (clear : ∀ n, shows start n = none)
    {s : Slice Std.U32} {notes : ShardNotes} {r : R} {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard inst hears inputs start s notes r = ok out) :
    Reached inputs on infos read (shows out.1) := by
  obtain ⟨ids,steps,_⟩ := walk_exact laws steady plain few inv clear ran
  exact ⟨walk_named laws steady plain few fresh inv clear ran,ids,steps⟩

/-- Only input rows are constrained. Weak definitions and references may
share a name with the sole regular definition. -/
structure Rows (fs : Array SystemLink.ObjectFile) (raw : List ByteArray)
    (infos : Nat → FileInfo) : Prop where
  size : fs.size = raw.length
  reads : ∀ f < fs.size, ∃ bytes path o, raw[f]? = some bytes ∧ SystemLink.ObjectFile.read path bytes = .ok o ∧
    o.machine = .x86 ∧ Relr.Elf.Objects.readInfoAs 8 1 bytes = .ok (infos f) ∧ fs[f]!.symbols = o.symbols
  plain : ∀ f < fs.size, ∀ (j : Nat) z, (infos f).symbols[j]? = some z → z.binding ≠ 0 →
    j ≠ 0 ∧ (z.binding = 1 ∨ z.binding = 2) ∧ z.sect < 0xff00

variable {fs : Array SystemLink.ObjectFile} {f j : Nat} {z : Symbol}

theorem Rows.symbol (rows : Rows fs raw infos) (lt : f < fs.size)
    (atRow : (infos f).symbols[j]? = some z) (nz : j ≠ 0) :
    j < fs[f]!.symbols.size ∧ fs[f]!.symbols[j]!.name = CoreLink.ofLetters z.name ∧
    fs[f]!.symbols[j]!.binding = z.binding ∧ fs[f]!.symbols[j]!.value = z.value ∧
    (z.sect = 0 → fs[f]!.symbols[j]!.location = .undefined) ∧
    (z.sect ≠ 0 → z.sect < 0xff00 → fs[f]!.symbols[j]!.location = .inside z.sect) := by
  obtain ⟨_,_,_,_,read,x86,old,eq⟩ := rows.reads f lt
  have shared := SystemLink.Reader.retained read x86 old
  obtain ⟨nm,bind,_,loc,value,_⟩ := shared.decoded.symbols _ _ atRow nz
  rw [eq]
  refine ⟨by rw [shared.decoded.count]; exact (Array.getElem?_eq_some_iff.mp atRow).1,
    nm,bind,value,fun zero => ?_,shared.direct atRow nz⟩
  rw [loc,zero]; rfl

theorem Rows.provider (rows : Rows fs raw infos) {nm}
    (strong : DriverStrongHome.Strong fs nm f j) :
    ∃ z, (infos f).symbols[j]? = some z ∧ z.binding = 1 ∧ z.sect ≠ 0 ∧ z.sect < 0xff00 ∧
      nm = CoreLink.ofLetters z.name ∧ fs[f]!.symbols[j]!.location = .inside z.sect ∧
      fs[f]!.symbols[j]!.value = z.value := by
  obtain ⟨_,_,_,_,read,x86,old,eq⟩ := rows.reads f strong.file
  have dec := (SystemLink.Reader.retained read x86 old).decoded
  have lt := strong.row
  rw [eq,dec.count] at lt
  have row := Array.getElem?_eq_getElem lt
  have defined : fs[f]!.symbols[j]!.location ≠ .undefined := by
    rcases strong.defined with ⟨_,loc⟩ | loc <;> simp [loc]
  have nz : j ≠ 0 := by
    intro zero
    apply defined
    rw [eq,zero]
    subst j
    exact (dec.empty _ row).2
  obtain ⟨_,spell,bind,value,undef,loc⟩ := rows.symbol strong.file row nz
  have one := bind.symm.trans strong.binding
  have small := (rows.plain f strong.file j _ row (by rw [one]; decide)).2.2
  have defn := mt undef defined
  exact ⟨_,row,one,defn,small,strong.spelling.symm.trans spell,loc defn small,value⟩

#print axioms reached
#print axioms Rows.provider
end DriverResolvedStrong
