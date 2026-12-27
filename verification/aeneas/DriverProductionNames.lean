import ParseIndexed
import BaldStages

/-! A finite spelling check on the string-table reads of a link. Include
queries from outside the objects in the same check, even on misses. -/
open Aeneas Aeneas.Std Result
open bald_input_parse (lookOf names_hold lookup_ok)
open BaldStage (Parsed Spells)
namespace DriverProductionNames

abbrev Keys := bald_input_name.NameHashKeys
abbrev ReadAt := Slice Std.U8 × Std.U32
abbrev Entry := (Nat × Nat) × List Nat

def spelling (r : ReadAt) := BaldStage.text r.1 r.2.val

/-- Keep the full length. Narrowing a query to a machine key requires a
separate bound. The failure branch is unreachable by lookup_ok. -/
def inspect (keys : Keys) (r : ReadAt) : Entry :=
  match (bald_input_name.c_str_hash2 keys r.1 r.2).match with
  | .ok (s,_,c) => ((c.val,s.val.length),s.val.map (·.val))
  | _ => ((0,0),[])

theorem inspected (keys : Keys) (r : ReadAt) :
    inspect keys r = (((lookOf keys).hash (spelling r),(spelling r).length),spelling r) := by
  obtain ⟨s,h,c,run,bytes,_⟩ := lookup_ok keys r.1 r.2
  obtain ⟨len,hash,_⟩ := (names_hold keys).hashed _ _ _ _ _ run
  rw [bald_input_parse.same_lookup] at run
  have text : s.val.map (·.val) = spelling r := by
    rw [bytes]
    unfold NameLookup.cString spelling BaldStage.text
    rw [List.takeWhile_map]
    congr 2
  simp only [inspect,run,Result.match.ok,len,hash,text]
  rfl

/-- Only the check discards repeated identical entries. -/
def unique (xs : List Entry) : Bool :=
  decide ((xs.eraseDups.map Prod.fst).Nodup)

theorem unique_eq {xs : List Entry} (ok_ : unique xs = true) {x y : Entry}
    (left : x ∈ xs) (right : y ∈ xs) (eq : x.1 = y.1) : x.2 = y.2 := by
  have once := of_decide_eq_true ok_
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_eraseDups.mpr left)
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_eraseDups.mpr right)
  have same : i = j := (List.Nodup.getElem?_inj
    (by simpa using (List.getElem?_eq_some_iff.mp hi).1) once).mp
      (by rw [List.getElem?_map,List.getElem?_map,hi,hj,Option.map_some,Option.map_some,eq])
  subst j
  exact congrArg Prod.snd (Option.some.inj (hi.symm.trans hj))

variable {τ : Type} [bald_output_apply_types.Foreign τ]

def reads (u : Parsed τ) : List ReadAt :=
  (u.file.symbols.val.map fun x => (u.file.strtab,x.st_name)) ++
    (u.file.sections.val.map fun h => (u.file.shstrtab,h.sh_name))

theorem reads_iff {u : Parsed τ} {n : List Nat} :
    n ∈ (reads u).map spelling ↔ Spells u n := by
  simp [reads,Spells,spelling,Function.comp_def]

def check (keys : Keys) (us : List (Parsed τ)) (extra : List ReadAt) : Bool :=
  unique (((us.flatMap reads) ++ extra).map (inspect keys))

variable {keys : Keys} {us : List (Parsed τ)} {extra : List ReadAt}

theorem entry_mem {u : Parsed τ} (mem : u ∈ us) {n} (named : Spells u n) :
    (((lookOf keys).hash n,n.length),n) ∈ ((us.flatMap reads) ++ extra).map (inspect keys) := by
  obtain ⟨r,here,rfl⟩ := List.mem_map.mp (reads_iff.mpr named)
  exact List.mem_map.mpr ⟨r,List.mem_append_left _ (List.mem_flatMap.mpr ⟨u,mem,here⟩),inspected keys r⟩

/-- The distinctness premise of BindClaim, covering section signatures too. -/
theorem distinct {s : BaldStage.Stages τ} (uses : s.look = lookOf keys)
    (pass : check keys us extra = true) : s.Distinct us := by
  intro u hu v hv a b ha hb len hash
  rw [uses] at hash
  exact unique_eq pass (entry_mem hu ha) (entry_mem hv hb) (Prod.ext hash len)

/-- A single successful stage read fixes the scope for the whole link.
Only the size and ELF marker conditions of Clear remain to be supplied. -/
theorem clear_of_read {s : BaldStage.Stages τ} {files args x raw}
    (uses : s.look = lookOf keys) (read : BaldStage.Read s files args x raw us)
    (pass : check keys us extra = true) (sized : BaldStage.Sized files args)
    (valid : ∀ b ∈ raw, BaldStage.Unmarked b ∧ b.size < 2^32) : s.Clear files args := by
  obtain ⟨xs,loaded,cmd,run,rfl,parsed⟩ := read
  refine ⟨sized,?_⟩
  rintro y _ vs ⟨ys,other,cmd',run',rfl,parsed'⟩
  cases Option.some.inj (cmd.symm.trans cmd')
  cases Option.some.inj (run.symm.trans run')
  cases Option.some.inj (parsed.symm.trans parsed')
  exact ⟨distinct uses pass,valid⟩

/-- A checked query need not occur in any object. -/
theorem matches_iff (pass : check keys us extra = true) {r : ReadAt} (asked : r ∈ us.flatMap reads ++ extra)
    {u : Parsed τ} (mem : u ∈ us) {n} (named : Spells u n) :
    ((lookOf keys).hash n,n.length) = (inspect keys r).1 ↔ n = spelling r := by
  have query := List.mem_map_of_mem (f := inspect keys) asked
  rw [inspected] at query ⊢
  exact ⟨fun eq => unique_eq pass (entry_mem mem named) query eq,by rintro rfl; rfl⟩

#print axioms inspected
#print axioms distinct
#print axioms clear_of_read
#print axioms matches_iff
end DriverProductionNames
