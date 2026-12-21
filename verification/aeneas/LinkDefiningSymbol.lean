import LinkDefiningReplay

/-! Symbol zero is the reserved ELF entry. It cannot identify a
file-backed winner. Use it for a synthetic assignment in the
selection replay, whose symbol argument has no synthetic variant. -/
open Aeneas Aeneas.Std Result LinkResolve LinkObjects LinkPlan LinkLayout
open Relr.Elf Relr.Elf.Objects
open bald_resolve_binding.bald_input_types
namespace LinkReference.Defining
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def toBinding (id : SourceId.InputSymbolId) : InputSymbolId := ⟨id.file,id.sym⟩

def symbol (r : Request) (j : Job) (d : Defn) : InputSymbolId :=
  if d.sectionId = 0 then ⟨0#u32,0#u32⟩
  else match (originId r j d).match with
    | .ok id => toBinding id
    | _ => ⟨0#u32,0#u32⟩

variable {r : Request} {j : Job} {k : Nat} {d : Defn} {l : Layout} {out : ByteArray} {a : Site}

theorem nonempty_slot {ms idx b f i s} (ready : prepare r = .ok j) (selected : idx ∈ files j)
    (archive : r.members = .ok ms) (hit : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[i]? = some s)
    (defined : s.sect ≠ 0) : i ≠ 0 := by
  obtain ⟨o,live,slot⟩ := List.mem_filterMap.mp selected
  obtain ⟨_,seen,source⟩ := input_declarations ready
  cases Except.ok.inj (seen.symm.trans archive)
  rcases source.member ((select_exact _ _).mp rfl) live with cmd | ⟨file,bytes,obj,pos,get,_,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    contradiction
  cases Option.some.inj (decl.fileSlot.symm.trans slot)
  cases Option.some.inj (pos.symm.trans hit)
  cases Except.ok.inj (get.symm.trans read)
  rintro rfl
  rcases decl.zero with ⟨_,empty,_⟩ | ⟨sym,atZero,zero⟩
  · have bound := (Array.getElem?_eq_some_iff.mp row).choose
    omega
  cases Option.some.inj (atZero.symm.trans row)
  simp [nullEntry,defined] at zero

theorem physical_symbol (ready : prepare r = .ok j) (image : Implements j l out) (fits : FitsFiles j)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d)
    {id : SourceId.InputSymbolId} (made : originId r j d = ok id) :
    symbol r j d = toBinding id ∧ id.sym ≠ 0#u32 := by
  obtain ⟨ms,idx,b,f,i,s,archive,member,read,located,row,small,_,_,limits⟩ :=
    Winning.found ready image live named win raw
  have selected : idx ∈ files j := by
    have atFile := (Defining.located located).1
    change idx = d.sectionId / 65536 at atFile
    rw [atFile]
    exact winner_file ready win raw
  have positive : s.sect ≠ 0 := by
    rcases limits with ⟨abs,_⟩ | ⟨pos,_⟩
    · rw [abs]; decide
    · omega
  have nonzero := nonempty_slot ready selected archive member read row positive
  have nz := (bne_iff_ne.mp ((Bool.and_eq_true _ _).mp raw).1)
  refine ⟨by simp [symbol,nz,made],?_⟩
  obtain ⟨create,_,_,index⟩ := identify fits selected small
  rw [originId,located] at made
  change sourceId j idx i = ok id at made
  have eq := create.symm.trans made
  rw [Result.ok.injEq] at eq
  cases eq
  intro zero
  rw [zero] at index
  exact nonzero index.symm

end LinkReference.Defining
