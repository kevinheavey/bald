import DriverProductionObserveInput
import DriverScopeDisk
import DriverGnuDomainClash

/-! The repeated provider before resolution. Keep the worker's symbol vector
in its original order, including STN_UNDEF. Neither the global-name table
nor the list of offers determines this vector. -/
namespace LinkReference.Equivalence.DriverRepeatAligned
open DriverProductionRoot DriverProductionObserve
open Relr.Elf.Objects (FileInfo readInfoAs)
open SystemLink (InputSymbol ObjectFile)
open LinkShared (second)
open LinkRoutes (Types)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Direct section indices on this pair. Row zero has no location. -/
def input (j : Nat) (z : Relr.Elf.Objects.Symbol) : InputSymbol :=
  ⟨CoreLink.ofLetters z.name,z.binding,z.kind,z.other % 4,
    if j = 0 ∨ z.sect = 0 then .undefined else .inside z.sect,
    z.value,z.size,z.other / 4 * 4⟩

/-- Check the complete records, including visibility and the machine bits
of st_other, which are absent from the general short reader theorem. -/
theorem provider {f : FileInfo} (read : readInfoAs 8 1 second = .ok f) :
    f.symbols.toList = [⟨[],0,0,0,0,0⟩,⟨[102],1,16,0,0,0⟩] := by
  have checked : (readInfoAs 8 1 second).toOption.map (fun t => t.symbols.toList) =
      some [⟨[],0,0,0,0,0⟩,⟨[102],1,16,0,0,0⟩] := by kernel_rfl
  rw [read] at checked
  exact Option.some.inj checked

variable {O S : Type}

/-- S is the native ELF symbol type. The indexed reader has access to
the enclosing object for string and extended section table lookups. -/
structure Table (O S : Type) where
  symbols : O → List S
  read : O → Nat → S → Relr.Elf.Objects.Symbol

namespace Table
variable (t : Table O S)

def project (u : O) : List InputSymbol :=
  (t.symbols u).mapIdx fun j x => input j (t.read u j x)

/-- The symbol part of the parser contract, before conversion to
SystemLink locations, names, bindings, types and visibility. -/
structure Reads (u : O) (f : FileInfo) : Prop where
  count : (t.symbols u).length = f.symbols.size
  row : ∀ j x z, (t.symbols u)[j]? = some x → f.symbols[j]? = some z →
    t.read u j x = z

theorem allRows {u : O} {f : FileInfo} (h : t.Reads u f) :
    t.project u = f.symbols.toList.mapIdx input := by
  apply List.ext_getElem?
  intro j
  rw [project,List.getElem?_mapIdx,List.getElem?_mapIdx,Array.getElem?_toList (xs := f.symbols)]
  by_cases lt : j < f.symbols.size
  · have inside : j < (t.symbols u).length := h.count.symm ▸ lt
    have here := List.getElem?_eq_getElem inside
    have there := Array.getElem?_eq_getElem lt
    rw [here,there,Option.map_some,Option.map_some,h.row _ _ _ here there]
  · rw [List.getElem?_eq_none (by rw [h.count]; omega),Array.getElem?_eq_none (by omega)]
    rfl

end Table

variable {T : Types} {front : Front T} {fs : CoreLink.Files} {x : T.Settings}
  {raw : Inputs T.Object} {t : Table T.Object S}

/-- Only the successful eager returns at the two original indices.
The two native objects may have different paths, origins and storage. -/
def Readers (t : Table T.Object S) (front : Front T) (x : T.Settings) : Prop :=
  ∀ i (lt : i < paths.length) u, front.eager x i paths[i] second = some u →
    ∀ f, readInfoAs 8 1 second = .ok f → t.Reads u f

theorem source (disk : DriverScopeDisk.Reads fs .repeated)
    (i : Nat) (lt : i < paths.length) : fs.read paths[i] = some second := by
  match i with
  | 0 => exact disk.readA
  | 1 => exact disk.readB
  | i+2 => simp [paths] at lt; omega

/-- The aligned field of DriverRepeatInstall.Snapshot, before bind. -/
theorem aligned (disk : DriverScopeDisk.Reads fs .repeated)
    (opened : expand front fs x paths = some raw) (readers : Readers t front x) :
    ∀ (i : Nat) (u : Raw T.Object) (obj : ObjectFile), raw[i]? = some u →
      ObjectFile.read u.path u.bytes = .ok obj → t.project u.object = obj.symbols.toList := by
  intro i u obj pos read
  obtain ⟨len,each⟩ := expand_iff.mp opened
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  rw [len] at lt
  obtain ⟨b,v,src,eager,get⟩ := each i lt
  cases Option.some.inj ((source disk i lt).symm.trans src)
  cases Option.some.inj (get.symm.trans pos)
  have parsed := LinkShared.read₂.1
  have rows := t.allRows (readers i lt v eager _ parsed)
  rw [provider parsed] at rows
  match i with
  | 0 =>
    cases Except.ok.inj (DriverGnuDomain.Clash.read_a.symm.trans read)
    exact rows
  | 1 =>
    cases Except.ok.inj (SystemExample.read_b.symm.trans read)
    exact rows
  | i+2 => simp [paths] at lt; omega

#print axioms provider
#print axioms Table.allRows
#print axioms aligned
end LinkReference.Equivalence.DriverRepeatAligned
