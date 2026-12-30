import ShortConditions
import ShortDynamic
import SystemLink

/-! What the proof about [output with a loader](../clanker-docs/short-dynamic.md) needs of a file besides the detailed description. Linkers always
write files so, and these functions check it. -/
namespace Short

/-- What the tests look up in the inputs. A program can hand over tables that are faster to search than the description (`lookups`). -/
structure Lookups where
  rows : Object → List NameRow
  supplied : Name → Option (Object × NameRow)
  own : Name → Bool
  /-- The names on which an input insists. -/
  names : List Name

def lookups (x : Inputs) (r : Request) : Lookups where
  rows := Object.rows
  supplied := supplied x
  own n := (ownDefinition x n).isSome
  names := r.asked ++ (objects x).toList.flatMap fun o => (o.symbols.toList.filter fun s => s.bind != 0 && s.bind != 2).map (·.name)

end Short

namespace SystemLink.Meaning.Case
variable (c : Case)

/-- The loader knows all tags, nothing asks it to write to read-only memory, and headers of kinds that it ignores make sense, too, such as that for
stack traces (PT_GNU_SFRAME). -/
def knownParts : Bool :=
  !(Short.tags c.bytes).isEmpty && (Short.tags c.bytes).all (fun t => Short.knownTags.contains t.1) && (Short.tag c.bytes 30).getD 0 &&& 4 == 0 &&
    (Short.headers c.bytes).all fun h => ([1,2,3,4,6,7,0x6474e550,0x6474e553].contains h.kind || h.stored ≤ h.size) &&
      (h.stored == 0 || h.kind == 1 || [2,3,4,6,7,0x6474e550,0x6474e552,0x6474e553].contains h.kind ||
        (Short.loads c.bytes).any fun l => l.address ≤ h.address && h.address+h.stored ≤ l.address+l.stored && h.offset+l.address == l.offset+h.address)

/-- There is a table of names, with a hash table for the loader, and its first row can be read. The version of a name that the file asks for is in its table of versions and not behind an `@`, and nothing says that it is hidden. -/
def plainRows : Bool := c.places.count != 0 && !(Short.tables c.bytes).isEmpty && (c.view.symbol c.bytes 0).isSome &&
  (List.range c.places.count).all fun i => let r := Short.nameRow c.bytes i; r.place != 0 || !r.name.contains 64 && !r.hidden

/-- Each version has a number of its own, behind those that mean none, and one that the file defines has a name. The name of one that the file defines is right behind its record. -/
def plainVersions : Bool := decide ((Short.versions c.bytes).map (·.number)).Nodup && c.view.versions.all (fun e => 2 ≤ e.1 && e.1 < 2^15) &&
  (Short.versionTable c.bytes 0x6ffffffc 16).all (fun a => Short.numberAt c.bytes (a+12) 4 < 28) && c.view.own.all (!·.2.isEmpty)

open Short in
/-- An input insists on `n`, and the file asks for a name with the same first part as an optional one, `s`. Then these are names of different versions. So no object
or option defines `n`, one library at most has it, the layout gives it no address, and the version of `s` is that of a library which has it. -/
def separate (x : Inputs) (t : Lookups) (n : Name) (s : View.Symbol) : Bool :=
  let m := CoreLink.ofLetters n
  let supplier := t.supplied n
  letters m == n && !(c.options.definitions.map (·.name)).contains m && c.options.script.isNone && c.options.machine == .x86 &&
    (plainObjects x).all (fun o => o.symbols.all fun t => t.bind == 0 || t.place == 0 || t.name != n && ((splitName n).2.isNone || t.name != (splitName n).1)) &&
    !t.own n && (if supplier.isNone then splitName n == (n,none) else supplier.all fun d => !d.2.name.contains 64) &&
    !(SystemLink.request c.options).supplied.supplied.contains m &&
    (c.link.source.index[m]?).all (fun k => !(c.link.source.globals[k]!.owner matches .layout _)) &&
    -- The same library can be there twice.
    (libraries x).all (fun o => (libraries x).all fun u => !((t.rows o).any fun q => q.defines && q.names.contains n) ||
      !((t.rows u).any fun q => q.defines && q.names.contains n) || o.bytes == u.bytes) &&
    (libraries x).all (fun o => ((t.rows o).filter fun q => q.defines && q.names.contains n).length ≤ 1 &&
      (t.rows o).all fun q => !(q.place == 0xfff1 && q.kind == 1 && q.size == 0 && q.version.map (·.2) == some q.name) || !q.names.contains n) &&
    (c.link.source.index[m]?).all fun k => match c.place k with
      | .shared l j => let lib := c.link.source.libraries[l]!
        s.version.all fun v => lib.symbols[j]!.version.map letters != some v.2 || v.1 == letters lib.soname
      | _ => true

open Short in
/-- The same for all optional names that the file asks for. -/
def separated (x : Inputs) (t : Lookups) : Bool :=
  (List.range c.places.count).all fun i => let q := nameRow c.bytes i
    q.place != 0 || q.bind != 2 || (c.view.symbol c.bytes i).all fun s => t.names.all fun n => (splitName n).1 != s.name || c.separate x t n s

/-- The conditions for output with a loader. -/
def asking : List (String × Bool) := if !c.loaded then [] else [("known parts",c.knownParts),("plain rows",c.plainRows),("plain versions",c.plainVersions)]

end SystemLink.Meaning.Case
