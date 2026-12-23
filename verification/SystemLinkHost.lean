import SystemLinkNames
import LinkReferenceDynamicHostProofs

/-! A shared object can leave names to the program that opens it. Without that program, each such name
is an open request. With it, the loader's own search finds a definition of the right
type in the program or its startup libraries, and every reference gets that address. -/
namespace SystemLink
open Std
open LinkReference.Dynamic (Import)
open LinkReference.Dynamic.Host (Asked Scoped)

/-- `call *name@GOTPCREL(%rip)`, or the same with `jmp`. -/
private def throughTable (d : ByteArray) (off : Nat) : Bool := off ≥ 2 && d[off-2]! == 0xff && (d[off-1]! == 0x15 || d[off-1]! == 0x25)

/-- The names that no input defines, and what the code does with them. -/
def Image.open_ (x : Image) : Asked :=
  let rows := x.tables.rowOf.toList.filterMap fun (k,row) =>
    let s := x.wantedSymbol k
    if s.defined then none else
      some (k,row,Import.mk s.name x.tables.rows[row]!.kind ((x.wantedVersion k).elim (match x.plan.place k with
        | .shared l _ => letters x.plan.link.source.libraries[l]!.soname
        | _ => []) (·.1)) (s.version.map (·.2)))
  let weak := rows.filterMap fun (_,row,i) => if x.tables.rows[row]!.binding == 2 then some i else none
  let called : HashSet Nat := x.fields.foldl (fun m f =>
    let k := x.fieldKey f
    let d := (x.plan.atoms[f.atom]!).data.data
    if f.rule.value ∈ [.branch,.branchFromTable] || x.machine == .x86 && f.rule.width == 4 && throughTable d f.reloc.offset then
      (x.tables.rowOf[k]?).elim m m.insert
    else m) {}
  ⟨letters (x.plan.options.soname.getD ""),rows.map (·.2),fun i => i.provider.isEmpty && !weak.contains i,called.contains⟩

/-- A planned shared object in the scope of the program that opens it, if there is one. -/
structure Opened (x : Image) (b : ByteArray) (src : Relr.Dynamic.Source) (libraries : List Relr.Dynamic.Source) (exe : Option ByteArray) where
  sound : Sound x b
  bytes : src.bytes = b
  scope : Scoped x.open_ src libraries exe
  names : Names x scope.obj

def opened (x : Image) (b : ByteArray) (bias : Nat) (libraries : List Relr.Dynamic.Source) (exe : Option ByteArray) :
    Result (Opened x b ⟨b,bias,some (LinkReference.Dynamic.ascii "<file>")⟩ libraries exe) := do
  CoreLink.require x.plan.shared "expected a shared object"
  let sound ← x.audit b
  let scope ← LinkReference.Dynamic.Host.openIn x.open_ _ libraries exe
  return ⟨sound.down,rfl,scope,(← names x scope.obj).down⟩

variable {x : Image} {b exe : ByteArray} {src : Relr.Dynamic.Source} {libraries : List Relr.Dynamic.Source}
  {row : Nat} {i : Import}

/-- Each strong name that no input defines stays a plain request without a version, and
some relocation uses it. This holds even if no program is known yet. -/
theorem Opened.obligation {host : Option ByteArray} (o : Opened x b src libraries host) (asks : (row,i) ∈ x.open_.rows)
    (strong : x.open_.required i = true) :
    i.version = none ∧ ∃ s, o.scope.obj.symbols[row]? = some s ∧ s.name = i.name ∧
      s.versionName = none ∧ s.defined = false ∧ s.weak = false ∧ s.visibility = 0 ∧
      s.bindLocal = false ∧ ∃ r ∈ o.scope.obj.rs, r.expr.ref = some s := by
  obtain ⟨v,s,hs,n,ver,d,w,vis,l,r,_⟩ := o.scope.obligation asks strong
  exact ⟨v,s,hs,n,ver,d,w,vis,l,r⟩

/-- The program or one of its startup libraries has the definition that the loader selects.
It has the right type, and each reference holds its address after any calls. -/
theorem Opened.binding (o : Opened x b src libraries (some exe)) (asks : (row,i) ∈ x.open_.rows)
    (strong : x.open_.required i = true) :
    ∃ s, o.scope.obj.symbols[row]? = some s ∧ s.name = i.name ∧
      (∃ r ∈ o.scope.obj.rs, r.expr.ref = some s) ∧
      ∃ d ∈ Relr.Dynamic.Runtime.entries o.scope.hosts, Relr.Dynamic.publicRow d.sym ∧
        LinkReference.Dynamic.Host.Kind x.open_ row i d.raw ∧
        Relr.Dynamic.Selected o.scope.symbols s d.sym ∧
        ∀ r ∈ o.scope.obj.rs, r.expr.ref = some s → ∀ calls,
          o.scope.value r calls = some ((d.sym.addr+Scoped.offset r)%2^64) :=
  o.scope.binding asks strong

/-- A weak name, or one that a library of the shared object has, also binds to the program if
the program defines it. -/
theorem Opened.selected (o : Opened x b src libraries (some exe)) (asks : (row,i) ∈ x.open_.rows)
    {s : Relr.Dynamic.Symbol} (sym : o.scope.obj.symbols[row]? = some s)
    (host : LinkReference.Dynamic.Host.selectedHost o.scope.hosts o.scope.objects s) :
    ∃ d ∈ Relr.Dynamic.Runtime.entries o.scope.hosts, Relr.Dynamic.publicRow d.sym ∧
      LinkReference.Dynamic.Host.Kind x.open_ row i d.raw ∧
      Relr.Dynamic.Selected o.scope.symbols s d.sym ∧
      ∀ r ∈ o.scope.obj.rs, r.expr.ref = some s → ∀ calls,
        o.scope.value r calls = some ((d.sym.addr+Scoped.offset r)%2^64) :=
  o.scope.selectedBinding asks sym (.inr host)

/-- The program and the libraries that it starts with come first in the search. -/
theorem Opened.startup (o : Opened x b src libraries (some exe)) :
    ∃ p, Relr.Dynamic.Mixed.image (LinkReference.Dynamic.Host.source exe) = .ok p ∧
      Relr.Dynamic.Discovery (LinkReference.Dynamic.Host.node p)
        ((o.scope.files.map LinkReference.Dynamic.Host.image).map LinkReference.Dynamic.Host.node) (o.scope.hosts.map (·.dir.soname)) ∧
      o.scope.symbols = (Relr.Dynamic.Runtime.entries o.scope.hosts).map Relr.Dynamic.Runtime.Entry.sym ++
        Relr.Dynamic.scopeOf (LinkReference.Dynamic.Host.localObjects o.scope.hosts o.scope.objects) :=
  o.scope.starts

end SystemLink
