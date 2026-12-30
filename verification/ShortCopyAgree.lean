import ShortExportAgree

/-! What the detailed description doesn't say about copied variables: a test for one file. It has the choice of the library, facts of the library itself, and the other names of the variable. -/
namespace Short.Agree
open SystemLink (Key)
open SystemLink.Meaning
open CoreLink (letters)

/-- `Unprotected` as a test. -/
def unprotected (b : ByteArray) (a n : Nat) : Bool := (headers b).all fun h => h.kind != 0x6474e552 ||
  let first := h.address/page*page
  let last := (h.address+h.size)/page*page
  last ≤ first || a+n ≤ first || last ≤ a

variable (t : Exporting) (c : Case)

/-- The library that both descriptions have for the copy. Symbol `i` of library `l` is the variable of row `d` in library `o`. It doesn't replace
storage of the program only after section collection (`Fate.lend`), as then the copy can have another size. -/
def lends (e : Fixup) (o : Object) (d : NameRow) (l i : Nat) : Bool :=
  let q := nameRow c.bytes e.symbol
  let lib := c.link.source.libraries[l]!
  let s := lib.symbols[i]!
  s.value == d.value && (c.link.source.replaces l s.value).1 == 0 && c.copied l i e.site && s.align % Nat.gcd (alignmentAt o.bytes d.value) d.value == 0 &&
    lib.symbols.all fun u => !(u.defined && u.value == s.value && letters u.name == q.name) || u.size == d.size

/-- If the detailed description takes the variable for one that the library can't write, the library can't. -/
def fixed (e : Fixup) (o : Object) (d : NameRow) : Bool :=
  let q := nameRow c.bytes e.symbol
  (c.link.source.libraries.all fun l => l.symbols.all fun u => !(u.defined && letters u.name == q.name && l.readonly.any fun (p,q) => p ≤ u.value && u.value < q)) ||
    access o.bytes d.value &&& 2 != 2 || !unprotected o.bytes d.value d.size

/-- The other names of the variable lead to the copy, if others can ask for them. `refers` says whether an object of the link has the name. -/
def spread (refers : Name → Bool) (e : Fixup) (o : Object) (d : NameRow) : Bool :=
  (t.rows o).all fun a => !(a.defines && a.value == d.value && a.kind ≤ 1) || a.size ≤ d.size && a.names.all fun n =>
    t.defined n || (t.supplied n).all (fun s => s.1.needed != o.needed || s.2 != a) || !(a.bind == 1 || refers n) ||
      (List.range c.places.count).any fun j => let r := nameRow c.bytes j
        r.name == a.name && r.place != 0 && r.value == e.site && (r.version == a.version || r.version == none) && (!r.hidden || a.hidden)

def refers (x : Inputs) (n : Name) : Bool := (objects x).any fun o => o.symbols.any fun s => s.bind != 0 && s.name == n

def copy (refers : Name → Bool) (e : Fixup) : Bool :=
  let q := nameRow c.bytes e.symbol
  let libraries := c.link.source.libraries
  !c.shared && q.place != 0 && (c.view.sites[e.site]?).any (fun f => f.code == 5 && f.row == e.symbol) &&
    (t.supplied (q.version.elim q.name fun v => versioned q.name v.2)).any fun (o,d) => d.visibility == 0 && d.kind ≤ 1 &&
      (List.range libraries.size).any (fun l => (List.range libraries[l]!.symbols.size).any (lends c e o d l)) && fixed c e o d && spread t c refers e o d

def copies (refers : Name → Bool) : Bool := t.copies.all (copy t c refers)

end Short.Agree
