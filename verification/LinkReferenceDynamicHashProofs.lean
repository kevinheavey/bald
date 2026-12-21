import LinkReferenceDynamicProofs

/-! Connect the chosen ELF hash style to the decoded tables, their
exact lookup results and the preferred lookup order used at runtime. -/
namespace LinkReference.Dynamic.HashStyle
open Relr.Dynamic Relr.Dynamic.HashIndex Relr.Mapping Relr.Elf

def Reads (style : HashStyle) (m : Map) (b : ByteArray) (ss : List Segment) (n : Nat)
    (tables : List HashIndex.Table) :=
  let a := readSysv b ss (addr m ".hash")
  let g := readGnu b ss (addr m ".gnu.hash") n
  match style with
  | .sysv => ∃ x, tables = [x] ∧ a = Except.ok x
  | .gnu => ∃ y, tables = [y] ∧ g = Except.ok y
  | .both => ∃ x y, tables = [x,y] ∧ a = Except.ok x ∧ g = Except.ok y

private theorem reads {m b ss ts n tables} {style : HashStyle} (cfg : Matches style m ts)
    (ok : HashIndex.decode b ss ts = .ok (n,tables)) : Reads style m b ss n tables := by
  unfold HashIndex.decode at ok
  obtain ⟨count,_,ok⟩ := Dir.bound ok
  obtain ⟨xs,ok,done⟩ := Dir.bound ok
  cases done
  unfold decodeCounted at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨sys,gnu⟩ := cfg
  cases style
  · simp only [sys,gnu] at ok
    obtain ⟨a,h,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨a,rfl,h⟩
  · simp only [sys,gnu] at ok
    obtain ⟨g,h,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨g,rfl,h⟩
  · simp only [sys,gnu] at ok
    obtain ⟨a,sa,ok⟩ := Dir.bound ok
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨g,h,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨a,g,rfl,sa,h⟩

theorem published {j m extra} {o : Dso} (pub : PublishesAt j o m extra) :
    ∃ tables, j.output.hashStyle.Reads m o.src.bytes o.dir.ss o.raw.length tables ∧
      (∀ t ∈ tables, ∀ n i, i ∈ t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n ↔
        i ∈ List.range' (j.imports.length+1) j.exports.length ∧ (o.raw.map DynSym.name)[i]? = some n) ∧
      ∃ t, tables.getLast? = some t ∧ ∀ n,
        (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filter
          (fun i => decide ((o.raw.map DynSym.name)[i]? = some n) && decide (i ∈ publicIndices o.symbols)) =
        t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n := by
  obtain ⟨_,_,_,_,_,_,_,indices,_,_,_,_,_,cfg,_⟩ := pub
  obtain ⟨ts,decode,_,exact⟩ := (indexed o).lookup
  obtain ⟨xs,t,h,last,order⟩ := (indexed o).active
  rw [decode] at h
  cases h
  refine ⟨ts,reads cfg decode,?_,t,last,order⟩
  intro table mem name i
  rw [exact table mem name i,indices]

end LinkReference.Dynamic.HashStyle
