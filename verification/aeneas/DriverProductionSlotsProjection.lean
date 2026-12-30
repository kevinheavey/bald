import RelocScanX8664
import ScanEnd
import GotLink

/-! The scanner, finish and GOT merger are three separate extractions of the
same Rust records. Copy every field, including local and site keys. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProductionSlots

def copyVec {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β :=
  .from (v.val.map f) (by rw [List.length_map]; exact v.property)

namespace finish

def symbol : bald_reloc_scan_x86_64.bald_got_key.GotTarget →
    bald_reloc_scan_loop.bald_got_key.GotTarget
  | .Global g => .Global g
  | .Local f s => .Local f s

def entry : bald_reloc_scan_x86_64.bald_got_key.GotEntry →
    bald_reloc_scan_loop.bald_got_key.GotEntry
  | .Addr s => .Addr (symbol s)
  | .AddrAt f s => .AddrAt f ⟨s.section,s.relocation⟩
  | .TpOff s => .TpOff (symbol s)
  | .TpOffAt f s => .TpOffAt f ⟨s.section,s.relocation⟩
  | .NegTpOff s => .NegTpOff (symbol s)
  | .TlsIndex s => .TlsIndex (symbol s)
  | .TlsLdIndex => .TlsLdIndex
  | .TlsDesc s => .TlsDesc (symbol s)
  | .DtpOff s => .DtpOff (symbol s)
  | .DtpOffAt f s => .DtpOffAt f ⟨s.section,s.relocation⟩
  | .AuthAddr s => .AuthAddr (symbol s)
  | .AuthTlsDesc s => .AuthTlsDesc (symbol s)

def kind : bald_reloc_scan_x86_64.bald_layout_types.ImportKind →
    bald_reloc_scan_loop.bald_layout_types.ImportKind
  | .WeakCodeZero => .WeakCodeZero
  | .Direct => .Direct
  | .Got => .Got
  | .Tls => .Tls
  | .PltCall => .PltCall
  | .AbsRef => .AbsRef
  | .Size => .Size
  | .TextWord => .TextWord
  | .NotextDirect => .NotextDirect
  | .PltAddress => .PltAddress

/-- The finish extraction hides what the filter is. Instantiate its type
with the actual scanner filter, even though finish discards that field. -/
inductive FilterModel : Type
instance : bald_reloc_scan_loop.Foreign FilterModel :=
  ⟨bald_reloc_scan_x86_64.bald_reloc_scan.import_filter.ImportFilter⟩

def project (d : bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands) :
    bald_reloc_scan_loop.demands.Demands (σ := FilterModel) where
  gnu_hidden_calls := d.gnu_hidden_calls.map (copyVec fun (g,s) => (g,⟨s.file,s.sym⟩))
  got := copyVec entry d.got
  gnu_relaxed_got := d.gnu_relaxed_got
  relaxable_got := d.relaxable_got
  narrow_got := d.narrow_got
  ifunc_targets := copyVec symbol d.ifunc_targets
  canonical_ifuncs := d.canonical_ifuncs.map (copyVec symbol)
  imports := copyVec (fun (g,k) => (g,kind k)) d.imports
  absolute := copyVec (fun s => ⟨s.section,s.relocation⟩) d.absolute
  has_auth_data := d.has_auth_data
  has_pc_relative_imports := d.has_pc_relative_imports
  notoc_plt := d.notoc_plt
  toc_base := d.toc_base
  relaxed_imports := d.relaxed_imports
  consumed_deferred := d.consumed_deferred
  filter := d.filter

end finish

namespace layout

def symbol : bald_reloc_scan_loop.bald_got_key.GotTarget →
    bald_layout_ifunc_aliases.bald_got_key.GotTarget
  | .Global g => .Global g
  | .Local f s => .Local f s

def entry : bald_reloc_scan_loop.bald_got_key.GotEntry →
    bald_layout_ifunc_aliases.bald_got_key.GotEntry
  | .Addr s => .Addr (symbol s)
  | .AddrAt f s => .AddrAt f ⟨s.section,s.relocation⟩
  | .TpOff s => .TpOff (symbol s)
  | .TpOffAt f s => .TpOffAt f ⟨s.section,s.relocation⟩
  | .NegTpOff s => .NegTpOff (symbol s)
  | .TlsIndex s => .TlsIndex (symbol s)
  | .TlsLdIndex => .TlsLdIndex
  | .TlsDesc s => .TlsDesc (symbol s)
  | .DtpOff s => .DtpOff (symbol s)
  | .DtpOffAt f s => .DtpOffAt f ⟨s.section,s.relocation⟩
  | .AuthAddr s => .AuthAddr (symbol s)
  | .AuthTlsDesc s => .AuthTlsDesc (symbol s)

def kind : bald_reloc_scan_loop.bald_layout_types.ImportKind →
    bald_layout_ifunc_aliases.bald_layout_types.ImportKind
  | .WeakCodeZero => .WeakCodeZero
  | .Direct => .Direct
  | .Got => .Got
  | .Tls => .Tls
  | .PltCall => .PltCall
  | .AbsRef => .AbsRef
  | .Size => .Size
  | .TextWord => .TextWord
  | .NotextDirect => .NotextDirect
  | .PltAddress => .PltAddress

def project (d : bald_reloc_scan_loop.bald_reloc_scan.ScanResult) :
    bald_layout_ifunc_aliases.bald_reloc_scan.ScanResult where
  gnu_hidden_calls := d.gnu_hidden_calls.map (copyVec fun (g,s) => (g,⟨s.file,s.sym⟩))
  got := copyVec entry d.got
  gnu_relaxed_got := d.gnu_relaxed_got
  deferred_global_addresses := d.deferred_global_addresses
  relaxable_got := d.relaxable_got
  narrow_got := d.narrow_got
  ifunc_targets := copyVec symbol d.ifunc_targets
  canonical_ifuncs := d.canonical_ifuncs.map (copyVec symbol)
  imports := copyVec (fun (g,k) => (g,kind k)) d.imports
  absolute_sites := copyVec (fun s => ⟨s.section,s.relocation⟩) d.absolute_sites
  has_auth_data := d.has_auth_data
  has_pc_relative_imports := d.has_pc_relative_imports
  i386_tls_models := d.i386_tls_models
  notoc_plt := d.notoc_plt
  toc_base := d.toc_base
  relaxed_imports := d.relaxed_imports
  consumed_deferred := d.consumed_deferred

end layout

abbrev Scan := bald_layout_ifunc_aliases.bald_reloc_scan.ScanResult
abbrev Demands := bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands

/-- No GOT key disappears at either crate boundary. -/
theorem projected (d : Demands) (s : bald_reloc_scan_loop.bald_reloc_scan.ScanResult) :
    (finish.project d).got.val = d.got.val.map finish.entry ∧
    (layout.project s).got.val = s.got.val.map layout.entry := by
  simp [finish.project,layout.project,copyVec]

def finishFile (d : Demands) : Result Scan := do
  let s ← bald_reloc_scan_loop.demands.Demands.finish (finish.project d)
  ok (layout.project s)

def quiet : Scan :=
  ⟨none,.new _,none,false,false,false,.new _,none,.new _,.new _,false,false,
    0#u8,false,false,.new _,none⟩

/-- Even outside the direct fragment, finish and the layout projection
preserve membership in the list of requests, including repeated keys. -/
theorem finish_keys (d : Demands) (few : ScanRepeats.Half d.got.val) :
    ∃ s, finishFile d = ok s ∧ ∀ k, k ∈ s.got.val ↔
      ∃ e ∈ d.got.val, layout.entry (finish.entry e) = k := by
  have bound : ScanRepeats.Half (finish.project d).got.val := by
    simpa [ScanRepeats.Half,finish.project,copyVec] using few
  obtain ⟨s,run,h,_⟩ := ScanRepeats.finished _ bound 0
  refine ⟨layout.project s,by simp only [finishFile,run,bind_ok],fun k => ?_⟩
  rw [(projected d s).2,List.mem_map]
  simp only [h.got.mem,(projected d s).1,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,m,rfl⟩,eq⟩
    exact ⟨e,m,eq⟩
  · rintro ⟨e,m,eq⟩
    exact ⟨_,⟨e,m,rfl⟩,eq⟩

#print axioms projected
#print axioms finish_keys
end LinkReference.Equivalence.DriverProductionSlots
