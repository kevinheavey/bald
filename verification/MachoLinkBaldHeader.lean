import MachoLinkBald
import MachoLinkCommands

/-! Bald's header and load commands do what the claim about Mach-O links asks for (`Asked`), given which numbers they hold.
See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Loads
open CoreLink Tables Image MachoLink.Meaning

/-! ## The other reader

The kernel, the unwinder and debuggers have a reader of their own in the claim. It agrees on where the signature is. -/

private theorem run {x : α} {f : α → Result β} : (Except.ok x >>= f) = f x := rfl

/-- The signature that a command says. -/
def Load.signs (l : Load) : Bool := l.code == 0x1d

private theorem step_signs {b : ByteArray} {stop : Nat} {x y : Runtime.Header.Scan} {d : Draft} {l : Load} (ready : l.Ready d) (h : Holds b x.next l.bytes)
    (ok : Runtime.Header.step b stop x = .ok y) : y.next = x.next+l.bytes.length ∧ y.signature.isSome = (x.signature.isSome || l.signs) := by
  obtain ⟨code,size,_,_⟩ := load_starts l ready h
  unfold Runtime.Header.step at ok
  dsimp only at ok
  rw [code,run,size,run] at ok
  unfold Load.signs
  generalize l.code = n at *
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; simp
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; simp
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; simp
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok; simp
  · rename_i no
    cases ok
    have : n ≠ 0x1d := fun e => no e
    simp [this]

private theorem scan_signs {b : ByteArray} {stop : Nat} : ∀ {ls : List Load} {x y : Runtime.Header.Scan} {d : Draft}, Takes d ls → Holds b x.next (bytes ls) →
    Runtime.Header.scan b stop ls.length x = .ok y → y.signature.isSome = (x.signature.isSome || ls.any Load.signs)
  | [], x, y, _, _, _, ok => by cases ok; simp
  | l :: ls, x, y, d, .cons ready rest, h, ok => by
    have h := holds_append.mp (show Holds b x.next (l.bytes ++ bytes ls) by simpa [bytes] using h)
    rw [List.length_cons,Runtime.Header.scan] at ok
    obtain ⟨z,one,ok⟩ := bind_ok.mp ok
    obtain ⟨next,signs⟩ := step_signs ready h.1 one
    rw [scan_signs rest (next ▸ h.2) ok,signs,List.any_cons,Bool.or_assoc]

theorem loading_code (l : Loading) : loadingCode l ≠ 0x1d := by cases l <;> decide

theorem old_code (id : Nat) : oldCode id ≠ 0x1d := by unfold oldCode; split <;> (try split) <;> (try split) <;> decide

namespace Commands
variable (c : Commands)

theorem signs (g : c.Good) : c.loads.any Load.signs = c.signature.isSome := by
  have plat := g.platform.2
  unfold loads libraryLoads fixupLoads
  revert plat
  cases c.platform <;> intro plat <;> first | (simp at plat; done) | skip
  all_goals
    rcases c.shape g with ⟨a,b,e⟩ | ⟨a,b,w,l,x,e⟩ <;> rw [e] <;> cases c.main <;> cases c.install <;> cases c.signature <;>
      simp [Load.signs,Load.code,loading_code,old_code]

/-- The other reader finds a signature exactly if there is a command for it. -/
theorem signature_there (g : c.Good) {b : ByteArray} {r : Runtime.Header} (h : Holds b 0 c.bytes) (ok : Runtime.Header.read b = .ok r) :
    r.signature.isSome = c.signature.isSome := by
  have count : field b 16 4 = .ok c.loads.length := by
    have := read (o := 16) h (n := 4) (v := c.loads.length) (by simp [Lies]) g.long.1
    simpa using this
  unfold Runtime.Header.read at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨arch,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  rw [count,run] at ok
  obtain ⟨x,scan,ok⟩ := bind_ok.mp ok
  have found := scan_signs (c.takes g .x64) (holds_append.mp h).2 scan
  have same : r.signature = x.signature := by
    unfold Runtime.Header.finish at ok
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; rfl
    · cases ok
  rw [same,found,c.signs g]
  rfl

/-- What the image checker finds beyond the load commands. -/
theorem read_parts {b : ByteArray} {v : View} (ok : Image.read b = .ok v) : ∃ d, header b = .ok d ∧
    v = { d.view with pointers := v.pointers, strong := v.strong, exports := v.exports, symbols := v.symbols, indirect := v.indirect, initializers := v.initializers } := by
  obtain ⟨d,first,ok⟩ := bind_ok.mp ok
  refine ⟨d,by cases h : header b <;> simp_all [label,Except.mapError],?_⟩
  unfold Image.tables at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  rfl

/-- Where the header is in memory: the first segment with the start of the file. -/
def base : Nat := ((c.segments.find? fun s => s.1.offset == 0 && s.1.stored != 0).map (·.1.address)).getD 0

theorem base_view (arch : Arch) : (c.view arch).base = c.base := by
  unfold View.base base view
  simp [List.find?_map,Function.comp_def,Segment.view]

/-- **The whole file is read as the numbers say**, apart from the tables that these lead to. -/
theorem image {b : ByteArray} {v : View} (g : c.Good) {arch : Arch} (arch_ : imageArch c.cpu c.subtype = some arch) (h : Holds b 0 c.bytes)
    (ok : Image.read b = .ok v) :
    v = { c.view arch with
      entry := c.main.map fun m => .main (c.base+m.1) m.2
      pointers := v.pointers, strong := v.strong, exports := v.exports, symbols := v.symbols, indirect := v.indirect, initializers := v.initializers } := by
  obtain ⟨d,first,is⟩ := read_parts ok
  rw [c.read_view g arch_ h] at first
  cases first
  rw [is]
  have base := c.base_view arch
  unfold Entered
  cases e : c.main <;> simp [view,e] <;> simpa [view,e] using base

/-! ## The stage -/

/-- **What the numbers stand for** in the words of the claim. Whoever makes them owes this. -/
structure Fits (l : Link) : Prop where
  arch : imageArch c.cpu c.subtype = some l.job.arch
  kind : c.kind = l.job.options.kind.code
  /-- Programs start at LC_MAIN, and nothing else has one. -/
  program : c.main.isSome = (l.job.options.kind == .program)
  platform : c.target ∈ l.job.platforms
  install : c.install.map (fun x => (Image.letters x.1,x.2.1,x.2.2)) = if l.job.options.kind = .library then
      some (CoreLink.named (l.job.options.install.getD l.job.options.output),l.job.options.current,l.job.options.compatibility) else none
  runpaths : c.runpaths.map Image.letters = l.job.options.runpaths.map CoreLink.named
  flags : (l.job.options.kind = .program → bit c.flags 21 = true) ∧ bit c.flags 7 = true ∧ bit c.flags 22 = l.job.options.strippable
  signed : c.signature.isSome = l.job.signed

/-- **The header does what the command asks for.** `x` is what the system finds in any file that starts with these commands. -/
theorem asked {l : Link} {x : Seen} {b : ByteArray} (g : c.Good) (fits : c.Fits l) (h : Holds b 0 c.bytes) (ok : Readable x b) : l.Asked x := by
  obtain ⟨v,r,read,_,valid,rfl⟩ := ok
  have is := c.image g fits.arch h read
  have program := fits.program
  have signature : r.signature.isSome = c.signature.isSome := by
    have same : r.signature.isSome = r.header.signature.isSome := by
      have := valid.signature
      revert this
      cases r.header.signature <;> cases r.signature <;> simp
    exact same.trans (c.signature_there g h valid.header)
  constructor <;> dsimp only [seen]
  · rw [is]; rfl
  · rw [is]; exact fits.kind
  · rw [is]; exact ⟨_,fits.platform,rfl⟩
  · rw [is]
    change (c.main.map fun _ => "/usr/lib/dyld") = _
    revert program
    cases c.main <;> cases l.job.options.kind <;> simp
  · rw [is]
    have := fits.install
    change (c.install.map fun x => (⟨Image.letters x.1,.regular,x.2.1,x.2.2⟩ : Dependency)) = _
    revert this
    cases c.install <;> split <;> simp
  · rw [is]; exact fits.runpaths
  · rw [is]; exact ⟨rfl,rfl⟩
  · rw [is]; exact fits.flags
  · rw [is]; rfl
  · exact signature.trans fits.signed

end Commands
end MachoLink.Loads
