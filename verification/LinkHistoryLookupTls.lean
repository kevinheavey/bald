import LinkHistoryLookupScope
import LinkReferenceDynamicTlsLibrary

/-! TLS symbol values are offsets within an independently placed block,
so erasing them as if they were ordinary virtual addresses is unsound.
Keep the ordered offsets per spelling and the complete initial image. -/
namespace LinkHistoryLookup.Local
open Relr.Dynamic Relr.Dynamic.Tls Relr.Store
open Relr.Elf (bytes)

def row (m : Module) (n : NameBytes) :=
  (m.defs.filter (·.name == n)).map DynSym.value

def initial (m : Module) := Relr.Store.read (bytes m.file) m.segment.offset m.segment.filesz

def Same (l r : Module) :=
  l.name = r.name ∧ l.align = r.align ∧ l.segment.memsz = r.segment.memsz ∧
  l.segment.filesz = r.segment.filesz ∧ initial l = initial r ∧
  ∀ s ∈ l.defs ++ r.defs, row l s.name = row r s.name

instance (l r) : Decidable (Same l r) := by unfold Same; infer_instance

variable {l r : Module}

theorem Same.image (h : Same l r) :
    template l.file l.segment = template r.file r.segment := by
  obtain ⟨_,_,mem,file,data,_⟩ := h
  change initial l ++ List.replicate (l.segment.memsz-l.segment.filesz) 0 =
    initial r ++ List.replicate (r.segment.memsz-r.segment.filesz) 0
  rw [mem,file,data]

theorem Same.row (h : Same l r) (n : NameBytes) :
    Local.row l n = Local.row r n := by
  by_cases existsName : ∃ s ∈ l.defs ++ r.defs, s.name = n
  · obtain ⟨s,mem,rfl⟩ := existsName
    exact h.2.2.2.2.2 s mem
  · have absent (m : Module) (sub : m.defs ⊆ l.defs ++ r.defs) :
        m.defs.filter (·.name == n) = [] :=
      List.filter_eq_nil_iff.mpr fun s mem eq => existsName ⟨s,sub mem,eq_of_beq eq⟩
    rw [Local.row,Local.row,absent l (fun _ h => List.mem_append_left _ h),
      absent r (fun _ h => List.mem_append_right _ h)]

def key (w : Binding) := {w with delta := 0}

def offers (ms : List Module) (n : NameBytes) :=
  ((exports ms).filter (·.name == n)).map key

def Matches (xs ys : List Module) := ∀ n, offers xs n = offers ys n

def place (m : Module) (id delta : Nat) := {m with id,delta}

private theorem slot (m : Module) (i d : Nat) (n : NameBytes) :
    offers [place m i d] n =
      (row m n).map (fun off => Binding.mk n i 0 off) := by
  simp only [offers,exports,List.flatMap_cons,List.flatMap_nil,List.append_nil,place,
    List.filter_map,List.map_map,Function.comp_def,row]
  apply List.map_congr_left
  intro a mem
  have eq : a.name = n := eq_of_beq (List.mem_filter.mp mem).2
  simp [key,eq]

theorem Same.place (h : Same l r) (id d e : Nat) :
    Matches [Local.place l id d] [Local.place r id e] := by
  intro n
  rw [slot,slot,h.row n]

variable {xs ys us vs : List Module}

theorem Matches.append (a : Matches xs ys) (b : Matches us vs) :
    Matches (xs ++ us) (ys ++ vs) := by
  intro n
  simp only [offers,exports,List.flatMap_append,List.filter_append,List.map_append]
  change offers xs n ++ offers us n = offers ys n ++ offers vs n
  rw [a n,b n]

theorem Matches.lookup (a : Matches xs ys) (n : NameBytes) :
    (Tls.lookup xs n).map key = (Tls.lookup ys n).map key := by
  simpa only [offers,List.head?_map,List.head?_filter,Tls.lookup] using
    congrArg List.head? (a n)

end LinkHistoryLookup.Local
