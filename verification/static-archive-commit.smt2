; Process interruption, assuming atomic renames, validated output identity,
; distinct fingerprints for distinct archive payloads and a single publisher.
; Each symbol denotes a checked identity, not a particular hash algorithm.
(set-logic ALL)
(declare-sort Identity 0)
(declare-datatypes () ((Ledger Cold (Required (fingerprint Identity)))))
(declare-datatypes () ((Image (image (output Identity) (members Ledger) (notes Identity)))))
(declare-const previous Image)
(declare-const current Image)
(declare-const observed Ledger)
(declare-const phase Int)
; At 0 the old image is committed. At 1 its successor output has landed.
; At 2 the new ledger is installed. At 3 the output marker is withdrawn.
; At 4 input metadata may be changing. At 5 the new ledger root is stored.
; At 6 the final output identity is sealed. A state-only edit may leave the
; output identical across all phases.
(assert (and (<= 0 phase) (<= phase 6)))
(define-fun file () Identity (ite (< phase 1) (output previous) (output current)))
(define-fun side () Ledger (ite (< phase 2) (members previous) (members current)))
(define-fun header-root () Ledger (ite (< phase 5) (members previous) (members current)))
(declare-const partial-notes Identity)
(define-fun header-notes () Identity
  (ite (< phase 4) (notes previous) (ite (= phase 4) partial-notes (notes current))))
(define-fun owned () Bool (or (< phase 3) (= phase 6)))
(define-fun marker () Identity (ite (= phase 6) (output current) (output previous)))
; The separate side file may be missing or replayed, even after a clean seal.
(define-fun admits () Bool (and owned (= marker file) (= header-root observed)))
(define-fun recovered () Image (image file observed header-notes))
(push)
(assert (and admits (distinct recovered previous) (distinct recovered current)))
(check-sat)
(pop)
(push)
(assert (and (= phase 6) (= observed side) (not admits)))
(check-sat)
(pop)
; Counterfactual: checking only the output identity would accept an old
; checksummed ledger following a successful edit at precisely the same addresses.
(push)
(assert (and (= phase 6) (= (output previous) (output current))
             (distinct (members previous) (members current)) (= observed (members previous))
             owned (= marker file) (not admits)))
(check-sat)
(pop)
