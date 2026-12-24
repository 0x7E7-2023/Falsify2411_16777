; Query 5d, part 2 (soundness): the polynomial P of part 1 has a zero off the imaginary axis.
; With w = x^2, P = 3(w+1)^6 + 64w^3. Let k > 0 with 3k^3 = 64, r = sqrt3, m = k(1 + ir)/2.
; If (w+1)^2 = m w, then P = 3 m^3 w^3 + 64 w^3 = (3m^3 + 64) w^3 (substitution, not part of the query).
; The query checks 3m^3 + 64 = 0 and that w = p + iq cannot be real. Then x = sqrt(w) has Re x != 0.
; Such w exists because a complex quadratic has a root (outside the query).
; m = m1 + i m2. unsat: no solution violates either claim.
(set-logic QF_NRA)
(declare-fun k () Real)
(declare-fun r () Real)
(declare-fun m1 () Real)
(declare-fun m2 () Real)
(declare-fun p () Real)
(declare-fun q () Real)
(assert (and (> k 0.0) (= (* 3.0 k k k) 64.0) (> r 0.0) (= (* r r) 3.0)))
(assert (and (= (* 2.0 m1) k) (= (* 2.0 m2) (* k r))))
(assert (or
  (distinct (+ (* 3.0 (- (* m1 m1 m1) (* 3.0 m1 m2 m2))) 64.0) 0.0)
  (distinct (- (* 3.0 m1 m1 m2) (* m2 m2 m2)) 0.0)
  (and (= q 0.0)
       (= (- (* (+ p 1.0) (+ p 1.0)) (* q q)) (- (* m1 p) (* m2 q)))
       (= (* 2.0 (+ p 1.0) q) (+ (* m1 q) (* m2 p))))))
(check-sat)
