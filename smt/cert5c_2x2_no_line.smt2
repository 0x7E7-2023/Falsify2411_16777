; Query 5c: is there a straight line through the five zeros of query 5b?
; (B, C) != 0 is scaled so that B = 1 or C = 1.
; unsat: no. Together with query 5b, no generalized circle in the x plane.
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun a2 () Real)
(declare-fun a1 () Real)
(declare-fun b2 () Real)
(declare-fun b1 () Real)
(declare-fun C () Real)
(declare-fun B () Real)
(declare-fun D () Real)
(assert
 (= (+ a1 a2) 1.0))
(assert
 (= (+ b1 b2) 1.0))
(assert
 (= (- (* a1 a2) (* b1 b2)) 1.0))
(assert
 (= (+ (* a1 b2) (* a2 b1)) 0.0))
(assert
 (or (= B 1.0) (= C 1.0)))
(assert
 (= (+ (+ (* B (- 1.0)) (* C 0.0)) D) 0.0))
(assert
 (= (+ (+ (* B a1) (* C b1)) D) 0.0))
(assert
 (= (+ (+ (* B a1) (* C (- b1))) D) 0.0))
(assert
 (= (+ (+ (* B a2) (* C b2)) D) 0.0))
(assert
 (= (+ (+ (* B a2) (* C (- b2))) D) 0.0))
(check-sat)
