; Query 5d, part 3 (closes the gap of the earlier version, which used only three collinear points):
; is there a generalized circle A(x^2+y^2) + Bx + Cy + D = 0, (A, B, C) != 0, through the zeros
; i y1, -i y1, i/y1 of part 1 and a zero a + bi off the imaginary axis (part 2)?
; unsat: no, so the zeros of this model are on no circle and no line in the x = exp(-2K) plane.
(set-logic QF_NRA)
(declare-fun y1 () Real)
(declare-fun y2 () Real)
(declare-fun a () Real)
(declare-fun b () Real)
(declare-fun A () Real)
(declare-fun B () Real)
(declare-fun C () Real)
(declare-fun D () Real)
(assert (and (< 0.0 y1) (< y1 1.0) (= (* y1 y2) 1.0)))
(assert (distinct a 0.0))
(assert (> (+ (* A A) (* B B) (* C C)) 0.0))
(assert (= (+ (* A y1 y1) (* C y1) D) 0.0))
(assert (= (+ (- (* A y1 y1) (* C y1)) D) 0.0))
(assert (= (+ (* A y2 y2) (* C y2) D) 0.0))
(assert (= (+ (* A (+ (* a a) (* b b))) (* B a) (* C b) D) 0.0))
(check-sat)
