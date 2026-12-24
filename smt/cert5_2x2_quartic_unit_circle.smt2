; Query 5a: 2x2 torus, J1 = 1, bonds (2, -1), x = exp(-2K).
; Z = 2 x^(-3) (x+1)^2 (x^4 - 2x^3 + 4x^2 - 2x + 1).
; unsat: no root of the QUARTIC factor lies on |x| = 1, so the zeros are not all on that circle
; (only the double root x = -1 of the other factor is).
; Only the sum of the two bonds enters Z, so (1/2, 1/2) is the same model.
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () Real)
(declare-fun b () Real)
(assert
 (let ((?x3253 (* 2.0 a)))
 (let ((?x3128 (- (* (- (* a a) (* b b)) a) (* (+ (* a b) (* b a)) b))))
 (let ((?x3070 (- (* (- (* a a) (* b b)) (- (* a a) (* b b))) (* (+ (* a b) (* b a)) (+ (* a b) (* b a))))))
 (let ((?x3252 (+ (- ?x3070 (* 2.0 ?x3128)) (* 4.0 (- (* a a) (* b b))))))
 (let ((?x3194 (+ (- ?x3252 ?x3253) 1.0)))
 (= ?x3194 0.0)))))))
(assert
 (let ((?x3191 (* 2.0 b)))
 (let ((?x3099 (+ (* (- (* a a) (* b b)) b) (* (+ (* a b) (* b a)) a))))
 (let ((?x3069 (+ (* (- (* a a) (* b b)) (+ (* a b) (* b a))) (* (+ (* a b) (* b a)) (- (* a a) (* b b))))))
 (let ((?x3190 (+ (- ?x3069 (* 2.0 ?x3099)) (* 4.0 (+ (* a b) (* b a))))))
 (let ((?x3192 (- ?x3190 ?x3191)))
 (= ?x3192 0.0)))))))
(assert
 (= (+ (* a a) (* b b)) 1.0))
(check-sat)
