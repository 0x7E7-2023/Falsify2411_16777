; Query 5e: 2x3 torus, J1 = 1, column bonds (1, -1, 1), x = exp(-2K).
; Z = 2 x^(-4) (x^2+1) (x^8 - x^6 + 10x^4 + 3x^2 + 3).
; unsat: no root of the OCTIC factor lies on |x| = 1 (written in w = x^2), so the zeros are not all
; on that circle (only x = +i and -i of the other factor are).
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun wi () Real)
(declare-fun wr () Real)
(assert
 (= (+ (* wr wr) (* wi wi)) 1.0))
(assert
 (let ((?x4022 (* 3.0 wr)))
 (let ((?x4027 (- (* (- (* wr wr) (* wi wi)) wr) (* (+ (* wr wi) (* wi wr)) wi))))
 (let ((?x4034 (* wr wi)))
 (let ((?x4018 (+ ?x4034 (* wi wr))))
 (let ((?x4000 (* wi wi)))
 (let ((?x4005 (* wr wr)))
 (let ((?x4006 (- ?x4005 ?x4000)))
 (let ((?x4009 (- (* ?x4006 ?x4006) (* ?x4018 ?x4018))))
 (= (+ (+ (+ (- ?x4009 ?x4027) (* 10.0 ?x4006)) ?x4022) 3.0) 0.0))))))))))
(assert
 (let ((?x4013 (+ (* (- (* wr wr) (* wi wi)) wi) (* (+ (* wr wi) (* wi wr)) wr))))
(let ((?x4000 (* wi wi)))
(let ((?x4005 (* wr wr)))
(let ((?x4006 (- ?x4005 ?x4000)))
(let ((?x4034 (* wr wi)))
(let ((?x4018 (+ ?x4034 (* wi wr))))
(let ((?x4015 (+ (* ?x4006 ?x4018) (* ?x4018 ?x4006))))
(= (+ (+ (- ?x4015 ?x4013) (* 10.0 ?x4018)) (* 3.0 wi)) 0.0)))))))))
(check-sat)
