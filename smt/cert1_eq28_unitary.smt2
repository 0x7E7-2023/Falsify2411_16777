; Query 1: is the 2x2 block of Eq. (28) ever unitary? (p. 25 says the rotation matrices are unitary)
; Unknowns: real c, s with c^2 - s^2 = 1, s != 0, and B1^dagger B1 = I_2.
; unsat: no such real pair exists. The block of Eq. (29) has the same form.
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun s () Real)
(declare-fun c () Real)
(assert
 (= (- (* c c) (* s s)) 1.0))
(assert
 (and (distinct s 0.0) true))
(assert
 (let ((?x53 (+ (+ 0.0 (- (* c c) (* (- 0.0) 0.0))) (- (* 0.0 0.0) (* (- (- s)) (- s))))))
 (= 1.0 ?x53)))
(assert
 (let ((?x54 (+ (+ 0.0 (+ (* c 0.0) (* (- 0.0) c))) (+ (* 0.0 (- s)) (* (- (- s)) 0.0)))))
 (= 0.0 ?x54)))
(assert
 (let ((?x65 (+ (+ 0.0 (- (* c 0.0) (* (- 0.0) s))) (- (* 0.0 c) (* (- (- s)) 0.0)))))
 (= 0.0 ?x65)))
(assert
 (let ((?x66 (+ (+ 0.0 (+ (* c s) (* (- 0.0) 0.0))) (+ (* 0.0 0.0) (* (- (- s)) c)))))
 (= 0.0 ?x66)))
(assert
 (let ((?x77 (+ (+ 0.0 (- (* 0.0 c) (* (- s) 0.0))) (- (* c 0.0) (* (- 0.0) (- s))))))
 (= 0.0 ?x77)))
(assert
 (let ((?x78 (+ (+ 0.0 (+ (* 0.0 0.0) (* (- s) c))) (+ (* c (- s)) (* (- 0.0) 0.0)))))
 (= 0.0 ?x78)))
(assert
 (let ((?x38 (- 0.0)))
 (let ((?x40 (* ?x38 0.0)))
 (let ((?x7 (* c c)))
 (let ((?x41 (- ?x7 ?x40)))
 (let ((?x85 (+ (+ 0.0 (- (* 0.0 0.0) (* (- s) s))) ?x41)))
 (= 1.0 ?x85)))))))
(assert
 (let ((?x42 (* c 0.0)))
(let ((?x44 (+ ?x42 (* (- 0.0) c))))
(let ((?x86 (+ (+ 0.0 (+ (* 0.0 s) (* (- s) 0.0))) ?x44)))
(= 0.0 ?x86)))))
(check-sat)
