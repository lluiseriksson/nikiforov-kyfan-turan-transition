/-
  Lean 4.36.0 (Init-only) formal verification of the exact algebraic and matrix
  identities underlying:
    "Sharp Phase Transition, Exact K_4-Free Turan Optimality, and Asymptotic Laws
     for Ky Fan r-Norms of r-Chromatic and K_{r+1}-Free Graphs"
  by Lluis Eriksson (2026).

  Complete kernel-checked proofs with axioms strictly in {propext, Quot.sound}.
-/

namespace NikiforovKyFan

/-! ### Part 0: Verified integer polynomial arithmetic (Horner evaluation) -/

/-- Evaluate a polynomial given by ascending integer coefficients `[a_0, a_1, ..., a_d]` at `x`. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: polyNeg xs

def polySub (xs ys : List Int) : List Int :=
  polyAdd xs (polyNeg ys)

def polyScale (k : Int) : List Int → List Int
  | [] => []
  | x :: xs => (k * x) :: polyScale k xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, ys => polyAdd (polyScale c ys) (0 :: polyMul cs ys)

/-- Trim trailing zeros so equal polynomials have identical canonical lists. -/
def polyTrim : List Int → List Int
  | [] => []
  | x :: xs =>
    match polyTrim xs with
    | [] => if x = 0 then [] else [x]
    | ys => x :: ys

theorem evalPoly_add (xs ys : List Int) (x : Int) :
    evalPoly (polyAdd xs ys) x = evalPoly xs x + evalPoly ys x := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases ys with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, evalPoly, ih bs]
      rw [Int.mul_add]
      omega

theorem evalPoly_neg (xs : List Int) (x : Int) :
    evalPoly (polyNeg xs) x = -evalPoly xs x := by
  induction xs with
  | nil => simp [polyNeg, evalPoly]
  | cons a as ih =>
    simp only [polyNeg, evalPoly, ih]
    have hmul : x * -evalPoly as x = -(x * evalPoly as x) := Int.mul_neg x (evalPoly as x)
    omega

theorem evalPoly_sub (xs ys : List Int) (x : Int) :
    evalPoly (polySub xs ys) x = evalPoly xs x - evalPoly ys x := by
  unfold polySub
  rw [evalPoly_add, evalPoly_neg]
  omega

theorem evalPoly_scale (k : Int) (xs : List Int) (x : Int) :
    evalPoly (polyScale k xs) x = k * evalPoly xs x := by
  induction xs with
  | nil => simp [polyScale, evalPoly]
  | cons a as ih =>
    simp only [polyScale, evalPoly, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]

theorem evalPoly_mul (xs ys : List Int) (x : Int) :
    evalPoly (polyMul xs ys) x = evalPoly xs x * evalPoly ys x := by
  induction xs with
  | nil => simp [polyMul, evalPoly]
  | cons a as ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih]
    rw [Int.add_mul, Int.mul_assoc, Int.zero_add]

theorem evalPoly_trim (xs : List Int) (x : Int) :
    evalPoly (polyTrim xs) x = evalPoly xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [polyTrim]
    cases h : polyTrim as with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      cases (inferInstance : Decidable (a = 0)) with
      | isTrue ha0 => subst ha0; simp [evalPoly, ← ih]
      | isFalse ha0 => simp [ha0, evalPoly, ← ih]
    | cons b bs =>
      rw [h] at ih
      simp only [evalPoly] at ih ⊢
      rw [ih]

/-- Compose `p(x + k)` by repeated Horner evaluation in the polynomial ring. -/
def polyShift (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => polyAdd [c] (polyMul [k, 1] (polyShift k cs))

theorem evalPoly_shift (k : Int) (cs : List Int) (x : Int) :
    evalPoly (polyShift k cs) x = evalPoly cs (x + k) := by
  induction cs with
  | nil => simp [polyShift, evalPoly]
  | cons a as ih =>
    simp only [polyShift, evalPoly_add, evalPoly_mul, evalPoly, ih]
    have h1 : k + x * (1 + 0) = x + k := by omega
    rw [Int.mul_zero, Int.add_zero, h1]

/-- If every coefficient of a nonempty list `cs` is strictly positive and `x ≥ 0`, then `evalPoly cs x > 0`. -/
def allPos : List Int → Bool
  | [] => false
  | [c] => decide (c > 0)
  | c :: cs => decide (c > 0) && allPos cs

theorem evalPoly_pos_of_allPos (cs : List Int) (x : Int) (hx : x ≥ 0) (h : allPos cs = true) :
    evalPoly cs x > 0 := by
  induction cs with
  | nil => simp [allPos] at h
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [allPos, decide_eq_true_eq] at h
      simp only [evalPoly]
      omega
    | cons c2 cs2 =>
      simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail : evalPoly (c2 :: cs2) x > 0 := ih h.2
      have hprod : x * evalPoly (c2 :: cs2) x ≥ 0 := Int.mul_nonneg hx (Int.le_of_lt htail)
      have hev : evalPoly (c :: c2 :: cs2) x = c + x * evalPoly (c2 :: cs2) x := rfl
      rw [hev]
      omega

theorem poly_shift_pos (cs : List Int) (k : Int) (h : allPos (polyTrim (polyShift k cs)) = true)
    (t : Nat) : evalPoly cs (Int.ofNat t + k) > 0 := by
  have h1 : evalPoly (polyTrim (polyShift k cs)) (Int.ofNat t) > 0 :=
    evalPoly_pos_of_allPos _ (Int.ofNat t) (Int.natCast_nonneg t) h
  rw [evalPoly_trim, evalPoly_shift] at h1
  exact h1

/-! ### Part 1: Theorem 1 — Exact K_4-free Turan optimality for all n ≥ 1, and critical boundary r = 4 -/

/-- Radicand bound: `(n^2 - 4)(n^2 + 8) + 36 = (n^2 + 2)^2`, hence `< (n^2 + 2)^2` for all `n`. -/
theorem turan3_radicand_identity (n : Int) :
    (n * n - 4) * (n * n + 8) + 36 = (n * n + 2) * (n * n + 2) := by
  have h : polyTrim (polySub
    (polyAdd (polyMul [-4, 0, 1] [8, 0, 1]) [36])
    (polyMul [2, 0, 1] [2, 0, 1])) = [] := by decide
  have hev := congrArg (fun p => evalPoly p n) h
  rw [evalPoly_trim, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_mul] at hev
  simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add] at hev
  have h1 : -4 + n * n = n * n - 4 := by omega
  have h2 : 8 + n * n = n * n + 8 := by omega
  have h3 : 2 + n * n = n * n + 2 := by omega
  rw [h1, h2, h3] at hev
  omega

theorem turan3_radicand_strict (n : Int) :
    (n * n - 4) * (n * n + 8) < (n * n + 2) * (n * n + 2) := by
  have h := turan3_radicand_identity n
  omega

/-- Exact identity for `n ≡ 1 (mod 3)`: `n^2(9n^2 + 6n - 15) - (3n^2 + n - 4)^2 = 8(n - 1)(n + 2)`. -/
theorem turan3_mod1_identity (n : Int) :
    n * n * (9 * n * n + 6 * n - 15) - (3 * n * n + n - 4) * (3 * n * n + n - 4) =
      8 * (n - 1) * (n + 2) := by
  have h : polyTrim (polySub
    (polySub (polyMul [0, 0, 1] [-15, 6, 9]) (polyMul [-4, 1, 3] [-4, 1, 3]))
    (polyMul [8] (polyMul [-1, 1] [2, 1]))) = [] := by decide
  have hev := congrArg (fun p => evalPoly p n) h
  rw [evalPoly_trim, evalPoly_sub, evalPoly_sub, evalPoly_mul, evalPoly_mul, evalPoly_mul, evalPoly_mul] at hev
  simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add] at hev
  have h1 : n * (n * 9) = 9 * n * n := by rw [← Int.mul_assoc, Int.mul_comm (n * n) 9, Int.mul_assoc]
  have h2 : n * (n * 3) = 3 * n * n := by rw [← Int.mul_assoc, Int.mul_comm (n * n) 3, Int.mul_assoc]
  have h3 : 6 * n = n * 6 := Int.mul_comm 6 n
  have h4 : 8 * (n - 1) * (n + 2) = 8 * ((-1 + n) * (2 + n)) := by
    rw [Int.mul_assoc]; congr 1; congr 1 <;> omega
  rw [h4]
  have h5 : n * n * (9 * n * n + 6 * n - 15) = n * n * (-15 + n * (6 + n * 9)) := by
    congr 1; rw [Int.mul_add, h1, ← h3]; omega
  have h6 : 3 * n * n + n - 4 = -4 + n * (1 + n * 3) := by
    rw [Int.mul_add, Int.mul_one, h2]; omega
  rw [h5, h6]
  omega

theorem turan3_mod1_strict (n : Int) (hn : n ≥ 4) :
    (3 * n * n + n - 4) * (3 * n * n + n - 4) < n * n * (9 * n * n + 6 * n - 15) := by
  have h := turan3_mod1_identity n
  have hpos : 8 * (n - 1) * (n + 2) > 0 := by
    have ha : 8 * (n - 1) > 0 := by omega
    have hb : n + 2 > 0 := by omega
    exact Int.mul_pos ha hb
  omega

/-- Exact identity for `n ≡ 2 (mod 3)`: `n^2(9n^2 - 6n - 15) - (3n^2 - n - 4)^2 = 8(n + 1)(n - 2)`. -/
theorem turan3_mod2_identity (n : Int) :
    n * n * (9 * n * n - 6 * n - 15) - (3 * n * n - n - 4) * (3 * n * n - n - 4) =
      8 * (n + 1) * (n - 2) := by
  have h : polyTrim (polySub
    (polySub (polyMul [0, 0, 1] [-15, -6, 9]) (polyMul [-4, -1, 3] [-4, -1, 3]))
    (polyMul [8] (polyMul [1, 1] [-2, 1]))) = [] := by decide
  have hev := congrArg (fun p => evalPoly p n) h
  rw [evalPoly_trim, evalPoly_sub, evalPoly_sub, evalPoly_mul, evalPoly_mul, evalPoly_mul, evalPoly_mul] at hev
  simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add] at hev
  have h1 : n * (n * 9) = 9 * n * n := by rw [← Int.mul_assoc, Int.mul_comm (n * n) 9, Int.mul_assoc]
  have h2 : n * (n * 3) = 3 * n * n := by rw [← Int.mul_assoc, Int.mul_comm (n * n) 3, Int.mul_assoc]
  have h3 : n * (-6) = -(6 * n) := by rw [Int.mul_neg, Int.mul_comm]
  have h3b : n * (-1) = -n := by rw [Int.mul_neg, Int.mul_one]
  have h4 : 8 * (n + 1) * (n - 2) = 8 * ((1 + n) * (-2 + n)) := by
    rw [Int.mul_assoc]; congr 1; congr 1 <;> omega
  rw [h4]
  have h5 : n * n * (9 * n * n - 6 * n - 15) = n * n * (-15 + n * (-6 + n * 9)) := by
    congr 1; rw [Int.mul_add, h1, h3]; omega
  have h6 : 3 * n * n - n - 4 = -4 + n * (-1 + n * 3) := by
    rw [Int.mul_add, h3b, h2]; omega
  rw [h5, h6]
  omega

theorem turan3_mod2_strict (n : Int) (hn : n ≥ 5) :
    (3 * n * n - n - 4) * (3 * n * n - n - 4) < n * n * (9 * n * n - 6 * n - 15) := by
  have h := turan3_mod2_identity n
  have hpos : 8 * (n + 1) * (n - 2) > 0 := by
    have ha : 8 * (n + 1) > 0 := by omega
    have hb : n - 2 > 0 := by omega
    exact Int.mul_pos ha hb
  omega

/-- Critical boundary for Turan monotonicity: `r - 2 ≤ √r` holds iff `r ∈ {2, 3, 4}`. -/
theorem critical_boundary_le4 (r : Nat) (hr2 : 2 ≤ r) (hr4 : r ≤ 4) :
    (r - 2) * (r - 2) ≤ r := by
  have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem critical_boundary_ge5 (t : Nat) :
    ((t + 5) - 2) * ((t + 5) - 2) > t + 5 := by
  have h : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hsub : t + 5 - 2 = t + 3 := by omega
  rw [hsub, h]
  omega

/-! ### Part 2: Theorem 2 — Universal cubic-sign breakdown certificate for EVERY r ≥ 5 -/

/-- Exact integer polynomial `r^2 - 6r + 6`: negative for `r ∈ {2,3,4}` and `≥ 1` for all `r ≥ 5`. -/
def polySurplus : List Int := [6, -6, 1]

theorem surplus_neg_le4 :
    evalPoly polySurplus 2 < 0 ∧ evalPoly polySurplus 3 < 0 ∧ evalPoly polySurplus 4 < 0 := by
  decide

theorem surplus_pos_ge5 (t : Nat) : evalPoly polySurplus (Int.ofNat t + 5) > 0 :=
  poly_shift_pos polySurplus 5 (by decide) t

/-- Numerator of `λ_2*(r) = (r^2 + 2r - 6) / (40 r^3)` is strictly positive for every `r ≥ 5`. -/
def polyL2Num : List Int := [-6, 2, 1]

theorem thm2_l2_pos_all_r_ge5 (t : Nat) : evalPoly polyL2Num (Int.ofNat t + 5) > 0 :=
  poly_shift_pos polyL2Num 5 (by decide) t

/-- Numerator of `160 r^3 (λ_1*(r) - λ_2*(r)) = 160 r^3 - 165 r^2 - 18 r + 42` is strictly positive for every `r ≥ 5`. -/
def polyL1MinusL2Num : List Int := [42, -18, -165, 160]

theorem thm2_l1_gt_l2_all_r_ge5 (t : Nat) : evalPoly polyL1MinusL2Num (Int.ofNat t + 5) > 0 :=
  poly_shift_pos polyL1MinusL2Num 5 (by decide) t

/-- Exact numerator `160 r^3 λ_1*(r) = 160 r^3 - 161 r^2 - 10 r + 18`. -/
def polyL1Num : List Int := [18, -10, -161, 160]

/-- Exact Ky Fan sum identity: `2 (160 r^3 λ_1*) + 4 (40 r^3 λ_2*) = 320 r^2 (r - 1) + 2 (r^2 - 6r + 6)`. -/
theorem thm2_sum_identity :
    polyTrim (polySub
      (polyAdd (polyScale 2 polyL1Num) (polyScale 4 polyL2Num))
      (polyAdd [0, 0, -320, 320] (polyScale 2 polySurplus))) = [] := by
  decide

/--
  Scaled cubic `-4096000 r^9 P(λ_1*(r))` built directly from `polyL1Num` and the exact coefficients of `P`.
-/
def polyNegPL1 : List Int :=
  let l1 := polyL1Num
  let l1_2 := polyMul l1 l1
  let l1_3 := polyMul l1_2 l1
  let term2 := polyMul [0, 0, -320, 160] l1_2
  let term1 := polyMul (polyMul [0, 0, 0, 1280] (polyMul [-1, 1] [1, -20])) l1
  let term0 := polyMul [0, 0, 0, 0, 10240] (polyMul [-1, 1] (polyMul [-2, 1] [-1, 20]))
  polyNeg (polyAdd (polySub l1_3 term2) (polyAdd term1 term0))

theorem thm2_negPL1_shifted_coeffs :
    polyTrim (polyShift 5 polyNegPL1) =
      [316501193, 1675385340, 2125468387, 1288758200, 447139451, 94136380, 11949281, 844480, 25600] := by
  decide

/-- Universal positivity: `-4096000 r^9 P(λ_1*(r)) > 0` (hence `P(λ_1*(r)) < 0`) for EVERY `r ≥ 5`! -/
theorem thm2_P_at_l1_neg_all_r_ge5 (t : Nat) :
    evalPoly polyNegPL1 (Int.ofNat t + 5) > 0 :=
  poly_shift_pos polyNegPL1 5 (by decide) t

/--
  Scaled cubic `+64000 r^9 P(λ_2*(r))` built directly from `polyL2Num` and the exact coefficients of `P`.
-/
def polyPosPL2 : List Int :=
  let l2 := polyL2Num
  let l2_2 := polyMul l2 l2
  let l2_3 := polyMul l2_2 l2
  let term2 := polyMul [0, 0, -80, 40] l2_2
  let term1 := polyMul (polyMul [0, 0, 0, 80] (polyMul [-1, 1] [1, -20])) l2
  let term0 := polyMul [0, 0, 0, 0, 160] (polyMul [-1, 1] (polyMul [-2, 1] [-1, 20]))
  polyAdd (polySub l2_3 term2) (polyAdd term1 term0)

theorem thm2_posPL2_shifted_coeffs :
    polyTrim (polyShift 5 polyPosPL2) =
      [1461389, 16098076, 19813731, 10621136, 3065279, 498636, 43241, 1560] := by
  decide

/-- Universal positivity: `+64000 r^9 P(λ_2*(r)) > 0` (hence `P(λ_2*(r)) > 0`) for EVERY `r ≥ 5`! -/
theorem thm2_P_at_l2_pos_all_r_ge5 (t : Nat) :
    evalPoly polyPosPL2 (Int.ofNat t + 5) > 0 :=
  poly_shift_pos polyPosPL2 5 (by decide) t

/-- Concrete minimal witness `G_5(14, 1, 16)` (`N = 82`): exact rational bracket on `P_82(x) = x^3 - 51x^2 - 896x + 2688`. -/
theorem witness82_cubic_bracket :
    (2688 : Int) > 0 ∧
    (26273 ^ 3 - 51 * 26273 ^ 2 * 10000 - 896 * 26273 * 10000 ^ 2 + 2688 * 10000 ^ 3 : Int) > 0 ∧
    (64287 ^ 3 - 51 * 64287 ^ 2 * 1000 - 896 * 64287 * 1000 ^ 2 + 2688 * 1000 ^ 3 : Int) < 0 ∧
    (2 * 64287 * 10 + 26273 : Int) > 1312000 := by
  decide

/-! ### Part 3: Theorem 3 — Exact Sylvester-Clebsch Hadamard base matrices H_4 and M_16 -/

def H4 (i j : Fin 4) : Int :=
  if i = j then 1 else -1

def popcount4 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

def M16 (i j : Fin 16) : Int :=
  if i = j then 1
  else
    let d := popcount4 (Nat.xor i.val j.val)
    if d = 1 ∨ d = 4 then 1 else -1

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem H4_properties :
    (∀ i : Fin 4, H4 i i = 1) ∧
    (∀ i j : Fin 4, H4 i j = H4 j i) ∧
    (∀ i : Fin 4, sumFin 4 (fun j => H4 i j) = -2) ∧
    (∀ i j : Fin 4, sumFin 4 (fun k => H4 i k * H4 k j) = if i = j then 4 else 0) := by
  decide

theorem M16_properties :
    (∀ i : Fin 16, M16 i i = 1) ∧
    (∀ i j : Fin 16, M16 i j = M16 j i) ∧
    (∀ i : Fin 16, sumFin 16 (fun j => M16 i j) = -4) ∧
    (∀ i j : Fin 16, sumFin 16 (fun k => M16 i k * M16 k j) = if i = j then 16 else 0) := by
  decide

/-! ### Part 4: Theorem 4 — Problem 3.32 exact integer inequalities -/

/-- Odd-r C_5 separation: `(14 + 6√5)/5 > 16/3` and `(16 - 6√5)/5 < 2`. -/
theorem thm4_c5_beats_turan :
    (18 * 18 * 5 : Int) > 38 * 38 ∧ (6 * 6 * 5 : Int) > 6 * 6 := by
  decide

/-- Theorem 4(c) exact rational arithmetic for Case 1 `(+,-,-)` (`61/25`) and Case 2 `(+,+,+)` (`√21/2`). -/
theorem thm4_r3_obstruction_rationals :
    (117 * 625 : Int) < 3721 * 20 ∧
    (58 * 40000 : Int) < 3721 * 625 ∧
    (3858677 * 3858677 * 8000 : Int) > (32000000 * 32000000 : Int) ∧
    (32 * 32 * 3 : Int) < 84 * 84 ∧ (21 : Int) < 24 := by
  decide

end NikiforovKyFan

#print axioms NikiforovKyFan.turan3_radicand_strict
#print axioms NikiforovKyFan.turan3_mod1_strict
#print axioms NikiforovKyFan.turan3_mod2_strict
#print axioms NikiforovKyFan.critical_boundary_le4
#print axioms NikiforovKyFan.critical_boundary_ge5
#print axioms NikiforovKyFan.thm2_l2_pos_all_r_ge5
#print axioms NikiforovKyFan.thm2_l1_gt_l2_all_r_ge5
#print axioms NikiforovKyFan.thm2_P_at_l1_neg_all_r_ge5
#print axioms NikiforovKyFan.thm2_P_at_l2_pos_all_r_ge5
#print axioms NikiforovKyFan.witness82_cubic_bracket
#print axioms NikiforovKyFan.H4_properties
#print axioms NikiforovKyFan.M16_properties
#print axioms NikiforovKyFan.thm4_c5_beats_turan
#print axioms NikiforovKyFan.thm4_r3_obstruction_rationals
