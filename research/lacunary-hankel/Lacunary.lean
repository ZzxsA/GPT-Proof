import Std

/-!
# Integer separation at a lacunary decimal cut
Formalization by GPT. Thanks to Mo Li and Ziwei Hong.

Section 2.2, following (2.5). The slope is (A + r/d)/Q.
We clear all denominators, so the two normalized coordinates are
|x|/Q and |residual A Q d r x y|/d. All input pairs are signed.
-/

namespace Lacunary

def residual (A Q d r x y : Int) : Int :=
  d * (A*x - Q*y) + r*x

/-- A decimal numerator ending in 1 is a unit modulo every power of 10. -/
theorem cancelDecimal (n : Nat) (a x : Int)
    (h : (10 : Int)^n ∣ (10*a+1)*x) : (10 : Int)^n ∣ x := by
  induction n generalizing x with
  | zero => rw [Int.pow_zero]; exact Int.one_dvd x
  | succ n ih =>
    rw [Int.pow_succ, Int.mul_comm _ 10] at h
    obtain ⟨z,hz⟩ := h
    rw [Int.mul_assoc] at hz
    have hx : 10 ∣ x := by
      refine ⟨10^n*z - a*x, ?_⟩
      rw [Int.add_mul, Int.one_mul, Int.mul_assoc] at hz
      rw [Int.mul_sub]
      omega
    obtain ⟨u, rfl⟩ := hx
    rw [Int.mul_left_comm] at hz
    have hu := ih u ⟨z, Int.eq_of_mul_eq_mul_left (by decide : (10:Int) ≠ 0) hz⟩
    obtain ⟨v, rfl⟩ := hu
    exact ⟨v, by rw [Int.pow_succ, Int.mul_comm _ 10, Int.mul_assoc]⟩

/-- A gap in the first coordinate forces a gap in the second. -/
theorem separation (A Q d r x y : Int) (hQ : 0 < Q)
    (reduced : ∀ t : Int, Q ∣ A*t → Q ∣ t)
    (small : 2 * r.natAbs * Q.natAbs ≤ d.natAbs)
    (nonzero : x ≠ 0 ∨ y ≠ 0) (short : x.natAbs < Q.natAbs) :
    d.natAbs ≤ 2 * (residual A Q d r x y).natAbs := by
  have gap : A*x - Q*y ≠ 0 := by
    intro he
    have heq := Int.sub_eq_zero.mp he
    have divx : Q ∣ x := reduced x ⟨y,heq⟩
    by_cases hx : x = 0
    · rw [hx, Int.mul_zero] at heq
      have hy := (Int.mul_eq_zero.mp heq.symm).resolve_left (by omega)
      exact nonzero.elim (fun h => h hx) (fun h => h hy)
    · have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr divx)
      omega
  have lower := Nat.le_mul_of_pos_right d.natAbs (Int.natAbs_pos.mpr gap)
  have upper := Int.natAbs_sub_le (residual A Q d r x y) (r*x)
  unfold residual at upper
  rw [Int.add_sub_cancel, Int.natAbs_mul, Int.natAbs_mul r x] at upper
  have tail := Nat.mul_le_mul_left r.natAbs (Nat.le_of_lt short)
  rw [Nat.mul_assoc] at small
  unfold residual
  omega

/-- The rational truncation itself supplies the upper witness. -/
theorem witness (A Q d r : Int) (small : 2 * r.natAbs * Q.natAbs ≤ d.natAbs) :
    2 * (residual A Q d r Q A).natAbs ≤ d.natAbs := by
  unfold residual
  rw [Int.mul_comm A Q, Int.sub_self, Int.mul_zero, Int.zero_add, Int.natAbs_mul]
  rwa [Nat.mul_assoc] at small

/-- The full, two-sided finite assertion. No optimization oracle is used. -/
theorem decimalBox (n : Nat) (a d r : Int) (hd : 0 < d)
    (small : 2 * r.natAbs * ((10:Int)^n).natAbs ≤ d.natAbs) :
    let Q := (10:Int)^n
    let A := 10*a+1
    (∀ x y : Int, x ≠ 0 ∨ y ≠ 0 →
      Q.natAbs ≤ x.natAbs ∨ d.natAbs ≤ 2 * (residual A Q d r x y).natAbs) ∧
    (0 < Q ∧ 0 < d ∧ 2 * (residual A Q d r Q A).natAbs ≤ d.natAbs) := by
  have hQ : 0 < (10:Int)^n := by
    clear small
    induction n with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; omega
  dsimp only
  refine ⟨?_, hQ, hd, witness _ _ _ _ small⟩
  intro x y hxy
  by_cases h : x.natAbs < ((10:Int)^n).natAbs
  · exact Or.inr (separation _ _ _ _ _ _ hQ (cancelDecimal n a) small hxy h)
  · exact Or.inl (by omega)

/-! The j-th truncation has numerator numer j and denominator denom j.
    The zeroth truncation is zero, with denominator 10. -/

def width : Nat → Nat
  | 0 => 1
  | j+1 => width j + width j * j

theorem factorialStep (j : Nat) : width (j+1) = width j * (j+1) := by
  rw [width, Nat.mul_succ, Nat.add_comm]

def denom (j : Nat) : Nat := 10 ^ width j
def jump (j : Nat) : Nat := 10 ^ (width j * j)

def numer : Nat → Nat
  | 0 => 0
  | j+1 => numer j * jump j + 1

theorem denomStep (j : Nat) : denom (j+1) = denom j * jump j := by
  simp only [denom, jump, width, Nat.pow_add]

private theorem widthPos (j : Nat) : 1 ≤ width j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem widthMono (j k : Nat) : width j ≤ width (j+k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem largeJump (j k : Nat) (hj : 2 ≤ j) :
    2 * denom j + 1 ≤ jump (j+k) := by
  have hw := widthMono j k
  have hp := widthPos j
  have he := Nat.mul_le_mul hw (show 2 ≤ j+k by omega)
  have h := Nat.pow_le_pow_right (by decide : 0 < 10)
    (show width j + 1 ≤ width (j+k)*(j+k) by omega)
  rw [Nat.pow_succ] at h
  have : 1 ≤ 10 ^ width j := Nat.pow_le_pow_right (by decide : 0 < 10)
    (show 0 ≤ width j by omega)
  unfold denom jump
  omega

/-- Denominator clearing for *every* later truncation. One spare unit
of slack absorbs the next digit when passing from k to k+1. -/
theorem tailBound (j k : Nat) (hj : 2 ≤ j) :
    ∃ d r : Nat, denom (j+k) = denom j*d ∧ numer (j+k) = numer j*d+r ∧
                 2*r*denom j + 1 ≤ d := by
  induction k with
  | zero => exact ⟨1,0,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨d,r,hd,hr,h⟩ := ih
    let f := jump (j+k)
    refine ⟨d*f, r*f+1, ?_, ?_, ?_⟩
    · rw [Nat.add_succ, denomStep, hd, Nat.mul_assoc]
    · rw [Nat.add_succ, numer, hr, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    · have hh := Nat.mul_le_mul_right f h
      have hf : 2 * denom j + 1 ≤ f := largeJump j k hj
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm (2*r)] at hh
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, ← Nat.mul_assoc 2 r f]
      omega


private theorem castPow (n : Nat) : ((10^n : Nat) : Int) = (10:Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]; rfl

private theorem finalDigit (j : Nat) (hj : 2 ≤ j) :
    ∃ a : Nat, numer j = 10*a+1 := by
  cases j with
  | zero => omega
  | succ j =>
    have h := Nat.le_mul_of_pos_right (width j) (show 0 < j by omega)
    have hp := widthPos j
    have hd : width j*j = width j*j - 1 + 1 := by omega
    refine ⟨numer j * 10^(width j*j-1), ?_⟩
    rw [numer, jump, hd, Nat.pow_succ, Nat.add_sub_cancel, ← Nat.mul_assoc,
        Nat.mul_comm _ 10]

/-- Both bounds at any cut j ≥ 2, simultaneously valid for any later
cut j+k. The first two identities identify the slope with L_(j+k). -/
theorem factorialBox (j k : Nat) (hj : 2 ≤ j) :
    let Q : Int := denom j
    let A : Int := numer j
    ∃ d r : Nat, denom (j+k) = denom j*d ∧ numer (j+k) = numer j*d+r ∧
      (∀ x y : Int, x ≠ 0 ∨ y ≠ 0 →
        Q.natAbs ≤ x.natAbs ∨ d ≤ 2 * (residual A Q d r x y).natAbs) ∧
      (0 < Q ∧ 0 < d ∧ 2 * (residual A Q d r Q A).natAbs ≤ d) := by
  obtain ⟨d,r,hd,hr,h⟩ := tailBound j k hj
  obtain ⟨a,ha⟩ := finalDigit j hj
  refine ⟨d,r,hd,hr,?_⟩
  have ht : 2 * (r:Int).natAbs * ((10:Int)^width j).natAbs ≤ (d:Int).natAbs := by
    rw [← castPow, Int.natAbs_ofNat, Int.natAbs_ofNat, Int.natAbs_ofNat]
    exact Nat.le_of_succ_le h
  have hb := decimalBox (width j) a d r (Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) ht
  rw [ha, Int.ofNat_add, Int.ofNat_mul, denom, castPow]
  exact ⟨hb.1, hb.2.1, Int.ofNat_lt.mp hb.2.2.1, hb.2.2.2⟩

#print axioms factorialBox


/-- Numerator of L_j x - y when the denominator is denom j. -/
def err (j : Nat) (x y : Int) : Int := (numer j : Int)*x - (denom j : Int)*y

/-- Direct statement with exactly the truncations of the series. -/
theorem truncationEstimate (j k : Nat) (hj : 2 ≤ j) :
    ∃ d : Nat, 0 < d ∧ denom (j+k) = denom j*d ∧
      (∀ x y : Int, x ≠ 0 ∨ y ≠ 0 →
        denom j ≤ x.natAbs ∨ d ≤ 2 * (err (j+k) x y).natAbs) ∧
      (0 < denom j ∧ 2 * (err (j+k) (denom j) (numer j)).natAbs ≤ d) := by
  obtain ⟨d,r,hd,hr,hl,hq,hpos,hu⟩ := factorialBox j k hj
  have convertErr (x y : Int) :
      err (j+k) x y = residual (numer j) (denom j) d r x y := by
    unfold err residual
    rw [hr, hd, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul, Int.add_mul,
        Int.mul_sub, Int.mul_comm (numer j : Int) (d : Int),
        Int.mul_comm (denom j : Int) (d : Int), Int.mul_assoc, Int.mul_assoc (d : Int) (denom j : Int)]
    omega
  refine ⟨d,hpos,hd,?_,Int.ofNat_lt.mp hq,?_⟩
  · intro x y hxy
    rw [convertErr]
    exact hl x y hxy
  · rw [convertErr]
    exact hu

#print axioms truncationEstimate
#print axioms decimalBox
end Lacunary
